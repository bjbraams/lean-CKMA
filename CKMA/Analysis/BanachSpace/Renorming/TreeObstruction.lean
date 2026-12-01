/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.BanachSpace.Renorming.TreeConvexity

import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Group.SeparationQuotient
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Separated dyadic tree heights in superreflexive spaces

Large finite trees give an infinite separated tree in the completion of a
normed ultrafilter quotient. The quotient is finitely representable in the
original space because its finite-dimensional subspaces lift to bounded
sequences and the coordinate norms converge uniformly on compact spheres.
The closed span of the tree is separable. In a reflexive space, Baire's theorem
and Krein–Milman produce a slice of the weakly compact convex hull in which two
children of a sufficiently high parent must be close.
-/

noncomputable section

namespace CKMA

open Filter Function Metric NormedSpace Set TopologicalSpace Topology UniformSpace
open scoped BoundedContinuousFunction

section LocalModels

variable {V E ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ V]

/-- Equicontinuity promotes pointwise convergence of the image norms to almost
isometry on the whole finite-dimensional space. -/
private theorem exists_almost_isometry_of_tendsto_norm {l : Filter ι} [NeBot l]
    (T : ι → V →L[ℝ] E) {M : ℝ} (hM : 0 ≤ M) (hT : ∀ i x, ‖T i x‖ ≤ M * ‖x‖)
    (ht : ∀ x, Tendsto (fun i ↦ ‖T i x‖) l (𝓝 ‖x‖)) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, ∀ x : V, (1 - ε) * ‖x‖ ≤ ‖T i x‖ ∧ ‖T i x‖ ≤ (1 + ε) * ‖x‖ := by
  let δ := ε / (2 * (M + 1))
  have hM₁ : 0 < M + 1 := by linarith
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hMδ : M * δ ≤ ε / 2 := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < 2 * (M + 1) by positivity)]
    nlinarith
  obtain ⟨K, hK, hf, hcover⟩ := (isCompact_sphere (0 : V) 1).finite_cover_balls hδ
  have hlim (y : V) (hy : y ∈ K) : ∀ᶠ i in l, |‖T i y‖ - 1| < ε / 2 := by
    have hny : ‖y‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hK hy
    simpa only [hny, Real.dist_eq] using Metric.tendsto_nhds.mp (ht y) (ε / 2) (half_pos hε)
  obtain ⟨i, hi⟩ := (hf.eventually_all.mpr hlim).exists
  have hSphere (x : V) (hx : ‖x‖ = 1) : 1 - ε ≤ ‖T i x‖ ∧ ‖T i x‖ ≤ 1 + ε := by
    have hIn : x ∈ sphere (0 : V) 1 := by simpa only [mem_sphere, dist_zero_right] using hx
    obtain ⟨y, hy, hxδ⟩ := mem_iUnion₂.mp (hcover hIn)
    have hDist : ‖x - y‖ < δ := by simpa only [mem_ball, dist_eq_norm] using hxδ
    have hup : ‖T i (x - y)‖ ≤ ε / 2 :=
      (hT i _).trans ((mul_le_mul_of_nonneg_left hDist.le hM).trans hMδ)
    have hh := abs_lt.mp (hi y hy)
    have hleft := norm_sub_norm_le (T i y) (T i x)
    have hright := norm_sub_norm_le (T i x) (T i y)
    rw [map_sub] at hup
    rw [norm_sub_rev] at hleft
    constructor <;> linarith only [hup, hh.1, hh.2, hleft, hright]
  refine ⟨i, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hh := hSphere _ hnorm
  simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
    ← div_eq_inv_mul] at hh
  exact ⟨(le_div_iff₀ hn).mp hh.1, (div_le_iff₀ hn).mp hh.2⟩

end LocalModels

section Limit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded real sequence has an ultrafilter limit. -/
private theorem tendsto_limUnder_ultrafilter_of_mem_Icc (u : Ultrafilter ℕ)
    (f : ℕ → ℝ) {a b : ℝ} (h : ∀ n, f n ∈ Icc a b) :
    Tendsto f (u : Filter ℕ) (𝓝 (limUnder (u : Filter ℕ) f)) := by
  have hm : ((u.map f : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Icc a b) := by
    apply le_principal_iff.mpr
    change ∀ᶠ n in (u : Filter ℕ), f n ∈ Icc a b
    exact Eventually.of_forall h
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map f) hm
  exact tendsto_nhds_limUnder ⟨x, hx⟩

/-- The ultrafilter limit of the coordinate norms is a seminorm. -/
private def ultrafilterSeminorm (u : Ultrafilter ℕ) : Seminorm ℝ (ℕ →ᵇ E) := by
  let p (x : ℕ →ᵇ E) := limUnder (u : Filter ℕ) (fun n ↦ ‖x n‖)
  have hp (x : ℕ →ᵇ E) : Tendsto (fun n ↦ ‖x n‖) (u : Filter ℕ) (𝓝 (p x)) :=
    tendsto_limUnder_ultrafilter_of_mem_Icc u _ (fun n ↦ ⟨norm_nonneg _, x.norm_coe_le_norm n⟩)
  apply Seminorm.of p
  · intro x y
    apply le_of_tendsto_of_tendsto (hp (x + y)) ((hp x).add (hp y))
    exact Eventually.of_forall fun n ↦ norm_add_le (x n) (y n)
  · intro c x
    apply tendsto_nhds_unique (hp (c • x))
    exact ((hp x).const_mul ‖c‖).congr (fun n ↦ (norm_smul c (x n)).symm)

/-- Convergence of coordinate norms to the ultrapower seminorm. -/
private theorem tendsto_ultrafilterSeminorm (u : Ultrafilter ℕ) (x : ℕ →ᵇ E) :
    Tendsto (fun n ↦ ‖x n‖) (u : Filter ℕ) (𝓝 (ultrafilterSeminorm u x)) :=
  tendsto_limUnder_ultrafilter_of_mem_Icc u _ fun n ↦ ⟨norm_nonneg _, x.norm_coe_le_norm n⟩

/-- A copy of the bounded sequences with the ultrafilter seminorm. -/
private def WithUltrafilterSeminorm (E : Type*) [NormedAddCommGroup E] (_u : Ultrafilter ℕ) := ℕ →ᵇ E

private instance (u : Ultrafilter ℕ) : SeminormedAddCommGroup (WithUltrafilterSeminorm E u) :=
  (ultrafilterSeminorm u).toAddGroupSeminorm.toSeminormedAddCommGroup

private instance (u : Ultrafilter ℕ) : Module ℝ (WithUltrafilterSeminorm E u) :=
  inferInstanceAs (Module ℝ (ℕ →ᵇ E))

private instance (u : Ultrafilter ℕ) : NormedSpace ℝ (WithUltrafilterSeminorm E u) where
  toModule := inferInstanceAs (Module ℝ (WithUltrafilterSeminorm E u))
  norm_smul_le a x := (map_smul_eq_mul (ultrafilterSeminorm u) a x).le

/-- The normed separation quotient for the ultrafilter seminorm. -/
private abbrev UltrafilterQuotient (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Ultrafilter ℕ) := SeparationQuotient (WithUltrafilterSeminorm E u)

/-- Projection of a bounded sequence into the ultrafilter quotient. -/
private def toUltrafilterQuotient (u : Ultrafilter ℕ) : (ℕ →ᵇ E) →ₗ[ℝ] UltrafilterQuotient E u :=
  (SeparationQuotient.mkCLM ℝ (WithUltrafilterSeminorm E u)).toLinearMap

/-- Every element of the ultrafilter quotient is represented by a bounded sequence. -/
private theorem surjective_toUltrafilterQuotient (u : Ultrafilter ℕ) :
    Function.Surjective (toUltrafilterQuotient (E := E) u) := by
  intro q
  obtain ⟨x, hx⟩ := (@SeparationQuotient.surjective_mk (WithUltrafilterSeminorm E u) _) q
  exact ⟨(x : ℕ →ᵇ E), hx⟩

/-- The norm of the projected sequence is the ultrafilter limit of its coordinate norms. -/
private theorem tendsto_norm_toUltrafilterQuotient (u : Ultrafilter ℕ) (x : ℕ →ᵇ E) :
    Tendsto (fun n ↦ ‖x n‖) (u : Filter ℕ) (𝓝 ‖toUltrafilterQuotient u x‖) := by
  have he : ‖toUltrafilterQuotient u x‖ = ultrafilterSeminorm u x :=
    @SeparationQuotient.norm_mk (WithUltrafilterSeminorm E u) _ x
  rw [he]
  exact tendsto_ultrafilterSeminorm u x

/-- Any finite-dimensional subspace of the quotient has almost isometric realizations
in the original space. A linear section gives bounded-sequence representatives. -/
private theorem finitelyRepresentable_ultrafilterQuotient (u : Ultrafilter ℕ) :
    TauCeti.FinitelyRepresentable ℝ (UltrafilterQuotient E u) E := by
  apply TauCeti.finitelyRepresentable_iff.mpr
  intro S hS ε hε
  obtain ⟨R, hR⟩ := (toUltrafilterQuotient (E := E) u).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (surjective_toUltrafilterQuotient u))
  let L : S →L[ℝ] (ℕ →ᵇ E) := (R.comp S.subtype).toContinuousLinearMap
  let eval (n : ℕ) : (ℕ →ᵇ E) →ₗ[ℝ] E :=
    { toFun := fun f ↦ f n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let T (n : ℕ) : S →L[ℝ] E := ((eval n).comp L.toLinearMap).mkContinuous ‖L‖ fun x ↦
    ((L x).norm_coe_le_norm n).trans (L.le_opNorm _)
  have hT (n : ℕ) (x : S) : ‖T n x‖ ≤ ‖L‖ * ‖x‖ :=
    ((L x).norm_coe_le_norm n).trans (L.le_opNorm _)
  have hL (x : S) : toUltrafilterQuotient u (L x) = (x : UltrafilterQuotient E u) := by
    exact DFunLike.congr_fun hR (x : UltrafilterQuotient E u)
  have ht (x : S) : Tendsto (fun n ↦ ‖T n x‖) (u : Filter ℕ) (𝓝 ‖x‖) := by
    change Tendsto (fun n ↦ ‖L x n‖) (u : Filter ℕ) (𝓝 ‖(x : UltrafilterQuotient E u)‖)
    rw [← hL x]
    exact tendsto_norm_toUltrafilterQuotient u (L x)
  obtain ⟨n, hn⟩ := exists_almost_isometry_of_tendsto_norm T (norm_nonneg L) hT ht hε
  exact ⟨T n, hn⟩

/-- The completed ultrafilter quotient is finitely representable in the original space. -/
private theorem finitelyRepresentable_ultrafilterCompletion (u : Ultrafilter ℕ) :
    TauCeti.FinitelyRepresentable ℝ (Completion (UltrafilterQuotient E u)) E :=
  (TauCeti.finitelyRepresentable_completion ℝ (UltrafilterQuotient E u)).trans
    (finitelyRepresentable_ultrafilterQuotient u)

end Limit

section CompactJoins

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
  [ContinuousAdd V] [ContinuousSMul ℝ V]

/-- The union of the segments joining two compact sets is compact. -/
private theorem isCompact_convexJoin_real {A B : Set V} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (convexJoin ℝ A B) := by
  let L (p : ℝ × (V × V)) := p.1 • p.2.1 + (1 - p.1) • p.2.2
  have he : convexJoin ℝ A B = L '' (Icc (0 : ℝ) 1 ×ˢ (A ×ˢ B)) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨a, ha, b, hb, r, s, hr, hs, hsum, rfl⟩ := mem_convexJoin.mp hx
      have hs' : s = 1 - r := by linarith
      refine ⟨(r, a, b), ⟨⟨hr, by linarith⟩, ha, hb⟩, ?_⟩
      change r • a + (1 - r) • b = r • a + s • b
      rw [hs']
    · rintro ⟨⟨r, a, b⟩, ⟨hr, ha, hb⟩, rfl⟩
      exact mem_convexJoin.mpr ⟨a, ha, b, hb, r, 1 - r, hr.1, sub_nonneg.mpr hr.2, by ring, rfl⟩
  rw [he]
  exact (isCompact_Icc.prod (hA.prod hB)).image (by fun_prop)

/-- A finite union of compact convex sets has compact convex hull. -/
private theorem isCompact_convexHull_finset_iUnion {ι : Type*} (t : Finset ι) (D : ι → Set V)
    (hD : ∀ i, IsCompact (D i)) (hC : ∀ i, Convex ℝ (D i)) :
    IsCompact (convexHull ℝ (⋃ i ∈ t, D i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.set_biUnion_insert]
    by_cases hI : (D i).Nonempty
    · by_cases hT : (⋃ j ∈ t, D j).Nonempty
      · rw [convexHull_union hI hT, (hC i).convexHull_eq]
        exact isCompact_convexJoin_real (hD i) ih
      · simpa only [Set.not_nonempty_iff_eq_empty.mp hT, union_empty, (hC i).convexHull_eq] using hD i
    · simpa only [Set.not_nonempty_iff_eq_empty.mp hI, empty_union] using ih

end CompactJoins

section Separation

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]

/-- A compact subset of a compact convex set can be strictly separated from any
extreme point it omits. Each point of the compact subset lies in a closed cut of
the original set. Finitely many such cuts have compact convex hull and omit the
extreme point. -/
private theorem exists_dual_lt_of_mem_extremePoints_of_isCompact {A K : Set V}
    (hK : IsCompact K) (hC : Convex ℝ K) (hA : IsCompact A) (hAK : A ⊆ K)
    {x : V} (hx : x ∈ K.extremePoints ℝ) (hxA : x ∉ A) :
    ∃ (f : StrongDual ℝ V) (c : ℝ), (∀ y ∈ A, f y < c) ∧ c < f x := by
  classical
  have hD (a : A) : ∃ f : StrongDual ℝ V, f x < f a :=
    geometric_hahn_banach_point_point fun he ↦ hxA (he.symm ▸ a.property)
  choose f hf using hD
  let m (a : A) := (f a x + f a a) / 2
  let U (a : A) := {y : V | m a < f a y}
  let D (a : A) := K ∩ {y : V | m a ≤ f a y}
  have hU (a : A) : IsOpen (U a) := isOpen_lt continuous_const (f a).continuous
  have hAcover : A ⊆ ⋃ a, U a := by
    intro a ha
    refine mem_iUnion.mpr ⟨⟨a, ha⟩, ?_⟩
    change m ⟨a, ha⟩ < f ⟨a, ha⟩ a
    dsimp only [m]
    linarith only [hf ⟨a, ha⟩]
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover U hU hAcover
  have hDc (a : A) : IsCompact (D a) :=
    hK.inter_right (isClosed_le continuous_const (f a).continuous)
  have hDconv (a : A) : Convex ℝ (D a) :=
    hC.inter (convex_halfSpace_ge (f a).toLinearMap.isLinear (m a))
  have hDout (a : A) : D a ⊆ K \ {x} := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    intro he
    change y = x at he
    have H := hy.2
    change m a ≤ f a y at H
    rw [he] at H
    dsimp only [m] at H
    linarith only [H, hf a]
  let S := ⋃ i ∈ t, D i
  have hSub : A ⊆ S := by
    intro a ha
    obtain ⟨i, hi, hia⟩ := mem_iUnion₂.mp (ht ha)
    exact mem_iUnion₂.mpr ⟨i, hi, hAK ha, (show m i < f i a from hia).le⟩
  have hS : S ⊆ K \ {x} := by
    intro y hy
    obtain ⟨i, _, hiy⟩ := mem_iUnion₂.mp hy
    exact hDout i hiy
  have hNo : x ∉ convexHull ℝ S :=
    fun h ↦ (hC.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hx).2 (convexHull_mono hS h)
  obtain ⟨g, c, hg, hcx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
    (isCompact_convexHull_finset_iUnion t D hDc hDconv).isClosed hNo
  exact ⟨g, c, fun y hy ↦ hg y (subset_convexHull ℝ _ (hSub hy)), hcx⟩

end Separation

section WeaklyCompact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private instance : LocallyConvexSpace ℝ (WeakSpace ℝ E) :=
  inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ E).flip))

/-- Closed balls are closed in the weak topology. -/
private theorem isClosed_toWeakSpace_closedBall_real (x : E) (r : ℝ) :
    IsClosed (toWeakSpace ℝ E '' closedBall x r) := by
  rw [← closure_eq_iff_isClosed, ← (convex_closedBall x r).toWeakSpace_closure ℝ,
    isClosed_closedBall.closure_eq]

/-- In a separable Banach space, the weak closure of the extreme points of a
nonempty weakly compact convex set has a nonempty relatively weakly open
subset lying in a ball of any prescribed positive radius. -/
private theorem exists_isOpen_extremeClosure_subset_ball [SeparableSpace E]
    {K : Set (WeakSpace ℝ E)} (hK : IsCompact K) (hne : K.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    ∃ u : E, ∃ U : Set (WeakSpace ℝ E), IsOpen U ∧
      (U ∩ K.extremePoints ℝ).Nonempty ∧
      U ∩ closure (K.extremePoints ℝ) ⊆ toWeakSpace ℝ E '' closedBall u r := by
  let S := closure (K.extremePoints ℝ)
  have hS : IsCompact S := hK.of_isClosed_subset isClosed_closure
    (closure_minimal extremePoints_subset hK.isClosed)
  have hE : (K.extremePoints ℝ).Nonempty := hK.extremePoints_nonempty hne
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hSnon : Nonempty S := ⟨⟨hE.choose, subset_closure hE.choose_spec⟩⟩
  let _ : Nonempty S := hSnon
  obtain ⟨d, hd⟩ := exists_dense_seq E
  let B (n : ℕ) := (Subtype.val : S → WeakSpace ℝ E) ⁻¹' (toWeakSpace ℝ E '' closedBall (d n) r)
  have hB (n : ℕ) : IsClosed (B n) := (isClosed_toWeakSpace_closedBall_real (d n) r).preimage continuous_subtype_val
  have hcover : ⋃ n, B n = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    let y := (toWeakSpace ℝ E).symm (x : WeakSpace ℝ E)
    obtain ⟨n, hn⟩ := hd.exists_dist_lt y hr
    exact mem_iUnion.mpr ⟨n, y, mem_closedBall.mpr hn.le, (toWeakSpace ℝ E).apply_symm_apply _⟩
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hB hcover
  obtain ⟨U, hU, hEq⟩ := isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior (B n)))
  obtain ⟨x, hx⟩ := hn
  have hxU : (x : WeakSpace ℝ E) ∈ U := by
    rw [← hEq] at hx
    exact hx
  obtain ⟨y, hyU, hyK⟩ := mem_closure_iff.mp x.property U hU hxU
  refine ⟨d n, U, hU, ⟨y, hyU, hyK⟩, ?_⟩
  intro z hz
  have hzin : (⟨z, hz.2⟩ : S) ∈ interior (B n) := hEq ▸ (show (⟨z, hz.2⟩ : S) ∈
    (Subtype.val : S → WeakSpace ℝ E) ⁻¹' U from hz.1)
  have hmem : (⟨z, hz.2⟩ : S) ∈ B n := interior_subset hzin
  exact hmem

/-- A bounded midpoint tree in a separable reflexive space cannot have a positive
lower bound on the distance between all siblings. The weakly compact convex hull
admits a slice of small norm diameter, forcing two children to be close when
their parent's slice functional value is sufficiently near the supremum. -/
private theorem not_exists_infinite_separatedDyadicTree_reflexive [SeparableSpace E]
    (hR : Function.Surjective (inclusionInDoubleDual ℝ E)) {ε : ℝ} (hε : 0 < ε)
    (x : List Bool → E) (hb : ∀ s, ‖x s‖ ≤ 1)
    (ht : ∀ s, x s = (1 / 2 : ℝ) • (x (s ++ [false]) + x (s ++ [true])))
    (hsep : ∀ s, ε ≤ ‖x (s ++ [false]) - x (s ++ [true])‖) : False := by
  let op := toWeakSpace ℝ E
  let Y := range fun s ↦ op (x s)
  let B := op '' closedBall (0 : E) 1
  let K := closure (convexHull ℝ Y)
  have hB := isClosed_toWeakSpace_closedBall_real (0 : E) 1
  have hBC : Convex ℝ B := (convex_closedBall _ _).linear_image op.toLinearMap
  have hYB : Y ⊆ B := by
    rintro _ ⟨s, rfl⟩
    exact mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hb s))
  have hKB : K ⊆ B := closure_minimal (convexHull_min hYB hBC) hB
  have hK : IsCompact K := (TauCeti.isCompact_toWeakSpace_closedBall hR 0 1).of_isClosed_subset
    isClosed_closure hKB
  have hKC : Convex ℝ K := (convex_convexHull ℝ Y).closure
  have hYK : Y ⊆ K := (subset_convexHull ℝ Y).trans subset_closure
  have hKne : K.Nonempty := ⟨op (x []), hYK (mem_range_self [])⟩
  let S := closure (K.extremePoints ℝ)
  have hSK : S ⊆ K := closure_minimal extremePoints_subset hK.isClosed
  have hS : IsCompact S := hK.of_isClosed_subset isClosed_closure hSK
  let r := ε / 8
  have hr : 0 < r := by dsimp only [r]; positivity
  obtain ⟨u, U, hU, ⟨v, hvU, hvE⟩, hloc⟩ :=
    exists_isOpen_extremeClosure_subset_ball hK hKne hr
  let A := S \ U
  have hA : IsCompact A := hS.diff hU
  have hAK : A ⊆ K := fun _ h ↦ hSK h.1
  have hvA : v ∉ A := fun h ↦ h.2 hvU
  obtain ⟨f, c, hfA, hcv⟩ := exists_dual_lt_of_mem_extremePoints_of_isCompact hK hKC hA hAK hvE hvA
  let F : E →L[ℝ] ℝ := f.comp (toWeakSpaceCLM ℝ E)
  let M := sSup (f '' Y)
  have hMbd : BddAbove (f '' Y) := (hK.image f.continuous).bddAbove.mono (image_mono hYK)
  have hMY (s : List Bool) : F (x s) ≤ M :=
    le_csSup hMbd (mem_image_of_mem f (mem_range_self s))
  have hMK : K ⊆ {y | f y ≤ M} := by
    apply closure_minimal _ (isClosed_le f.continuous continuous_const)
    apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear M)
    rintro _ ⟨s, rfl⟩
    exact hMY s
  have hcM : c < M := hcv.trans_le (hMK hvE.1)
  let R := 1 + ‖u‖
  let κ := R / (M - c)
  have hκ : 0 ≤ κ := div_nonneg (by dsimp only [R]; positivity) (sub_pos.mpr hcM).le
  have hκR : κ * (M - c) = R := div_mul_cancel₀ _ (sub_pos.mpr hcM).ne'
  let W := {y : E | ‖y - u‖ + κ * F y ≤ r + κ * M}
  have hWclosed : IsClosed W := isClosed_le (by fun_prop) continuous_const
  have hWconvOn : ConvexOn ℝ univ fun y : E ↦ ‖y - u‖ + κ * F y := by
    refine ⟨convex_univ, fun a _ b _ p q hp hq hpq ↦ ?_⟩
    have he : p • a + q • b - u = p • (a - u) + q • (b - u) := by
      rw [smul_sub, smul_sub]
      rw [show p • a - p • u + (q • b - q • u) = (p • a + q • b) - (p + q) • u by
        rw [add_smul]; abel, hpq, one_smul]
    have hn := (norm_add_le (p • (a - u)) (q • (b - u)))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg hq] at hn
    simp only [he, map_add, map_smul, smul_eq_mul]
    linarith only [hn]
  have hWconv : Convex ℝ W := by
    simpa only [mem_univ, true_and] using hWconvOn.convex_le (r + κ * M)
  have hWeakW : IsClosed (op '' W) := by
    rw [← closure_eq_iff_isClosed, ← hWconv.toWeakSpace_closure ℝ, hWclosed.closure_eq]
  have hEw : K.extremePoints ℝ ⊆ op '' W := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hKB hy.1
    have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    refine ⟨z, ?_, rfl⟩
    have hFy : F z ≤ M := hMK hy.1
    change ‖z - u‖ + κ * F z ≤ r + κ * M
    by_cases h : op z ∈ U
    · have hsmall := hloc ⟨h, subset_closure hy⟩
      obtain ⟨w, hw, hwz⟩ := hsmall
      have hw' : w = z := op.injective hwz
      subst w
      have H : ‖z - u‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hw
      exact add_le_add H (mul_le_mul_of_nonneg_left hFy hκ)
    · have hzA : op z ∈ A := ⟨subset_closure hy, h⟩
      have H : ‖z - u‖ ≤ R := (norm_sub_le z u).trans (add_le_add_left hzn _)
      have hFz : F z ≤ c := (hfA (op z) hzA).le
      have H' := mul_le_mul_of_nonneg_left hFz hκ
      linarith only [H, H', hκR, hr, mul_sub κ M c]
  have hKW : K ⊆ op '' W := by
    rw [← closure_convexHull_extremePoints hK hKC]
    exact closure_minimal (convexHull_min hEw (hWconv.linear_image op.toLinearMap)) hWeakW
  have hdial (s : List Bool) : ‖x s - u‖ + κ * F (x s) ≤ r + κ * M := by
    obtain ⟨y, hy, he⟩ := hKW (hYK (mem_range_self s))
    exact op.injective he ▸ hy
  let d := ε / (8 * (κ + 1))
  have hκ₁ : 0 < κ + 1 := by linarith
  have hd : 0 < d := div_pos hε (by positivity)
  have hκd : κ * d ≤ ε / 8 := by
    dsimp only [d]
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < 8 * (κ + 1) by positivity)]
    nlinarith
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hs⟩ := exists_lt_of_lt_csSup
    ((show Y.Nonempty from ⟨_, mem_range_self []⟩).image f) (sub_lt_self M (half_pos hd))
  change M - d / 2 < F (x s) at hs
  have hLinear : F (x s) = (F (x (s ++ [false])) + F (x (s ++ [true]))) / 2 := by
    rw [ht s, map_smul, map_add, smul_eq_mul]
    ring
  have hchild0 : M - d ≤ F (x (s ++ [false])) := by
    linarith only [hLinear, hs, hMY (s ++ [true])]
  have hchild1 : M - d ≤ F (x (s ++ [true])) := by
    linarith only [hLinear, hs, hMY (s ++ [false])]
  have hnear (t : List Bool) (ht : M - d ≤ F (x t)) : ‖x t - u‖ ≤ ε / 4 := by
    have H := hdial t
    have H' := mul_le_mul_of_nonneg_left ht hκ
    dsimp only [r] at H
    linarith only [H, H', hκd, mul_sub κ M d]
  have hdist : ‖x (s ++ [false]) - x (s ++ [true])‖ ≤ ε / 2 := by
    have H := norm_sub_le (x (s ++ [false]) - u) (x (s ++ [true]) - u)
    rw [sub_sub_sub_cancel_right] at H
    linarith only [H, hnear _ hchild0, hnear _ hchild1]
  linarith only [hdist, hsep s, hε]

end WeaklyCompact

section SeparatedTrees

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite tree supplies an everywhere-defined, norm-bounded labeling of binary words.
The identities at internal nodes hold up to the prescribed height. -/
private theorem exists_labeling_of_hasSeparatedDyadicTree {ε : ℝ} {n : ℕ} {x : E}
    (h : HasSeparatedDyadicTree ε n x) :
    ∃ t : List Bool → E, t [] = x ∧ (∀ s, ‖t s‖ ≤ 1) ∧
      ∀ s : List Bool, s.length < n →
        t s = (1 / 2 : ℝ) • (t (s ++ [false]) + t (s ++ [true])) ∧
          ε ≤ ‖t (s ++ [false]) - t (s ++ [true])‖ := by
  induction n generalizing x with
  | zero =>
    exact ⟨fun _ ↦ x, rfl, fun _ ↦ h, fun _ hlt ↦ (Nat.not_lt_zero _ hlt).elim⟩
  | succ n ih =>
    obtain ⟨y, z, hmid, hsep, hy, hz⟩ := h
    obtain ⟨u, hu₀, huB, hu⟩ := ih hy
    obtain ⟨v, hv₀, hvB, hv⟩ := ih hz
    let t : List Bool → E
      | [] => x
      | false :: s => u s
      | true :: s => v s
    have hx : ‖x‖ ≤ 1 := by
      have hn := (norm_add_le y z).trans (add_le_add (hu₀ ▸ huB []) (hv₀ ▸ hvB []))
      rw [hmid, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    refine ⟨t, rfl, fun s ↦ ?_, fun s hlt ↦ ?_⟩
    · cases s with
      | nil => exact hx
      | cons a s => cases a <;> first | exact huB s | exact hvB s
    · cases s with
      | nil =>
        change x = (1 / 2 : ℝ) • (u [] + v []) ∧ ε ≤ ‖u [] - v []‖
        simpa only [hu₀, hv₀] using And.intro hmid hsep
      | cons a s =>
        have hs : s.length < n := Nat.lt_of_succ_lt_succ hlt
        cases a <;> first | exact hu s hs | exact hv s hs

/-- Bounded sequences map linearly to the completed normed ultrafilter quotient. -/
private def toUltrafilterCompletion (u : Ultrafilter ℕ) :
    (ℕ →ᵇ E) →ₗ[ℝ] Completion (UltrafilterQuotient E u) :=
  (Completion.toComplₗᵢ : UltrafilterQuotient E u →ₗᵢ[ℝ]
    Completion (UltrafilterQuotient E u)).toLinearMap.comp (toUltrafilterQuotient u)

/-- Coordinate norms converge to the norm in the completed ultrafilter quotient. -/
private theorem tendsto_norm_toUltrafilterCompletion (u : Ultrafilter ℕ) (f : ℕ →ᵇ E) :
    Tendsto (fun n ↦ ‖f n‖) (u : Filter ℕ) (𝓝 ‖toUltrafilterCompletion u f‖) := by
  change Tendsto _ _ (𝓝 ‖(Completion.toComplₗᵢ : UltrafilterQuotient E u →ₗᵢ[ℝ]
    Completion (UltrafilterQuotient E u)) (toUltrafilterQuotient u f)‖)
  rw [LinearIsometry.norm_map]
  exact tendsto_norm_toUltrafilterQuotient u f

public section

/-- Superreflexivity bounds the height of separated dyadic trees at every positive separation
scale. Trees of arbitrarily large height give an infinite tree in a complete separable space
finitely representable in the original one. -/
theorem exists_no_tall_separatedDyadicTree_of_isSuperreflexive
    (h : IsSuperreflexive E) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ x : E, ¬ HasSeparatedDyadicTree ε n x := by
  by_contra! hlarge
  choose x hx using hlarge
  choose t ht0 htB ht using fun n ↦ exists_labeling_of_hasSeparatedDyadicTree (hx n)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let f (s : List Bool) : ℕ →ᵇ E :=
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n ↦ t n s) 1 (fun n ↦ htB n s)
  let X := Completion (UltrafilterQuotient E u)
  let J := toUltrafilterCompletion (E := E) u
  let z (s : List Bool) : X := J (f s)
  have hzB (s : List Bool) : ‖z s‖ ≤ 1 :=
    le_of_tendsto (tendsto_norm_toUltrafilterCompletion u (f s))
      (Eventually.of_forall fun n ↦ htB n s)
  have hzMid (s : List Bool) :
      z s = (1 / 2 : ℝ) • (z (s ++ [false]) + z (s ++ [true])) := by
    let g := f s - (1 / 2 : ℝ) • (f (s ++ [false]) + f (s ++ [true]))
    have hg₀ : Tendsto (fun n ↦ ‖g n‖) (u : Filter ℕ) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hu (eventually_gt_atTop s.length)] with n hn
      change 0 = ‖t n s - (1 / 2 : ℝ) • (t n (s ++ [false]) + t n (s ++ [true]))‖
      rw [(ht n s hn).1, sub_self, norm_zero]
    have hJ : ‖J g‖ = 0 := tendsto_nhds_unique (tendsto_norm_toUltrafilterCompletion u g) hg₀
    apply sub_eq_zero.mp
    have H := norm_eq_zero.mp hJ
    simpa only [g, z, map_sub, map_smul, map_add] using H
  have hzSep (s : List Bool) : ε ≤ ‖z (s ++ [false]) - z (s ++ [true])‖ := by
    have hL := tendsto_norm_toUltrafilterCompletion u (f (s ++ [false]) - f (s ++ [true]))
    rw [map_sub] at hL
    apply ge_of_tendsto hL
    filter_upwards [hu (eventually_gt_atTop s.length)] with n hn
    exact (ht n s hn).2
  let Y := (Submodule.span ℝ (range z)).topologicalClosure
  let _ : CompleteSpace Y := (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (range z))).completeSpace_coe
  let _ : SeparableSpace Y := ((countable_range z).isSeparable.span (R := ℝ)).closure.separableSpace
  have hYrep := (finitelyRepresentable_ultrafilterCompletion (E := E) u).submodule Y
  have hYR := h Y hYrep
  let y (s : List Bool) : Y := ⟨z s, Submodule.le_topologicalClosure _
    (Submodule.subset_span (mem_range_self s))⟩
  exact not_exists_infinite_separatedDyadicTree_reflexive hYR hε y (fun s ↦ hzB s)
    (fun s ↦ Subtype.ext (hzMid s)) (fun s ↦ hzSep s)

end

end SeparatedTrees

end CKMA
