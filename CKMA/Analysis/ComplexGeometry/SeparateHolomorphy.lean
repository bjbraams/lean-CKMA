/-
Copyright (c) 2026 Bastiaan J Braams and CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, CKMA contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

import CKMA.Analysis.ComplexGeometry.SeparateHolomorphy.Fiber
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Hartogs's theorem on separate holomorphy

Separate holomorphy implies joint holomorphy in finitely many complex variables.
The proof is by induction after splitting off one coordinate. Baire's theorem
supplies a uniform bound on a small cylinder. Cauchy's derivative estimate gives
joint continuity there, so TauCeti's Osgood theorem gives joint analyticity.
The fiber extension lemma supplies local bounds on a larger cylinder that
contains the original point, allowing a second application of Osgood's theorem.

## Main results

* `CKMA.analyticOnNhd_of_separately_analytic_locally_bounded`: joint analyticity
  from separate analyticity and local bounds.
* `CKMA.analyticOnNhd_of_separately_analytic`: Hartogs's separate-analyticity theorem,
  including the empty coordinate type.

Adapted from lean-SCV's `SeveralComplexVariables.SeparateAnalytic` and
`SeveralComplexVariables.LocallyBounded`, using its coordinate-update and Baire
lemmas (Bastiaan J. Braams).
-/

public noncomputable section

open Filter Function Metric Set
open scoped Topology NNReal

namespace CKMA
section Update

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  [∀ i, PseudoMetricSpace (X i)]

/-- Updating one coordinate of a point of a closed ball in a finite product, within the closed
ball of the same radius around the matching coordinate of the center, stays in the closed
ball. -/
theorem update_mem_closedBall {c z : ∀ i, X i} {r : ℝ} (hr : 0 ≤ r) (hz : z ∈ closedBall c r)
    (i : ι) {w : X i} (hw : w ∈ closedBall (c i) r) : update z i w ∈ closedBall c r := by
  rw [mem_closedBall, dist_pi_le_iff hr] at hz ⊢
  intro j
  by_cases hji : j = i
  · subst hji
    simpa using hw
  · simpa [hji] using hz j

/-- **Telescoping coordinatewise bounds.** If changing the `i`-th coordinate of a point of the
product set `Set.pi univ s` within `s i` moves `f` by at most `C i` times the distance moved,
then `f` moves by at most `∑ i, C i * dist (y i) (x i)` between any two points of the product
set. This includes the empty index type, where every function is constant. -/
theorem dist_le_sum_of_dist_update_le {Y : Type*} [PseudoMetricSpace Y] {s : ∀ i, Set (X i)}
    {f : (∀ i, X i) → Y} {C : ι → ℝ}
    (hf : ∀ z ∈ Set.pi univ s, ∀ i, ∀ w ∈ s i, dist (f (update z i w)) (f z) ≤ C i * dist w (z i))
    {x y : ∀ i, X i} (hx : x ∈ Set.pi univ s) (hy : y ∈ Set.pi univ s) :
    dist (f y) (f x) ≤ ∑ i, C i * dist (y i) (x i) := by
  have hmem (t : Finset ι) : (fun i ↦ if i ∈ t then y i else x i) ∈ Set.pi univ s := by
    intro i hi
    dsimp only
    split_ifs <;> [exact hy i hi; exact hx i hi]
  suffices hstep : ∀ t : Finset ι,
      dist (f fun i ↦ if i ∈ t then y i else x i) (f x) ≤ ∑ i ∈ t, C i * dist (y i) (x i) by
    simpa using hstep Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have heq : (fun j ↦ if j ∈ insert i t then y j else x j) =
        update (fun j ↦ if j ∈ t then y j else x j) i (y i) := by
      funext j
      by_cases hji : j = i
      · subst hji
        simp
      · simp [hji]
    rw [heq, Finset.sum_insert hi]
    refine (dist_triangle _ (f fun j ↦ if j ∈ t then y j else x j) _).trans (add_le_add ?_ ih)
    simpa [hi] using hf _ (hmem t) i (y i) (hy i (mem_univ i))
end Update
end CKMA

namespace CKMA

/-- A pointwise bounded-above family of lower semicontinuous functions has a uniform upper
bound on a nonempty open subset of any nonempty open domain in a Baire space. -/
theorem exists_open_uniformly_boundedAbove_of_lowerSemicontinuousOn
    {X ι : Type*} [TopologicalSpace X] [BaireSpace X] {U : Set X} {g : ι → X → ℝ}
    (hU : IsOpen U) (hne : U.Nonempty) (hg : ∀ i, LowerSemicontinuousOn (g i) U)
    (hb : ∀ x ∈ U, BddAbove (range (fun i ↦ g i x))) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∃ M : ℝ, ∀ x ∈ V, ∀ i, g i x ≤ M := by
  let : BaireSpace U := hU.baireSpace
  let : Nonempty U := hne.to_subtype
  let S : ℕ → Set U := fun n ↦ {x | ∀ i, g i x ≤ n}
  have hclosed (n : ℕ) : IsClosed (S n) := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun i ↦
      (lowerSemicontinuous_restrict_iff.mpr (hg i)).isClosed_preimage (n : ℝ)
  have hcover : ⋃ n, S n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨M, hM⟩ := hb x x.property
    obtain ⟨n, hn⟩ := exists_nat_ge M
    exact mem_iUnion.mpr ⟨n, fun i ↦ (hM (mem_range_self i)).trans hn⟩
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  refine ⟨Subtype.val '' interior (S n), hU.isOpenMap_subtype_val _ isOpen_interior,
    hn.image _, ?_, n, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rintro _ ⟨x, hx, rfl⟩ i
    exact interior_subset hx i


/-- Baire's theorem gives a uniform bound on an open cylinder from separate continuity and
compactness of the second factor. The compact set may be empty. -/
theorem exists_open_bounded_cylinder_of_separately_continuous
    {X Y F : Type*} [TopologicalSpace X] [BaireSpace X] [TopologicalSpace Y]
    [SeminormedAddCommGroup F] {U : Set X} {K : Set Y} {f : X → Y → F}
    (hU : IsOpen U) (hne : U.Nonempty) (hK : IsCompact K)
    (hx : ∀ y ∈ K, ContinuousOn (fun x ↦ f x y) U)
    (hy : ∀ x ∈ U, ContinuousOn (f x) K) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∃ M : ℝ, ∀ x ∈ V, ∀ y ∈ K, ‖f x y‖ ≤ M := by
  have hb (x : X) (hxU : x ∈ U) : BddAbove (range (fun y : K ↦ ‖f x y‖)) := by
    obtain ⟨M, hM⟩ := hK.bddAbove_image (hy x hxU).norm
    exact ⟨M, by rintro _ ⟨y, rfl⟩; exact hM (mem_image_of_mem _ y.property)⟩
  obtain ⟨V, hV, hneV, hVU, M, hM⟩ :=
    exists_open_uniformly_boundedAbove_of_lowerSemicontinuousOn
      (g := fun (y : K) x ↦ ‖f x y‖) hU hne
      (fun y ↦ (hx y y.property).norm.lowerSemicontinuousOn) hb
  exact ⟨V, hV, hneV, hVU, M, fun x hxV y hyK ↦ hM x hxV ⟨y, hyK⟩⟩

end CKMA

namespace CKMA

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A bounded separately holomorphic map is jointly Lipschitz on a smaller polydisc. The constant is
explicit and uniform over families with the same bound. -/
theorem norm_sub_le_of_separately_analytic_bounded {f : (ι → ℂ) → F}
    {c : ι → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ closedBall c (2 * r), ∀ i,
      AnalyticAt ℂ (fun w => f (update z i w)) (z i))
    (hM : ∀ z ∈ closedBall c (2 * r), ‖f z‖ ≤ M)
    {x y : ι → ℂ} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    ‖f y - f x‖ ≤ (Fintype.card ι : ℝ) * (M / r) * ‖y - x‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg (f c)).trans (hM c (mem_closedBall_self (by positivity)))
  have hsmall : closedBall c r ⊆ closedBall c (2 * r) := closedBall_subset_closedBall (by linarith)
  have hdiff (z : ι → ℂ) (i : ι) (w : ℂ) (hw : update z i w ∈ closedBall c (2 * r)) :
      DifferentiableAt ℂ (fun v => f (update z i v)) w := by
    simpa only [update_idem, update_self] using (hf _ hw i).differentiableAt
  have hcoord (z : ι → ℂ) (hz : z ∈ closedBall c r) (i : ι) (w : ℂ)
      (hw : w ∈ closedBall (c i) r) :
      ‖f (update z i w) - f z‖ ≤ (M / r) * ‖w - z i‖ := by
    have hder (v : ℂ) (hv : v ∈ closedBall (c i) r) :
        ‖deriv (fun a => f (update z i a)) v‖ ≤ M / r := by
      have hp := update_mem_closedBall hr.le hz i hv
      have hball : closedBall (update z i v) r ⊆ closedBall c (2 * r) :=
        closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hp])
      have hmem {a : ℂ} (ha : a ∈ closedBall v r) :
          update z i a ∈ closedBall c (2 * r) := by
        have hp' := update_mem_closedBall hr.le
          (mem_closedBall_self hr.le (x := update z i v)) i (w := a)
        simp only [update_self, update_idem] at hp'
        exact hball (hp' ha)
      have hdiff' : DifferentiableOn ℂ (fun a ↦ f (update z i a)) (closedBall v r) :=
        fun a ha ↦ (hdiff _ i a (hmem ha)).differentiableWithinAt
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
        (hdiff'.diffContOnCl_ball Subset.rfl) (fun a ha ↦ hM _ (hmem (sphere_subset_closedBall ha)))
    have hzi : z i ∈ closedBall (c i) r := (dist_pi_le_iff hr.le).mp (mem_closedBall.mp hz) i
    simpa only [update_eq_self] using
      (convex_closedBall (c i) r).norm_image_sub_le_of_norm_deriv_le
        (fun v hv => hdiff z i v (hsmall (update_mem_closedBall hr.le hz i hv)))
        hder hzi hw
  have hprod : closedBall c r = Set.pi univ (fun i => closedBall (c i) r) := closedBall_pi c hr.le
  have hsum := dist_le_sum_of_dist_update_le (f := f) (C := fun _ => M / r)
    (fun z hz i w hw => by
      rw [dist_eq_norm, dist_eq_norm]
      exact hcoord z (hprod.symm ▸ hz) i w hw)
    (hprod ▸ hx) (hprod ▸ hy)
  simp only [dist_eq_norm] at hsum
  refine hsum.trans ?_
  calc
    ∑ i, (M / r) * ‖y i - x i‖ ≤ ∑ i : ι, (M / r) * ‖y - x‖ :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - x) i)
        (div_nonneg hM0 hr.le))
    _ = _ := by simp [mul_assoc]

/-- Local bounds and separate holomorphy give a Lipschitz neighborhood of each point. -/
theorem exists_lipschitzOnWith_of_separately_analytic_locally_bounded
    {U : Set (ι → ℂ)} {f : (ι → ℂ) → F} (hU : IsOpen U)
    (hf : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun w => f (update z i w)) (z i))
    {c : ι → ℂ} (hc : c ∈ U) (hb : ∃ M : ℝ, ∀ᶠ z in 𝓝 c, ‖f z‖ ≤ M) :
    ∃ r > 0, ∃ C : ℝ≥0, LipschitzOnWith C f (closedBall c r) := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (hU.mem_nhds hc) hM)
  have hM0 : 0 ≤ M := (norm_nonneg (f c)).trans
    (hball (mem_closedBall_self hR.le)).2
  have hr : 0 < R / 2 := by positivity
  have htwo : 2 * (R / 2) = R := by ring
  have hfa : ∀ z ∈ closedBall c (2 * (R / 2)), ∀ i,
      AnalyticAt ℂ (fun w => f (update z i w)) (z i) := by
    intro z hz
    exact hf z (hball (by simpa only [htwo] using hz)).1
  have hbound : ∀ z ∈ closedBall c (2 * (R / 2)), ‖f z‖ ≤ M := by
    intro z hz
    exact (hball (by simpa only [htwo] using hz)).2
  refine ⟨R / 2, hr, ⟨(Fintype.card ι : ℝ) * (M / (R / 2)), by positivity⟩, ?_⟩
  apply lipschitzOnWith_iff_norm_sub_le.mpr
  intro x hx y hy
  exact norm_sub_le_of_separately_analytic_bounded hr hfa hbound hy hx

variable [CompleteSpace F]

/-- **Locally bounded Osgood theorem.** Joint continuity need not be assumed when a
separately holomorphic map is locally bounded on its open domain.

Coordinate Cauchy estimates give local continuity, which supplies the hypothesis of
Osgood’s theorem. -/
theorem analyticOnNhd_of_separately_analytic_locally_bounded
    {U : Set (ι → ℂ)} {f : (ι → ℂ) → F} (hU : IsOpen U)
    (hf : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun w => f (update z i w)) (z i))
    (hb : ∀ c ∈ U, ∃ M : ℝ, ∀ᶠ z in 𝓝 c, ‖f z‖ ≤ M) : AnalyticOnNhd ℂ f U := by
  refine ContinuousOn.analyticOnNhd_of_differentiableAt_update ?_ hU
    (fun z hz i ↦ by convert (hf z hz i).differentiableAt)
  apply continuousOn_of_forall_continuousAt
  intro c hc
  obtain ⟨r, hr, C, hC⟩ := exists_lipschitzOnWith_of_separately_analytic_locally_bounded
    hU hf hc (hb c hc)
  exact hC.continuousOn.continuousAt (closedBall_mem_nhds _ hr)

end CKMA

namespace CKMA

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

section Split

variable (κ : Type*) [Fintype κ] [DecidableEq κ]

/-- Splitting off the `none` coordinate of a finite coordinate space as the fiber variable. The
remaining coordinates form the base. -/
def optionSplit : (Option κ → ℂ) ≃L[ℂ] (κ → ℂ) × ℂ :=
  ((LinearEquiv.piOptionEquivProd ℂ (M := fun _ : Option κ => ℂ)).trans
    (LinearEquiv.prodComm ℂ ℂ (κ → ℂ))).toContinuousLinearEquiv

variable {κ}

omit [DecidableEq κ] in
/-- The splitting map records the base coordinates and the fiber coordinate. -/
theorem optionSplit_apply (z : Option κ → ℂ) :
    optionSplit κ z = (fun i => z (some i), z none) := by rfl

omit [DecidableEq κ] in
/-- The inverse splitting map reassembles a point from base and fiber coordinates. -/
theorem optionSplit_symm_apply (z' : κ → ℂ) (w : ℂ) :
    (optionSplit κ).symm (z', w) = fun o => o.elim w z' := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  rfl

/-- Updating the missing coordinate of a split point changes only the fiber. -/
theorem optionSplit_symm_update_none (z' : κ → ℂ) (w v : ℂ) :
    update ((optionSplit κ).symm (z', w)) none v = (optionSplit κ).symm (z', v) := by
  rw [optionSplit_symm_apply, optionSplit_symm_apply]
  funext o
  cases o <;> simp [update]

/-- Updating a present coordinate of a split point changes only the corresponding base
coordinate. -/
theorem optionSplit_symm_update_some (z' : κ → ℂ) (w v : ℂ) (i : κ) :
    update ((optionSplit κ).symm (z', w)) (some i) v =
      (optionSplit κ).symm (update z' i v, w) := by
  rw [optionSplit_symm_apply, optionSplit_symm_apply]
  funext o
  cases o with
  | none => simp
  | some j => by_cases hji : j = i <;> simp [hji, update]

omit [DecidableEq κ] in
/-- Closed balls in the product coordinates are products of closed balls. -/
theorem optionSplit_symm_mem_closedBall {c : Option κ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (z' : κ → ℂ) (w : ℂ) :
    (optionSplit κ).symm (z', w) ∈ closedBall c R ↔
      z' ∈ closedBall ((optionSplit κ) c).1 R ∧ w ∈ closedBall ((optionSplit κ) c).2 R := by
  have hnone : (optionSplit κ).symm (z', w) none = w := by rw [optionSplit_symm_apply]; rfl
  have hsome (i : κ) : (optionSplit κ).symm (z', w) (some i) = z' i := by
    rw [optionSplit_symm_apply]; rfl
  rw [mem_closedBall, dist_pi_le_iff hR, Option.forall, mem_closedBall, mem_closedBall,
    dist_pi_le_iff hR, hnone]
  simp only [hsome, optionSplit_apply]
  exact and_comm

end Split

omit [CompleteSpace F] in
/-- The base slices of a separately analytic function in the split coordinates are analytic,
by Hartogs' theorem for the coordinate type `κ`. -/
private theorem analyticOnNhd_optionSplit_base_slice {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ih : ∀ {U : Set (κ → ℂ)} {g : (κ → ℂ) → F}, IsOpen U →
      (∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun w => g (update z i w)) (z i)) → AnalyticOnNhd ℂ g U)
    {U : Set (Option κ → ℂ)} {f : (Option κ → ℂ) → F} (hU : IsOpen U)
    (hf : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun w => f (update z i w)) (z i)) (w : ℂ) :
    AnalyticOnNhd ℂ (fun z' => f ((optionSplit κ).symm (z', w)))
      {z' | (optionSplit κ).symm (z', w) ∈ U} := by
  apply ih (hU.preimage (by fun_prop))
  intro z' hz' i
  have h := hf _ hz' (some i)
  dsimp only at h
  have : (optionSplit κ).symm (z', w) (some i) = z' i := by rw [optionSplit_symm_apply]; rfl
  rw [this] at h
  convert h using 2
  rw [optionSplit_symm_update_some]

omit [CompleteSpace F] in
/-- The fiber slices of a separately analytic function in the split coordinates are analytic. -/
private theorem analyticOnNhd_optionSplit_fiber_slice {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Set (Option κ → ℂ)} {f : (Option κ → ℂ) → F}
    (hf : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun w => f (update z i w)) (z i)) (z' : κ → ℂ) :
    AnalyticOnNhd ℂ (fun w => f ((optionSplit κ).symm (z', w)))
      {w | (optionSplit κ).symm (z', w) ∈ U} := by
  intro w hw
  have h := hf _ hw none
  have : (optionSplit κ).symm (z', w) none = w := by rw [optionSplit_symm_apply]; rfl
  rw [this] at h
  convert h using 2
  rw [optionSplit_symm_update_none]

/-- Within a polydisc, Baire's theorem supplies a thin cylinder of joint analyticity
at which to start the fiber extension argument. -/
private theorem exists_analyticOnNhd_optionSplit_cylinder {κ : Type*}
    [Fintype κ] [DecidableEq κ] {U : Set (Option κ → ℂ)} {f : (Option κ → ℂ) → F}
    (hf : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun w ↦ f (update z i w)) (z i))
    (hslice_base : ∀ w : ℂ, AnalyticOnNhd ℂ (fun z' ↦ f ((optionSplit κ).symm (z', w)))
      {z' | (optionSplit κ).symm (z', w) ∈ U})
    (hslice_fiber : ∀ z' : κ → ℂ, AnalyticOnNhd ℂ (fun w ↦ f ((optionSplit κ).symm (z', w)))
      {w | (optionSplit κ).symm (z', w) ∈ U})
    {c : Option κ → ℂ} {R : ℝ} (hR : 0 < R) (hRU : closedBall c R ⊆ U) :
    ∃ b : ℂ, dist b ((optionSplit κ) c).2 < R / 2 ∧ ∃ ε₁ > 0,
      AnalyticOnNhd ℂ (f ∘ (optionSplit κ).symm)
        (ball ((optionSplit κ) c).1 R ×ˢ ball b ε₁) := by
  let L := optionSplit κ
  set z₀ : κ → ℂ := (L c).1 with hz₀
  set w₀ : ℂ := (L c).2 with hw₀
  have hmem (z' : κ → ℂ) (w : ℂ) :
      L.symm (z', w) ∈ closedBall c R ↔ z' ∈ closedBall z₀ R ∧ w ∈ closedBall w₀ R := by
    simpa [hz₀, hw₀] using optionSplit_symm_mem_closedBall hR.le z' w
  -- Baire: a bounded cylinder over the whole closed base ball
  have hR2 : 0 < R / 2 := by positivity
  obtain ⟨W, hWo, hWne, hWsub, M₁, hM₁⟩ := exists_open_bounded_cylinder_of_separately_continuous
    (X := ℂ) (Y := κ → ℂ) (f := fun w z' => f (L.symm (z', w))) isOpen_ball
    (nonempty_ball.mpr hR2) (isCompact_closedBall z₀ R)
    (fun z' hz' => (hslice_fiber z').continuousOn.mono fun w hw => hRU ((hmem z' w).mpr
      ⟨hz', ball_subset_closedBall (ball_subset_ball (half_le_self hR.le) hw)⟩))
    (fun w hw => (hslice_base w).continuousOn.mono fun z' hz' => hRU ((hmem z' w).mpr
      ⟨hz', ball_subset_closedBall (ball_subset_ball (half_le_self hR.le) hw)⟩))
  obtain ⟨b, hb⟩ := hWne
  obtain ⟨ε₁, hε₁, hbW⟩ := nhds_basis_closedBall.mem_iff.mp (hWo.mem_nhds hb)
  have hbw₀ : dist b w₀ < R / 2 := mem_ball.mp (hWsub hb)
  -- Osgood: joint analyticity on the bounded cylinder
  let Ω := L ⁻¹' (ball z₀ R ×ˢ W)
  have hΩo : IsOpen Ω := (isOpen_ball.prod hWo).preimage L.continuous
  have hΩU : Ω ⊆ U := by
    intro z hz
    have := (hmem (L z).1 (L z).2).mpr ⟨ball_subset_closedBall hz.1,
      ball_subset_closedBall (ball_subset_ball (half_le_self hR.le) (hWsub hz.2))⟩
    rw [Prod.mk.eta, L.symm_apply_apply] at this
    exact hRU this
  have hfΩ : AnalyticOnNhd ℂ f Ω := by
    refine analyticOnNhd_of_separately_analytic_locally_bounded hΩo
      (fun z hz i => by convert hf z (hΩU hz) i) ?_
    intro z hz
    refine ⟨M₁, Filter.mem_of_superset (hΩo.mem_nhds hz) fun y hy => ?_⟩
    have := hM₁ (L y).2 hy.2 (L y).1 (ball_subset_closedBall hy.1)
    rwa [Prod.mk.eta, L.symm_apply_apply] at this
  refine ⟨b, hbw₀, ε₁, hε₁, ?_⟩
  intro q hq
  have hq' : L.symm q ∈ Ω := by
    change L (L.symm q) ∈ ball z₀ R ×ˢ W
    rw [L.apply_symm_apply]
    exact ⟨hq.1, hbW (ball_subset_closedBall hq.2)⟩
  exact (hfΩ _ hq').comp_of_eq (L.symm.analyticAt q) rfl

/-- The induction step of Hartogs' theorem: one further coordinate. The hypothesis is Hartogs'
theorem for the coordinate type `κ`. -/
theorem analyticOnNhd_of_separately_analytic_option {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ih : ∀ {U : Set (κ → ℂ)} {g : (κ → ℂ) → F}, IsOpen U →
      (∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun w => g (update z i w)) (z i)) → AnalyticOnNhd ℂ g U)
    {U : Set (Option κ → ℂ)} {f : (Option κ → ℂ) → F} (hU : IsOpen U)
    (hf : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun w => f (update z i w)) (z i)) :
    AnalyticOnNhd ℂ f U := by
  have hslice_base := analyticOnNhd_optionSplit_base_slice ih hU hf
  have hslice_fiber := analyticOnNhd_optionSplit_fiber_slice hf
  let L := optionSplit κ
  -- the decidability instance of the coordinate type is adjusted by `convert`
  refine analyticOnNhd_of_separately_analytic_locally_bounded hU
    (fun z hz i => by convert hf z hz i) ?_
  intro c hc
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hc)
  set z₀ : κ → ℂ := (L c).1 with hz₀
  set w₀ : ℂ := (L c).2 with hw₀
  have hmem (z' : κ → ℂ) (w : ℂ) :
      L.symm (z', w) ∈ closedBall c R ↔ z' ∈ closedBall z₀ R ∧ w ∈ closedBall w₀ R := by
    simpa [hz₀, hw₀] using optionSplit_symm_mem_closedBall hR.le z' w
  obtain ⟨b, hbw₀, ε₁, hε₁, hg1⟩ :=
    exists_analyticOnNhd_optionSplit_cylinder hf hslice_base hslice_fiber hR hRU
  have hg2 : ∀ z' ∈ ball z₀ R,
      AnalyticOnNhd ℂ (fun w => (f ∘ L.symm) (z', w)) (ball b (R - dist b w₀)) := by
    intro z' hz'
    apply (hslice_fiber z').mono
    intro w hw
    apply hRU
    rw [hmem]
    refine ⟨ball_subset_closedBall hz', ?_⟩
    rw [mem_closedBall]
    have := mem_ball.mp hw
    calc dist w w₀ ≤ dist w b + dist b w₀ := dist_triangle _ _ _
      _ ≤ R := by linarith
  have hw₀ : w₀ ∈ ball b (R - dist b w₀) := by
    rw [mem_ball, dist_comm]
    linarith
  obtain ⟨M, hM⟩ := exists_eventually_norm_le_of_fiber_analytic isOpen_ball hε₁ hg1 hg2
    (mem_ball_self hR) hw₀
  refine ⟨M, ?_⟩
  have := (L.continuous.tendsto c).eventually hM
  simpa only [L, Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using this

omit [CompleteSpace F] in
/-- Hartogs' theorem transports along a bijection of coordinate types. -/
theorem analyticOnNhd_of_separately_analytic_of_equiv {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β)
    (hα : ∀ {U : Set (α → ℂ)} {g : (α → ℂ) → F}, IsOpen U →
      (∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun w => g (update z i w)) (z i)) → AnalyticOnNhd ℂ g U)
    {U : Set (β → ℂ)} {f : (β → ℂ) → F} (hU : IsOpen U)
    (hf : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun w => f (update z i w)) (z i)) :
    AnalyticOnNhd ℂ f U := by
  let L : (α → ℂ) ≃L[ℂ] (β → ℂ) := ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : β => ℂ) e
  have hL_apply (z : α → ℂ) (j : α) : L z (e j) = z j :=
    Equiv.piCongrLeft_apply_apply (fun _ : β => ℂ) e z j
  have hL_update (z : α → ℂ) (j : α) (w : ℂ) : L (update z j w) = update (L z) (e j) w := by
    funext i
    obtain ⟨k, rfl⟩ := e.surjective i
    by_cases hkj : k = j
    · subst k
      simp [hL_apply]
    · have hek : e k ≠ e j := fun he => hkj (e.injective he)
      simp [hkj, hek, hL_apply]
  have hg : AnalyticOnNhd ℂ (f ∘ L) (L ⁻¹' U) := by
    apply hα (hU.preimage L.continuous)
    intro z hz j
    have h := hf (L z) hz (e j)
    rw [← hL_apply z j]
    convert h using 2
    simp only [Function.comp_apply, hL_update]
  intro z hz
  have hzV : L.symm z ∈ L ⁻¹' U := by
    change L (L.symm z) ∈ U
    simpa
  have := (hg _ hzV).comp_of_eq (L.symm.analyticAt z) rfl
  simpa only [Function.comp_def, L.apply_symm_apply] using this

/-- **Hartogs' separate-holomorphy theorem.** On an open finite complex coordinate domain,
analyticity of every coordinate slice implies joint analyticity, with no continuity or local
boundedness hypothesis. Empty and singleton coordinate types are included. -/
theorem analyticOnNhd_of_separately_analytic
    {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}
    (hU : IsOpen U)
    (hf : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun w => f (update z i w)) (z i)) :
    AnalyticOnNhd ℂ f U := by
  suffices H : ∀ [DecidableEq ι] {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}, IsOpen U →
      (∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun w => f (update z i w)) (z i)) → AnalyticOnNhd ℂ f U from
    H hU hf
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∀ [DecidableEq ι] {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}, IsOpen U →
      (∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun w => f (update z i w)) (z i)) → AnalyticOnNhd ℂ f U)
    ?_ ?_ ?_ ι
  · intro α β _ e hα _ U f hU hf
    classical
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact analyticOnNhd_of_separately_analytic_of_equiv e (fun hU hf => hα hU hf) hU hf
  · intro _ U f hU hf
    exact analyticOnNhd_of_separately_analytic_locally_bounded hU hf fun c _ =>
      ⟨‖f c‖, .of_forall fun z => by rw [Subsingleton.elim z c]⟩
  · intro α _ ih _ U f hU hf
    classical
    exact analyticOnNhd_of_separately_analytic_option (fun hU hf => ih hU hf) hU
      (fun z hz i => by convert hf z hz i)

end CKMA
