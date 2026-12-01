/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Restricted isometry and stable sparse recovery

Coordinate sparsity and the finite coordinate l1 norm describe best sparse approximation
and basis-pursuit minimizers. A restricted isometry bound at order twice the sparsity
gives a dimension-independent recovery estimate, with constants depending only on the
isometry bound below `√2 - 1`. Polarization gives restricted orthogonality
for disjoint sparse vectors. Successive largest-coordinate blocks bound the tail,
and the coordinate-sum minimality inequality absorbs the leading error terms.

Source: GAPS 29.68.

## Main definitions

* `CKMA.coordinateOneNorm`: the finite coordinate `ℓ¹` norm.
* `CKMA.IsCoordinateSparse`: coordinate sparsity of a finite vector.
* `CKMA.bestSparseOneError`: best `s`-term `ℓ¹` approximation error.
* `CKMA.HasRestrictedIsometryBound`: restricted isometry property with explicit bound.
* `CKMA.IsBasisPursuitMinimizer`: feasibility and `ℓ¹` minimality for basis pursuit.

## Main results

* `CKMA.coordinateOneNorm_def`, `CKMA.isCoordinateSparse_iff`, `CKMA.bestSparseOneError_def`,
  `CKMA.hasRestrictedIsometryBound_iff`, `CKMA.isBasisPursuitMinimizer_iff`: defining lemmas.
* `CKMA.isCoordinateSparse_zero`: the zero vector is sparse at every order.
* `CKMA.restricted_isometry_stable_recovery`: stable basis-pursuit recovery below `√2 - 1`.
-/

public section

noncomputable section

namespace CKMA

open scoped BigOperators

/-- The finite coordinate l1 norm, given by the sum of the coordinate norms. -/
@[expose]
def coordinateOneNorm {ι α : Type*} [Fintype ι] [Norm α] (x : ι → α) : ℝ :=
  ∑ i, ‖x i‖

/-- Coordinate sparsity, including the zero vector at sparsity zero. -/
@[expose]
def IsCoordinateSparse {ι α : Type*} [Fintype ι] [Zero α] (s : ℕ) (x : ι → α) : Prop := by
  classical
  exact (Finset.univ.filter (fun i ↦ x i ≠ 0)).card ≤ s

/-- The best s-term l1 approximation error. -/
@[expose]
def bestSparseOneError {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (s : ℕ)
    (x : EuclideanSpace 𝕜 (Fin N)) : ℝ :=
  sInf {r | ∃ z : EuclideanSpace 𝕜 (Fin N),
    IsCoordinateSparse s z ∧ r = coordinateOneNorm (x - z)}

/-- Restricted isometry with an explicit admissible bound; the infimal constant is unnecessary
in recovery statements, which can use any valid bound below the threshold. -/
@[expose]
def HasRestrictedIsometryBound {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    (A : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m)) (s : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ x : EuclideanSpace 𝕜 (Fin N), IsCoordinateSparse s x →
    (1 - δ) * ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2 ∧ ‖A x‖ ^ 2 ≤ (1 + δ) * ‖x‖ ^ 2

/-- Basis-pursuit feasibility and minimality in the actual l1 objective. -/
@[expose]
def IsBasisPursuitMinimizer {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    (A : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m))
    (y : EuclideanSpace 𝕜 (Fin m)) (η : ℝ) (z : EuclideanSpace 𝕜 (Fin N)) : Prop :=
  ‖A z - y‖ ≤ η ∧ ∀ w, ‖A w - y‖ ≤ η → coordinateOneNorm z ≤ coordinateOneNorm w

/-- The coordinate `ℓ¹` norm is the sum of the coordinate norms. -/
lemma coordinateOneNorm_def {ι α : Type*} [Fintype ι] [Norm α] (x : ι → α) :
    coordinateOneNorm x = ∑ i, ‖x i‖ :=
  rfl

/-- A vector is `s`-sparse when at most `s` coordinates are nonzero. -/
lemma isCoordinateSparse_iff {ι α : Type*} [Fintype ι] [Zero α] {s : ℕ} {x : ι → α}
    [DecidablePred (fun i ↦ x i ≠ 0)] :
    IsCoordinateSparse s x ↔ (Finset.univ.filter (fun i ↦ x i ≠ 0)).card ≤ s := by
  unfold IsCoordinateSparse
  convert Iff.rfl

/-- The best `s`-term error is the infimum of the `ℓ¹` distances to `s`-sparse vectors. -/
lemma bestSparseOneError_def {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (s : ℕ)
    (x : EuclideanSpace 𝕜 (Fin N)) :
    bestSparseOneError s x = sInf {r | ∃ z : EuclideanSpace 𝕜 (Fin N),
      IsCoordinateSparse s z ∧ r = coordinateOneNorm (x - z)} :=
  rfl

/-- Characterization of a restricted isometry bound. -/
lemma hasRestrictedIsometryBound_iff {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    {A : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m)} {s : ℕ} {δ : ℝ} :
    HasRestrictedIsometryBound A s δ ↔ 0 ≤ δ ∧ ∀ x : EuclideanSpace 𝕜 (Fin N),
      IsCoordinateSparse s x →
        (1 - δ) * ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2 ∧ ‖A x‖ ^ 2 ≤ (1 + δ) * ‖x‖ ^ 2 :=
  Iff.rfl

/-- Characterization of a basis-pursuit minimizer. -/
lemma isBasisPursuitMinimizer_iff {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    {A : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m)}
    {y : EuclideanSpace 𝕜 (Fin m)} {η : ℝ} {z : EuclideanSpace 𝕜 (Fin N)} :
    IsBasisPursuitMinimizer A y η z ↔
      ‖A z - y‖ ≤ η ∧ ∀ w, ‖A w - y‖ ≤ η → coordinateOneNorm z ≤ coordinateOneNorm w :=
  Iff.rfl

/-- The zero vector is sparse at every order. -/
theorem isCoordinateSparse_zero {ι α : Type*} [Fintype ι] [Zero α] {s : ℕ} :
    IsCoordinateSparse s (0 : ι → α) := by
  simp [IsCoordinateSparse]

section Recovery

open Finset

/-- A finite-dimensional coordinate Hilbert space. -/
private abbrev CoordinateSpace (𝕜 : Type*) (N : ℕ) := EuclideanSpace 𝕜 (Fin N)

variable {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}

/-- Retain the coordinates in the given set and put zero elsewhere. -/
private def restrictCoordinates (x : CoordinateSpace 𝕜 N) (S : Finset (Fin N)) :
    CoordinateSpace 𝕜 N :=
  WithLp.toLp 2 fun i ↦ if i ∈ S then x i else 0

/-- Evaluate a coordinate restriction. -/
private theorem restrictCoordinates_apply (x : CoordinateSpace 𝕜 N) (S : Finset (Fin N))
    (i : Fin N) : restrictCoordinates x S i = if i ∈ S then x i else 0 :=
  rfl

/-- Restricting to all coordinates is the identity. -/
private theorem restrictCoordinates_univ (x : CoordinateSpace 𝕜 N) :
    restrictCoordinates x univ = x := by
  ext i
  simp only [restrictCoordinates_apply, mem_univ, ite_true]

/-- Restricting to no coordinates gives zero. -/
private theorem restrictCoordinates_empty (x : CoordinateSpace 𝕜 N) :
    restrictCoordinates x ∅ = 0 := by
  ext i
  simp only [restrictCoordinates_apply, notMem_empty, ite_false, PiLp.zero_apply]

/-- Restriction to a disjoint union is the sum of the two restrictions. -/
private theorem restrictCoordinates_union (x : CoordinateSpace 𝕜 N) {S T : Finset (Fin N)}
    (hST : Disjoint S T) :
    restrictCoordinates x (S ∪ T) = restrictCoordinates x S + restrictCoordinates x T := by
  ext i
  simp only [PiLp.add_apply, restrictCoordinates_apply, mem_union]
  by_cases hi : i ∈ S
  · have hj : i ∉ T := fun ht ↦ Finset.disjoint_left.mp hST hi ht
    simp only [hi, hj, or_false, ite_true, ite_false, add_zero]
  · simp only [hi, false_or, ite_false, zero_add]

/-- Split a coordinate restriction into a selected block and its complement. -/
private theorem restrictCoordinates_eq_add_sdiff (x : CoordinateSpace 𝕜 N) {S T : Finset (Fin N)}
    (hTS : T ⊆ S) :
    restrictCoordinates x S = restrictCoordinates x T + restrictCoordinates x (S \ T) := by
  rw [← restrictCoordinates_union x (Finset.disjoint_sdiff), union_sdiff_of_subset hTS]

/-- The squared norm of a restriction is the sum over its retained coordinates. -/
private theorem norm_sq_restrictCoordinates (x : CoordinateSpace 𝕜 N) (S : Finset (Fin N)) :
    ‖restrictCoordinates x S‖ ^ 2 = ∑ i ∈ S, ‖x i‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, restrictCoordinates_apply,
    apply_ite norm, norm_zero, ite_pow, zero_pow two_ne_zero, ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- A coordinate set of cardinality at most the sparsity bound gives sparsity. -/
private theorem isCoordinateSparse_of_supported {x : CoordinateSpace 𝕜 N}
    {S : Finset (Fin N)} {s : ℕ} (hS : S.card ≤ s) (hx : ∀ i ∉ S, x i = 0) :
    IsCoordinateSparse s x := by
  classical
  rw [isCoordinateSparse_iff]
  refine (Finset.card_le_card ?_).trans hS
  intro i hi
  by_contra h
  exact (Finset.mem_filter.mp hi).2 (hx i h)

/-- Vectors with disjoint coordinate supports are orthogonal. -/
private theorem inner_eq_zero_of_disjoint_coordinates
    {x y : CoordinateSpace 𝕜 N} {S T : Finset (Fin N)} (hST : Disjoint S T)
    (hx : ∀ i ∉ S, x i = 0) (hy : ∀ i ∉ T, y i = 0) :
    inner 𝕜 x y = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · have ht : i ∉ T := fun ht ↦ Finset.disjoint_left.mp hST hi ht
    simp only [hy i ht, inner_zero_right]
  · simp only [hx i hi, inner_zero_left]

/-- Polarization and restricted isometry control the real inner product of disjoint unit
vectors. -/
private theorem cross_bound_for_unit_vectors {s : ℕ} {δ : ℝ}
    {A : CoordinateSpace 𝕜 N →ₗ[𝕜] CoordinateSpace 𝕜 m}
    (hA : HasRestrictedIsometryBound A (2 * s) δ)
    {u v : CoordinateSpace 𝕜 N} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {S T : Finset (Fin N)} (hST : Disjoint S T) (hS : S.card ≤ s) (hT : T.card ≤ s)
    (huS : ∀ i ∉ S, u i = 0) (hvT : ∀ i ∉ T, v i = 0) :
    |RCLike.re (inner 𝕜 (A u) (A v))| ≤ δ := by
  have hcard : (S ∪ T).card ≤ 2 * s :=
    (Finset.card_union_le S T).trans (by omega)
  have hsum : IsCoordinateSparse (2 * s) (u + v) := by
    refine isCoordinateSparse_of_supported hcard fun i hi ↦ ?_
    have h := Finset.notMem_union.mp hi
    simp only [PiLp.add_apply, huS i h.1, hvT i h.2, add_zero]
  have hsub : IsCoordinateSparse (2 * s) (u - v) := by
    refine isCoordinateSparse_of_supported hcard fun i hi ↦ ?_
    have h := Finset.notMem_union.mp hi
    simp only [PiLp.sub_apply, huS i h.1, hvT i h.2, sub_zero]
  have horth : inner 𝕜 u v = 0 := inner_eq_zero_of_disjoint_coordinates hST huS hvT
  have hsum_norm : ‖u + v‖ ^ 2 = 2 := by
    rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, hu, hv]
    norm_num
  have hsub_norm : ‖u - v‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := 𝕜), horth, map_zero, hu, hv]
    norm_num
  have h₁ := hA.2 (u + v) hsum
  have h₂ := hA.2 (u - v) hsub
  rw [hsum_norm, map_add, norm_add_sq (𝕜 := 𝕜)] at h₁
  rw [hsub_norm, map_sub, norm_sub_sq (𝕜 := 𝕜)] at h₂
  exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

/-- Restricted orthogonality for arbitrary vectors on disjoint sparse coordinate sets. -/
private theorem rip_cross_bound {s : ℕ} {δ : ℝ}
    {A : CoordinateSpace 𝕜 N →ₗ[𝕜] CoordinateSpace 𝕜 m}
    (hA : HasRestrictedIsometryBound A (2 * s) δ)
    {u v : CoordinateSpace 𝕜 N} {S T : Finset (Fin N)}
    (hST : Disjoint S T) (hS : S.card ≤ s) (hT : T.card ≤ s)
    (huS : ∀ i ∉ S, u i = 0) (hvT : ∀ i ∉ T, v i = 0) :
    |RCLike.re (inner 𝕜 (A u) (A v))| ≤ δ * ‖u‖ * ‖v‖ := by
  by_cases hu : u = 0
  · simp only [hu, map_zero, inner_zero_left, abs_zero, norm_zero, mul_zero, zero_mul, le_refl]
  by_cases hv : v = 0
  · simp only [hv, map_zero, inner_zero_right, abs_zero, norm_zero, mul_zero, le_refl]
  have ha : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hb : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let a := ((‖u‖⁻¹ : ℝ) : 𝕜)
  let b := ((‖v‖⁻¹ : ℝ) : 𝕜)
  let u' := a • u
  let v' := b • v
  have hnu : ‖u'‖ = 1 := by
    dsimp only [u', a]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne']
  have hnv : ‖v'‖ = 1 := by
    dsimp only [v', b]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hb.le), inv_mul_cancel₀ hb.ne']
  have hsupU (i : Fin N) (hi : i ∉ S) : u' i = 0 := by
    simp only [u', PiLp.smul_apply, huS i hi, smul_zero]
  have hsupV (i : Fin N) (hi : i ∉ T) : v' i = 0 := by
    simp only [v', PiLp.smul_apply, hvT i hi, smul_zero]
  have h := cross_bound_for_unit_vectors hA hnu hnv hST hS hT hsupU hsupV
  have he : RCLike.re (inner 𝕜 (A u') (A v')) =
      (‖u‖⁻¹ * ‖v‖⁻¹) * RCLike.re (inner 𝕜 (A u) (A v)) := by
    simp only [u', v', a, b, map_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal, RCLike.re_ofReal_mul]
    ring
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖u‖⁻¹ * ‖v‖⁻¹)] at h
  calc
    _ = (‖u‖ * ‖v‖) *
        ((‖u‖⁻¹ * ‖v‖⁻¹) * |RCLike.re (inner 𝕜 (A u) (A v))|) := by
      field_simp
    _ ≤ _ := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_left h (mul_nonneg ha.le hb.le)

/-- Select the largest weights up to the prescribed cardinality, with ties allowed. -/
private theorem exists_largestCoordinates {ι : Type*} [DecidableEq ι] (w : ι → ℝ)
    (k : ℕ) (S : Finset ι) :
    ∃ T ⊆ S, T.card = min k S.card ∧
      ∀ i ∈ T, ∀ j ∈ S, j ∉ T → w j ≤ w i := by
  induction k generalizing S with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ k ih =>
    by_cases h : S.Nonempty
    · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image S w h
      obtain ⟨T, hT, hcard, htop⟩ := ih (S.erase a)
      have haT : a ∉ T := fun ha' ↦ (Finset.notMem_erase a S) (hT ha')
      refine ⟨insert a T, Finset.insert_subset_iff.mpr ⟨ha, hT.trans (erase_subset a S)⟩, ?_, ?_⟩
      · rw [card_insert_of_notMem haT, hcard, card_erase_of_mem ha]
        have hS := h.card_pos
        omega
      · intro i hi j hj hjT
        rcases mem_insert.mp hi with rfl | hi
        · exact hmax j hj
        · have hja : j ≠ a := fun e ↦ hjT (mem_insert.mpr (Or.inl e))
          exact htop i hi j (mem_erase.mpr ⟨hja, hj⟩)
            (fun ht ↦ hjT (mem_insert.mpr (Or.inr ht)))
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅, empty_subset _, by simp, by simp⟩

/-- If a full block dominates a smaller block, its average bounds the latter norm. -/
private theorem norm_restrictCoordinates_le_average {x : CoordinateSpace 𝕜 N}
    {s : ℕ} (hs : 0 < s) {T U : Finset (Fin N)} (hT : T.card ≤ s) (hU : U.card = s)
    (hdom : ∀ j ∈ T, ∀ i ∈ U, ‖x j‖ ≤ ‖x i‖) :
    ‖restrictCoordinates x T‖ ≤ (∑ i ∈ U, ‖x i‖) / Real.sqrt s := by
  let L := ∑ i ∈ U, ‖x i‖
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsR : 0 < (s : ℝ) := by positivity
  have hAvg (j : Fin N) (hj : j ∈ T) : ‖x j‖ ≤ L / s := by
    apply (le_div_iff₀ hsR).2
    calc
      _ = ∑ i ∈ U, ‖x j‖ := by rw [sum_const, nsmul_eq_mul, hU, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i hi ↦ hdom j hj i hi
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_restrictCoordinates x T]
  calc
    _ ≤ ∑ j ∈ T, (L / (s : ℝ)) ^ 2 :=
      Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀ (norm_nonneg _) (hAvg j hj) 2
    _ ≤ (s : ℝ) * (L / (s : ℝ)) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (sq_nonneg _)
    _ = _ := by
      rw [div_pow, div_pow, Real.sq_sqrt hsR.le]
      dsimp only [L]
      field_simp

/-- Cauchy–Schwarz bounds the coordinate sum by the block norm and its size. -/
private theorem coordinateOneNorm_restrict_le {x : CoordinateSpace 𝕜 N}
    {s : ℕ} {S : Finset (Fin N)} (hS : S.card ≤ s) :
    (∑ i ∈ S, ‖x i‖) ≤ Real.sqrt s * ‖restrictCoordinates x S‖ := by
  have hc := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖x i‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  rw [← norm_sq_restrictCoordinates x S, Real.sqrt_sq (norm_nonneg _)] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (by exact_mod_cast hS)) (norm_nonneg _))

/-- Successive largest-coordinate blocks control a subadditive functional on the tail. -/
private theorem tail_subadditive_bound {x : CoordinateSpace 𝕜 N} {s : ℕ} (hs : 0 < s)
    {K : ℝ} (hK : 0 ≤ K) {S₀ : Finset (Fin N)}
    {F : CoordinateSpace 𝕜 N → ℝ}
    (hFadd : ∀ u v, F (u + v) ≤ F u + F v)
    (hFlocal : ∀ T ⊆ S₀, T.card ≤ s → F (restrictCoordinates x T) ≤ K * ‖restrictCoordinates x T‖)
    {S U : Finset (Fin N)} (hS : S ⊆ S₀) (hU : U.card = s)
    (hdom : ∀ j ∈ S, ∀ i ∈ U, ‖x j‖ ≤ ‖x i‖) :
    F (restrictCoordinates x S) ≤ K * ((∑ i ∈ U, ‖x i‖) + ∑ j ∈ S, ‖x j‖) / Real.sqrt s := by
  induction S using Finset.strongInductionOn generalizing U
  rename_i S IH
  obtain ⟨T, hTS, hTcard, htop⟩ := exists_largestCoordinates (fun i ↦ ‖x i‖) s S
  have hc : T.card ≤ s := hTcard.trans_le (min_le_left _ _)
  have hsplit := restrictCoordinates_eq_add_sdiff x hTS
  have hTbound : F (restrictCoordinates x T) ≤ K * (∑ i ∈ U, ‖x i‖) / Real.sqrt s := by
    have hb := norm_restrictCoordinates_le_average hs hc hU (fun j hj ↦ hdom j (hTS hj))
    rw [mul_div_assoc]
    exact (hFlocal T (hTS.trans hS) hc).trans (mul_le_mul_of_nonneg_left hb hK)
  by_cases hNonempty : (S \ T).Nonempty
  · have hDcard := card_sdiff_add_card_eq_card hTS
    have hDpos := hNonempty.card_pos
    have hTfull : T.card = s := by omega
    have hsmall : S \ T ⊂ S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun he ↦ by
        rw [he] at hDcard
        omega⟩
    have hDom' : ∀ j ∈ S \ T, ∀ i ∈ T, ‖x j‖ ≤ ‖x i‖ :=
      fun j hj i hi ↦ htop i hi j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2
    have hTail := IH (S \ T) hsmall (sdiff_subset.trans hS) hTfull hDom'
    have hSum : (∑ j ∈ S \ T, ‖x j‖) + (∑ i ∈ T, ‖x i‖) = ∑ j ∈ S, ‖x j‖ :=
      sum_sdiff hTS
    rw [add_comm] at hSum
    rw [hSum] at hTail
    calc
      _ = F (restrictCoordinates x T + restrictCoordinates x (S \ T)) := congrArg F hsplit
      _ ≤ F (restrictCoordinates x T) + F (restrictCoordinates x (S \ T)) := hFadd _ _
      _ ≤ _ := (add_le_add hTbound hTail).trans_eq (by ring)
  · have he : S \ T = ∅ := not_nonempty_iff_eq_empty.mp hNonempty
    have hST : S = T := by simpa only [he, union_empty] using (union_sdiff_of_subset hTS).symm
    rw [hST]
    refine hTbound.trans ?_
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) hK

/-- The tail after the first block is bounded by the coordinate sum of the full set. -/
private theorem tail_subadditive_bound_of_largest {x : CoordinateSpace 𝕜 N}
    {s : ℕ} (hs : 0 < s) {K : ℝ} (hK : 0 ≤ K) {S T : Finset (Fin N)}
    {F : CoordinateSpace 𝕜 N → ℝ} (hFzero : F 0 = 0)
    (hFadd : ∀ u v, F (u + v) ≤ F u + F v)
    (hFlocal : ∀ B ⊆ S \ T, B.card ≤ s →
      F (restrictCoordinates x B) ≤ K * ‖restrictCoordinates x B‖)
    (hTS : T ⊆ S) (hTcard : T.card = min s S.card)
    (hTop : ∀ i ∈ T, ∀ j ∈ S, j ∉ T → ‖x j‖ ≤ ‖x i‖) :
    F (restrictCoordinates x (S \ T)) ≤ K * (∑ i ∈ S, ‖x i‖) / Real.sqrt s := by
  by_cases hNonempty : (S \ T).Nonempty
  · have hDcard := card_sdiff_add_card_eq_card hTS
    have hDpos := hNonempty.card_pos
    have hTfull : T.card = s := by omega
    have hDom : ∀ j ∈ S \ T, ∀ i ∈ T, ‖x j‖ ≤ ‖x i‖ :=
      fun j hj i hi ↦ hTop i hi j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2
    have hb := tail_subadditive_bound hs hK hFadd hFlocal (subset_refl _) hTfull hDom
    rw [add_comm, sum_sdiff hTS] at hb
    exact hb
  · rw [not_nonempty_iff_eq_empty.mp hNonempty, restrictCoordinates_empty, hFzero]
    exact div_nonneg (mul_nonneg hK (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      (Real.sqrt_nonneg _)

/-- A coordinate outside the retained set vanishes. -/
private theorem restrictCoordinates_eq_zero_of_notMem (x : CoordinateSpace 𝕜 N)
    (S : Finset (Fin N)) {i : Fin N} (hi : i ∉ S) : restrictCoordinates x S i = 0 := by
  rw [restrictCoordinates_apply, ite_eq_right hi]

/-- For disjoint blocks the sum of their norms is at most square root of two times the combined
norm. -/
private theorem norm_restrict_add_le_sqrt_two (h : CoordinateSpace 𝕜 N) {T U : Finset (Fin N)}
    (hTU : Disjoint T U) :
    ‖restrictCoordinates h T‖ + ‖restrictCoordinates h U‖ ≤
      Real.sqrt 2 * ‖restrictCoordinates h T + restrictCoordinates h U‖ := by
  let t := restrictCoordinates h T
  let u := restrictCoordinates h U
  have he : inner 𝕜 t u = 0 := inner_eq_zero_of_disjoint_coordinates hTU
    (fun _ ↦ restrictCoordinates_eq_zero_of_notMem h T)
    (fun _ ↦ restrictCoordinates_eq_zero_of_notMem h U)
  have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero t u he
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  change (‖t‖ + ‖u‖) ^ 2 ≤ (Real.sqrt 2 * ‖t + u‖) ^ 2
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [sq_nonneg (‖t‖ - ‖u‖), hnorm]

/-- Restricted isometry gives an upper norm bound on sparse vectors. -/
private theorem norm_apply_le_sqrt_one_add {A : CoordinateSpace 𝕜 N →ₗ[𝕜] CoordinateSpace 𝕜 m}
    {s : ℕ} {δ : ℝ} (hA : HasRestrictedIsometryBound A (2 * s) δ)
    {h : CoordinateSpace 𝕜 N} (hH : IsCoordinateSparse (2 * s) h) :
    ‖A h‖ ≤ Real.sqrt (1 + δ) * ‖h‖ := by
  have hδ : 0 ≤ 1 + δ := by linarith [hA.1]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hδ]
  exact (hA.2 _ hH).2

/-- The real part of an inner product satisfies Cauchy–Schwarz. -/
private theorem abs_re_inner_le_norm_mul (u v : CoordinateSpace 𝕜 m) :
    |RCLike.re (inner 𝕜 u v)| ≤ ‖u‖ * ‖v‖ :=
  (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm u v)

/-- Restricted orthogonality controls the aggregate measurement cross term for the tail. -/
private theorem rip_tail_cross_bound {s : ℕ} (hs : 0 < s) {δ : ℝ}
    {A : CoordinateSpace 𝕜 N →ₗ[𝕜] CoordinateSpace 𝕜 m}
    (hA : HasRestrictedIsometryBound A (2 * s) δ) (h : CoordinateSpace 𝕜 N)
    {T₀ S T₁ : Finset (Fin N)} (h₀S : Disjoint T₀ S) (h₀ : T₀.card ≤ s)
    (h₁S : T₁ ⊆ S) (h₁ : T₁.card = min s S.card)
    (htop : ∀ i ∈ T₁, ∀ j ∈ S, j ∉ T₁ → ‖h j‖ ≤ ‖h i‖) :
    let h₀ := restrictCoordinates h T₀
    let h₁ := restrictCoordinates h T₁
    let H := h₀ + h₁
    |RCLike.re (inner 𝕜 (A H) (A (restrictCoordinates h (S \ T₁))))| ≤
      δ * (‖h₀‖ + ‖h₁‖) * (∑ i ∈ S, ‖h i‖) / Real.sqrt s := by
  intro u v H
  let F (w : CoordinateSpace 𝕜 N) := |RCLike.re (inner 𝕜 (A H) (A w))|
  have hF0 : F 0 = 0 := by simp only [F, map_zero, inner_zero_right, abs_zero]
  have hFadd (a b : CoordinateSpace 𝕜 N) : F (a + b) ≤ F a + F b := by
    simp only [F, map_add, inner_add_right]
    exact abs_add_le _ _
  let K := δ * (‖u‖ + ‖v‖)
  have hK : 0 ≤ K := mul_nonneg hA.1 (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hFlocal (B : Finset (Fin N)) (hB : B ⊆ S \ T₁) (hBcard : B.card ≤ s) :
      F (restrictCoordinates h B) ≤ K * ‖restrictCoordinates h B‖ := by
    let w := restrictCoordinates h B
    have hu : Disjoint T₀ B := h₀S.mono_right (hB.trans sdiff_subset)
    have hv : Disjoint T₁ B := disjoint_sdiff.mono_right hB
    have hu₀ := rip_cross_bound hA hu h₀ hBcard
      (fun _ ↦ restrictCoordinates_eq_zero_of_notMem h T₀)
      (fun _ ↦ restrictCoordinates_eq_zero_of_notMem h B)
    have hv₀ := rip_cross_bound hA hv (h₁.trans_le (min_le_left _ _)) hBcard
      (fun _ ↦ restrictCoordinates_eq_zero_of_notMem h T₁)
      (fun _ ↦ restrictCoordinates_eq_zero_of_notMem h B)
    dsimp only [F]
    change |RCLike.re (inner 𝕜 (A (u + v)) (A w))| ≤ K * ‖w‖
    rw [map_add, inner_add_left, map_add]
    calc
      _ ≤ |RCLike.re (inner 𝕜 (A u) (A w))| + |RCLike.re (inner 𝕜 (A v) (A w))| :=
        abs_add_le _ _
      _ ≤ (δ * ‖u‖ * ‖w‖) + (δ * ‖v‖ * ‖w‖) := add_le_add hu₀ hv₀
      _ = _ := by dsimp only [K]; ring
  exact tail_subadditive_bound_of_largest hs hK hF0 hFadd hFlocal h₁S h₁ htop

/-- The norm after the first block is bounded by the coordinate sum divided by square root of
the sparsity. -/
private theorem rip_tail_norm_bound {s : ℕ} (hs : 0 < s) (h : CoordinateSpace 𝕜 N)
    {S T₁ : Finset (Fin N)} (h₁S : T₁ ⊆ S) (h₁ : T₁.card = min s S.card)
    (htop : ∀ i ∈ T₁, ∀ j ∈ S, j ∉ T₁ → ‖h j‖ ≤ ‖h i‖) :
    ‖restrictCoordinates h (S \ T₁)‖ ≤ (∑ i ∈ S, ‖h i‖) / Real.sqrt s := by
  simpa only [one_mul] using tail_subadditive_bound_of_largest
    (x := h) (K := 1) (F := norm) hs zero_le_one norm_zero norm_add_le
    (fun B _ _ ↦ by rw [one_mul]) h₁S h₁ htop

/-- Minimality of the coordinate sum bounds the error outside a selected coordinate set. -/
private theorem oneNorm_tail_cone {x z : CoordinateSpace 𝕜 N}
    (hMin : coordinateOneNorm z ≤ coordinateOneNorm x) (T : Finset (Fin N)) :
    (∑ i ∈ univ \ T, ‖(x - z) i‖) ≤
      (∑ i ∈ T, ‖(x - z) i‖) + 2 * ∑ i ∈ univ \ T, ‖x i‖ := by
  let S := (univ : Finset (Fin N)) \ T
  have h₁ : (∑ i ∈ T, ‖x i‖) ≤ (∑ i ∈ T, ‖z i‖) + ∑ i ∈ T, ‖(x - z) i‖ := by
    rw [← sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have he : z i + (x - z) i = x i := by
      rw [PiLp.sub_apply, add_comm, sub_add_cancel]
    rw [← he]
    exact norm_add_le _ _
  have h₂ : (∑ i ∈ S, ‖(x - z) i‖) ≤ (∑ i ∈ S, ‖x i‖) + ∑ i ∈ S, ‖z i‖ := by
    rw [← sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [PiLp.sub_apply]
      exact norm_sub_le _ _
  have hSplit (w : CoordinateSpace 𝕜 N) :
      coordinateOneNorm w = (∑ i ∈ T, ‖w i‖) + ∑ i ∈ S, ‖w i‖ := by
    rw [add_comm]
    exact (sum_sdiff (subset_univ T)).symm
  rw [hSplit x, hSplit z] at hMin
  change (∑ i ∈ S, ‖(x - z) i‖) ≤ _
  linarith

/-- The squared measurement norm of the head is controlled by the total measurement and the tail
pairing. -/
private theorem rip_head_energy {A : CoordinateSpace 𝕜 N →ₗ[𝕜] CoordinateSpace 𝕜 m}
    {h H v : CoordinateSpace 𝕜 N} (hh : h = H + v) :
    ‖A H‖ ^ 2 ≤ ‖A H‖ * ‖A h‖ + |RCLike.re (inner 𝕜 (A H) (A v))| := by
  have he : ‖A H‖ ^ 2 = RCLike.re (inner 𝕜 (A H) (A h)) -
      RCLike.re (inner 𝕜 (A H) (A v)) := by
    rw [hh, map_add, inner_add_right, map_add, add_sub_cancel_right,
      inner_self_eq_norm_sq]
  rw [he, sub_eq_add_neg]
  exact add_le_add ((le_abs_self _).trans (abs_re_inner_le_norm_mul (A H) (A h))) (neg_le_abs _)

/-- Enlarging the retained coordinate set can only increase the norm. -/
private theorem norm_restrictCoordinates_mono (h : CoordinateSpace 𝕜 N) {T U : Finset (Fin N)}
    (hTU : T ⊆ U) : ‖restrictCoordinates h T‖ ≤ ‖restrictCoordinates h U‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_restrictCoordinates, norm_sq_restrictCoordinates]
  exact sum_le_sum_of_subset_of_nonneg hTU (fun i _ _ ↦ sq_nonneg _)

/-- The two leading blocks control both the total error and its measurement estimate. -/
private theorem rip_head_bounds {s : ℕ} (hs : 0 < s) {δ η : ℝ} (hη : 0 ≤ η)
    {A : CoordinateSpace 𝕜 N →ₗ[𝕜] CoordinateSpace 𝕜 m}
    (hA : HasRestrictedIsometryBound A (2 * s) δ) {h : CoordinateSpace 𝕜 N}
    (hAh : ‖A h‖ ≤ 2 * η) {T₀ T₁ : Finset (Fin N)} (h₀ : T₀.card ≤ s)
    (h₁S : T₁ ⊆ univ \ T₀) (h₁ : T₁.card = min s (univ \ T₀).card)
    (htop : ∀ i ∈ T₁, ∀ j ∈ univ \ T₀, j ∉ T₁ → ‖h j‖ ≤ ‖h i‖) :
    let H := restrictCoordinates h T₀ + restrictCoordinates h T₁
    let L := (∑ i ∈ univ \ T₀, ‖h i‖) / Real.sqrt s
    ‖h‖ ≤ ‖H‖ + L ∧ ‖restrictCoordinates h T₀‖ ≤ ‖H‖ ∧
      (1 - δ) * ‖H‖ ≤ 2 * Real.sqrt (1 + δ) * η + δ * Real.sqrt 2 * L := by
  intro H L
  let S := (univ : Finset (Fin N)) \ T₀
  let v := restrictCoordinates h (S \ T₁)
  have h₀S : Disjoint T₀ S := Finset.disjoint_sdiff
  have hd : Disjoint T₀ T₁ := h₀S.mono_right h₁S
  have hsplit : h = H + v := calc
    _ = restrictCoordinates h univ := (restrictCoordinates_univ h).symm
    _ = restrictCoordinates h T₀ + restrictCoordinates h S :=
      restrictCoordinates_eq_add_sdiff h (subset_univ _)
    _ = _ := by
      rw [restrictCoordinates_eq_add_sdiff h h₁S, ← add_assoc]
  have hH : H = restrictCoordinates h (T₀ ∪ T₁) := (restrictCoordinates_union h hd).symm
  have hTail : ‖v‖ ≤ L := rip_tail_norm_bound hs h h₁S h₁ htop
  have h₁card := h₁.trans_le (min_le_left _ _)
  have hCard : (T₀ ∪ T₁).card ≤ 2 * s := (Finset.card_union_le _ _).trans (by omega)
  have hSparse : IsCoordinateSparse (2 * s) H := by
    rw [hH]
    exact isCoordinateSparse_of_supported hCard
      (fun _ ↦ restrictCoordinates_eq_zero_of_notMem h _)
  have hNormH : ‖A H‖ ≤ Real.sqrt (1 + δ) * ‖H‖ := norm_apply_le_sqrt_one_add hA hSparse
  have hL : 0 ≤ L := (norm_nonneg v).trans hTail
  have hCross : |RCLike.re (inner 𝕜 (A H) (A v))| ≤ δ * Real.sqrt 2 * ‖H‖ * L := calc
    _ ≤ δ * (‖restrictCoordinates h T₀‖ + ‖restrictCoordinates h T₁‖) * L := by
      exact (rip_tail_cross_bound hs hA h h₀S h₀ h₁S h₁ htop).trans_eq (by
        dsimp only [L]
        rw [mul_div_assoc])
    _ ≤ _ := by
      rw [mul_assoc δ (Real.sqrt 2) ‖H‖]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_restrict_add_le_sqrt_two h hd) hA.1) hL
  refine ⟨?_, ?_, ?_⟩
  · calc
      ‖h‖ = ‖H + v‖ := congrArg norm hsplit
      _ ≤ ‖H‖ + ‖v‖ := norm_add_le H v
      _ ≤ _ := add_le_add_right hTail _
  · calc
      _ ≤ ‖restrictCoordinates h (T₀ ∪ T₁)‖ :=
        norm_restrictCoordinates_mono h subset_union_left
      _ = _ := congrArg norm hH.symm
  · by_cases hzero : H = 0
    · simp only [hzero, norm_zero, mul_zero]
      positivity [hA.1]
    have hpos : 0 < ‖H‖ := norm_pos_iff.mpr hzero
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      _ = (1 - δ) * ‖H‖ ^ 2 := by ring
      _ ≤ ‖A H‖ ^ 2 := (hA.2 _ hSparse).1
      _ ≤ ‖A H‖ * ‖A h‖ + |RCLike.re (inner 𝕜 (A H) (A v))| := rip_head_energy hsplit
      _ ≤ (Real.sqrt (1 + δ) * ‖H‖) * (2 * η) + (δ * Real.sqrt 2 * ‖H‖ * L) :=
        add_le_add (mul_le_mul hNormH hAh (norm_nonneg _) (by positivity)) hCross
      _ = _ := by ring

/-- The restricted-isometry threshold makes the absorption gap positive. -/
private theorem rip_gap_pos {δ : ℝ} (hδ : δ < Real.sqrt 2 - 1) :
    0 < 1 - δ - δ * Real.sqrt 2 := by
  have hm := mul_lt_mul_of_pos_right hδ (by positivity : 0 < Real.sqrt 2 + 1)
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Absorb the leading-block norm in the scalar recovery inequalities. -/
private theorem rip_real_bound {a b d h H L E η : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (hTotal : h ≤ H + L) (hCone : L ≤ H + 2 * E)
    (hHead : (d + a) * H ≤ 2 * b * η + a * L) :
    h ≤ (2 + 4 * a / d) * E + (4 * b / d) * η := by
  have hMul : H * d ≤ 2 * b * η + 2 * a * E := by
    nlinarith [mul_le_mul_of_nonneg_left hCone ha, hHead]
  have hH := (le_div_iff₀ hd).2 hMul
  calc
    _ ≤ 2 * H + 2 * E := by linarith
    _ ≤ 2 * ((2 * b * η + 2 * a * E) / d) + 2 * E := by linarith
    _ = _ := by ring

/-- Recover the error bound in terms of the mass outside any admissible support. -/
private theorem rip_stability_for_support {s : ℕ} (hs : 0 < s) {δ η : ℝ}
    (hδ : δ < Real.sqrt 2 - 1) (hη : 0 ≤ η)
    {A : CoordinateSpace 𝕜 N →ₗ[𝕜] CoordinateSpace 𝕜 m}
    (hA : HasRestrictedIsometryBound A (2 * s) δ) {x z : CoordinateSpace 𝕜 N}
    (hAh : ‖A (x - z)‖ ≤ 2 * η) (hMin : coordinateOneNorm z ≤ coordinateOneNorm x)
    {T₀ : Finset (Fin N)} (h₀ : T₀.card ≤ s) :
    let d := 1 - δ - δ * Real.sqrt 2
    ‖x - z‖ ≤ (2 + 4 * (δ * Real.sqrt 2) / d) *
      (∑ i ∈ univ \ T₀, ‖x i‖) / Real.sqrt s + (4 * Real.sqrt (1 + δ) / d) * η := by
  intro d
  let h := x - z
  let S := (univ : Finset (Fin N)) \ T₀
  obtain ⟨T₁, h₁S, h₁, htop⟩ := exists_largestCoordinates (fun i ↦ ‖h i‖) s S
  let H := restrictCoordinates h T₀ + restrictCoordinates h T₁
  let L := (∑ i ∈ S, ‖h i‖) / Real.sqrt s
  let E := (∑ i ∈ S, ‖x i‖) / Real.sqrt s
  obtain ⟨hTotal, h₀H, hHead⟩ := rip_head_bounds hs hη hA hAh h₀ h₁S h₁ htop
  have hsr : 0 < Real.sqrt (s : ℝ) := by positivity
  have hCone : L ≤ ‖H‖ + 2 * E := calc
    _ ≤ ((∑ i ∈ T₀, ‖h i‖) + 2 * ∑ i ∈ S, ‖x i‖) / Real.sqrt s :=
      div_le_div_of_nonneg_right (oneNorm_tail_cone hMin T₀) hsr.le
    _ ≤ _ := by
      rw [add_div, mul_div_assoc]
      refine add_le_add_left ((div_le_iff₀ hsr).2 ?_) _
      rw [mul_comm ‖H‖]
      exact (coordinateOneNorm_restrict_le (x := h) h₀).trans
        (mul_le_mul_of_nonneg_left h₀H hsr.le)
  have he : d + δ * Real.sqrt 2 = 1 - δ := by dsimp only [d]; ring
  have hb := rip_real_bound (mul_nonneg hA.1 (Real.sqrt_nonneg 2)) (rip_gap_pos hδ)
    hTotal hCone (he.symm ▸ hHead)
  simpa only [E, mul_div_assoc] using hb

/-- The difference of two feasible signals has measurement residual at most twice the tolerance. -/
private theorem norm_measurement_residual_le {A : CoordinateSpace 𝕜 N →ₗ[𝕜] CoordinateSpace 𝕜 m}
    {x z : CoordinateSpace 𝕜 N} {y : CoordinateSpace 𝕜 m} {η : ℝ}
    (hx : ‖A x - y‖ ≤ η) (hz : ‖A z - y‖ ≤ η) :
    ‖A (x - z)‖ ≤ 2 * η := by
  rw [map_sub, ← sub_sub_sub_cancel_right (A x) (A z) y]
  exact (norm_sub_le _ _).trans ((add_le_add hx hz).trans_eq (two_mul η).symm)

/-- The support of a sparse approximant leaves an original tail bounded by its approximation
error. -/
private theorem norm_tail_le_sparse_approximation {x w : CoordinateSpace 𝕜 N} {s : ℕ}
    (hw : IsCoordinateSparse s w) :
    ∃ T : Finset (Fin N), T.card ≤ s ∧
      (∑ i ∈ univ \ T, ‖x i‖) ≤ coordinateOneNorm (x - w) := by
  classical
  let T := univ.filter (fun i ↦ w i ≠ 0)
  refine ⟨T, isCoordinateSparse_iff.mp hw, ?_⟩
  have hzero (i : Fin N) (hi : i ∈ univ \ T) : w i = 0 := by
    have hh := (mem_sdiff.mp hi).2
    simpa only [T, mem_filter, mem_univ, true_and, not_not] using hh
  calc
    _ = ∑ i ∈ univ \ T, ‖(x - w) i‖ := by
      exact sum_congr rfl fun i hi ↦ by rw [PiLp.sub_apply, hzero i hi, sub_zero]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ norm_nonneg _)

end Recovery

open Finset in
/-- **29.68**: stable basis-pursuit recovery below the classical sqrt(2)-1 RIP threshold.
The constants depend on delta only, uniformly in dimensions, sample data and sparsity. -/
theorem restricted_isometry_stable_recovery {𝕜 : Type*} [RCLike 𝕜] {δ : ℝ}
    (hδsmall : δ < Real.sqrt 2 - 1) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (m N s : ℕ), 0 < s →
      ∀ (A : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m)),
      HasRestrictedIsometryBound A (2 * s) δ →
      ∀ (x z : EuclideanSpace 𝕜 (Fin N)) (y : EuclideanSpace 𝕜 (Fin m)) (η : ℝ), 0 ≤ η →
      ‖A x - y‖ ≤ η → IsBasisPursuitMinimizer A y η z →
        ‖x - z‖ ≤ C * bestSparseOneError s x / Real.sqrt s + D * η := by
  by_cases hδ : 0 ≤ δ
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun m N s hs A hA ↦ (hδ hA.1).elim⟩
  let d := 1 - δ - δ * Real.sqrt 2
  have hd : 0 < d := rip_gap_pos hδsmall
  let C := 2 + 4 * (δ * Real.sqrt 2) / d
  let D := 4 * Real.sqrt (1 + δ) / d
  have hC : 0 < C := by dsimp only [C]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨C, D, hC, hD, fun m N s hs A hA x z y η hη hx hz ↦ ?_⟩
  have hAh := norm_measurement_residual_le hx hz.1
  have hMin := hz.2 x hx
  have hsR : 0 < Real.sqrt (s : ℝ) := by positivity
  have hb : (‖x - z‖ - D * η) * Real.sqrt s / C ≤ bestSparseOneError s x := by
    apply le_csInf
    · let w : CoordinateSpace 𝕜 N := 0
      exact ⟨coordinateOneNorm (x - w), w, isCoordinateSparse_zero, rfl⟩
    · rintro r ⟨w, hw, rfl⟩
      obtain ⟨T, hT, hTail⟩ := norm_tail_le_sparse_approximation (x := x) hw
      have h := rip_stability_for_support hs hδsmall hη hA hAh hMin hT
      have he : ‖x - z‖ - D * η ≤ C * coordinateOneNorm (x - w) / Real.sqrt s := by
        apply sub_le_iff_le_add.mpr
        exact h.trans (add_le_add_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTail hC.le) hsR.le) _)
      refine (div_le_iff₀ hC).2 ?_
      rw [mul_comm (coordinateOneNorm (x - w)) C]
      exact (le_div_iff₀ hsR).1 he
  apply sub_le_iff_le_add.mp
  apply (le_div_iff₀ hsR).2
  rw [mul_comm C (bestSparseOneError s x)]
  exact (div_le_iff₀ hC).1 hb

end CKMA
