/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Normed.Module.GaussianSum.Cotype
import TauCeti.Analysis.Normed.Module.GaussianSum.Comparison
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Kwapień's theorem

Type two and cotype two compare the total squared norms of two finite families
with the same scalar quadratic evaluations. For finite-dimensional spaces, the comparison
separates the convex hull of squared coordinate matrices from a sufficiently large
dilate. A separating functional gives a positive bilinear form with two-sided bounds.
Compactness gives one such form on the whole space, and completeness of the original
norm transfers to the equivalent Hilbert norm.

The main result is `CKMA.exists_hilbertSpace_of_hasType_two_hasCotype_two`.
The argument uses TauCeti's Gaussian comparison and cotype, Mathlib's geometric
Hahn–Banach theorem, and Tychonoff compactness.
-/

noncomputable section

namespace CKMA

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal NNReal

section GaussianType

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rademacher type two also bounds the Gaussian second moment. Apply the type
inequality to the family obtained after fixing the Gaussian multipliers, then integrate. -/
private theorem gaussianSecondMoment_le_of_hasType_two_fin {C : ℝ≥0}
    (h : HasType E 2 C) {n : ℕ} (y : Fin n → E) :
    gaussianSecondMoment y ≤ C * ‖WithLp.toLp 2 y‖ := by
  refine (sq_le_sq₀ (gaussianSecondMoment_nonneg _)
    (mul_nonneg C.2 (norm_nonneg _))).mp ?_
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hpt (g : EuclideanSpace ℝ (Fin n)) :
      (Finset.univ.expect fun ε : Fin n → ℤˣ ↦ ‖∑ i, g i • ε i • y i‖ ^ 2) ≤
        (C : ℝ) ^ 2 * ‖WithLp.toLp 2 (fun i ↦ g i • y i)‖ ^ 2 := by
    calc
      _ = rademacherSecondMoment (fun i ↦ g i • y i) ^ 2 := by
        rw [rademacherSecondMoment_sq]
        simp_rw [smul_comm (g _)]
      _ ≤ (C * ‖WithLp.toLp 2 (fun i ↦ g i • y i)‖) ^ 2 :=
        pow_le_pow_left₀ (rademacherSecondMoment_nonneg _) (h.rademacherSecondMoment_le _) 2
      _ = _ := by ring
  have hint (ε : Fin n → ℤˣ) :
      Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖∑ i, g i • ε i • y i‖ ^ 2) μ :=
    integrable_norm_sq_gaussianSum fun i ↦ ε i • y i
  have hInt : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦
      ‖WithLp.toLp 2 (fun i ↦ g i • y i)‖ ^ 2) μ := by
    simp_rw [PiLp.norm_sq_eq_of_L2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have hgi (g : EuclideanSpace ℝ (Fin n)) : g i = inner ℝ (EuclideanSpace.single i 1) g := by
      simp [EuclideanSpace.inner_single_left]
    simp_rw [hgi]
    exact ((TauCeti.Probability.memLp_inner_stdGaussian _ 2 (by simp)).integrable_sq).mul_const _
  calc
    gaussianSecondMoment y ^ 2 =
        ∫ g : EuclideanSpace ℝ (Fin n),
          (Finset.univ.expect fun ε : Fin n → ℤˣ ↦ ‖∑ i, g i • ε i • y i‖ ^ 2) ∂μ := by
      simp_rw [Finset.expect_eq_sum_div_card]
      rw [integral_div, integral_finsetSum _ fun ε _ ↦ hint ε]
      simp_rw [μ, ← gaussianSecondMoment_sq, gaussianSecondMoment_units_smul]
      simp
    _ ≤ ∫ g : EuclideanSpace ℝ (Fin n),
          (C : ℝ) ^ 2 * ‖WithLp.toLp 2 (fun i ↦ g i • y i)‖ ^ 2 ∂μ := by
      apply integral_mono _ (hInt.const_mul _) hpt
      simp_rw [Finset.expect_eq_sum_div_card]
      exact (integrable_finsetSum _ fun ε _ ↦ hint ε).div_const _
    _ = _ := by
      have hg (i : Fin n) (g : EuclideanSpace ℝ (Fin n)) :
          g i = inner ℝ (EuclideanSpace.single i 1) g := by
        simp [EuclideanSpace.inner_single_left]
      simp_rw [PiLp.norm_sq_eq_of_L2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hg]
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
        ((TauCeti.Probability.memLp_inner_stdGaussian _ 2 (by simp)).integrable_sq).mul_const _]
      have hnorm (i : Fin n) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
        rw [← EuclideanSpace.basisFun_apply]
        exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one i
      simp only [integral_mul_const, TauCeti.Probability.integral_sq_inner_stdGaussian,
        hnorm, one_pow, one_mul, PiLp.norm_sq_eq_of_L2]
      rfl

/-- Gaussian type two is invariant under reindexing finite families. -/
private theorem gaussianSecondMoment_le_of_hasType_two {C : ℝ≥0}
    (h : HasType E 2 C) {ι : Type*} [Fintype ι] (y : ι → E) :
    gaussianSecondMoment y ≤ C * ‖WithLp.toLp 2 y‖ := by
  let e := Fintype.equivFin ι
  have hy := gaussianSecondMoment_le_of_hasType_two_fin h (y ∘ e.symm)
  rwa [gaussianSecondMoment_comp_equiv, PiLp.norm_toLp_comp_equiv] at hy

/-- Two families with identical quadratic evaluations have squared norm sums comparable
by the product of the Gaussian type and cotype constants. -/
private theorem sum_norm_sq_le_of_weakTwo_eq {C D : ℝ≥0}
    (hT : HasType E 2 C) (hC : HasCotype E 2 D)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → E) (y : κ → E)
    (h : ∀ f : StrongDual ℝ E, ∑ i, |f (x i)| ^ 2 = ∑ j, |f (y j)| ^ 2) :
    (∑ i, ‖x i‖ ^ 2) ≤ ((D : ℝ) * C) ^ 2 * ∑ j, ‖y j‖ ^ 2 := by
  have h₂ : ‖WithLp.toLp 2 x‖ ≤ ((D : ℝ) * C) * ‖WithLp.toLp 2 y‖ := calc
    _ ≤ D * gaussianSecondMoment x := hC.hasGaussianCotype_two.norm_toLp_le x
    _ = D * gaussianSecondMoment y := by rw [gaussianSecondMoment_eq_of_weakTwo_eq x y h]
    _ ≤ D * (C * ‖WithLp.toLp 2 y‖) :=
      mul_le_mul_of_nonneg_left (gaussianSecondMoment_le_of_hasType_two hT y) D.2
    _ = _ := by rw [mul_assoc]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  simpa only [mul_pow, PiLp.norm_sq_eq_of_L2] using hsq

end GaussianType

section FiniteDimensional

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- The matrix of products of two vectors' coordinates in a fixed basis. -/
private def coordinateProduct (b : Module.Basis ι ℝ E) (x y : E) : (ι × ι) → ℝ :=
  fun i ↦ b.equivFun x i.1 * b.equivFun y i.2

/-- The diagonal product of coordinates scales quadratically. -/
private theorem coordinateProduct_smul_diag (b : Module.Basis ι ℝ E) (a : ℝ) (x : E) :
    coordinateProduct b (a • x) (a • x) = a ^ 2 • coordinateProduct b x x := by
  ext i
  simp only [coordinateProduct, Pi.smul_apply, map_smul, smul_eq_mul]
  ring

/-- The map sending a vector to its matrix of squared coordinates is continuous. -/
private theorem continuous_coordinateProduct_diag [FiniteDimensional ℝ E]
    (b : Module.Basis ι ℝ E) : Continuous (fun x : E ↦ coordinateProduct b x x) := by
  have hc : Continuous b.equivFun := b.equivFun.toLinearMap.continuous_of_finiteDimensional
  apply continuous_pi
  intro i
  exact ((continuous_apply i.1).comp hc).mul ((continuous_apply i.2).comp hc)

/-- A functional on the space of coordinate matrices induces a bilinear form
on the original space. -/
private def bilinFormOfCoordinates (b : Module.Basis ι ℝ E)
    (L : StrongDual ℝ ((ι × ι) → ℝ)) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun x y ↦ L (coordinateProduct b x y))
    (fun x y z ↦ by
      rw [← map_add]
      congr 1
      ext i
      simp only [coordinateProduct, Pi.add_apply, map_add, add_mul])
    (fun r x y ↦ by
      rw [← map_smul]
      congr 1
      ext i
      simp only [coordinateProduct, Pi.smul_apply, map_smul, smul_eq_mul, mul_assoc])
    (fun x y z ↦ by
      rw [← map_add]
      congr 1
      ext i
      simp only [coordinateProduct, Pi.add_apply, map_add, mul_add])
    (fun r x y ↦ by
      rw [← map_smul]
      congr 1
      ext i
      simp only [coordinateProduct, Pi.smul_apply, map_smul, smul_eq_mul, mul_left_comm])

/-- Evaluating the induced bilinear form applies the given functional to the coordinate product. -/
private theorem bilinFormOfCoordinates_apply (b : Module.Basis ι ℝ E)
    (L : StrongDual ℝ ((ι × ι) → ℝ)) (x y : E) :
    bilinFormOfCoordinates b L x y = L (coordinateProduct b x y) := rfl

/-- A convex combination of squared coordinates on unit vectors is the sum of
squared coordinates of vectors whose squared norms sum to one. -/
private theorem exists_sum_coordinateProduct_of_mem_convexHull (b : Module.Basis ι ℝ E)
    {q : (ι × ι) → ℝ}
    (hq : q ∈ convexHull ℝ ((fun x : E ↦ coordinateProduct b x x) '' sphere 0 1)) :
    ∃ (κ : Type) (_ : Fintype κ) (x : κ → E), (∑ i, ‖x i‖ ^ 2) = 1 ∧
      (∑ i, coordinateProduct b (x i) (x i)) = q := by
  obtain ⟨κ, _, w, z, hw, hsum, hz, hq⟩ := mem_convexHull_iff_exists_fintype.mp hq
  choose v hv he using hz
  let x (i : κ) := Real.sqrt (w i) • v i
  have hnorm (i : κ) : ‖x i‖ ^ 2 = w i := by
    dsimp only [x]
    rw [norm_smul, mem_sphere_zero_iff_norm.mp (hv i), mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw i)]
  refine ⟨κ, inferInstance, x, by simpa only [hnorm] using hsum, ?_⟩
  simp only [x, coordinateProduct_smul_diag, Real.sq_sqrt (hw _), he, hq]

/-- The square of a functional at a vector is a linear combination of its squared coordinates. -/
private theorem sq_apply_eq_sum_coordinateProduct (b : Module.Basis ι ℝ E)
    (f : StrongDual ℝ E) (x : E) :
    |f x| ^ 2 = ∑ i : ι × ι, (f (b i.1) * f (b i.2)) * coordinateProduct b x x i := by
  have he : f x = ∑ i, b.equivFun x i * f (b i) := by
    have hh := congrArg f (b.sum_repr x)
    simpa only [map_sum, map_smul, smul_eq_mul, Module.Basis.equivFun_apply] using hh.symm
  rw [sq_abs, he, pow_two, Finset.sum_mul, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [coordinateProduct]
  ring

/-- Equality of sums of squared coordinates implies equality of the scalar square
sums tested by every continuous linear functional. -/
private theorem weakTwo_eq_of_sum_coordinateProduct_eq (b : Module.Basis ι ℝ E)
    {κ κ' : Type*} [Fintype κ] [Fintype κ'] (x : κ → E) (y : κ' → E)
    (h : ∑ i, coordinateProduct b (x i) (x i) = ∑ j, coordinateProduct b (y j) (y j))
    (f : StrongDual ℝ E) :
    (∑ i, |f (x i)| ^ 2) = ∑ j, |f (y j)| ^ 2 := by
  have he (r : ι × ι) : (∑ i, coordinateProduct b (x i) (x i) r) =
      ∑ j, coordinateProduct b (y j) (y j) r := by
    simpa only [Finset.sum_apply] using congrFun h r
  simp_rw [sq_apply_eq_sum_coordinateProduct b f]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j r ↦
    (f (b r.1) * f (b r.2)) * coordinateProduct b (y j) (y j) r)]
  simp_rw [← Finset.mul_sum, he]

/-- The convex hull of squared coordinates on the unit sphere is disjoint from any
dilate larger than the squared product of the type and cotype constants. -/
private theorem disjoint_convexHull_coordinateProduct_smul (b : Module.Basis ι ℝ E) {C D : ℝ≥0}
    (hT : HasType E 2 C) (hC : HasCotype E 2 D) {K : ℝ} (hK : ((D : ℝ) * C) ^ 2 < K) :
    let A := convexHull ℝ ((fun x : E ↦ coordinateProduct b x x) '' sphere 0 1)
    Disjoint A ((fun q : (ι × ι) → ℝ ↦ K • q) '' A) := by
  have hK₀ : 0 ≤ K := (sq_nonneg _).trans hK.le
  apply Set.disjoint_left.mpr
  rintro q hq ⟨r, hr, rfl⟩
  obtain ⟨κ, _, x, hx, hr⟩ := exists_sum_coordinateProduct_of_mem_convexHull b hr
  obtain ⟨κ', _, y, hy, hq⟩ := exists_sum_coordinateProduct_of_mem_convexHull b hq
  let x' (i : κ) := Real.sqrt K • x i
  have he : ∑ i, coordinateProduct b (x' i) (x' i) = ∑ j, coordinateProduct b (y j) (y j) := by
    simp only [x', coordinateProduct_smul_diag, Real.sq_sqrt hK₀, ← Finset.smul_sum, hr, hq]
  have h := sum_norm_sq_le_of_weakTwo_eq hT hC x' y
    (weakTwo_eq_of_sum_coordinateProduct_eq b x' y he)
  simp only [x', norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hK₀,
    ← Finset.mul_sum, hx, hy, mul_one] at h
  exact hK.not_ge (by simpa only [mul_pow] using h)

/-- A separating functional gives a positive bilinear form whose diagonal is between one
and K on the unit sphere. -/
private theorem exists_bilinForm_unit_bounds_of_separation [FiniteDimensional ℝ E]
    (b : Module.Basis ι ℝ E) {K : ℝ} (hK : 1 < K)
    (hDisj : let A := convexHull ℝ ((fun x : E ↦ coordinateProduct b x x) '' sphere 0 1)
      Disjoint A ((fun q : (ι × ι) → ℝ ↦ K • q) '' A)) :
    ∃ B : LinearMap.BilinForm ℝ E, (∀ x y, B x y = B y x) ∧
      ∀ x, ‖x‖ = 1 → 1 ≤ B x x ∧ B x x ≤ K := by
  by_cases hSphere : (sphere (0 : E) 1).Nonempty
  · let A := convexHull ℝ ((fun x : E ↦ coordinateProduct b x x) '' sphere 0 1)
    let L : ((ι × ι) → ℝ) →ₗ[ℝ] ((ι × ι) → ℝ) := K • LinearMap.id
    have hA : IsCompact A :=
      ((isCompact_sphere (0 : E) 1).image (continuous_coordinateProduct_diag b)).convexHull
    have hAc : Convex ℝ A := convex_convexHull ℝ _
    have hLc : IsCompact (L '' A) := hA.image L.continuous_of_finiteDimensional
    obtain ⟨l, u, v, hu, huv, hv⟩ :=
      geometric_hahn_banach_compact_closed hAc hA (hAc.linear_image L) hLc.isClosed hDisj
    have hM (q : (ι × ι) → ℝ) (hq : q ∈ A) : v < K * l q := by
      have hh := hv (L q) ⟨q, hq, rfl⟩
      simpa only [L, LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul] using hh
    have hv₀ : 0 < v := by
      obtain ⟨x, hx⟩ := hSphere
      let q := coordinateProduct b x x
      have hq : q ∈ A := subset_convexHull ℝ _ ⟨x, hx, rfl⟩
      have hl := (hu q hq).trans huv
      have hp : 0 < l q := by
        by_contra! h
        have hle : K * l q ≤ 1 * l q := mul_le_mul_of_nonpos_right hK.le h
        exact (hl.trans (hM q hq)).not_ge (by simpa only [one_mul] using hle)
      exact hp.trans hl
    let B := bilinFormOfCoordinates b l
    let B' := (K / v) • ((1 / 2 : ℝ) • (B + LinearMap.BilinForm.flipHom B))
    have hB (x : E) : B' x x = (K / v) * l (coordinateProduct b x x) := by
      simp only [B', B, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.BilinForm.flip_apply,
        smul_eq_mul, bilinFormOfCoordinates_apply]
      ring
    refine ⟨B', fun x y ↦ ?_, fun x hx ↦ ?_⟩
    · simp [B', add_comm]
    · have hq : coordinateProduct b x x ∈ A :=
        subset_convexHull ℝ _ ⟨x, mem_sphere_zero_iff_norm.mpr hx, rfl⟩
      rw [hB, div_mul_eq_mul_div]
      constructor
      · exact le_of_lt ((lt_div_iff₀ hv₀).mpr (by simpa only [one_mul] using hM _ hq))
      · apply (div_le_iff₀ hv₀).mpr
        exact mul_le_mul_of_nonneg_left ((hu _ hq).trans huv).le (by linarith)
  · refine ⟨0, by simp, fun x hx ↦ ?_⟩
    exact (hSphere ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩).elim

/-- Kwapień's finite-dimensional estimate, with an arbitrarily larger squared
distortion constant than the product of the type and cotype constants. -/
private theorem exists_bilinForm_norm_sq_bounds [FiniteDimensional ℝ E] {C D : ℝ≥0}
    (hT : HasType E 2 C) (hC : HasCotype E 2 D) {K : ℝ}
    (hK : 1 < K) (hCD : ((D : ℝ) * C) ^ 2 < K) :
    ∃ B : LinearMap.BilinForm ℝ E, (∀ x y, B x y = B y x) ∧
      ∀ x, ‖x‖ ^ 2 ≤ B x x ∧ B x x ≤ K * ‖x‖ ^ 2 := by
  let b := Module.finBasis ℝ E
  obtain ⟨B, hSymm, hB⟩ := exists_bilinForm_unit_bounds_of_separation
    b hK (disjoint_convexHull_coordinateProduct_smul b hT hC hCD)
  refine ⟨B, hSymm, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx₀.le), inv_mul_cancel₀ hx₀.ne']
  have he : x = ‖x‖ • y := by
    dsimp only [y]
    rw [smul_smul, mul_inv_cancel₀ hx₀.ne', one_smul]
  have hb : B x x = ‖x‖ ^ 2 * B y y := by
    conv_lhs => rw [he]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, pow_two, mul_assoc]
  obtain ⟨hlo, hhi⟩ := hB y hy
  rw [hb]
  constructor
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hlo (sq_nonneg ‖x‖)
  · exact (mul_le_mul_of_nonneg_left hhi (sq_nonneg ‖x‖)).trans_eq (mul_comm _ _)

end FiniteDimensional

section GlobalForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A polarization estimate bounds all entries of a positive symmetric form
from an upper bound on its diagonal. -/
private theorem abs_bilinForm_le_of_diag_le (B : LinearMap.BilinForm ℝ E)
    (hSymm : ∀ x y, B x y = B y x) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ x, 0 ≤ B x x ∧ B x x ≤ K * ‖x‖ ^ 2) (x y : E) :
    |B x y| ≤ K * (‖x‖ + ‖y‖) ^ 2 := by
  have he : 4 * B x y = B (x + y) (x + y) - B (x - y) (x - y) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hSymm y x]
    ring
  have hp := (hB (x + y)).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2) hK)
  have hm := (hB (x - y)).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2) hK)
  have hpos : 0 ≤ K * (‖x‖ + ‖y‖) ^ 2 := mul_nonneg hK (sq_nonneg _)
  exact abs_le.mpr
    ⟨by linarith [he, hm, (hB (x + y)).1], by linarith [he, hp, (hB (x - y)).1]⟩

/-- The compact product of intervals containing the entries of all admissible forms. -/
private def bilinFormBox (E : Type*) [NormedAddCommGroup E] (K : ℝ) : Set (E → E → ℝ) :=
  Set.pi univ fun x ↦ Set.pi univ fun y ↦
    Icc (-(K * (‖x‖ + ‖y‖) ^ 2)) (K * (‖x‖ + ‖y‖) ^ 2)

omit [NormedSpace ℝ E] in
/-- Entrywise bounds characterize membership in the product of intervals. -/
private theorem mem_bilinFormBox {K : ℝ} {B : E → E → ℝ} :
    B ∈ bilinFormBox E K ↔ ∀ x y, |B x y| ≤ K * (‖x‖ + ‖y‖) ^ 2 := by
  simp only [bilinFormBox, Set.mem_pi, mem_univ, true_implies, abs_le, mem_Icc]

omit [NormedSpace ℝ E] in
/-- Tychonoff's theorem makes the product of the interval bounds compact. -/
private theorem isCompact_bilinFormBox (K : ℝ) : IsCompact (bilinFormBox E K) :=
  isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Local constraints on a form restricted to a subspace. Symmetry gives linearity
in the second variable from linearity in the first. -/
private def localBilinConstraints (K : ℝ) (P : Submodule ℝ E) : Set (E → E → ℝ) :=
  {b | (∀ x y z : P, b ((x : E) + y) z = b x z + b y z) ∧
    (∀ (r : ℝ) (x y : P), b (r • (x : E)) y = r * b x y) ∧
    (∀ x y : P, b x y = b y x) ∧
    (∀ x : P, ‖(x : E)‖ ^ 2 ≤ b x x) ∧ (∀ x : P, b x x ≤ K * ‖(x : E)‖ ^ 2)}

/-- Bilinearity, symmetry, and the diagonal inequalities are closed under pointwise limits. -/
private theorem isClosed_localBilinConstraints (K : ℝ) (P : Submodule ℝ E) :
    IsClosed (localBilinConstraints K P) := by
  have hc (x y : E) : Continuous (fun b : E → E → ℝ ↦ b x y) :=
    (continuous_apply y).comp (continuous_apply x)
  simp only [localBilinConstraints, Set.ofPred_and, Set.ofPred_forall]
  refine .inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_)))
  · exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun z ↦
      isClosed_eq (hc _ _) ((hc _ _).add (hc _ _))
  · exact isClosed_iInter fun r ↦ isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq (hc _ _) ((hc _ _).const_mul r)
  · exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_eq (hc _ _) (hc _ _)
  · exact isClosed_iInter fun x ↦ isClosed_le continuous_const (hc _ _)
  · exact isClosed_iInter fun x ↦ isClosed_le (hc _ _) continuous_const

/-- Constraints on a larger subspace include those on any smaller subspace. -/
private theorem localBilinConstraints_anti {K : ℝ} {P Q : Submodule ℝ E} (hPQ : P ≤ Q) :
    localBilinConstraints K Q ⊆ localBilinConstraints K P := by
  intro b hb
  obtain ⟨hadd, hsmul, hsym, hlo, hhi⟩ := hb
  let f (x : P) : Q := ⟨x, hPQ x.2⟩
  exact ⟨fun x y z ↦ hadd (f x) (f y) (f z), fun r x y ↦ hsmul r (f x) (f y),
    fun x y ↦ hsym (f x) (f y), fun x ↦ hlo (f x), fun x ↦ hhi (f x)⟩

/-- Extending a bounded form by zero outside its domain gives a function in the
product of intervals which satisfies all constraints on the domain. -/
private theorem exists_mem_bilinFormBox_inter_localBilinConstraints
    (P : Submodule ℝ E) {K : ℝ} (hK : 0 ≤ K)
    (B : LinearMap.BilinForm ℝ P) (hSymm : ∀ x y, B x y = B y x)
    (hB : ∀ x, ‖x‖ ^ 2 ≤ B x x ∧ B x x ≤ K * ‖x‖ ^ 2) :
    (bilinFormBox E K ∩ localBilinConstraints K P).Nonempty := by
  classical
  let b (x y : E) : ℝ :=
    if hx : x ∈ P then if hy : y ∈ P then B ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0
  have hb (x y : P) : b (x : E) y = B x y := by simp [b, x.2, y.2]
  refine ⟨b, mem_bilinFormBox.mpr ?_, ?_⟩
  · intro x y
    by_cases hx : x ∈ P
    · by_cases hy : y ∈ P
      · rw [hb (⟨x, hx⟩ : P) (⟨y, hy⟩ : P)]
        exact abs_bilinForm_le_of_diag_le B hSymm hK
          (fun v ↦ ⟨(sq_nonneg _).trans (hB v).1, (hB v).2⟩) ⟨x, hx⟩ ⟨y, hy⟩
      · simp [b, hx, hy, mul_nonneg hK (sq_nonneg _)]
    · simp [b, hx, mul_nonneg hK (sq_nonneg _)]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y z
      rw [← Submodule.coe_add, hb, hb, hb, map_add, LinearMap.add_apply]
    · intro r x y
      rw [← Submodule.coe_smul, hb, hb, map_smul, LinearMap.smul_apply, smul_eq_mul]
    · intro x y
      simpa only [hb] using hSymm x y
    · intro x
      simpa only [hb, Submodule.norm_coe] using (hB x).1
    · intro x
      simpa only [hb, Submodule.norm_coe] using (hB x).2

/-- Intersecting the closed conditions on finite-dimensional subspaces yields
a positive symmetric bilinear form with a uniform two-sided diagonal bound. -/
private theorem exists_globalBilin_norm_sq_bounds {C D : ℝ≥0}
    (hT : HasType E 2 C) (hC : HasCotype E 2 D) {K : ℝ}
    (hK : 1 < K) (hCD : ((D : ℝ) * C) ^ 2 < K) :
    ∃ b : E → E → ℝ, b ∈ localBilinConstraints K ⊤ := by
  classical
  let Q (s : Finset E) := Submodule.span ℝ (s : Set E)
  let t (s : Finset E) := bilinFormBox E K ∩ localBilinConstraints K (Q s)
  have hmono {s s' : Finset E} (h : s ⊆ s') : t s' ⊆ t s :=
    inter_subset_inter_right _ (localBilinConstraints_anti (Submodule.span_mono h))
  have hdir : Directed (· ⊇ ·) t := fun s s' ↦
    ⟨s ∪ s', hmono Finset.subset_union_left, hmono Finset.subset_union_right⟩
  have hne (s : Finset E) : (t s).Nonempty := by
    let P := Q s
    let _ : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ s.finite_toSet
    obtain ⟨B, hSymm, hB⟩ := exists_bilinForm_norm_sq_bounds
      (hT.of_linearIsometry P.subtypeₗᵢ) (hC.of_linearIsometry P.subtypeₗᵢ) hK hCD
    exact exists_mem_bilinFormBox_inter_localBilinConstraints P (zero_lt_one.trans hK).le B hSymm hB
  have hc (s : Finset E) : IsCompact (t s) :=
    (isCompact_bilinFormBox K).inter_right (isClosed_localBilinConstraints K (Q s))
  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t hdir hne hc (fun s ↦ (hc s).isClosed)
  have hb' (s : Finset E) : b ∈ localBilinConstraints K (Q s) := (mem_iInter.mp hb s).2
  have hspan {s : Finset E} {x : E} (hx : x ∈ s) : x ∈ Q s := Submodule.subset_span hx
  refine ⟨b, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    let s : Finset E := {x.1, y.1, z.1}
    have h := (hb' s).1 ⟨x, hspan (s := s) (by simp [s])⟩
      ⟨y, hspan (s := s) (by simp [s])⟩ ⟨z, hspan (s := s) (by simp [s])⟩
    exact h
  · intro r x y
    let s : Finset E := {x.1, y.1}
    exact (hb' s).2.1 r ⟨x, hspan (s := s) (by simp [s])⟩
      ⟨y, hspan (s := s) (by simp [s])⟩
  · intro x y
    let s : Finset E := {x.1, y.1}
    exact (hb' s).2.2.1 ⟨x, hspan (s := s) (by simp [s])⟩
      ⟨y, hspan (s := s) (by simp [s])⟩
  · intro x
    exact (hb' {x.1}).2.2.2.1 ⟨x, hspan (s := {x.1}) (by simp)⟩
  · intro x
    exact (hb' {x.1}).2.2.2.2 ⟨x, hspan (s := {x.1}) (by simp)⟩

end GlobalForm

section HilbertModel

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A copy of the real vector space on which the induced Hilbert norm is installed. -/
private def HilbertNormCarrier (E : Type*) := E

/-- The copy inherits the additive group of the original space. -/
private instance hilbertNormCarrierAddCommGroup (E : Type*) [AddCommGroup E] :
    AddCommGroup (HilbertNormCarrier E) :=
  inferInstanceAs (AddCommGroup E)

/-- The copy inherits the original real scalar multiplication. -/
private instance hilbertNormCarrierModule (E : Type*) [AddCommGroup E] [Module ℝ E] :
    Module ℝ (HilbertNormCarrier E) :=
  inferInstanceAs (Module ℝ E)

/-- The identification of the original vector space with its copy. -/
private def hilbertNormCarrierLinearEquiv (E : Type*) [AddCommGroup E] [Module ℝ E] :
    E ≃ₗ[ℝ] HilbertNormCarrier E :=
  { toFun := fun x ↦ x
    invFun := fun x ↦ x
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-- A uniformly bounded positive symmetric form gives an equivalent complete Hilbert norm
on a Banach space. -/
private theorem exists_hilbertModel_of_localBilinConstraints {K : ℝ} (hK : 0 ≤ K)
    {b : E → E → ℝ} (hb : b ∈ localBilinConstraints K ⊤) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H), Nonempty (E ≃L[ℝ] H) := by
  obtain ⟨hadd, hsmul, hsym, hlo, hhi⟩ := hb
  let F := HilbertNormCarrier E
  let f : E ≃ₗ[ℝ] F := hilbertNormCarrierLinearEquiv E
  let elem (x : F) : (⊤ : Submodule ℝ E) := ⟨f.symm x, trivial⟩
  let heart : InnerProductSpace.Core ℝ F :=
    { inner := fun x y ↦ b (f.symm x) (f.symm y)
      conj_inner_symm := fun x y ↦ by
        simpa using hsym (elem y) (elem x)
      re_inner_nonneg := fun x ↦ by
        exact (sq_nonneg ‖f.symm x‖).trans (hlo (elem x))
      add_left := fun x y z ↦ by
        simpa only [map_add] using hadd (elem x) (elem y) (elem z)
      smul_left := fun x y r ↦ by
        simpa [map_smul] using hsmul r (elem x) (elem y)
      definite := fun x hx ↦ by
        have hn : ‖f.symm x‖ ^ 2 ≤ 0 := hx ▸ hlo (elem x)
        have h₀ : ‖f.symm x‖ = 0 := by
          exact sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _))
        exact f.symm.injective (by simpa only [map_zero] using norm_eq_zero.mp h₀) }
  let _ : InnerProductSpace.Core ℝ F := heart
  let _ : NormedAddCommGroup F := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ F :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ F)
  have hn (x : E) : ‖f x‖ ^ 2 = b x x := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ)]
    change b (f.symm (f x)) (f.symm (f x)) = _
    rw [f.symm_apply_apply]
  have hL (x : E) : ‖x‖ ≤ ‖f x‖ := by
    apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
    rw [← pow_two, ← pow_two, hn]
    exact hlo ⟨x, trivial⟩
  have hU (x : E) : ‖f x‖ ≤ Real.sqrt K * ‖x‖ := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    rw [← pow_two, ← pow_two, hn, mul_pow, Real.sq_sqrt hK]
    exact hhi ⟨x, trivial⟩
  have hInv (y : F) : ‖f.symm.toLinearMap y‖ ≤ 1 * ‖y‖ := by
    change ‖f.symm y‖ ≤ _
    simpa only [f.apply_symm_apply, one_mul] using hL (f.symm y)
  let e : E ≃L[ℝ] F :=
    { f with
      continuous_toFun := ((f.toLinearMap).mkContinuous (Real.sqrt K) hU).continuous
      continuous_invFun := (f.symm.toLinearMap.mkContinuous 1 hInv).continuous }
  let u : E ≃ᵤ F :=
    { f.toEquiv with
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  let _ : CompleteSpace F := u.completeSpace_iff.mp inferInstance
  exact ⟨F, inferInstance, inferInstance, inferInstance, ⟨e⟩⟩

public section

/-- Kwapień's theorem in terms of the Rademacher type and cotype predicates.
A real Banach space with type two and cotype two is continuously linearly isomorphic
to a Hilbert space. -/
theorem exists_hilbertSpace_of_hasType_two_hasCotype_two {C D : ℝ≥0}
    (hT : HasType E 2 C) (hC : HasCotype E 2 D) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H), Nonempty (E ≃L[ℝ] H) := by
  let K := ((D : ℝ) * C) ^ 2 + 2
  have hK : 1 < K := by dsimp only [K]; nlinarith [sq_nonneg ((D : ℝ) * C)]
  have hCD : ((D : ℝ) * C) ^ 2 < K := by dsimp only [K]; linarith
  obtain ⟨b, hb⟩ := exists_globalBilin_norm_sq_bounds hT hC hK hCD
  exact exists_hilbertModel_of_localBilinConstraints (zero_lt_one.trans hK).le hb

end

end HilbertModel

end CKMA
