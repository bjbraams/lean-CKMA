/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Semigroup.Sectorial.Basic
import CKMA.Analysis.Semigroup.Sectorial.DunfordContour
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Semigroups.Resolvent.Complex
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Bounded analytic semigroup generation from sectoriality

A Dunford contour integral gives a bounded holomorphic family on a smaller sector. It preserves
the generator domain and solves the generator equation there. The domain-orbit identity gives
strong convergence to the identity at zero, and differentiating a product along a segment gives
the semigroup law. For the positive ray, TauCeti's Laplace resolvent identifies the generator
with the original operator after negation.

The main result is `CKMA.IsSectorialOperator.exists_hasBoundedAnalyticSemigroupExtension`.
-/

public section

noncomputable section

namespace CKMA

open DunfordContour Filter MeasureTheory Set Topology TauCeti.Semigroups
open scoped NNReal Interval

section ResolventContour

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Resolvent estimates on a strip containing the contour. The two outward rays are at
imaginary coordinates `±(π / 2 + 2 * δ)`. -/
private structure DunfordResolventData (A : X →ₗ.[ℂ] X) (δ M : ℝ) : Prop where
  angle_pos : 0 < δ
  angle_lt : δ < Real.pi / 8
  bound_nonneg : 0 ≤ M
  resolvent : ∀ w : ℂ, |w.im| < Real.pi / 2 + 3 * δ →
    Complex.exp w ∈ A.resolventSet ∧ ‖Complex.exp w • A.resolvent (Complex.exp w)‖ ≤ M

omit [CompleteSpace X] in
/-- The time sector has angle below a right angle. -/
private theorem DunfordResolventData.angle_lt_pi_div_two {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) : δ < Real.pi / 2 := by
  linarith [h.angle_lt, Real.pi_pos]

omit [CompleteSpace X] in
/-- The outer rays have angles within the principal range. -/
private theorem DunfordResolventData.contourAngle_le_pi {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) : Real.pi / 2 + 2 * δ ≤ Real.pi := by
  linarith [h.angle_lt, Real.pi_pos]

omit [CompleteSpace X] in
/-- The contour lies between two distinct rays. -/
private theorem DunfordResolventData.contourAngle_pos {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) : 0 < Real.pi / 2 + 2 * δ := by
  linarith [h.angle_pos, Real.pi_pos]

omit [CompleteSpace X] in
/-- The logarithmic contour lies strictly inside the resolvent strip. -/
private theorem DunfordResolventData.contourAngle_lt_strip {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) : Real.pi / 2 + 2 * δ < Real.pi / 2 + 3 * δ := by
  linarith [h.angle_pos]

omit [CompleteSpace X] in
/-- Sectoriality gives uniform resolvent estimates in a logarithmic strip for the
negative operator. -/
private theorem exists_dunfordResolventData {B : X →ₗ.[ℂ] X} {θ : ℝ}
    (hB : IsSectorialOperator B θ) (hθ : θ < Real.pi / 2) :
    ∃ δ M : ℝ, DunfordResolventData (-B) δ M := by
  let δ := (Real.pi / 2 - θ) / 5
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ' : δ < Real.pi / 8 := by dsimp [δ]; linarith [hB.1, Real.pi_pos]
  let γ := Real.pi / 2 + 3 * δ
  have hγ : γ < Real.pi - θ := by dsimp [γ, δ]; linarith
  have hγ' : γ < Real.pi := hγ.trans_le (sub_le_self _ hB.1)
  let φ := (Real.pi - γ + θ) / 2
  have hφ : θ < φ := by dsimp [φ]; linarith
  have hφ' : φ < Real.pi - γ := by dsimp [φ]; linarith
  have hφπ : φ < Real.pi :=
    hφ'.trans_le (sub_le_self _ (by dsimp [γ]; positivity))
  obtain ⟨C, hC⟩ := hB.2.2.2.2.2 φ hφ hφπ
  refine ⟨δ, max C 0, hδ, hδ', le_max_right _ _, fun w hw ↦ ?_⟩
  let v := Complex.exp w
  have hv : v ≠ 0 := Complex.exp_ne_zero w
  have harg : |(-v).arg| = Real.pi - |w.im| := by
    rw [abs_arg_neg_eq hv, arg_exp_of_abs_im_lt_pi (hw.trans hγ')]
  have hOut : -v ∉ closedOperatorSector φ := by
    rw [mem_closedOperatorSector, not_or, harg]
    exact ⟨neg_ne_zero.mpr hv, by change |w.im| < γ at hw; linarith⟩
  obtain ⟨hR, hbound⟩ := hC (-v) hOut
  refine ⟨by simpa only [neg_neg] using LinearPMap.mem_resolventSet_neg_iff.mpr hR, ?_⟩
  have he := LinearPMap.resolvent_neg hR
  rw [neg_neg] at he
  rw [he, smul_neg, ← neg_smul]
  exact hbound.trans (le_max_left _ _)

/-- The generator resolvent multiplied by the logarithmic Jacobian and by the
semigroup exponential. -/
private def sectorialLogIntegrand (A : X →ₗ.[ℂ] X) (z w : ℂ) : X →L[ℂ] X :=
  Complex.exp (z * Complex.exp w) • (Complex.exp w • A.resolvent (Complex.exp w))

/-- The operator integrand is holomorphic throughout the resolvent strip. -/
private theorem DunfordResolventData.differentiableOn_logIntegrand
    {A : X →ₗ.[ℂ] X} {δ M : ℝ} (h : DunfordResolventData A δ M) (z : ℂ) :
    DifferentiableOn ℂ (sectorialLogIntegrand A z) {w : ℂ | |w.im| < Real.pi / 2 + 3 * δ} := by
  intro w hw
  have hr := ((A.analyticOnNhd_resolvent _ (h.resolvent w hw).1).differentiableAt).comp w
    (Complex.differentiable_exp w)
  have he : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (z * Complex.exp w)) w := by fun_prop
  exact (he.smul ((Complex.differentiable_exp w).smul hr)).differentiableWithinAt

omit [CompleteSpace X] in
/-- A resolvent bound controls the integrand by the scalar exponential. -/
private theorem DunfordResolventData.norm_logIntegrand_le
    {A : X →ₗ.[ℂ] X} {δ M : ℝ} (h : DunfordResolventData A δ M) (z : ℂ)
    {w : ℂ} (hw : |w.im| < Real.pi / 2 + 3 * δ) :
    ‖sectorialLogIntegrand A z w‖ ≤ ‖Complex.exp (z * Complex.exp w)‖ * M := by
  rw [sectorialLogIntegrand, norm_smul]
  exact mul_le_mul_of_nonneg_left (h.resolvent w hw).2 (norm_nonneg _)

/-- The extension is the normalized resolvent contour integral. -/
private def dunfordSemigroup (A : X →ₗ.[ℂ] X) (δ : ℝ) (z : ℂ) : X →L[ℂ] X :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    dunfordLogIntegral (sectorialLogIntegrand A z) (Real.pi / 2 + 2 * δ) 0

/-- Bounding the exponent by its modulus gives an estimate at every logarithmic point. -/
private theorem norm_exp_mul_exp_le (z w : ℂ) :
    ‖Complex.exp (z * Complex.exp w)‖ ≤ Real.exp (‖z‖ * Real.exp w.re) := by
  rw [Complex.norm_exp, Real.exp_le_exp, ← Complex.norm_exp w, ← norm_mul]
  exact Complex.re_le_norm _

omit [CompleteSpace X] in
/-- Each outgoing log ray is contained in the open resolvent strip. -/
private theorem DunfordResolventData.logPoint_mem_strip_of_ray {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) {y : ℝ}
    (hy : y = Real.pi / 2 + 2 * δ ∨ y = -(Real.pi / 2 + 2 * δ)) (x : ℝ) :
    |(logPoint x y).im| < Real.pi / 2 + 3 * δ := by
  rcases hy with rfl | rfl <;>
    simpa only [logPoint_im, abs_neg, abs_of_pos h.contourAngle_pos] using h.contourAngle_lt_strip

omit [CompleteSpace X] in
/-- The finite connecting segment is contained in the open resolvent strip. -/
private theorem DunfordResolventData.logPoint_mem_strip_of_arc {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) {y : ℝ}
    (hy : y ∈ uIcc (-(Real.pi / 2 + 2 * δ)) (Real.pi / 2 + 2 * δ)) (a : ℝ) :
    |(logPoint a y).im| < Real.pi / 2 + 3 * δ := by
  rw [uIcc_of_le (neg_le_self h.contourAngle_pos.le)] at hy
  rw [logPoint_im]
  exact (abs_le.mpr hy).trans_lt h.contourAngle_lt_strip

omit [CompleteSpace X] in
/-- The scalar ray decay gives the operator norm bound on either outgoing ray. -/
private theorem DunfordResolventData.norm_logIntegrand_on_ray {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) {z : ℂ} (hz : z ∈ operatorSector δ) {y : ℝ}
    (hy : y = Real.pi / 2 + 2 * δ ∨ y = -(Real.pi / 2 + 2 * δ)) (x : ℝ) :
    ‖sectorialLogIntegrand A z (logPoint x y)‖ ≤ M * Real.exp (-sectorDecay δ z * Real.exp x) := by
  calc
    _ ≤ ‖Complex.exp (z * Complex.exp (logPoint x y))‖ * M :=
      h.norm_logIntegrand_le z (h.logPoint_mem_strip_of_ray hy x)
    _ ≤ Real.exp (-sectorDecay δ z * Real.exp x) * M :=
      mul_le_mul_of_nonneg_right
        (norm_exp_mul_exp_logPoint_le_of_ray h.angle_pos h.contourAngle_le_pi hz hy x)
        h.bound_nonneg
    _ = _ := mul_comm _ _

/-- The semigroup integrand is integrable along each component of the contour. -/
private theorem DunfordResolventData.logIntegrable {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) {z : ℂ} (hz : z ∈ operatorSector δ) (a : ℝ) :
    DunfordLogIntegrable (sectorialLogIntegrand A z) (Real.pi / 2 + 2 * δ) a :=
  ContinuousOn.dunfordLogIntegrable h.contourAngle_pos.le h.contourAngle_lt_strip
    (sectorDecay_pos h.angle_pos h.angle_lt_pi_div_two hz) h.bound_nonneg
    (h.differentiableOn_logIntegrand z).continuousOn a
    (fun _ hy x _ ↦ h.norm_logIntegrand_on_ray hz hy x)

/-- Contour deformation allows any radius to define the same semigroup operator. -/
private theorem DunfordResolventData.dunfordSemigroup_eq {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) {z : ℂ} (hz : z ∈ operatorSector δ) (a : ℝ) :
    dunfordSemigroup A δ z = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      dunfordLogIntegral (sectorialLogIntegrand A z) (Real.pi / 2 + 2 * δ) a := by
  let β := Real.pi / 2 + 2 * δ
  have he {x y : ℝ} (hxy : x ≤ y) :
      dunfordLogIntegral (sectorialLogIntegrand A z) β x =
        dunfordLogIntegral (sectorialLogIntegrand A z) β y :=
    dunfordLogIntegral_eq_of_le h.contourAngle_pos.le h.contourAngle_lt_strip hxy
      (h.differentiableOn_logIntegrand z) (h.logIntegrable hz x)
  rw [dunfordSemigroup]
  rcases le_total a 0 with ha | ha
  · rw [he ha]
  · rw [he ha]

omit [CompleteSpace X] in
/-- The finite segment has a uniform bound from its fixed radius. -/
private theorem DunfordResolventData.norm_logIntegrand_on_arc {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) (z : ℂ) {y : ℝ}
    (hy : y ∈ uIcc (-(Real.pi / 2 + 2 * δ)) (Real.pi / 2 + 2 * δ)) (a : ℝ) :
    ‖sectorialLogIntegrand A z (logPoint a y)‖ ≤ Real.exp (‖z‖ * Real.exp a) * M := by
  refine (h.norm_logIntegrand_le z (h.logPoint_mem_strip_of_arc hy a)).trans
    (mul_le_mul_of_nonneg_right ?_ h.bound_nonneg)
  simpa only [logPoint_re] using norm_exp_mul_exp_le z (logPoint a y)

/-- Taking the negative logarithm of the time modulus gives its reciprocal radius. -/
private theorem exp_neg_log_norm {z : ℂ} (hz : z ≠ 0) :
    Real.exp (-Real.log ‖z‖) = ‖z‖⁻¹ := by
  rw [Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hz)]

/-- A common bound for the contour operator and its domain-orbit remainder. -/
private def dunfordSemigroupBound (δ M : ℝ) : ℝ :=
  ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
    (2 * (M * (Real.exp (Real.cos (Real.pi / 2 + δ)) /
      (-Real.cos (Real.pi / 2 + δ)))) + (2 * (Real.pi / 2 + 2 * δ)) * (Real.exp 1 * M))

/-- Taking the contour radius to be the reciprocal time modulus gives a uniform
operator bound throughout the smaller sector. -/
private theorem DunfordResolventData.norm_dunfordSemigroup_le {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) {z : ℂ} (hz : z ∈ operatorSector δ) :
    ‖dunfordSemigroup A δ z‖ ≤
      dunfordSemigroupBound δ M := by
  unfold dunfordSemigroupBound
  let a := -Real.log ‖z‖
  let d := sectorDecay δ z
  have ha : Real.exp a = ‖z‖⁻¹ := exp_neg_log_norm hz.1
  have hd : sectorDecay δ z * Real.exp a = -Real.cos (Real.pi / 2 + δ) := by
    rw [ha, sectorDecay, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz.1), mul_one]
  rw [h.dunfordSemigroup_eq hz a, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he : ‖z‖ * Real.exp a = 1 := by rw [ha, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz.1)]
  have hb := norm_dunfordLogIntegral_le h.contourAngle_pos.le
    (sectorDecay_pos h.angle_pos h.angle_lt_pi_div_two hz) h.bound_nonneg
    (fun y hy x _ ↦ h.norm_logIntegrand_on_ray hz hy x)
    (fun y hy ↦ h.norm_logIntegrand_on_arc z hy a)
  simpa only [he, hd, neg_neg] using hb

/-- Differentiating the exponential in the semigroup parameter gives one more power
of the resolvent parameter. -/
private def sectorialLogDeriv (A : X →ₗ.[ℂ] X) (z w : ℂ) : X →L[ℂ] X :=
  Complex.exp w • sectorialLogIntegrand A z w

omit [CompleteSpace X] in
/-- The derivative in the time parameter contributes one extra resolvent parameter. -/
private theorem hasDerivAt_sectorialLogIntegrand (A : X →ₗ.[ℂ] X) (z w : ℂ) :
    HasDerivAt (fun z ↦ sectorialLogIntegrand A z w) (sectorialLogDeriv A z w) z := by
  have h := ((hasDerivAt_id z).mul_const (Complex.exp w)).cexp.smul_const
    (Complex.exp w • A.resolvent (Complex.exp w))
  have he : Complex.exp (z * Complex.exp w) * Complex.exp w =
      Complex.exp w * Complex.exp (z * Complex.exp w) := mul_comm _ _
  simpa only [sectorialLogIntegrand, sectorialLogDeriv, id_eq, one_mul, mul_one, smul_smul, he,
    mul_assoc] using h

/-- The derivative of either ray integral follows by domination on a neighborhood
of the semigroup parameter. -/
private theorem DunfordResolventData.hasDerivAt_logRay {A : X →ₗ.[ℂ] X} {δ M d : ℝ}
    (h : DunfordResolventData A δ M) {z : ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 z)
    (hd : 0 < d) (hs' : ∀ v ∈ s, v ∈ operatorSector δ ∧ d ≤ sectorDecay δ v)
    {y : ℝ} (hy : y = Real.pi / 2 + 2 * δ ∨ y = -(Real.pi / 2 + 2 * δ))
    (hI : IntegrableOn (fun x : ℝ ↦ sectorialLogIntegrand A z (logPoint x y)) (Ioi 0)) :
    IntegrableOn (fun x : ℝ ↦ sectorialLogDeriv A z (logPoint x y)) (Ioi 0) ∧
      HasDerivAt (fun v ↦ ∫ x in Ioi (0 : ℝ), sectorialLogIntegrand A v (logPoint x y))
        (∫ x in Ioi (0 : ℝ), sectorialLogDeriv A z (logPoint x y)) z := by
  have hcont {v : ℂ} :
      Continuous (fun x : ℝ ↦ sectorialLogIntegrand A v (logPoint x y)) :=
    (h.differentiableOn_logIntegrand v).continuousOn.comp_continuous (continuous_logPoint_left y)
      (fun x ↦ h.logPoint_mem_strip_of_ray hy x)
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v x ↦ sectorialLogIntegrand A v (logPoint x y)) hs
    (.of_forall fun v ↦ hcont.aestronglyMeasurable) hI
    (bound := fun x ↦ (M * (2 / d)) * logRayBound (d / 2) 0 x)
  · exact ((Complex.continuous_exp.comp (continuous_logPoint_left y)).smul
      hcont).aestronglyMeasurable
  · refine .of_forall fun x v hv ↦ ?_
    obtain ⟨hv, hvd⟩ := hs' v hv
    have hη : Real.exp (-sectorDecay δ v * Real.exp x) ≤ Real.exp (-d * Real.exp x) := by
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hvd) (Real.exp_pos x).le)
    rw [sectorialLogDeriv, norm_smul, norm_exp_logPoint]
    calc
      _ ≤ Real.exp x * (M * Real.exp (-sectorDecay δ v * Real.exp x)) :=
        mul_le_mul_of_nonneg_left (h.norm_logIntegrand_on_ray hv hy x) (Real.exp_pos x).le
      _ ≤ Real.exp x * (M * Real.exp (-d * Real.exp x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη h.bound_nonneg)
          (Real.exp_pos _).le
      _ = M * (Real.exp x * Real.exp (-d * Real.exp x)) := by ring
      _ ≤ M * ((2 / d) * Real.exp (-(d / 2) * Real.exp x)) :=
        mul_le_mul_of_nonneg_left (exp_mul_exp_neg_exp_le_half hd x) h.bound_nonneg
      _ ≤ M * ((2 / d) * logRayBound (d / 2) 0 x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (exp_neg_exp_le_logRayBound (half_pos hd)) (by positivity)) h.bound_nonneg
      _ = _ := by ring
  · exact (integrableOn_logRayBound (half_pos hd) 0).const_mul _
  · exact .of_forall fun x v _ ↦ hasDerivAt_sectorialLogIntegrand A v (logPoint x y)

/-- The derivative of the finite contour segment follows by domination on the segment
and on a bounded neighborhood of the semigroup parameter. -/
private theorem DunfordResolventData.hasDerivAt_logArc {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) {z : ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 z)
    (hs' : ∀ v ∈ s, ‖v‖ ≤ ‖z‖ + 1)
    (hI : DunfordLogIntegrable (sectorialLogIntegrand A z) (Real.pi / 2 + 2 * δ) 0) :
    let β := Real.pi / 2 + 2 * δ
    IntervalIntegrable (fun y : ℝ ↦ sectorialLogDeriv A z (logPoint 0 y)) volume (-β) β ∧
      HasDerivAt (fun v ↦ ∫ y in -β..β, sectorialLogIntegrand A v (logPoint 0 y))
        (∫ y in -β..β, sectorialLogDeriv A z (logPoint 0 y)) z := by
  let β := Real.pi / 2 + 2 * δ
  have hArcCont (v : ℂ) : ContinuousOn (fun y : ℝ ↦ sectorialLogIntegrand A v (logPoint 0 y))
      (uIcc (-β) β) := continuousOn_logPoint_right_in_strip h.contourAngle_pos.le
    h.contourAngle_lt_strip 0 (h.differentiableOn_logIntegrand v).continuousOn
  apply intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (.of_forall fun v ↦
      (intervalIntegrable_iff.mp (hArcCont v).intervalIntegrable).aestronglyMeasurable)
    hI.arc
    (bound := fun _ ↦ Real.exp (‖z‖ + 1) * M)
  · exact (intervalIntegrable_iff.mp ((Complex.continuous_exp.comp
      (continuous_logPoint_right 0)).continuousOn.smul
      (hArcCont z)).intervalIntegrable).aestronglyMeasurable
  · refine .of_forall fun y hy v hv ↦ ?_
    rw [sectorialLogDeriv, norm_smul, norm_exp_logPoint, Real.exp_zero, one_mul]
    have hη := h.norm_logIntegrand_on_arc v (uIoc_subset_uIcc hy) 0
    rw [Real.exp_zero, mul_one] at hη
    exact hη.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hs' v hv))
      h.bound_nonneg)
  · exact intervalIntegrable_const
  · exact .of_forall fun y _ v _ ↦ hasDerivAt_sectorialLogIntegrand A v (logPoint 0 y)

/-- Local estimates on the two rays and finite segment permit differentiation of the
operator-valued contour integral in its complex time parameter. -/
private theorem DunfordResolventData.hasDerivAt_dunfordSemigroup {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) {z : ℂ} (hz : z ∈ operatorSector δ) :
    DunfordLogIntegrable (sectorialLogDeriv A z) (Real.pi / 2 + 2 * δ) 0 ∧
      HasDerivAt (dunfordSemigroup A δ)
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          dunfordLogIntegral (sectorialLogDeriv A z) (Real.pi / 2 + 2 * δ) 0) z := by
  let β := Real.pi / 2 + 2 * δ
  let d := sectorDecay δ z / 2
  have hd : 0 < d := half_pos (sectorDecay_pos h.angle_pos h.angle_lt_pi_div_two hz)
  let s := operatorSector δ ∩ {v : ℂ | d < sectorDecay δ v} ∩ Metric.ball z 1
  have hSector : IsOpen (operatorSector δ) := isOpen_operatorSector (by
    linarith [h.angle_lt, Real.pi_pos])
  have hDecay : Continuous (sectorDecay δ) := by unfold sectorDecay; fun_prop
  have hs : s ∈ 𝓝 z := by
    have hn : {v : ℂ | d < sectorDecay δ v} ∈ 𝓝 z :=
      hDecay.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (half_lt_self (sectorDecay_pos h.angle_pos h.angle_lt_pi_div_two hz)))
    exact inter_mem (inter_mem (hSector.mem_nhds hz) hn) (Metric.ball_mem_nhds z zero_lt_one)
  have hs' (v : ℂ) (hv : v ∈ s) : v ∈ operatorSector δ ∧ d ≤ sectorDecay δ v ∧ ‖v‖ ≤ ‖z‖ + 1 := by
    refine ⟨hv.1.1, hv.1.2.le, ?_⟩
    have hh : ‖v - z‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hv.2
    exact (norm_le_norm_sub_add v z).trans (by linarith)
  have hi := h.logIntegrable hz 0
  have hLoc (v : ℂ) (hv : v ∈ s) : v ∈ operatorSector δ ∧ d ≤ sectorDecay δ v :=
    ⟨(hs' v hv).1, (hs' v hv).2.1⟩
  have hArc := h.hasDerivAt_logArc hs (fun v hv ↦ (hs' v hv).2.2) hi
  obtain ⟨huI, huD⟩ := h.hasDerivAt_logRay hs hd hLoc (Or.inl rfl) hi.upper
  obtain ⟨hlI, hlD⟩ := h.hasDerivAt_logRay hs hd hLoc (Or.inr rfl) hi.lower
  refine ⟨⟨huI, hlI, hArc.1⟩, ?_⟩
  have hh := ((huD.sub hlD).add (hArc.2.const_smul Complex.I)).const_smul
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹)
  exact hh

end ResolventContour

section GeneratorDomain

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- The resolvent splits on the generator domain into the identity and a remainder. -/
private theorem smul_resolvent_apply_eq_add {A : X →ₗ.[ℂ] X} {v : ℂ}
    (hv : v ∈ A.resolventSet) (x : A.domain) :
    v • A.resolvent v (x : X) = (x : X) + A.resolvent v (A x) := by
  have he := LinearPMap.resolvent_smul_sub_apply hv x
  rw [map_sub, map_smul] at he
  exact eq_add_of_sub_eq he

/-- On the generator domain, the resolvent identity leaves a remainder with one
negative power of the resolvent parameter. -/
private def sectorialLogRemainder (A : X →ₗ.[ℂ] X) (z w : ℂ) : X →L[ℂ] X :=
  (Complex.exp w)⁻¹ • sectorialLogIntegrand A z w

omit [CompleteSpace X] in
/-- The inverse exponential has reciprocal radius. -/
private theorem norm_exp_logPoint_inv (x y : ℝ) :
    ‖(Complex.exp (logPoint x y))⁻¹‖ = Real.exp (-x) := by
  rw [norm_inv, norm_exp_logPoint, Real.exp_neg]

omit [CompleteSpace X] in
/-- The extra inverse radius is bounded by its value at the start of the ray. -/
private theorem DunfordResolventData.norm_logRemainder_on_ray {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) {z : ℂ} (hz : z ∈ operatorSector δ) {y : ℝ}
    (hy : y = Real.pi / 2 + 2 * δ ∨ y = -(Real.pi / 2 + 2 * δ))
    {a x : ℝ} (hx : x ∈ Ioi a) :
    ‖sectorialLogRemainder A z (logPoint x y)‖ ≤
      (Real.exp (-a) * M) * Real.exp (-sectorDecay δ z * Real.exp x) := by
  rw [sectorialLogRemainder, norm_smul, norm_exp_logPoint_inv, mul_assoc]
  have hax : a ≤ x := hx.le
  exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hax)) (h.norm_logIntegrand_on_ray hz hy x)
    (norm_nonneg _) (Real.exp_pos _).le

omit [CompleteSpace X] in
/-- The extra inverse radius is constant on the finite segment. -/
private theorem DunfordResolventData.norm_logRemainder_on_arc {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) (z : ℂ) {y : ℝ}
    (hy : y ∈ uIcc (-(Real.pi / 2 + 2 * δ)) (Real.pi / 2 + 2 * δ)) (a : ℝ) :
    ‖sectorialLogRemainder A z (logPoint a y)‖ ≤
      Real.exp (-a) * (Real.exp (‖z‖ * Real.exp a) * M) := by
  rw [sectorialLogRemainder, norm_smul, norm_exp_logPoint_inv]
  exact mul_le_mul_of_nonneg_left (h.norm_logIntegrand_on_arc z hy a) (Real.exp_pos _).le

/-- The domain-orbit remainder remains integrable on the contour. -/
private theorem DunfordResolventData.logRemainder_integrable {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) {z : ℂ} (hz : z ∈ operatorSector δ) (a : ℝ) :
    DunfordLogIntegrable (sectorialLogRemainder A z) (Real.pi / 2 + 2 * δ) a := by
  apply ContinuousOn.dunfordLogIntegrable h.contourAngle_pos.le h.contourAngle_lt_strip
    (sectorDecay_pos h.angle_pos h.angle_lt_pi_div_two hz)
    (mul_nonneg (Real.exp_pos (-a)).le h.bound_nonneg) _ a
    (fun y hy x hx ↦ h.norm_logRemainder_on_ray hz hy hx)
  have he : Continuous (fun w : ℂ ↦ (Complex.exp w)⁻¹) :=
    Complex.continuous_exp.inv₀ Complex.exp_ne_zero
  exact he.continuousOn.smul (h.differentiableOn_logIntegrand z).continuousOn

omit [CompleteSpace X] in
/-- On the generator domain the contour integrand splits into a scalar term and an
operator remainder applied to the generator value. -/
private theorem DunfordResolventData.logIntegrand_apply_eq {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) (z : ℂ) (x : A.domain) {w : ℂ}
    (hw : |w.im| < Real.pi / 2 + 3 * δ) :
    sectorialLogIntegrand A z w (x : X) =
      Complex.exp (z * Complex.exp w) • (x : X) + sectorialLogRemainder A z w (A x) := by
  have hr := smul_resolvent_apply_eq_add (h.resolvent w hw).1 x
  simp only [sectorialLogRemainder, sectorialLogIntegrand, smul_apply]
  rw [hr, smul_add, smul_comm (Complex.exp w)⁻¹, inv_smul_smul₀ (Complex.exp_ne_zero w)]

/-- Scalar contour normalization leaves the difference from the identity as an
integral of the domain-orbit remainder. -/
private theorem DunfordResolventData.dunfordSemigroup_apply_sub {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) {z : ℂ} (hz : z ∈ operatorSector δ)
    (a : ℝ) (x : A.domain) :
    dunfordSemigroup A δ z (x : X) - (x : X) =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        dunfordLogIntegral (sectorialLogRemainder A z) (Real.pi / 2 + 2 * δ) a) (A x) := by
  let L (y : X) : (X →L[ℂ] X) →L[ℂ] X := ContinuousLinearMap.apply ℂ X y
  let LX : ℂ →L[ℂ] X := (ContinuousLinearMap.id ℂ ℂ).smulRight (x : X)
  let f (w : ℂ) : ℂ := Complex.exp (z * Complex.exp w)
  let β := Real.pi / 2 + 2 * δ
  have hScalar := scalarLogContour_integrable h.angle_pos h.angle_lt_pi_div_two
    h.contourAngle_le_pi hz a
  have hR := h.logRemainder_integrable hz a
  have hEq : dunfordLogIntegral (fun w ↦ L (x : X) (sectorialLogIntegrand A z w)) β a =
      dunfordLogIntegral (fun w ↦ LX (f w)) β a +
        dunfordLogIntegral (fun w ↦ L (A x) (sectorialLogRemainder A z w)) β a := by
    rw [← dunfordLogIntegral_add (hScalar.map LX) (hR.map (L (A x)))]
    exact dunfordLogIntegral_congr h.contourAngle_pos.le h.contourAngle_lt_strip
      (fun w hw ↦ h.logIntegrand_apply_eq z x hw)
  rw [h.dunfordSemigroup_eq hz a, smul_apply, smul_apply]
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      L (x : X) (dunfordLogIntegral (sectorialLogIntegrand A z) β a) - (x : X) =
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      L (A x) (dunfordLogIntegral (sectorialLogRemainder A z) β a)
  rw [map_dunfordLogIntegral (L (x : X)) (h.logIntegrable hz a), hEq,
    ← map_dunfordLogIntegral LX hScalar, ← map_dunfordLogIntegral (L (A x)) hR]
  have hs : dunfordLogIntegral f β a = 2 * (Real.pi : ℂ) * Complex.I :=
    scalarLogContour_eq h.angle_pos h.angle_lt_pi_div_two h.contourAngle_le_pi hz a
  have hC : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [hs, smul_add, ← LX.map_smul, smul_eq_mul, inv_mul_cancel₀ hC]
  simp [LX, β]

/-- On the domain, the difference from the identity is bounded by the time modulus
times the generator norm. -/
private theorem DunfordResolventData.norm_dunfordSemigroup_apply_sub_le {A : X →ₗ.[ℂ] X} {δ M : ℝ}
    (h : DunfordResolventData A δ M) {z : ℂ} (hz : z ∈ operatorSector δ) (x : A.domain) :
    ‖dunfordSemigroup A δ z (x : X) - (x : X)‖ ≤
      dunfordSemigroupBound δ M * ‖z‖ * ‖A x‖ := by
  unfold dunfordSemigroupBound
  let a := -Real.log ‖z‖
  have ha : Real.exp a = ‖z‖⁻¹ := exp_neg_log_norm hz.1
  have hd : sectorDecay δ z * Real.exp a = -Real.cos (Real.pi / 2 + δ) := by
    rw [ha, sectorDecay, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz.1), mul_one]
  have he : ‖z‖ * Real.exp a = 1 := by rw [ha, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz.1)]
  have he' : Real.exp (-a) = ‖z‖ := by simp [a, Real.exp_log (norm_pos_iff.mpr hz.1)]
  rw [h.dunfordSemigroup_apply_sub hz a x]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hb := norm_dunfordLogIntegral_le h.contourAngle_pos.le
    (sectorDecay_pos h.angle_pos h.angle_lt_pi_div_two hz)
    (mul_nonneg (Real.exp_pos (-a)).le h.bound_nonneg)
    (fun y hy _ hx ↦ h.norm_logRemainder_on_ray hz hy hx)
    (fun y hy ↦ h.norm_logRemainder_on_arc z hy a)
  rw [he, hd, he', neg_neg] at hb
  refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq ?_
  ring

/-- The contour orbit tends to the initial vector on the generator domain. -/
private theorem DunfordResolventData.tendsto_dunfordSemigroup_apply_domain {A : X →ₗ.[ℂ] X}
    {δ M : ℝ} (h : DunfordResolventData A δ M) (x : A.domain) :
    Tendsto (fun z ↦ dunfordSemigroup A δ z (x : X)) (𝓝[operatorSector δ] 0) (𝓝 (x : X)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hn : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[operatorSector δ] 0) (𝓝 0) := by
    have ht : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[operatorSector δ] 0) (𝓝 ‖(0 : ℂ)‖) :=
      continuous_norm.continuousWithinAt
    simpa only [norm_zero] using ht
  have ht := (hn.const_mul (dunfordSemigroupBound δ M)).mul_const ‖A x‖
  refine squeeze_zero' (g := fun z ↦ dunfordSemigroupBound δ M * ‖z‖ * ‖A x‖)
    (.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact h.norm_dunfordSemigroup_apply_sub_le hz x
  · simpa only [mul_zero, zero_mul] using ht

/-- The uniform operator bound extends strong continuity at zero to all vectors. -/
private theorem DunfordResolventData.tendsto_dunfordSemigroup_apply {A : X →ₗ.[ℂ] X}
    {δ M : ℝ} (h : DunfordResolventData A δ M) (hA : Dense (A.domain : Set X)) (x : X) :
    Tendsto (fun z ↦ dunfordSemigroup A δ z x) (𝓝[operatorSector δ] 0) (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K := max 1 (dunfordSemigroupBound δ M)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  let r := ε / (2 * (K + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨y, hy, hxy⟩ := hA.exists_dist_lt x hr
  have hY := Metric.tendsto_nhds.mp (h.tendsto_dunfordSemigroup_apply_domain ⟨y, hy⟩)
    (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, hY] with z hz hzy
  let F := dunfordSemigroup A δ z
  have hF : ‖F‖ ≤ K := (h.norm_dunfordSemigroup_le hz).trans (le_max_right _ _)
  have h₁ : dist (F x) (F y) ≤ K * dist x y := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact (F.le_opNorm _).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
  have h₂ : dist (F y) y < ε / 2 := hzy
  calc
    _ ≤ dist (F x) (F y) + dist (F y) y + dist y x := dist_triangle4 _ _ _ _
    _ ≤ K * dist x y + dist (F y) y + dist x y := by rw [dist_comm y x]; gcongr
    _ < K * r + ε / 2 + r := by gcongr
    _ = ε := by dsimp [r]; field_simp [show K + 1 ≠ 0 by positivity]; ring

/-- The contour operator commutes with every resolvent of its generator. -/
private theorem DunfordResolventData.dunfordSemigroup_comp_resolvent
    {A : X →ₗ.[ℂ] X} {δ M : ℝ} (h : DunfordResolventData A δ M) {z : ℂ}
    (hz : z ∈ operatorSector δ) {v : ℂ} (hv : v ∈ A.resolventSet) :
    (dunfordSemigroup A δ z).comp (A.resolvent v) =
      (A.resolvent v).comp (dunfordSemigroup A δ z) := by
  let C := ContinuousLinearMap.compL ℂ X X X
  let L : (X →L[ℂ] X) →L[ℂ] (X →L[ℂ] X) := C.flip (A.resolvent v)
  let R : (X →L[ℂ] X) →L[ℂ] (X →L[ℂ] X) := C (A.resolvent v)
  let β := Real.pi / 2 + 2 * δ
  change L (dunfordSemigroup A δ z) = R (dunfordSemigroup A δ z)
  rw [dunfordSemigroup, map_smul, map_smul,
    map_dunfordLogIntegral L (h.logIntegrable hz 0),
    map_dunfordLogIntegral R (h.logIntegrable hz 0)]
  congr 1
  apply dunfordLogIntegral_congr h.contourAngle_pos.le h.contourAngle_lt_strip
  intro w hw
  change L (_ • (_ • A.resolvent _)) = R (_ • (_ • A.resolvent _))
  rw [map_smul, map_smul, map_smul, map_smul]
  congr 2
  exact LinearPMap.resolvent_comm (h.resolvent w hw).1 hv

/-- The contour integral preserves the generator domain and commutes with the
generator on that domain. -/
private theorem DunfordResolventData.dunfordSemigroup_domain
    {A : X →ₗ.[ℂ] X} {δ M : ℝ} (h : DunfordResolventData A δ M) {z : ℂ}
    (hz : z ∈ operatorSector δ) (x : A.domain) :
    ∃ hx : dunfordSemigroup A δ z (x : X) ∈ A.domain,
      A ⟨dunfordSemigroup A δ z (x : X), hx⟩ = dunfordSemigroup A δ z (A x) := by
  have h₀ : |(0 : ℂ).im| < Real.pi / 2 + 3 * δ := by simp; linarith [h.angle_pos, Real.pi_pos]
  have hv : (1 : ℂ) ∈ A.resolventSet := by
    simpa only [Complex.exp_zero] using (h.resolvent 0 h₀).1
  let F := dunfordSemigroup A δ z
  let y := (1 : ℂ) • (x : X) - A x
  have hxy : A.resolvent (1 : ℂ) y = x := LinearPMap.resolvent_smul_sub_apply hv x
  have he : F (x : X) = A.resolvent 1 (F y) := by
    rw [← hxy]
    exact DFunLike.congr_fun (h.dunfordSemigroup_comp_resolvent hz hv) y
  have hdom : F (x : X) ∈ A.domain := by
    rw [he]
    exact LinearPMap.resolvent_mem_domain hv (F y)
  refine ⟨hdom, ?_⟩
  have hh : (⟨F (x : X), hdom⟩ : A.domain) =
      ⟨A.resolvent (1 : ℂ) (F y), LinearPMap.resolvent_mem_domain hv (F y)⟩ := Subtype.ext he
  rw [hh, LinearPMap.apply_resolvent hv, ← he]
  simp [y, F, map_sub]

/-- The holomorphic orbit solves the generator equation on the original domain. -/
private theorem DunfordResolventData.hasDerivAt_dunfordSemigroup_apply_domain
    {A : X →ₗ.[ℂ] X} {δ M : ℝ} (h : DunfordResolventData A δ M) {z : ℂ}
    (hz : z ∈ operatorSector δ) (x : A.domain) :
    HasDerivAt (fun z ↦ dunfordSemigroup A δ z (x : X)) (dunfordSemigroup A δ z (A x)) z := by
  let L (y : X) : (X →L[ℂ] X) →L[ℂ] X := ContinuousLinearMap.apply ℂ X y
  let LX : ℂ →L[ℂ] X := (ContinuousLinearMap.id ℂ ℂ).smulRight (x : X)
  let f (w : ℂ) : ℂ := Complex.exp w * Complex.exp (z * Complex.exp w)
  let β := Real.pi / 2 + 2 * δ
  obtain ⟨hi, hd⟩ := h.hasDerivAt_dunfordSemigroup hz
  have hd' := (L (x : X)).hasFDerivAt.comp_hasDerivAt z hd
  have hScalar := scalarLogContour_integrable_mul h.angle_pos h.angle_lt_pi_div_two
    h.contourAngle_le_pi hz 0
  have hEq : dunfordLogIntegral (fun w ↦ L (x : X) (sectorialLogDeriv A z w)) β 0 =
      dunfordLogIntegral (fun w ↦ LX (f w)) β 0 +
        dunfordLogIntegral (fun w ↦ L (A x) (sectorialLogIntegrand A z w)) β 0 := by
    rw [← dunfordLogIntegral_add (hScalar.map LX) ((h.logIntegrable hz 0).map (L (A x)))]
    apply dunfordLogIntegral_congr h.contourAngle_pos.le h.contourAngle_lt_strip
    intro w hw
    change sectorialLogDeriv A z w (x : X) =
      (Complex.exp w * Complex.exp (z * Complex.exp w)) • (x : X) +
        sectorialLogIntegrand A z w (A x)
    rw [sectorialLogDeriv, smul_apply, h.logIntegrand_apply_eq z x hw, smul_add, smul_smul,
      sectorialLogRemainder, smul_apply, smul_inv_smul₀ (Complex.exp_ne_zero w)]
  have he : L (x : X) ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      dunfordLogIntegral (sectorialLogDeriv A z) β 0) =
      dunfordSemigroup A δ z (A x) := by
    rw [map_smul, map_dunfordLogIntegral (L (x : X)) hi, hEq,
      ← map_dunfordLogIntegral LX hScalar,
      ← map_dunfordLogIntegral (L (A x)) (h.logIntegrable hz 0)]
    have hs : dunfordLogIntegral f β 0 = 0 :=
      scalarLogContour_mul_eq_zero h.angle_pos h.angle_lt_pi_div_two h.contourAngle_le_pi hz 0
    rw [hs, map_zero, zero_add]
    rfl
  change HasDerivAt (fun v ↦ dunfordSemigroup A δ v (x : X))
    (L (x : X) ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      dunfordLogIntegral (sectorialLogDeriv A z) β 0)) z at hd'
  rwa [he] at hd'

end GeneratorDomain

section SemigroupLaw

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- The extension is assigned the identity at the vertex for the strong continuity argument. -/
private def unitalDunfordSemigroup (A : X →ₗ.[ℂ] X) (δ : ℝ) (z : ℂ) : X →L[ℂ] X :=
  if z = 0 then 1 else dunfordSemigroup A δ z

/-- The contour operator is norm continuous in the open time sector. -/
private theorem DunfordResolventData.continuousOn_dunfordSemigroup
    {A : X →ₗ.[ℂ] X} {δ M : ℝ} (h : DunfordResolventData A δ M) :
    ContinuousOn (dunfordSemigroup A δ) (operatorSector δ) :=
  fun _ hz ↦ (h.hasDerivAt_dunfordSemigroup hz).2.continuousAt.continuousWithinAt

/-- Assigning the identity at the vertex gives strong continuity there. -/
private theorem DunfordResolventData.continuousOn_unitalDunfordSemigroup_apply
    {A : X →ₗ.[ℂ] X} {δ M : ℝ} (h : DunfordResolventData A δ M)
    (hA : Dense (A.domain : Set X)) (x : X) :
    ContinuousOn (fun z ↦ unitalDunfordSemigroup A δ z x) (insert 0 (operatorSector δ)) := by
  intro z hz
  obtain rfl | hz := mem_insert_iff.mp hz
  · rw [continuousWithinAt_insert_self]
    change Tendsto _ _ (𝓝 (unitalDunfordSemigroup A δ 0 x))
    rw [unitalDunfordSemigroup, ite_eq_left rfl, one_apply_eq_self]
    apply (h.tendsto_dunfordSemigroup_apply hA x).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [unitalDunfordSemigroup, hz.1]
  · have hh := ((h.hasDerivAt_dunfordSemigroup hz).2.continuousAt.clm_apply
      (continuousAt_const (x := z) (y := x)))
    apply ContinuousAt.continuousWithinAt
    refine hh.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds
      (show z ∈ ({0} : Set ℂ)ᶜ from hz.1)] with w hw
    simp [unitalDunfordSemigroup, show w ≠ 0 from hw]

/-- The derivative of the product along a real segment vanishes on the generator domain. -/
private theorem DunfordResolventData.hasDerivAt_dunfordSemigroup_segment
    {A : X →ₗ.[ℂ] X} {δ M : ℝ} (h : DunfordResolventData A δ M)
    {z w : ℂ} (hz : z ∈ operatorSector δ) (hw : w ∈ operatorSector δ)
    (x : A.domain) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r : ℝ ↦ dunfordSemigroup A δ (w + (r : ℂ) * z)
      (unitalDunfordSemigroup A δ ((1 - (r : ℂ)) * z) (x : X))) 0 t := by
  let F := dunfordSemigroup A δ
  let a (q : ℂ) := w + q * z
  let b (q : ℂ) := (1 - q) * z
  let P (q : ℂ) := F (a q) (unitalDunfordSemigroup A δ (b q) (x : X))
  have ha {t : ℝ} (ht : 0 ≤ t) : a t ∈ operatorSector δ := by
    obtain rfl | ht := eq_or_lt_of_le ht
    · simpa [a] using hw
    · exact add_mem_operatorSector h.angle_pos h.angle_lt_pi_div_two hw
        (ofReal_mul_mem_operatorSector ht hz)
  have hb {t : ℝ} (ht : t < 1) : b t ∈ operatorSector δ := by
    have he : b t = ((1 - t : ℝ) : ℂ) * z := by push_cast; rfl
    rw [he]
    exact ofReal_mul_mem_operatorSector (sub_pos.mpr ht) hz
  let r : ℂ := t
  have ha' : HasDerivAt a z r := by
    simpa only [a, id_eq, one_mul] using ((hasDerivAt_id r).mul_const z).const_add w
  have hb' : HasDerivAt b (-z) r := by
    simpa only [b, id_eq, neg_mul, one_mul] using ((hasDerivAt_id r).const_sub 1).mul_const z
  let y := F (b r) (x : X)
  obtain ⟨hy, hAy⟩ := h.dunfordSemigroup_domain (hb ht.2) x
  have hq := (h.hasDerivAt_dunfordSemigroup (ha ht.1.le)).2
  let D : X →L[ℂ] X := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    dunfordLogIntegral (sectorialLogDeriv A (a r)) (Real.pi / 2 + 2 * δ) 0
  have hq' : HasDerivAt F D (a r) := hq
  have hEval : D y = F (a r) (A ⟨y, hy⟩) := by
    have h₁ := (ContinuousLinearMap.apply ℂ X y).hasFDerivAt.comp_hasDerivAt (a r) hq'
    exact h₁.unique (h.hasDerivAt_dunfordSemigroup_apply_domain (ha ht.1.le) ⟨y, hy⟩)
  have hOuter : HasDerivAt (fun q ↦ F (a q)) (z • D) r := hq'.scomp r ha'
  have hInner₀ : HasDerivAt (fun q ↦ F (b q) (x : X)) ((-z) • F (b r) (A x)) r :=
    (h.hasDerivAt_dunfordSemigroup_apply_domain (hb ht.2) x).scomp r hb'
  have hInner : HasDerivAt (fun q ↦ unitalDunfordSemigroup A δ (b q) (x : X))
      ((-z) • F (b r) (A x)) r := by
    refine hInner₀.congr_of_eventuallyEq ?_
    have hn : ∀ᶠ q in 𝓝 r, b q ∈ operatorSector δ :=
      hb'.continuousAt.preimage_mem_nhds
        ((isOpen_operatorSector (by linarith [h.angle_lt, Real.pi_pos])).mem_nhds (hb ht.2))
    filter_upwards [hn] with q hq
    simp only [unitalDunfordSemigroup, ite_eq_right hq.1, F]
  have hY : unitalDunfordSemigroup A δ (b r) (x : X) = y := by
    change unitalDunfordSemigroup A δ (b (t : ℂ)) (x : X) = _
    rw [unitalDunfordSemigroup, ite_eq_right (hb ht.2).1]
  have hProd := hOuter.clm_apply hInner
  rw [hY, smul_apply, hEval, hAy, map_smul, neg_smul, add_neg_cancel] at hProd
  have hReal := hProd.scomp t (hasDerivAt_id t).ofReal_comp
  simpa only [P, a, b, F, Function.comp_def, id_eq, Complex.ofReal_one, one_smul] using hReal

/-- On the generator domain, differentiating a product along the segment joining
two decompositions of the same complex time shows that the product is constant. -/
private theorem DunfordResolventData.dunfordSemigroup_add_apply_domain
    {A : X →ₗ.[ℂ] X} {δ M : ℝ} (h : DunfordResolventData A δ M)
    (hA : Dense (A.domain : Set X)) {z w : ℂ} (hz : z ∈ operatorSector δ)
    (hw : w ∈ operatorSector δ) (x : A.domain) :
    dunfordSemigroup A δ (w + z) (x : X) =
      dunfordSemigroup A δ w (dunfordSemigroup A δ z (x : X)) := by
  let F := dunfordSemigroup A δ
  let a (q : ℂ) := w + q * z
  let b (q : ℂ) := (1 - q) * z
  let P (q : ℂ) := F (a q) (unitalDunfordSemigroup A δ (b q) (x : X))
  let p (t : ℝ) := P t
  have ha {t : ℝ} (ht : 0 ≤ t) : a t ∈ operatorSector δ := by
    obtain rfl | ht := eq_or_lt_of_le ht
    · simpa [a] using hw
    · exact add_mem_operatorSector h.angle_pos h.angle_lt_pi_div_two hw
        (ofReal_mul_mem_operatorSector ht hz)
  have hb {t : ℝ} (ht : t < 1) : b t ∈ operatorSector δ := by
    have he : b t = ((1 - t : ℝ) : ℂ) * z := by push_cast; rfl
    rw [he]
    exact ofReal_mul_mem_operatorSector (sub_pos.mpr ht) hz
  have hp : ContinuousOn p (Icc 0 1) := by
    have hca : Continuous (fun t : ℝ ↦ a t) := by unfold a; fun_prop
    have hcb : Continuous (fun t : ℝ ↦ b t) := by unfold b; fun_prop
    apply ContinuousOn.clm_apply
    · exact h.continuousOn_dunfordSemigroup.comp hca.continuousOn fun t ht ↦ ha ht.1
    · apply (h.continuousOn_unitalDunfordSemigroup_apply hA (x : X)).comp hcb.continuousOn
      intro t ht
      obtain ht | rfl := lt_or_eq_of_le ht.2
      · exact mem_insert_of_mem _ (hb ht)
      · exact mem_insert_iff.mpr (Or.inl (by simp [b]))
  have hEq : EqOn p (fun _ ↦ p 1) (Ioc 0 1) := by
    intro t ht
    have hc : ContinuousOn p (Icc t 1) := hp.mono (Icc_subset_Icc_left ht.1.le)
    exact (constant_of_has_deriv_right_zero hc
      (fun r hr ↦ (h.hasDerivAt_dunfordSemigroup_segment hz hw x r
        ⟨ht.1.trans_le hr.1, hr.2⟩).hasDerivWithinAt)
      1 ⟨ht.2, le_rfl⟩).symm
  have hEq' := hEq.of_subset_closure hp continuousOn_const Ioc_subset_Icc_self
    (by rw [closure_Ioc zero_ne_one])
  have he := hEq' (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  simpa [p, P, a, b, F, unitalDunfordSemigroup, hz.1] using he.symm

/-- The multiplication identity on the dense domain extends to equality of operators. -/
private theorem DunfordResolventData.dunfordSemigroup_add
    {A : X →ₗ.[ℂ] X} {δ M : ℝ} (h : DunfordResolventData A δ M)
    (hA : Dense (A.domain : Set X)) {z w : ℂ}
    (hz : z ∈ operatorSector δ) (hw : w ∈ operatorSector δ) :
    dunfordSemigroup A δ (w + z) = dunfordSemigroup A δ w * dunfordSemigroup A δ z := by
  let f := dunfordSemigroup A δ (w + z)
  let g := dunfordSemigroup A δ w * dunfordSemigroup A δ z
  have hEq : EqOn f g (A.domain : Set X) :=
    fun x hx ↦ h.dunfordSemigroup_add_apply_domain hA hz hw ⟨x, hx⟩
  exact DFunLike.ext' (Continuous.ext_on hA f.continuous g.continuous hEq)

end SemigroupLaw

section Generation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- A sectorial operator of angle below a right angle generates, after negation, a
bounded holomorphic semigroup. The extension is obtained by integrating the resolvent along a
sectorial contour, and its generator is identified on the original operator domain. -/
theorem IsSectorialOperator.exists_hasBoundedAnalyticSemigroupExtension
    {B : X →ₗ.[ℂ] X} {θ : ℝ} (hB : IsSectorialOperator B θ) (hθ : θ < Real.pi / 2) :
    ∃ (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear),
      S.complexGenerator hS = -B ∧ ∃ δ : ℝ, HasBoundedAnalyticSemigroupExtension S hS δ := by
  let A := -B
  have hA : Dense (A.domain : Set X) := hB.2.2.2.1
  obtain ⟨δ, M, h⟩ := exists_dunfordResolventData hB hθ
  let F := dunfordSemigroup A δ
  have hone : (1 : ℂ) ∈ operatorSector δ := by
    simpa only [Complex.ofReal_one] using ofReal_mem_operatorSector h.angle_pos (t := 1) zero_lt_one
  have hmul (z w : ℂ) (hz : z ∈ operatorSector δ) (hw : w ∈ operatorSector δ)
      (_ : z + w ∈ operatorSector δ) : F (z + w) = F z * F w :=
    h.dunfordSemigroup_add hA hw hz
  have hlim (φ : ℝ) (_ : 0 < φ) (hφ : φ < δ) (x : X) :
      Tendsto (fun z ↦ F z x) (𝓝[operatorSector φ] 0) (𝓝 x) :=
    (h.tendsto_dunfordSemigroup_apply hA x).mono_left
      (nhdsWithin_mono _ fun _ hz ↦ ⟨hz.1, hz.2.trans hφ⟩)
  let S := analyticRaySemigroup F hone hmul hlim
  let hS := analyticRaySemigroup_isComplexLinear F hone hmul hlim
  have hM : ∀ z ∈ operatorSector δ, ‖F z‖ ≤ dunfordSemigroupBound δ M :=
    fun _ hz ↦ h.norm_dunfordSemigroup_le hz
  have hpositive {t : ℝ} (ht : 0 < t) (x : X) : S.realOperator t x = F t x := by
    simpa only [mul_one] using analyticRaySemigroup_realOperator_apply hone hmul hlim ht x
  have hgenLe : A ≤ S.complexGenerator hS := by
    apply le_complexGenerator_of_hasDerivAt_realOperator S hS A
    intro x t ht
    have hD := (h.hasDerivAt_dunfordSemigroup_apply_domain
      (ofReal_mem_operatorSector h.angle_pos ht) x).scomp t (hasDerivAt_id t).ofReal_comp
    have hD' : HasDerivAt (fun s : ℝ ↦ F s (x : X)) (S.realOperator t (A x)) t := by
      simpa only [hpositive ht, F, id_eq, Function.comp_def, Complex.ofReal_one, one_smul]
        using hD
    apply hD'.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hpositive hs (x : X)
  have hgen : S.complexGenerator hS = A := by
    have h₀ : |(0 : ℂ).im| < Real.pi / 2 + 3 * δ := by
      simp only [Complex.zero_im, abs_zero]
      linarith [h.angle_pos, Real.pi_pos]
    have hv : (1 : ℂ) ∈ A.resolventSet := by
      simpa only [Complex.exp_zero] using (h.resolvent 0 h₀).1
    have hb := analyticRaySemigroup_hasGrowthBound hone hmul hlim hM
    have hR : (1 : ℂ) ∈ (S.complexGenerator hS).resolventSet :=
      S.mem_resolventSet_complexGenerator hS hb (by simp)
    exact (LinearPMap.eq_of_le_of_mem_resolventSet hgenLe hv hR).symm
  refine ⟨S, hS, hgen, δ, h.angle_pos, h.angle_lt_pi_div_two.le, F, ?_, ⟨_, hM⟩, ?_, hmul, hlim⟩
  · exact fun _ hz ↦ (h.hasDerivAt_dunfordSemigroup hz).2.differentiableAt.differentiableWithinAt
  · intro t ht
    ext x
    rw [S.complexLinearOperator_apply]
    have ht' : 0 < (t : ℝ) := show (0 : ℝ≥0) < t from pos_iff_ne_zero.mpr ht
    simpa only [StronglyContinuousSemigroup.realOperator_def, Real.toNNReal_coe] using
      (hpositive ht' x).symm

end Generation

end CKMA
