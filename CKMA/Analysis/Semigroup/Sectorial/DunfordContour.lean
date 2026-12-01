/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Semigroup.Sectorial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Dunford contours in logarithmic coordinates

Taking logarithmic coordinates makes the sectorial resolvent contour a pair of horizontal rays
and a finite vertical segment. Changing the radius uses Mathlib's rectangular Cauchy theorem.
For the scalar exponential, the cap to the left vanishes at infinity, reducing its integral
to Mathlib's Cauchy formula for a circle.

* `CKMA.DunfordContour.dunfordLogIntegral_eq_of_le` deforms the finite segment in a holomorphic
  strip.
* `CKMA.DunfordContour.scalarLogContour_eq` and
  `CKMA.DunfordContour.scalarLogContour_mul_eq_zero` evaluate the scalar integrals needed for
  semigroup generation and the generator equation.
-/

public section

noncomputable section

namespace CKMA.DunfordContour

open Filter MeasureTheory Set Topology
open scoped Interval

section LogContour

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- Points in the logarithmic plane, with real coordinate the logarithm of the radius. -/
def logPoint (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

/-- The first coordinate is the real part of the logarithmic point. -/
@[simp] theorem logPoint_re (x y : ℝ) : (logPoint x y).re = x := by
  simp [logPoint, Complex.mul_re]

/-- The second coordinate is the imaginary part of the logarithmic point. -/
@[simp] theorem logPoint_im (x y : ℝ) : (logPoint x y).im = y := by
  simp [logPoint, Complex.mul_im]

/-- The oriented log-plane contour goes inwards along `Im w = -β`, up at `Re w = a`,
and outwards along `Im w = β`. -/
@[expose]
def dunfordLogIntegral (g : ℂ → E) (β a : ℝ) : E :=
  (∫ t in Ioi a, g (logPoint t β)) - (∫ t in Ioi a, g (logPoint t (-β))) +
    Complex.I • (∫ y in -β..β, g (logPoint a y))

/-- Integrability of an integrand on the two log rays and the finite segment. -/
structure DunfordLogIntegrable (g : ℂ → E) (β a : ℝ) : Prop where
  upper : IntegrableOn (fun t : ℝ ↦ g (logPoint t β)) (Ioi a)
  lower : IntegrableOn (fun t : ℝ ↦ g (logPoint t (-β))) (Ioi a)
  arc : IntervalIntegrable (fun y : ℝ ↦ g (logPoint a y)) volume (-β) β

omit [CompleteSpace E] in
/-- The contour integral is additive for integrable integrands. -/
theorem dunfordLogIntegral_add {g h : ℂ → E} {β a : ℝ}
    (hg : DunfordLogIntegrable g β a) (hh : DunfordLogIntegrable h β a) :
    dunfordLogIntegral (fun z ↦ g z + h z) β a =
      dunfordLogIntegral g β a + dunfordLogIntegral h β a := by
  simp only [dunfordLogIntegral, integral_add hg.upper hh.upper, integral_add hg.lower hh.lower,
    intervalIntegral.integral_add hg.arc hh.arc, smul_add]
  abel

/-- Continuous linear maps commute with the three contour integrals. -/
theorem map_dunfordLogIntegral (L : E →L[ℂ] G) {g : ℂ → E} {β a : ℝ}
    (hg : DunfordLogIntegrable g β a) :
    L (dunfordLogIntegral g β a) = dunfordLogIntegral (fun z ↦ L (g z)) β a := by
  rw [dunfordLogIntegral, dunfordLogIntegral, map_add, map_sub, map_smul,
    L.integral_comp_comm hg.upper, L.integral_comp_comm hg.lower,
    L.intervalIntegral_comp_comm hg.arc]

omit [CompleteSpace E] [CompleteSpace G] in
/-- Applying a continuous linear map preserves contour integrability. -/
theorem DunfordLogIntegrable.map (L : E →L[ℂ] G) {g : ℂ → E} {β a : ℝ}
    (hg : DunfordLogIntegrable g β a) : DunfordLogIntegrable (fun z ↦ L (g z)) β a :=
  ⟨L.integrable_comp hg.upper, L.integrable_comp hg.lower,
    ⟨L.integrable_comp hg.arc.1, L.integrable_comp hg.arc.2⟩⟩

omit [CompleteSpace E] in
/-- Agreement on a strip containing the contour gives equal integrals. -/
theorem dunfordLogIntegral_congr {g h : ℂ → E} {β a γ : ℝ}
    (hβ : 0 ≤ β) (hβγ : β < γ) (he : EqOn g h {w : ℂ | |w.im| < γ}) :
    dunfordLogIntegral g β a = dunfordLogIntegral h β a := by
  simp only [dunfordLogIntegral]
  congr 2
  · exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦
      he (by simpa only [mem_ofPred_eq, logPoint_im, abs_of_nonneg hβ] using hβγ)
  · exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦
      he (by simpa only [mem_ofPred_eq, logPoint_im, abs_neg, abs_of_nonneg hβ] using hβγ)
  · apply intervalIntegral.integral_congr
    intro y hy
    apply he
    rw [mem_ofPred_eq, logPoint_im]
    rw [uIcc_of_le (neg_le_self hβ)] at hy
    exact (abs_le.mpr hy).trans_lt hβγ

omit [CompleteSpace E] in
/-- Integral of a holomorphic function around a rectangle in log coordinates. -/
private theorem logPoint_rect_integral_eq {g : ℂ → E} {γ β : ℝ} (hβ : 0 ≤ β) (hβγ : β < γ)
    (hg : DifferentiableOn ℂ g {w : ℂ | |w.im| < γ}) (a b : ℝ) :
    (∫ t in a..b, g (logPoint t β)) - (∫ t in a..b, g (logPoint t (-β))) =
      Complex.I • (∫ y in -β..β, g (logPoint b y)) -
        Complex.I • (∫ y in -β..β, g (logPoint a y)) := by
  have hd : DifferentiableOn ℂ g
      (uIcc (logPoint a (-β)).re (logPoint b β).re ×ℂ
        uIcc (logPoint a (-β)).im (logPoint b β).im) := by
    refine hg.mono fun w hw ↦ ?_
    have h : w.im ∈ uIcc (-β) β := by
      have h := hw.2
      change w.im ∈ uIcc (logPoint a (-β)).im (logPoint b β).im at h
      simpa only [logPoint_im] using h
    rw [uIcc_of_le (by linarith)] at h
    exact (abs_le.mpr h).trans_lt hβγ
  have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    (logPoint a (-β)) (logPoint b β) hd
  simp only [logPoint_re, logPoint_im] at hr
  change _ - _ + Complex.I • (∫ y in -β..β, g (logPoint b y)) -
    Complex.I • (∫ y in -β..β, g (logPoint a y)) = 0 at hr
  have he := sub_eq_zero.mp hr
  change (∫ t in a..b, g (logPoint t (-β))) - (∫ t in a..b, g (logPoint t β)) + _ = _ at he
  rw [← he]
  abel

omit [CompleteSpace E] in
/-- Deforming the vertical segment of the log-plane contour keeps its integral unchanged. -/
theorem dunfordLogIntegral_eq_of_le {g : ℂ → E} {γ β a b : ℝ}
    (hβ : 0 ≤ β) (hβγ : β < γ) (hab : a ≤ b)
    (hg : DifferentiableOn ℂ g {w : ℂ | |w.im| < γ})
    (hInt : DunfordLogIntegrable g β a) :
    dunfordLogIntegral g β a = dunfordLogIntegral g β b := by
  have hUp := intervalIntegral.integral_interval_add_Ioi hInt.upper
    (hInt.upper.mono_set (Ioi_subset_Ioi hab))
  have hLo := intervalIntegral.integral_interval_add_Ioi hInt.lower
    (hInt.lower.mono_set (Ioi_subset_Ioi hab))
  have hr := logPoint_rect_integral_eq hβ hβγ hg a b
  simp only [dunfordLogIntegral]
  rw [← hUp, ← hLo]
  calc
    _ = ((∫ t in a..b, g (logPoint t β)) - (∫ t in a..b, g (logPoint t (-β)))) +
        ((∫ t in Ioi b, g (logPoint t β)) - (∫ t in Ioi b, g (logPoint t (-β)))) +
          Complex.I • (∫ y in -β..β, g (logPoint a y)) := by abel
    _ = _ := by rw [hr]; abel

omit [CompleteSpace E] in
/-- A vertical cap at infinity vanishes under uniform exponential decay on that cap. -/
private theorem tendsto_logContour_cap_zero {g : ℂ → E} {α β C d : ℝ}
    (hd : 0 < d)
    (hg : ∀ x : ℝ, 0 ≤ x → ∀ y ∈ uIcc α β,
      ‖g (logPoint x y)‖ ≤ C * Real.exp (-d * x)) :
    Tendsto (fun x : ℝ ↦ Complex.I • (∫ y in α..β, g (logPoint x y))) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hExp : Tendsto (fun x : ℝ ↦ Real.exp (-d * x)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hd)))
    simpa only [Function.comp_def, id_eq] using h
  refine squeeze_zero' (g := fun x ↦ (|β - α| * C) * Real.exp (-d * x))
    (.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun y hy ↦ hg x hx y (uIoc_subset_uIcc hy))).trans_eq (by ring)
  · simpa only [mul_zero] using hExp.const_mul (|β - α| * C)

end LogContour

section SectorGeometry

/-- The absolute arguments of a nonzero complex number and its negative sum to π. -/
theorem abs_arg_neg_eq {z : ℂ} (hz : z ≠ 0) : |(-z).arg| = Real.pi - |z.arg| := by
  apply Real.strictAntiOn_cos.injOn
  · exact ⟨abs_nonneg _, abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩⟩
  · have h : |z.arg| ≤ Real.pi :=
      abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    exact ⟨sub_nonneg.mpr h, sub_le_self _ (abs_nonneg _)⟩
  rw [Real.cos_abs, Real.cos_pi_sub, Real.cos_abs, Complex.cos_arg (neg_ne_zero.mpr hz),
    Complex.cos_arg hz, Complex.neg_re, norm_neg, neg_div]

/-- In the principal logarithmic strip, the exponential has the given argument. -/
theorem arg_exp_of_abs_im_lt_pi {w : ℂ} (hw : |w.im| < Real.pi) :
    (Complex.exp w).arg = w.im := by
  rw [Complex.arg_exp]
  apply (toIocMod_eq_self Real.two_pi_pos).mpr
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  exact ⟨(abs_lt.mp hw).1, (abs_lt.mp hw).2.le⟩

/-- The exponential of a logarithmic point separates into radius and angle. -/
private theorem logPoint_add (x y : ℝ) :
    Complex.exp (logPoint x y) = (Real.exp x : ℂ) * Complex.exp ((y : ℂ) * Complex.I) := by
  rw [logPoint, Complex.exp_add, Complex.ofReal_exp]

/-- The real part after rotation is given by the cosine of the rotated angle. -/
private theorem re_mul_exp_imaginary (z : ℂ) (y : ℝ) :
    (z * Complex.exp ((y : ℂ) * Complex.I)).re = ‖z‖ * Real.cos (z.arg + y) := by
  nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  simp [Complex.mul_re, Complex.exp_re]

/-- On the arc to the left of the two outer rays, the exponential decays
uniformly for parameters in the smaller sector. -/
private theorem re_mul_exp_logPoint_le {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz : z ∈ operatorSector δ) {y : ℝ}
    (hy : y ∈ Icc (Real.pi / 2 + 2 * δ) (2 * Real.pi - (Real.pi / 2 + 2 * δ))) (x : ℝ) :
    (z * Complex.exp (logPoint x y)).re ≤
      Real.cos (Real.pi / 2 + δ) * ‖z‖ * Real.exp x := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hz.2
  have hl' : Real.pi / 2 + δ ≤ z.arg + y := by linarith [hy.1]
  have hu' : z.arg + y ≤ 2 * Real.pi - (Real.pi / 2 + δ) := by linarith [hy.2]
  have hcos : Real.cos (z.arg + y) ≤ Real.cos (Real.pi / 2 + δ) := by
    by_cases h : z.arg + y ≤ Real.pi
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h hl'
    · rw [← Real.cos_two_pi_sub (z.arg + y)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  rw [logPoint_add, mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, re_mul_exp_imaginary]
  calc
    _ ≤ Real.exp x * (‖z‖ * Real.cos (Real.pi / 2 + δ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos (norm_nonneg _)) (Real.exp_pos _).le
    _ = _ := by ring

/-- On the outer arc, the semigroup exponential has a decaying norm bound. -/
private theorem norm_exp_mul_exp_logPoint_le {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz : z ∈ operatorSector δ) {y : ℝ}
    (hy : y ∈ Icc (Real.pi / 2 + 2 * δ) (2 * Real.pi - (Real.pi / 2 + 2 * δ))) (x : ℝ) :
    ‖Complex.exp (z * Complex.exp (logPoint x y))‖ ≤
      Real.exp (Real.cos (Real.pi / 2 + δ) * ‖z‖ * Real.exp x) := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr (re_mul_exp_logPoint_le hδ hz hy x)

/-- The logarithmic exponential is periodic in the angle with period 2π. -/
private theorem exp_logPoint_neg (x y : ℝ) :
    Complex.exp (logPoint x (-y)) = Complex.exp (logPoint x (2 * Real.pi - y)) := by
  rw [logPoint_add, logPoint_add]
  congr 1
  have h := Complex.exp_mul_I_periodic ((-y : ℝ) : ℂ)
  dsimp only at h
  have he : (((2 * Real.pi - y : ℝ) : ℂ)) = ((-y : ℝ) : ℂ) + 2 * (Real.pi : ℂ) := by
    push_cast
    ring
  rw [he]
  exact h.symm

/-- The angular condition below a right angle is equivalent to a bound involving
the real coordinate and the norm. -/
private theorem mem_operatorSector_iff_re {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) {z : ℂ} :
    z ∈ operatorSector δ ↔ Real.cos δ * ‖z‖ < z.re := by
  by_cases hz : z = 0
  · simp [hz, mem_operatorSector]
  have harg : |z.arg| ∈ Icc (0 : ℝ) Real.pi :=
    ⟨abs_nonneg _, abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩⟩
  have hd : δ ∈ Icc (0 : ℝ) Real.pi := ⟨hδ.le, by linarith [Real.pi_pos]⟩
  rw [mem_operatorSector, and_iff_right hz, ← Real.strictAntiOn_cos.lt_iff_gt hd harg,
    Real.cos_abs, Complex.cos_arg hz, lt_div_iff₀ (norm_pos_iff.mpr hz)]

/-- The open sector of angle below a right angle is closed under addition. -/
theorem add_mem_operatorSector {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2)
    {z w : ℂ} (hz : z ∈ operatorSector δ) (hw : w ∈ operatorSector δ) :
    z + w ∈ operatorSector δ := by
  rw [mem_operatorSector_iff_re hδ hδπ] at hz hw ⊢
  have hc : 0 ≤ Real.cos δ := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδπ⟩).le
  calc
    _ ≤ Real.cos δ * (‖z‖ + ‖w‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hc
    _ < _ := by rw [mul_add, Complex.add_re]; exact add_lt_add hz hw

end SectorGeometry

section LogDecay

/-- The superexponential decay along the log rays is bounded by an ordinary
exponential based at the lower endpoint. -/
def logRayBound (d a x : ℝ) : ℝ :=
  Real.exp ((d * Real.exp a) * (a - 1)) * Real.exp (-(d * Real.exp a) * x)

/-- The tangent inequality for the exponential gives a log-ray majorant. -/
theorem exp_neg_exp_le_logRayBound {d a x : ℝ} (hd : 0 < d) :
    Real.exp (-d * Real.exp x) ≤ logRayBound d a x := by
  have he : 1 + (x - a) ≤ Real.exp (x - a) := by rw [add_comm]; exact Real.add_one_le_exp _
  have he' : Real.exp a * (1 + (x - a)) ≤ Real.exp x := by
    calc
      _ ≤ Real.exp a * Real.exp (x - a) := mul_le_mul_of_nonneg_left he (Real.exp_pos a).le
      _ = _ := by rw [← Real.exp_add, add_sub_cancel]
  rw [logRayBound, ← Real.exp_add, Real.exp_le_exp]
  have hh := mul_le_mul_of_nonpos_left he' (neg_nonpos.mpr hd.le)
  calc
    _ ≤ -d * (Real.exp a * (1 + (x - a))) := hh
    _ = _ := by ring

/-- The exponential majorant is integrable on the outgoing ray. -/
theorem integrableOn_logRayBound {d : ℝ} (hd : 0 < d) (a : ℝ) :
    IntegrableOn (logRayBound d a) (Ioi a) := by
  exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos (mul_pos hd (Real.exp_pos a))) a).const_mul _

/-- The integral of the exponential ray majorant is explicit. -/
theorem integral_logRayBound {d : ℝ} (hd : 0 < d) (a : ℝ) :
    (∫ x in Ioi a, logRayBound d a x) = Real.exp (-(d * Real.exp a)) / (d * Real.exp a) := by
  let D := d * Real.exp a
  change (∫ x in Ioi a, Real.exp (D * (a - 1)) * Real.exp (-D * x)) = Real.exp (-D) / D
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (mul_pos hd (Real.exp_pos a))),
    div_neg, ← neg_div, neg_neg, ← mul_div_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Half of the exponential decay absorbs one factor of the radius. -/
theorem exp_mul_exp_neg_exp_le_half {d : ℝ} (hd : 0 < d) (x : ℝ) :
    Real.exp x * Real.exp (-d * Real.exp x) ≤
      (2 / d) * Real.exp (-(d / 2) * Real.exp x) := by
  have h : (d / 2) * Real.exp x ≤ Real.exp ((d / 2) * Real.exp x) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hx : Real.exp x ≤ Real.exp ((d / 2) * Real.exp x) * (2 / d) := by
    rw [← mul_div_assoc, le_div_iff₀ hd]
    linarith [show Real.exp x * d = 2 * ((d / 2) * Real.exp x) by ring]
  calc
    _ ≤ (Real.exp ((d / 2) * Real.exp x) * (2 / d)) * Real.exp (-d * Real.exp x) :=
      mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = _ := by
      rw [mul_comm _ (2 / d), mul_assoc, ← Real.exp_add]
      congr 2
      ring

end LogDecay

section ScalarContour

open scoped Complex

/-- The decay rate of the scalar semigroup exponential on the outer rays. -/
@[expose]
def sectorDecay (δ : ℝ) (z : ℂ) : ℝ := - Real.cos (Real.pi / 2 + δ) * ‖z‖

/-- The ray decay rate is positive for nonzero times in the smaller sector. -/
theorem sectorDecay_pos {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2)
    {z : ℂ} (hz : z ∈ operatorSector δ) : 0 < sectorDecay δ z := by
  apply mul_pos _ (norm_pos_iff.mpr hz.1)
  exact neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [Real.pi_pos]))

/-- The full outer cap satisfies the angular decay estimate. -/
private theorem norm_exp_mul_exp_logPoint_le_of_mem_arc {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz : z ∈ operatorSector δ) {y : ℝ}
    (hy : y ∈ Icc (Real.pi / 2 + 2 * δ) (2 * Real.pi - (Real.pi / 2 + 2 * δ))) (x : ℝ) :
    ‖Complex.exp (z * Complex.exp (logPoint x y))‖ ≤ Real.exp (-sectorDecay δ z * Real.exp x) := by
  simpa only [sectorDecay, neg_mul, neg_neg] using norm_exp_mul_exp_logPoint_le hδ hz hy x

/-- Both boundary rays of the contour satisfy the decay estimate. -/
theorem norm_exp_mul_exp_logPoint_le_of_ray {δ : ℝ} (hδ : 0 < δ)
    (hβ : Real.pi / 2 + 2 * δ ≤ Real.pi) {z : ℂ} (hz : z ∈ operatorSector δ)
    {y : ℝ} (hy : y = Real.pi / 2 + 2 * δ ∨ y = -(Real.pi / 2 + 2 * δ)) (x : ℝ) :
    ‖Complex.exp (z * Complex.exp (logPoint x y))‖ ≤ Real.exp (-sectorDecay δ z * Real.exp x) := by
  rcases hy with rfl | rfl
  · exact norm_exp_mul_exp_logPoint_le_of_mem_arc hδ hz ⟨le_rfl, by linarith⟩ x
  · rw [exp_logPoint_neg]
    exact norm_exp_mul_exp_logPoint_le_of_mem_arc hδ hz ⟨by linarith, le_rfl⟩ x

/-- The modulus of the exponential is the radius of the logarithmic point. -/
@[simp] theorem norm_exp_logPoint (x y : ℝ) :
    ‖Complex.exp (logPoint x y)‖ = Real.exp x := by rw [Complex.norm_exp, logPoint_re]

/-- The logarithmic point depends continuously on the radial coordinate. -/
theorem continuous_logPoint_left (y : ℝ) : Continuous (fun x : ℝ ↦ logPoint x y) := by
  unfold logPoint
  fun_prop

/-- The logarithmic point depends continuously on the angular coordinate. -/
theorem continuous_logPoint_right (x : ℝ) : Continuous (fun y : ℝ ↦ logPoint x y) := by
  unfold logPoint
  fun_prop

/-- A strip-continuous integrand is continuous on the finite segment. -/
theorem continuousOn_logPoint_right_in_strip {G : Type*} [TopologicalSpace G]
    {g : ℂ → G} {γ β : ℝ} (hβ : 0 ≤ β) (hβγ : β < γ) (a : ℝ)
    (hg : ContinuousOn g {w : ℂ | |w.im| < γ}) :
    ContinuousOn (fun y : ℝ ↦ g (logPoint a y)) (uIcc (-β) β) := by
  refine hg.comp (continuous_logPoint_right a).continuousOn fun y hy ↦ ?_
  rw [uIcc_of_le (by linarith)] at hy
  exact (by simpa only [mem_ofPred_eq, logPoint_im] using (abs_le.mpr hy).trans_lt hβγ)

/-- A closing cap with vanishing limit reduces the contour to a full period. -/
private theorem tendsto_logContour_eq_of_cap {g : ℂ → ℂ} {β a : ℝ} (hβ : 0 ≤ β)
    (hg : Differentiable ℂ g) (hInt : DunfordLogIntegrable g β a)
    (hcap : Tendsto (fun b : ℝ ↦ Complex.I • (∫ y in β..2 * Real.pi - β, g (logPoint b y)))
      atTop (𝓝 0)) {L : ℂ}
    (hfull : ∀ b : ℝ, Complex.I • (∫ y in -β..2 * Real.pi - β, g (logPoint b y)) = L) :
    dunfordLogIntegral g β a = L := by
  have htUp := intervalIntegral_tendsto_integral_Ioi a hInt.upper tendsto_id
  have htLo := intervalIntegral_tendsto_integral_Ioi a hInt.lower tendsto_id
  have ht := ((htUp.sub htLo).add
      (tendsto_const_nhds (x := Complex.I • (∫ y in -β..β, g (logPoint a y))))).add hcap
  simp only [add_zero] at ht
  change Tendsto _ atTop (𝓝 (dunfordLogIntegral g β a)) at ht
  have he (b : ℝ) :
      ((∫ t in a..b, g (logPoint t β)) - (∫ t in a..b, g (logPoint t (-β))) +
        Complex.I • (∫ y in -β..β, g (logPoint a y))) +
        Complex.I • (∫ y in β..2 * Real.pi - β, g (logPoint b y)) = L := by
    rw [logPoint_rect_integral_eq hβ (lt_add_one β) hg.differentiableOn,
      sub_add_cancel, ← smul_add, intervalIntegral.integral_add_adjacent_intervals,
      hfull]
    all_goals exact (hg.continuous.comp (continuous_logPoint_right b)).intervalIntegrable _ _
  apply tendsto_nhds_unique ht
  exact tendsto_const_nhds.congr fun b ↦ (he b).symm

/-- The exponential on any fixed logarithmic radius has angular period 2π. -/
private theorem periodic_logPoint_exp (b : ℝ) :
    Function.Periodic (fun y : ℝ ↦ Complex.exp (logPoint b y)) (2 * Real.pi) := by
  intro y
  dsimp only
  rw [logPoint_add, logPoint_add]
  congr 1
  have h := Complex.exp_mul_I_periodic (y : ℂ)
  dsimp only at h
  push_cast
  exact h

/-- Integrating over one angular period is a full circle integral with weight 1/z. -/
private theorem integral_full_logCircle (φ : ℂ → ℂ) (b β : ℝ) :
    Complex.I • (∫ y in -β..2 * Real.pi - β, φ (Complex.exp (logPoint b y))) =
      ∮ v in C(0, Real.exp b), v⁻¹ • φ v := by
  have h := (periodic_logPoint_exp b).comp φ |>.intervalIntegral_add_eq (-β) 0
  simp only [zero_add, neg_add_eq_sub, Function.comp_apply] at h
  rw [h, circleIntegral, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [deriv_circleMap, circleMap_zero, ← logPoint_add, smul_smul]
  have hv := Complex.exp_ne_zero (logPoint b y)
  rw [mul_comm _ Complex.I, mul_assoc, mul_inv_cancel₀ hv, mul_one]

/-- One factor of the radius parameter cancels the 1/z weight. -/
private theorem integral_full_logCircle_mul (φ : ℂ → ℂ) (b β : ℝ) :
    Complex.I • (∫ y in -β..2 * Real.pi - β,
      Complex.exp (logPoint b y) * φ (Complex.exp (logPoint b y))) =
      ∮ v in C(0, Real.exp b), φ v := by
  rw [integral_full_logCircle (fun v ↦ v * φ v)]
  apply circleIntegral.integral_congr (Real.exp_pos b).le
  intro v hv
  have hv₀ : v ≠ 0 := by
    intro he
    subst v
    have he : (0 : ℝ) = Real.exp b := by simpa using hv
    exact (Real.exp_pos b).ne' he.symm
  change v⁻¹ • (v * φ v) = φ v
  rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hv₀, one_mul]

/-- The scalar semigroup exponential is integrable along the contour. -/
theorem scalarLogContour_integrable {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2)
    (hβ : Real.pi / 2 + 2 * δ ≤ Real.pi) {z : ℂ} (hz : z ∈ operatorSector δ) (a : ℝ) :
    DunfordLogIntegrable (fun w : ℂ ↦ Complex.exp (z * Complex.exp w)) (Real.pi / 2 + 2 * δ) a := by
  let d := sectorDecay δ z
  have hd : 0 < d := sectorDecay_pos hδ hδπ hz
  have hcont : Continuous fun w : ℂ ↦ Complex.exp (z * Complex.exp w) := by fun_prop
  have hRay {y : ℝ} (hy : y = Real.pi / 2 + 2 * δ ∨ y = -(Real.pi / 2 + 2 * δ)) :
      IntegrableOn (fun x : ℝ ↦ Complex.exp (z * Complex.exp (logPoint x y))) (Ioi a) := by
    apply (integrableOn_logRayBound hd a).mono'
      (hcont.comp (continuous_logPoint_left y)).aestronglyMeasurable
    exact .of_forall fun x ↦
      (norm_exp_mul_exp_logPoint_le_of_ray hδ hβ hz hy x).trans (exp_neg_exp_le_logRayBound hd)
  exact ⟨hRay (Or.inl rfl), hRay (Or.inr rfl),
    (hcont.comp (continuous_logPoint_right a)).intervalIntegrable _ _⟩

/-- Scalar contour integrability persists with one extra radius factor. -/
theorem scalarLogContour_integrable_mul {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2)
    (hβ : Real.pi / 2 + 2 * δ ≤ Real.pi) {z : ℂ} (hz : z ∈ operatorSector δ) (a : ℝ) :
    DunfordLogIntegrable (fun w : ℂ ↦ Complex.exp w * Complex.exp (z * Complex.exp w))
      (Real.pi / 2 + 2 * δ) a := by
  let d := sectorDecay δ z
  have hd : 0 < d := sectorDecay_pos hδ hδπ hz
  have hd' : 0 < d / 2 := half_pos hd
  have hcont : Continuous fun w : ℂ ↦ Complex.exp w * Complex.exp (z * Complex.exp w) := by fun_prop
  have hRay {y : ℝ} (hy : y = Real.pi / 2 + 2 * δ ∨ y = -(Real.pi / 2 + 2 * δ)) :
      IntegrableOn (fun x : ℝ ↦ Complex.exp (logPoint x y) *
        Complex.exp (z * Complex.exp (logPoint x y))) (Ioi a) := by
    apply ((integrableOn_logRayBound hd' a).const_mul (2 / d)).mono'
      (hcont.comp (continuous_logPoint_left y)).aestronglyMeasurable
    refine .of_forall fun x ↦ ?_
    simp only [Function.comp_apply, norm_mul, norm_exp_logPoint]
    exact (mul_le_mul_of_nonneg_left (norm_exp_mul_exp_logPoint_le_of_ray hδ hβ hz hy x)
      (Real.exp_pos x).le).trans <| (exp_mul_exp_neg_exp_le_half hd x).trans <|
        mul_le_mul_of_nonneg_left (exp_neg_exp_le_logRayBound hd') (by positivity)
  exact ⟨hRay (Or.inl rfl), hRay (Or.inr rfl),
    (hcont.comp (continuous_logPoint_right a)).intervalIntegrable _ _⟩

/-- The scalar semigroup exponential has contour integral 2πi in the time sector. -/
theorem scalarLogContour_eq {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2)
    (hβ : Real.pi / 2 + 2 * δ ≤ Real.pi) {z : ℂ} (hz : z ∈ operatorSector δ) (a : ℝ) :
    dunfordLogIntegral (fun w : ℂ ↦ Complex.exp (z * Complex.exp w)) (Real.pi / 2 + 2 * δ) a =
      2 * (Real.pi : ℂ) * Complex.I := by
  let β := Real.pi / 2 + 2 * δ
  let d := sectorDecay δ z
  have hd : 0 < d := sectorDecay_pos hδ hδπ hz
  have hβ₀ : 0 ≤ β := by dsimp [β]; positivity
  have hβle : β ≤ Real.pi := hβ
  have hDiff : Differentiable ℂ (fun w : ℂ ↦ Complex.exp (z * Complex.exp w)) := by fun_prop
  refine tendsto_logContour_eq_of_cap hβ₀ hDiff
    (scalarLogContour_integrable hδ hδπ hβ hz a)
    (tendsto_logContour_cap_zero (g := fun w ↦ Complex.exp (z * Complex.exp w))
      (α := β) (β := 2 * Real.pi - β) (C := 1) hd ?_) ?_
  · intro x _ y hy
    rw [uIcc_of_le (show β ≤ 2 * Real.pi - β by linarith [hβle])] at hy
    rw [one_mul]
    exact (norm_exp_mul_exp_logPoint_le_of_mem_arc hδ hz hy x).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x))
        (neg_nonpos.mpr hd.le)))
  · intro b
    rw [integral_full_logCircle (fun v : ℂ ↦ Complex.exp (z * v)) b β]
    simpa using Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
      (Real.exp_pos b) (c := 0) (f := fun v ↦ Complex.exp (z * v))
      countable_empty (by fun_prop) (fun v _ ↦ by fun_prop)

/-- The scalar integrand with one extra radius factor has zero contour integral. -/
theorem scalarLogContour_mul_eq_zero {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2)
    (hβ : Real.pi / 2 + 2 * δ ≤ Real.pi) {z : ℂ} (hz : z ∈ operatorSector δ) (a : ℝ) :
    dunfordLogIntegral (fun w : ℂ ↦ Complex.exp w * Complex.exp (z * Complex.exp w))
      (Real.pi / 2 + 2 * δ) a = 0 := by
  let β := Real.pi / 2 + 2 * δ
  let d := sectorDecay δ z
  have hd : 0 < d := sectorDecay_pos hδ hδπ hz
  have hβ₀ : 0 ≤ β := by dsimp [β]; positivity
  have hβle : β ≤ Real.pi := hβ
  have hDiff : Differentiable ℂ (fun w ↦ Complex.exp w * Complex.exp (z * Complex.exp w)) := by
    fun_prop
  refine tendsto_logContour_eq_of_cap hβ₀ hDiff
    (scalarLogContour_integrable_mul hδ hδπ hβ hz a)
    (tendsto_logContour_cap_zero (g := fun w ↦ Complex.exp w * Complex.exp (z * Complex.exp w))
      (α := β) (β := 2 * Real.pi - β) (C := 2 / d) (half_pos hd) ?_) ?_
  · intro x _ y hy
    rw [uIcc_of_le (show β ≤ 2 * Real.pi - β by linarith [hβle])] at hy
    rw [norm_mul, norm_exp_logPoint]
    exact (mul_le_mul_of_nonneg_left (norm_exp_mul_exp_logPoint_le_of_mem_arc hδ hz hy x)
      (Real.exp_pos x).le).trans <| (exp_mul_exp_neg_exp_le_half hd x).trans <|
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x))
          (neg_nonpos.mpr (half_pos hd).le))) (by positivity)
  · intro b
    rw [integral_full_logCircle_mul (fun v : ℂ ↦ Complex.exp (z * v)) b β]
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
      (Real.exp_pos b).le countable_empty (by fun_prop) (fun v _ ↦ by fun_prop)

end ScalarContour

/-- Continuity on the strip and exponential ray decay imply integrability. -/
theorem ContinuousOn.dunfordLogIntegrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℂ → E} {γ β d M : ℝ} (hβ : 0 ≤ β) (hβγ : β < γ)
    (hd : 0 < d) (hM : 0 ≤ M) (hg : ContinuousOn g {w : ℂ | |w.im| < γ})
    (a : ℝ) (hRay : ∀ y : ℝ, y = β ∨ y = -β → ∀ x ∈ Ioi a,
      ‖g (logPoint x y)‖ ≤ M * Real.exp (-d * Real.exp x)) :
    DunfordLogIntegrable g β a := by
  have hI {y : ℝ} (hy : y = β ∨ y = -β) : IntegrableOn (fun x ↦ g (logPoint x y)) (Ioi a) := by
    have hc : Continuous (fun x : ℝ ↦ g (logPoint x y)) := by
      refine hg.comp_continuous (continuous_logPoint_left y) fun x ↦ ?_
      have hy' : |y| = β := by rcases hy with rfl | rfl <;> simp [abs_of_nonneg hβ]
      simpa only [mem_ofPred_eq, logPoint_im, hy'] using hβγ
    apply ((integrableOn_logRayBound hd a).const_mul M).mono' hc.aestronglyMeasurable
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun x hx ↦ (hRay y hy x hx).trans
      (mul_le_mul_of_nonneg_left (exp_neg_exp_le_logRayBound hd) hM))
  exact ⟨hI (Or.inl rfl), hI (Or.inr rfl),
    (continuousOn_logPoint_right_in_strip hβ hβγ a hg).intervalIntegrable⟩

/-- Ray majorants and a uniform bound on the segment control the contour integral. -/
theorem norm_dunfordLogIntegral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {β a d M H : ℝ} (hβ : 0 ≤ β) (hd : 0 < d) (hM : 0 ≤ M)
    (hRay : ∀ y : ℝ, y = β ∨ y = -β → ∀ x ∈ Ioi a,
      ‖g (logPoint x y)‖ ≤ M * Real.exp (-d * Real.exp x))
    (hArc : ∀ y ∈ uIcc (-β) β, ‖g (logPoint a y)‖ ≤ H) :
    ‖dunfordLogIntegral g β a‖ ≤
      2 * (M * (Real.exp (-(d * Real.exp a)) / (d * Real.exp a))) + (2 * β) * H := by
  have hI {y : ℝ} (hy : y = β ∨ y = -β) :
      ‖∫ x in Ioi a, g (logPoint x y)‖ ≤ M * (Real.exp (-(d * Real.exp a)) / (d * Real.exp a)) := by
    rw [← integral_logRayBound hd a, ← integral_const_mul]
    exact norm_integral_le_of_norm_le ((integrableOn_logRayBound hd a).const_mul M)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun x hx ↦
        (hRay y hy x hx).trans (mul_le_mul_of_nonneg_left (exp_neg_exp_le_logRayBound hd) hM)))
  have hV : ‖Complex.I • (∫ y in -β..β, g (logPoint a y))‖ ≤ 2 * β * H := by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun y hy ↦ hArc y (uIoc_subset_uIcc hy))).trans_eq ?_
    rw [sub_neg_eq_add, abs_of_nonneg (add_nonneg hβ hβ), ← two_mul, mul_comm]
  unfold dunfordLogIntegral
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (by
      rw [two_mul]
      exact add_le_add (hI (Or.inl rfl)) (hI (Or.inr rfl)))) hV)

end CKMA.DunfordContour
