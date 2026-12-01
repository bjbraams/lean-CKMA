/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Fourier.NonuniformSampling.Kadec
public import CKMA.Analysis.Fourier.Sampling.Band
public import CKMA.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonuniform band sampling

Normalized frequency-interval exponentials give Kadec's one-quarter perturbation
criterion and its sharpness. Uniformly separated sample families have lower and upper
Beurling densities defined by interval counts. Stable sampling and bounded L²
interpolation of inverse-integral bandlimited representatives obey Landau's necessary
density bounds at bandwidth `[-B,B]`.

Sources: GAPS 29.61 and 29.62.

## Main definitions

* `CKMA.samplingExponential`: normalized exponential `(2B)⁻¹/² exp(-2πi λ ξ)` on `[-B, B]`.
* `CKMA.IsUniformlySeparatedSamples`: positive minimum separation between distinct sample points.
* `CKMA.sampleCount`, `CKMA.lowerSampleDensity`, `CKMA.upperSampleDensity`: sample counting and
  lower/upper uniform Beurling densities.
* `CKMA.HasFrequencyBand`: spectral support inside `[-B, B]`.
* `CKMA.IsStableBandSampling`, `CKMA.IsStableBandInterpolation`: stable sampling and interpolation
  predicates for bandlimited functions.

## Main results

* `CKMA.kadec_oneQuarter`: Kadec's `1/4` perturbation theorem for exponential Riesz bases
  (**29.61**).
* `CKMA.kadec_oneQuarter_sharp`: sharpness of the `1/4` threshold in Kadec's theorem.
* `CKMA.landau_sampling_density`, `CKMA.landau_interpolation_density`: Landau's necessary Beurling
  density bounds for stable sampling and interpolation (**29.62**).
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

section KadecSharpness

open Set
open scoped Real ComplexConjugate

/-- The power of cosine used on the symmetric frequency interval. -/
private def kadecCosPower (r x : ℝ) : ℝ := Real.cos (π * x) ^ r

/-- Cosine is positive in the interior of the frequency interval. -/
private theorem cos_kadec_pos {x : ℝ} (hx : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    0 < Real.cos (π * x) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos, hx.1, hx.2]

/-- A real power of cosine is measurable, including at its zeros. -/
private theorem kadecCosPower_measurable (r : ℝ) : Measurable (kadecCosPower r) := by
  have h : Measurable (fun x : ℝ ↦ x ^ r) :=
    measurable_of_continuousOn_compl_singleton 0
      (continuousOn_id.rpow_const fun _ hx ↦ Or.inl hx)
  exact h.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable

/-- Nonnegative powers of cosine are continuous. -/
private theorem kadecCosPower_continuous {r : ℝ} (hr : 0 ≤ r) :
    Continuous (kadecCosPower r) :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).rpow_const fun _ ↦ Or.inr hr

/-- Powers of cosine are even. -/
private theorem kadecCosPower_neg (r x : ℝ) : kadecCosPower r (-x) = kadecCosPower r x := by
  simp [kadecCosPower]

/-- A nonzero power of cosine vanishes at the right endpoint by the real power convention. -/
private theorem kadecCosPower_half (r : ℝ) (hr : r ≠ 0) : kadecCosPower r (1 / 2) = 0 := by
  rw [kadecCosPower, mul_one_div, Real.cos_pi_div_two, Real.zero_rpow hr]

/-- Cosine powers of exponent above minus one are integrable through the endpoints. -/
private theorem kadecCosPower_intervalIntegrable {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (kadecCosPower r) volume (-1 / 2) (1 / 2) := by
  by_cases h : 0 ≤ r
  · exact (kadecCosPower_continuous h).intervalIntegrable _ _
  have hr' : r < 0 := lt_of_not_ge h
  have href : IntervalIntegrable (fun x : ℝ ↦ (1 / 2 - x) ^ r) volume 0 (1 / 2) := by
    have hl := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2)
      hr).comp_sub_left (1 / 2)
    convert hl.symm using 1 <;> norm_num
  have hab : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hright : IntervalIntegrable (kadecCosPower r) volume 0 (1 / 2) := by
    apply href.mono_fun' (kadecCosPower_measurable r).aestronglyMeasurable
    rw [uIoc_of_le hab]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun x hx ↦ ?_)
    dsimp only
    rcases eq_or_lt_of_le hx.2 with hx' | hx'
    · subst x
      rw [kadecCosPower_half r hr'.ne, norm_zero, sub_self, Real.zero_rpow hr'.ne]
    · have hl : (1 / 2 : ℝ) - x ≤ Real.cos (π * x) := by
        have hsin : 1 - 2 * x ≤ Real.sin (π / 2 * (1 - 2 * x)) :=
          Real.le_sin_mul (by linarith) (by linarith [hx.1])
        have heq : π / 2 * (1 - 2 * x) = π / 2 - π * x := by ring
        rw [heq, Real.sin_pi_div_two_sub] at hsin
        linarith
      have hpos : 0 < (1 / 2 : ℝ) - x := sub_pos.mpr hx'
      rw [kadecCosPower, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hpos.le.trans hl) _)]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hl hr'.le
  have hleft : IntervalIntegrable (kadecCosPower r) volume (-1 / 2) 0 := by
    have hneg := IntervalIntegrable.iff_comp_neg (f := kadecCosPower r)
      (a := 0) (b := 1 / 2)
    simpa only [kadecCosPower_neg, neg_zero, neg_div] using (hneg.mp hright).symm
  exact hleft.trans hright

/-- The positive-frequency exponential used in the conjugated sampling coefficient. -/
private def kadecExponential (b x : ℝ) : ℂ := Complex.exp ((2 * π * b * x : ℝ) * Complex.I)

/-- The frequency exponential is continuous in its argument. -/
private theorem kadecExponential_continuous (b : ℝ) : Continuous (kadecExponential b) := by
  unfold kadecExponential
  fun_prop

/-- The frequency exponential has unit modulus. -/
private theorem kadecExponential_norm (b x : ℝ) : ‖kadecExponential b x‖ = 1 := by
  simp [kadecExponential, Complex.norm_exp_mul_I]

/-- The derivative scales the frequency exponential by its complex angular frequency. -/
private theorem kadecExponential_hasDerivAt (b x : ℝ) :
    HasDerivAt (kadecExponential b) (((2 * π * b : ℝ) : ℂ) * Complex.I * kadecExponential b x) x := by
  have h : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hphase : HasDerivAt
      (fun y : ℝ ↦ ((2 * π * b * y : ℝ) : ℂ) * Complex.I)
      (((2 * π * b : ℝ) : ℂ) * Complex.I) x := by
    convert (h.const_mul ((2 * π * b : ℝ) : ℂ)).mul_const Complex.I using 1
    · ext y
      rw [Complex.ofReal_mul]
    · rw [mul_one]
  convert hphase.cexp using 1
  · rfl
  · exact mul_comm _ _

/-- The derivative in the open interval is a sine times a lower cosine power. -/
private theorem kadecCosPower_hasDerivAt (r : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt (kadecCosPower r) (-π * r * (Real.sin (π * x) * kadecCosPower (r - 1) x)) x := by
  have harg : HasDerivAt (fun y : ℝ ↦ π * y) π x := by
    convert (hasDerivAt_id x).const_mul π using 1
    · rfl
    · rw [mul_one]
  have hcos : HasDerivAt (fun y ↦ Real.cos (π * y)) (-Real.sin (π * x) * π) x :=
    (Real.hasDerivAt_cos (π * x)).comp x harg
  convert hcos.rpow_const (p := r) (Or.inl (cos_kadec_pos hx).ne') using 1
  · rfl
  · unfold kadecCosPower
    ring

/-- Adding frequencies corresponds to multiplying the exponentials. -/
private theorem kadecExponential_add (b c x : ℝ) :
    kadecExponential (b + c) x = kadecExponential b x * kadecExponential c x := by
  unfold kadecExponential
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  have heq : 2 * π * (b + c) * x = 2 * π * b * x + 2 * π * c * x := by ring
  rw [heq]

/-- Opposite frequency exponentials multiply to one. -/
private theorem kadecExponential_neg_mul (b x : ℝ) :
    kadecExponential (-b) x * kadecExponential b x = 1 := by
  rw [← kadecExponential_add, neg_add_cancel]
  simp [kadecExponential]

/-- Multiplying the half-shifted exponential by sine or cosine produces adjacent frequencies. -/
private theorem kadec_halfAngle_integrand (b x : ℝ) :
    (Real.cos (π * x) : ℂ) * kadecExponential (b + 1 / 2) x =
      (kadecExponential b x + kadecExponential (b + 1) x) / 2 ∧
    (Real.sin (π * x) : ℂ) * kadecExponential (b + 1 / 2) x =
      (kadecExponential b x - kadecExponential (b + 1) x) * Complex.I / 2 := by
  have hpos : Complex.exp ((π * x : ℝ) * Complex.I) = kadecExponential (1 / 2) x := by
    unfold kadecExponential
    have heq : 2 * π * (1 / 2) * x = π * x := by ring
    rw [heq]
  have hneg : Complex.exp (((-(π * x) : ℝ) : ℂ) * Complex.I) =
      kadecExponential (- (1 / 2)) x := by
    unfold kadecExponential
    have heq : 2 * π * (-(1 / 2)) * x = -(π * x) := by ring
    rw [heq]
  have h1 : kadecExponential (1 / 2) x * kadecExponential (1 / 2) x = kadecExponential 1 x := by
    rw [← kadecExponential_add]
    norm_num
  have h2 := kadecExponential_neg_mul (1 / 2) x
  have hcos : 2 * (Real.cos (π * x) : ℂ) = kadecExponential (1 / 2) x +
      kadecExponential (-(1 / 2)) x := by
    rw [Complex.ofReal_cos, Complex.two_cos, ← Complex.ofReal_neg, hpos, hneg]
  have hsin : 2 * (Real.sin (π * x) : ℂ) =
      (kadecExponential (-(1 / 2)) x - kadecExponential (1 / 2) x) * Complex.I := by
    rw [Complex.ofReal_sin, Complex.two_sin, ← Complex.ofReal_neg, hpos, hneg]
  constructor
  · apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
    calc
      _ = (2 * (Real.cos (π * x) : ℂ)) * kadecExponential (b + 1 / 2) x := by ring
      _ = _ := by
        rw [hcos, kadecExponential_add b (1 / 2), kadecExponential_add b 1]
        linear_combination kadecExponential b x * (h1 + h2)
  · apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
    calc
      _ = (2 * (Real.sin (π * x) : ℂ)) * kadecExponential (b + 1 / 2) x := by ring
      _ = _ := by
        rw [hsin, kadecExponential_add b (1 / 2), kadecExponential_add b 1]
        linear_combination (kadecExponential b x * Complex.I) * (h2 - h1)

/-- The oscillatory integrand for a cosine power and a real frequency. -/
private def kadecPowerWave (r b x : ℝ) : ℂ :=
  (kadecCosPower r x : ℂ) * kadecExponential b x

/-- The Fourier integral of the cosine power on the frequency interval. -/
private def kadecCosIntegral (r b : ℝ) : ℂ :=
  ∫ x in (-1 / 2 : ℝ)..(1 / 2), kadecPowerWave r b x

/-- An exponential factor preserves integrability of the cosine power. -/
private theorem kadecPowerWave_intervalIntegrable {r : ℝ} (hr : -1 < r) (b : ℝ) :
    IntervalIntegrable (kadecPowerWave r b) volume (-1 / 2) (1 / 2) := by
  apply (kadecCosPower_intervalIntegrable hr).mono_fun
  · have hcast : Measurable (fun x ↦ (kadecCosPower r x : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (kadecCosPower_measurable r)
    exact (hcast.mul (kadecExponential_continuous b).measurable).aestronglyMeasurable
  · exact .of_forall fun x ↦ by
      simp [kadecPowerWave, kadecExponential_norm]

/-- For a nonnegative power the oscillatory integrand is continuous. -/
private theorem kadecPowerWave_continuous {r : ℝ} (hr : 0 ≤ r) (b : ℝ) :
    Continuous (kadecPowerWave r b) :=
  (Complex.continuous_ofReal.comp (kadecCosPower_continuous hr)).mul
    (kadecExponential_continuous b)

/-- Both boundary values of the cosine power wave vanish at nonzero exponent. -/
private theorem kadecPowerWave_endpoint (r b : ℝ) (hr : r ≠ 0) :
    kadecPowerWave r b (1 / 2) = 0 ∧ kadecPowerWave r b (-1 / 2) = 0 := by
  have h : kadecCosPower r (-1 / 2) = 0 := by
    rw [neg_div, kadecCosPower_neg, kadecCosPower_half r hr]
  simp only [kadecPowerWave, kadecCosPower_half r hr, h, Complex.ofReal_zero, zero_mul, and_self]

/-- Increasing the exponent by one multiplies by the cosine on the open interval. -/
private theorem kadecCosPower_add_one {x : ℝ} (hx : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) (r : ℝ) :
    kadecCosPower (r + 1) x = kadecCosPower r x * Real.cos (π * x) := by
  unfold kadecCosPower
  rw [Real.rpow_add (cos_kadec_pos hx), Real.rpow_one]

/-- Integration of the derivative of the next cosine power gives an adjacent-frequency identity. -/
private theorem kadecCosIntegral_recurrence {r : ℝ} (hr : 0 < r) (b : ℝ) :
    (((b - r / 2 : ℝ) : ℂ) * (π : ℂ) * Complex.I) * kadecCosIntegral r b +
      (((b + 1 + r / 2 : ℝ) : ℂ) * (π : ℂ) * Complex.I) * kadecCosIntegral r (b + 1) = 0 := by
  let A := ((b - r / 2 : ℝ) : ℂ) * (π : ℂ) * Complex.I
  let B := ((b + 1 + r / 2 : ℝ) : ℂ) * (π : ℂ) * Complex.I
  let f := kadecPowerWave (r + 1) (b + 1 / 2)
  have hderiv x (hx : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
      HasDerivAt f (A * kadecPowerWave r b x + B * kadecPowerWave r (b + 1) x) x := by
    have h := ((kadecCosPower_hasDerivAt (r + 1) hx).ofReal_comp).mul
      (kadecExponential_hasDerivAt (b + 1 / 2) x)
    convert h using 1
    · rfl
    · dsimp only [kadecPowerWave, A, B]
      rw [kadecCosPower_add_one hx, add_sub_cancel_right]
      obtain ⟨hcos, hsin⟩ := kadec_halfAngle_integrand b x
      symm
      calc
        _ = -(π : ℂ) * ((r + 1 : ℝ) : ℂ) * (kadecCosPower r x : ℂ) *
              ((Real.sin (π * x) : ℂ) * kadecExponential (b + 1 / 2) x) +
            ((2 * π * (b + 1 / 2) : ℝ) : ℂ) * Complex.I * (kadecCosPower r x : ℂ) *
              ((Real.cos (π * x) : ℂ) * kadecExponential (b + 1 / 2) x) := by push_cast; ring
        _ = _ := by
          rw [hcos, hsin]
          push_cast
          ring
  have hf₀ : f (1 / 2) = 0 ∧ f (-1 / 2) = 0 := kadecPowerWave_endpoint _ _ (by positivity)
  have hA := (kadecPowerWave_intervalIntegrable (by linarith : -1 < r) b).const_mul A
  have hB := (kadecPowerWave_intervalIntegrable (by linarith : -1 < r) (b + 1)).const_mul B
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    (kadecPowerWave_continuous (by positivity) _).continuousOn hderiv (hA.add hB)
  dsimp only [f] at hf₀
  rw [hf₀.1, hf₀.2, sub_zero, intervalIntegral.integral_add hA hB,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at heq
  exact heq


/-- The cosine power integral vanishes at positive integral shifts of half the exponent. -/
private theorem kadecCosIntegral_zero {r : ℝ} (hr : 0 < r) (n : ℕ) :
    kadecCosIntegral r (r / 2 + (n : ℝ) + 1) = 0 := by
  have hsucc {b : ℝ} (hb : 0 ≤ b) (h : b = r / 2 ∨ kadecCosIntegral r b = 0) :
      kadecCosIntegral r (b + 1) = 0 := by
    have hB : (((b + 1 + r / 2 : ℝ) : ℂ) * (π : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by exact_mod_cast (show 0 < b + 1 + r / 2 by linarith).ne')
        (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have heq := kadecCosIntegral_recurrence hr b
    have hzero : (((b - r / 2 : ℝ) : ℂ) * (π : ℂ) * Complex.I) * kadecCosIntegral r b = 0 := by
      rcases h with h | h
      · simp [h]
      · rw [h, mul_zero]
    rw [hzero, zero_add] at heq
    exact (mul_eq_zero.mp heq).resolve_left hB
  induction n with
  | zero => simpa only [Nat.cast_zero, add_zero] using hsucc (by positivity : 0 ≤ r / 2) (Or.inl rfl)
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact hsucc (by positivity) (Or.inr ih)

/-- The real-valued odd test function, represented in the complex Hilbert space. -/
private def kadecOddTest (r x : ℝ) : ℂ :=
  ((Real.sin (π * x) * kadecCosPower (r - 1) x : ℝ) : ℂ)

/-- The exponential-modulated odd test function. -/
private def kadecOddWave (r b x : ℝ) : ℂ :=
  kadecOddTest r x * kadecExponential b x

/-- The Fourier integral of the odd test function. -/
private def kadecOddIntegral (r b : ℝ) : ℂ :=
  ∫ x in (-1 / 2 : ℝ)..(1 / 2), kadecOddWave r b x

/-- The odd test function is measurable. -/
private theorem kadecOddTest_measurable (r : ℝ) : Measurable (kadecOddTest r) :=
  Complex.continuous_ofReal.measurable.comp
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.mul
      (kadecCosPower_measurable (r - 1)))

/-- Positive base exponent makes the modulated odd test function integrable. -/
private theorem kadecOddWave_intervalIntegrable {r : ℝ} (hr : 0 < r) (b : ℝ) :
    IntervalIntegrable (kadecOddWave r b) volume (-1 / 2) (1 / 2) := by
  apply (kadecCosPower_intervalIntegrable (by linarith : -1 < r - 1)).mono_fun
  · have h : Measurable (kadecOddWave r b) :=
      (kadecOddTest_measurable r).mul (kadecExponential_continuous b).measurable
    exact h.aestronglyMeasurable
  · refine .of_forall fun x ↦ ?_
    simp only [kadecOddWave, kadecOddTest, norm_mul, kadecExponential_norm, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
      ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)

/-- The odd integral vanishes at zero frequency and at each zero of the cosine power integral. -/
private theorem kadecOddIntegral_zero {r b : ℝ} (hr : 0 < r)
    (hb : b = 0 ∨ kadecCosIntegral r b = 0) : kadecOddIntegral r b = 0 := by
  let A : ℂ := (-π * r : ℝ)
  let B : ℂ := ((2 * π * b : ℝ) : ℂ) * Complex.I
  have hderiv x (hx : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
      HasDerivAt (kadecPowerWave r b)
        (A * kadecOddWave r b x + B * kadecPowerWave r b x) x := by
    convert ((kadecCosPower_hasDerivAt r hx).ofReal_comp).mul
      (kadecExponential_hasDerivAt b x) using 1
    · rfl
    · dsimp only [A, B, kadecOddWave, kadecOddTest, kadecPowerWave]
      push_cast
      ring
  have hA := (kadecOddWave_intervalIntegrable hr b).const_mul A
  have hB := (kadecPowerWave_intervalIntegrable (by linarith : -1 < r) b).const_mul B
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    (kadecPowerWave_continuous hr.le b).continuousOn hderiv (hA.add hB)
  obtain ⟨hp, hm⟩ := kadecPowerWave_endpoint r b hr.ne'
  rw [hp, hm, sub_zero, intervalIntegral.integral_add hA hB,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at heq
  have hz : B * kadecCosIntegral r b = 0 := by
    rcases hb with rfl | hb
    · simp [B]
    · rw [hb, mul_zero]
  have heq' : A * kadecOddIntegral r b + B * kadecCosIntegral r b = 0 := heq
  rw [hz, add_zero] at heq'
  have hA0 : A ≠ 0 := by
    dsimp only [A]
    exact_mod_cast mul_ne_zero (neg_ne_zero.mpr Real.pi_ne_zero) hr.ne'
  exact (mul_eq_zero.mp heq').resolve_left hA0

/-- Negating the variable negates the frequency. -/
private theorem kadecExponential_neg_right (b x : ℝ) :
    kadecExponential b (-x) = kadecExponential (-b) x := by
  have heq : 2 * π * b * (-x) = 2 * π * (-b) * x := by ring
  rw [kadecExponential, kadecExponential, heq]

/-- The integral of the odd test changes sign under negation of frequency. -/
private theorem kadecOddIntegral_neg (r b : ℝ) :
    kadecOddIntegral r (-b) = -kadecOddIntegral r b := by
  have heq (x : ℝ) : kadecOddWave r b (-x) = -kadecOddWave r (-b) x := by
    simp [kadecOddWave, kadecOddTest, kadecExponential_neg_right, kadecCosPower_neg]
  have hi := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := 1 / 2)
    (f := kadecOddWave r b)
  simp only [heq, intervalIntegral.integral_neg, neg_div, neg_neg] at hi
  simpa only [kadecOddIntegral, neg_div] using neg_eq_iff_eq_neg.mp hi


local notation "bandMeasure" => (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2)))

/-- The odd test is square integrable when the base exponent exceeds one half. -/
private theorem kadecOddTest_memLp {r : ℝ} (hr : 1 / 2 < r) :
    MemLp (kadecOddTest r) 2 bandMeasure := by
  refine (memLp_two_iff_integrable_sq_norm (kadecOddTest_measurable r).aestronglyMeasurable).2 ?_
  have hint : Integrable (kadecCosPower (2 * (r - 1))) bandMeasure :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1
      (kadecCosPower_intervalIntegrable (by linarith))
  have hmeas : Measurable (fun x ↦ ‖kadecOddTest r x‖ ^ 2) :=
    (kadecOddTest_measurable r).norm.pow_const 2
  refine hint.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
  have hcos : 0 ≤ Real.cos (π * x) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Real.pi_pos, hx.1, hx.2]
  have hP : 0 ≤ kadecCosPower (r - 1) x := Real.rpow_nonneg hcos _
  have hnorm : ‖kadecOddTest r x‖ ≤ kadecCosPower (r - 1) x := by
    simp only [kadecOddTest, Complex.norm_real, norm_mul, Real.norm_eq_abs, abs_of_nonneg hP]
    exact mul_le_of_le_one_left hP (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
  have hpow : kadecCosPower (r - 1) x ^ 2 = kadecCosPower (2 * (r - 1)) x := by
    unfold kadecCosPower
    rw [mul_comm 2, Real.rpow_mul hcos, Real.rpow_two]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖kadecOddTest r x‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq hpow

/-- The odd test is positive on the open right half-interval and has nonzero square norm. -/
private theorem kadecOddTest_toLp_ne_zero {r : ℝ} (hr : 1 / 2 < r) :
    (kadecOddTest_memLp hr).toLp (kadecOddTest r) ≠ 0 := by
  intro h
  have heq := (kadecOddTest_memLp hr).coeFn_toLp
  rw [h] at heq
  have hzero : kadecOddTest r =ᵐ[bandMeasure] (0 : ℝ → ℂ) := heq.symm.trans (Lp.coeFn_zero ℂ 2 bandMeasure)
  have hpos (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)) : kadecOddTest r x ≠ 0 := by
    have hs : 0 < Real.sin (π * x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
        (by nlinarith [Real.pi_pos, hx.2])
    have hc : 0 < Real.cos (π * x) := cos_kadec_pos ⟨by linarith [hx.1], hx.2⟩
    dsimp only [kadecOddTest, kadecCosPower]
    exact_mod_cast (mul_pos hs (Real.rpow_pos_of_pos hc (r - 1))).ne'
  have hnull : bandMeasure (Set.Ioo (0 : ℝ) (1 / 2)) = 0 :=
    measure_mono_null (fun x hx ↦ hpos x hx) (ae_iff.mp hzero)
  have hsub : Set.Ioo (0 : ℝ) (1 / 2) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    fun _ hx ↦ ⟨by linarith [hx.1], hx.2.le⟩
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
    at hnull
  norm_num at hnull

/-- At bandwidth one half the conjugated sampling atom is the positive-frequency exponential. -/
private theorem conj_samplingExponential_half (b x : ℝ) :
    conj (samplingExponential (1 / 2) b x) = kadecExponential b x := by
  rw [samplingExponential_def, kadecExponential]
  norm_num [← Complex.exp_conj]
  congr 1
  simp only [map_ofNat]
  ring

/-- The sampling coefficient of the odd test is its Fourier integral. -/
private theorem kadec_coefficient_eq (r b : ℝ) :
    (∫ x, conj (samplingExponential (1 / 2) b x) * kadecOddTest r x ∂bandMeasure) =
      kadecOddIntegral r b := by
  rw [kadecOddIntegral, intervalIntegral.integral_of_le (by norm_num)]
  simp only [conj_samplingExponential_half, kadecOddWave,
    integral_Icc_eq_integral_Ioc, mul_comm]

/-- Sharpness of Kadec's threshold: for every `c > 1/4` an outward perturbation with
`|λₖ - k| < c` has a nonzero square-integrable function orthogonal to every exponential. -/
theorem kadec_oneQuarter_sharp {c : ℝ} (hc : 1 / 4 < c) :
    ∃ samples : ℤ → ℝ, (∀ k : ℤ, |samples k - k| < c) ∧
      ¬ IsL2RieszBasis (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2)))
        (fun k ↦ samplingExponential (1 / 2) (samples k)) := by
  let δ := (1 / 4 + min c (1 / 2)) / 2
  have hm : 1 / 4 < min c (1 / 2) := lt_min hc (by norm_num)
  have hδ : 1 / 4 < δ := by dsimp only [δ]; linarith
  have hδc : δ < c := by
    dsimp only [δ]
    linarith [min_le_left c (1 / 2)]
  let r := 2 * δ
  have hr : 1 / 2 < r := by dsimp only [r]; linarith
  have hr0 : 0 < r := by linarith
  let samples (k : ℤ) := if 0 < k then (k : ℝ) + δ else if k < 0 then (k : ℝ) - δ else 0
  refine ⟨samples, ?_, ?_⟩
  · intro k
    dsimp only [samples]
    split_ifs with hk hk
    · simpa only [add_sub_cancel_left, abs_of_pos (by linarith : 0 < δ)] using hδc
    · simpa only [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith : 0 < δ)] using hδc
    · have h : k = 0 := by omega
      simp [h, lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hc]
  have hpositive (k : ℤ) (hk : 0 < k) : kadecOddIntegral r (samples k) = 0 := by
    let n := (k - 1).toNat
    have hn : k = (n : ℤ) + 1 := by dsimp only [n]; omega
    have hcast : (k : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hn
    have hsam : samples k = r / 2 + (n : ℝ) + 1 := by
      simp only [samples, hk, ite_true, hcast, r]
      ring
    rw [hsam]
    exact kadecOddIntegral_zero hr0 (Or.inr (kadecCosIntegral_zero hr0 n))
  have hall (k : ℤ) : kadecOddIntegral r (samples k) = 0 := by
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hneg : samples k = -samples (-k) := by
        have hp : 0 < -k := neg_pos.mpr hk
        simp only [samples, hk, not_lt.mpr hk.le, hp, ite_true, ite_false, Int.cast_neg]
        ring
      rw [hneg, kadecOddIntegral_neg, hpositive (-k) (neg_pos.mpr hk), neg_zero]
    · exact kadecOddIntegral_zero hr0 (Or.inl (by simp [samples]))
    · exact hpositive k hk
  intro h
  apply kadecOddTest_toLp_ne_zero hr
  apply h.isL2CompleteFamily
  intro k
  calc
    _ = ∫ x, conj (samplingExponential (1 / 2) (samples k) x) * kadecOddTest r x ∂bandMeasure := by
      apply integral_congr_ae
      filter_upwards [(kadecOddTest_memLp hr).coeFn_toLp] with x hx
      rw [hx]
    _ = 0 := (kadec_coefficient_eq r (samples k)).trans (hall k)

end KadecSharpness

/-- Uniform separation of a sample family; it also implies that the indexing is injective. -/
@[expose]
def IsUniformlySeparatedSamples {ι : Type*} (samples : ι → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → δ ≤ dist (samples i) (samples j)

/-- Unfolding uniform separation. -/
theorem isUniformlySeparatedSamples_iff {ι : Type*} {samples : ι → ℝ} :
    IsUniformlySeparatedSamples samples ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → δ ≤ dist (samples i) (samples j) := Iff.rfl

/-- A uniformly separated sample family is injective. -/
theorem IsUniformlySeparatedSamples.injective {ι : Type*} {samples : ι → ℝ}
    (h : IsUniformlySeparatedSamples samples) : Function.Injective samples := by
  obtain ⟨δ, hδ, hsep⟩ := h
  intro i j hij
  by_contra hne
  have := hsep i j hne
  rw [hij, dist_self] at this
  exact (lt_irrefl _ (hδ.trans_le this))

/-- Sample counting on a closed interval. Under uniform separation this cardinal is finite.
Outside the locally finite regime, `Set.ncard` assigns zero to infinite sets. -/
@[expose]
def sampleCount {ι : Type*} (samples : ι → ℝ) (x R : ℝ) : ℕ :=
  (Set.range samples ∩ Set.Icc x (x + R)).ncard

/-- Unfolding the sample count. -/
theorem sampleCount_def {ι : Type*} (samples : ι → ℝ) (x R : ℝ) :
    sampleCount samples x R = (Set.range samples ∩ Set.Icc x (x + R)).ncard := rfl

/-- Lower uniform Beurling density for locally finite sample sets.
The Landau targets impose uniform separation. -/
@[expose]
def lowerSampleDensity {ι : Type*} (samples : ι → ℝ) : ℝ≥0∞ :=
  liminf (fun R : ℝ ↦ ⨅ x : ℝ, ENNReal.ofReal (sampleCount samples x R / R)) atTop

/-- Unfolding the lower density. -/
theorem lowerSampleDensity_def {ι : Type*} (samples : ι → ℝ) :
    lowerSampleDensity samples =
      liminf (fun R : ℝ ↦ ⨅ x : ℝ, ENNReal.ofReal (sampleCount samples x R / R)) atTop := rfl

/-- Upper uniform Beurling density for locally finite sample sets. -/
@[expose]
def upperSampleDensity {ι : Type*} (samples : ι → ℝ) : ℝ≥0∞ :=
  limsup (fun R : ℝ ↦ ⨆ x : ℝ, ENNReal.ofReal (sampleCount samples x R / R)) atTop

/-- Unfolding the upper density. -/
theorem upperSampleDensity_def {ι : Type*} (samples : ι → ℝ) :
    upperSampleDensity samples =
      limsup (fun R : ℝ ↦ ⨆ x : ℝ, ENNReal.ofReal (sampleCount samples x R / R)) atTop := rfl

/-- Spectral support in the band [-B,B], interpreted almost everywhere. -/
@[expose]
def HasFrequencyBand (B : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ᵐ ξ ∂volume, ξ ∉ Set.Icc (-B) B → u ξ = 0

/-- Unfolding the band condition. -/
theorem hasFrequencyBand_iff {B : ℝ} {u : Lp ℂ 2 (volume : Measure ℝ)} :
    HasFrequencyBand B u ↔ ∀ᵐ ξ ∂volume, ξ ∉ Set.Icc (-B) B → u ξ = 0 := Iff.rfl

/-- The band condition is monotone in the bandwidth. -/
theorem HasFrequencyBand.mono {B B' : ℝ} {u : Lp ℂ 2 (volume : Measure ℝ)}
    (h : HasFrequencyBand B u) (hB : B ≤ B') : HasFrequencyBand B' u := by
  filter_upwards [h] with ξ hξ hξ'
  exact hξ fun hm ↦ hξ' ⟨(neg_le_neg hB).trans hm.1, hm.2.trans hB⟩

/-- Stable sampling for all inverse-integral bandlimited representatives. -/
@[expose]
def IsStableBandSampling {ι : Type*} (B : ℝ) (samples : ι → ℝ) : Prop :=
  ∃ A C : ℝ, 0 < A ∧ A ≤ C ∧ ∀ u : Lp ℂ 2 (volume : Measure ℝ),
    HasFrequencyBand B u →
    ENNReal.ofReal (A * ‖u‖ ^ 2) ≤
      (∑' i, ENNReal.ofReal (‖bandlimitedRepresentative B u (samples i)‖ ^ 2)) ∧
    (∑' i, ENNReal.ofReal (‖bandlimitedRepresentative B u (samples i)‖ ^ 2)) ≤
      ENNReal.ofReal (C * ‖u‖ ^ 2)

/-- Unfolding stable sampling. -/
theorem isStableBandSampling_iff {ι : Type*} {B : ℝ} {samples : ι → ℝ} :
    IsStableBandSampling B samples ↔ ∃ A C : ℝ, 0 < A ∧ A ≤ C ∧
      ∀ u : Lp ℂ 2 (volume : Measure ℝ), HasFrequencyBand B u →
        ENNReal.ofReal (A * ‖u‖ ^ 2) ≤
          (∑' i, ENNReal.ofReal (‖bandlimitedRepresentative B u (samples i)‖ ^ 2)) ∧
        (∑' i, ENNReal.ofReal (‖bandlimitedRepresentative B u (samples i)‖ ^ 2)) ≤
          ENNReal.ofReal (C * ‖u‖ ^ 2) := Iff.rfl

/-- Stable interpolation means bounded solvability for all l2 data. -/
@[expose]
def IsStableBandInterpolation {ι : Type*} (B : ℝ) (samples : ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ c : lp (fun _ : ι ↦ ℂ) 2,
    ∃ u : Lp ℂ 2 (volume : Measure ℝ), HasFrequencyBand B u ∧
      (∀ i, bandlimitedRepresentative B u (samples i) = c i) ∧ ‖u‖ ≤ C * ‖c‖

/-- Unfolding stable interpolation. -/
theorem isStableBandInterpolation_iff {ι : Type*} {B : ℝ} {samples : ι → ℝ} :
    IsStableBandInterpolation B samples ↔ ∃ C : ℝ, 0 < C ∧ ∀ c : lp (fun _ : ι ↦ ℂ) 2,
      ∃ u : Lp ℂ 2 (volume : Measure ℝ), HasFrequencyBand B u ∧
        (∀ i, bandlimitedRepresentative B u (samples i) = c i) ∧ ‖u‖ ≤ C * ‖c‖ := Iff.rfl

/-- **29.62**: a uniformly separated stable sampling family for the band `[-B, B]` has lower
Beurling density at least `2B` (Landau). -/
theorem landau_sampling_density {ι : Type*} {B : ℝ} (hB : 0 < B) (samples : ι → ℝ)
    (hs : IsUniformlySeparatedSamples samples) (hf : IsStableBandSampling B samples) :
    ENNReal.ofReal (2 * B) ≤ lowerSampleDensity samples := by
  sorry

/-- A uniformly separated stable interpolation family for the band `[-B, B]` has upper Beurling
density at most `2B` (Landau). -/
theorem landau_interpolation_density {ι : Type*} {B : ℝ} (hB : 0 < B) (samples : ι → ℝ)
    (hs : IsUniformlySeparatedSamples samples) (hf : IsStableBandInterpolation B samples) :
    upperSampleDensity samples ≤ ENNReal.ofReal (2 * B) := by
  sorry

end CKMA
