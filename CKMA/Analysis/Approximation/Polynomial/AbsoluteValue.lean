/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Approximation.Polynomial.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Polynomial approximation of absolute value

The upper bound truncates the Fourier series of the periodic function `|sin x|`.
Every cosine term becomes a polynomial in `sin x` by Chebyshev composition.
The explicit Fourier coefficients give a telescoping bound on the omitted tail.

For the lower bound a modulated Fejér kernel supplies a uniform-norm test. Its
frequencies annihilate the even part of every polynomial of the prescribed degree.
Their pairings with `|sin x|` all have the same sign and add up to order `1 / n`.

## Main result

* `CKMA.absoluteValue_polynomial_approximation`: at positive degree bound `n`,
  the best uniform error of the absolute-value function is between `c / n` and
  `C / n` for absolute positive constants.
-/

public section

noncomputable section

namespace CKMA

open Filter MeasureTheory Polynomial Real Set Topology
open scoped BigOperators

/-- A real cosine of integer frequency for period π. -/
private def cosineMode (k : ℤ) (x : ℝ) : ℝ := cos ((2 * (k : ℝ)) * x)

/-- A real sine of integer frequency for period π. -/
private def sineMode (k : ℤ) (x : ℝ) : ℝ := sin ((2 * (k : ℝ)) * x)

/-- Each cosine mode is continuous. -/
private theorem continuous_cosineMode (k : ℤ) : Continuous (cosineMode k) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

/-- A cosine with nonzero integer frequency has zero integral over the half-period. -/
private theorem integral_cos_int_mul_pi {j : ℤ} (hj : j ≠ 0) :
    (∫ x in (0 : ℝ)..π, cos ((j : ℝ) * x)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left cos (Int.cast_ne_zero.mpr hj), integral_cos,
    mul_zero, sin_zero, sin_int_mul_pi, sub_zero, smul_zero]

/-- Each nonzero cosine mode integrates to zero over the period. -/
private theorem integral_cosineMode {k : ℤ} (hk : k ≠ 0) :
    (∫ x in (0 : ℝ)..π, cosineMode k x) = 0 := by
  simpa only [cosineMode, Int.cast_mul, Int.cast_ofNat] using
    integral_cos_int_mul_pi (mul_ne_zero (by norm_num : (2 : ℤ) ≠ 0) hk)

/-- The cosine of an odd integer multiple of π equals minus one. -/
private theorem cos_odd_mul_pi (k : ℤ) : cos (((1 + 2 * k : ℤ) : ℝ) * π) = -1 := by
  rw [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat,
    (by ring : (1 + 2 * (k : ℝ)) * π = (k : ℝ) * (2 * π) + π),
    cos_int_mul_two_pi_add_pi]

/-- The integral of a sine of odd integer frequency over the half-period. -/
private theorem integral_sin_odd_mul (k : ℤ) :
    (∫ x in (0 : ℝ)..π, sin (((1 + 2 * k : ℤ) : ℝ) * x)) =
      2 / (((1 + 2 * k : ℤ) : ℝ)) := by
  have hk : (1 + 2 * k : ℤ) ≠ 0 := by omega
  rw [intervalIntegral.integral_comp_mul_left sin (Int.cast_ne_zero.mpr hk), integral_sin,
    mul_zero, cos_zero, cos_odd_mul_pi, smul_eq_mul, div_eq_mul_inv]
  ring

/-- The integrals of sine against the cosine modes give rational coefficients. -/
private theorem integral_sin_mul_cosineMode (k : ℤ) :
    (∫ x in (0 : ℝ)..π, sin x * cosineMode k x) = 2 / (1 - 4 * (k : ℝ) ^ 2) := by
  have he (x : ℝ) : sin x * cosineMode k x =
      (2 : ℝ)⁻¹ * (sin (((1 + 2 * k : ℤ) : ℝ) * x) +
        sin (((1 + 2 * -k : ℤ) : ℝ) * x)) := by
    simp only [cosineMode, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat,
      Int.cast_neg]
    rw [show (1 + 2 * (k : ℝ)) * x = x + (2 * (k : ℝ)) * x by ring,
      show (1 + 2 * -(k : ℝ)) * x = x - (2 * (k : ℝ)) * x by ring, sin_add, sin_sub]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
    integral_sin_odd_mul, integral_sin_odd_mul]
  · have h₁ : (1 + 2 * k : ℤ) ≠ 0 := by omega
    have h₂ : (1 + 2 * -k : ℤ) ≠ 0 := by omega
    have h₁' : (1 + 2 * (k : ℝ)) ≠ 0 := by exact_mod_cast h₁
    have h₂' : (1 + 2 * -(k : ℝ)) ≠ 0 := by exact_mod_cast h₂
    simp only [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat, Int.cast_neg]
    have hprod : (1 + 2 * (k : ℝ)) * (1 + 2 * -(k : ℝ)) = 1 - 4 * (k : ℝ) ^ 2 := by ring
    rw [div_add_div _ _ h₁' h₂', ← mul_div_assoc, hprod]
    congr 1
    ring
  · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

/-- Sine is orthogonal to the sine modes of period π on the half-period. -/
private theorem integral_sin_mul_sineMode (k : ℤ) :
    (∫ x in (0 : ℝ)..π, sin x * sineMode k x) = 0 := by
  have he (x : ℝ) : sin x * sineMode k x =
      (2 : ℝ)⁻¹ * (cos (((1 + 2 * -k : ℤ) : ℝ) * x) -
        cos (((1 + 2 * k : ℤ) : ℝ) * x)) := by
    simp only [sineMode, Int.cast_add, Int.cast_neg, Int.cast_one, Int.cast_mul, Int.cast_ofNat]
    rw [show (1 + 2 * -(k : ℝ)) * x = x - (2 * (k : ℝ)) * x by ring,
      show (1 + 2 * (k : ℝ)) * x = x + (2 * (k : ℝ)) * x by ring, cos_sub, cos_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
    integral_cos_int_mul_pi (by omega), integral_cos_int_mul_pi (by omega), sub_self, mul_zero]
  · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

/-- Absolute sine is periodic with period π. -/
private theorem absSin_periodic :
    Function.Periodic (fun x : ℝ ↦ ((|sin x| : ℝ) : ℂ)) π := by
  intro x
  dsimp only
  rw [sin_add_pi, abs_neg]

/-- Absolute sine, viewed as a complex-valued continuous function on its period circle. -/
private def absSinCircle : C(AddCircle π, ℂ) where
  toFun := absSin_periodic.lift
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr (by
    -- The quotient function pulls back to the original periodic function.
    change Continuous (fun x : ℝ ↦ absSin_periodic.lift (x : AddCircle π))
    simp only [Function.Periodic.lift_coe]
    fun_prop)

/-- On the real line the circle function evaluates to absolute sine. -/
private theorem absSinCircle_apply_coe (x : ℝ) :
    absSinCircle (x : AddCircle π) = ((|sin x| : ℝ) : ℂ) :=
  absSin_periodic.lift_coe x

/-- The period-π Fourier character has angular frequency twice its index. -/
private theorem fourier_pi_coe (k : ℤ) (x : ℝ) :
    fourier k (x : AddCircle π) = Complex.exp
      (((2 * (k : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_intCast]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- The real Fourier coefficient of absolute sine at an integer index. -/
private def cuspCoeff (k : ℤ) : ℝ := 2 / (π * (1 - 4 * (k : ℝ) ^ 2))

/-- The period of the absolute-sine circle is positive. -/
private theorem piPosFact : Fact (0 < π) := ⟨pi_pos⟩

attribute [local instance] piPosFact

/-- The explicit Fourier coefficients of absolute sine on its period circle. -/
private theorem fourierCoeff_absSinCircle (k : ℤ) :
    fourierCoeff absSinCircle k = (cuspCoeff k : ℂ) := by
  let f (x : ℝ) := fourier (-k) (x : AddCircle π) * (sin x : ℂ)
  have hf : Continuous f :=
    (((fourier (-k) : C(AddCircle π, ℂ)).continuous.comp (AddCircle.continuous_mk' π))).mul
      (Complex.continuous_ofReal.comp Real.continuous_sin)
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  have hreplace : (∫ x in (0 : ℝ)..π, fourier (-k) (x : AddCircle π) •
      absSinCircle (x : AddCircle π)) = ∫ x in (0 : ℝ)..π, f x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le pi_pos.le] at hx
    rw [absSinCircle_apply_coe, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)]
    rfl
  rw [hreplace]
  apply Complex.ext
  · have hreal (x : ℝ) : (f x).re = sin x * cosineMode k x := by
      simp only [f, fourier_pi_coe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.exp_ofReal_mul_I_re, Int.cast_neg, cosineMode]
      rw [show (2 * -(k : ℝ) * x) = -(2 * k * x) by ring, cos_neg, mul_comm]
    have hI := Complex.reCLM.intervalIntegral_comp_comm
      (hf.intervalIntegrable (μ := volume) (0 : ℝ) π)
    simp only [Complex.reCLM_apply, hreal, integral_sin_mul_cosineMode] at hI
    rw [Complex.smul_re, ← hI, Complex.ofReal_re, cuspCoeff]
    simp only [smul_eq_mul, div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  · have himag (x : ℝ) : (f x).im = -(sin x * sineMode k x) := by
      simp only [f, fourier_pi_coe, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_add, Complex.exp_ofReal_mul_I_im, Int.cast_neg, sineMode]
      rw [show (2 * -(k : ℝ) * x) = -(2 * k * x) by ring, sin_neg]
      ring
    have hI := Complex.imCLM.intervalIntegral_comp_comm
      (hf.intervalIntegrable (μ := volume) (0 : ℝ) π)
    simp only [Complex.imCLM_apply, himag, intervalIntegral.integral_neg,
      integral_sin_mul_sineMode, neg_zero] at hI
    rw [Complex.smul_im, ← hI, smul_zero, Complex.ofReal_im]

/-- The positive weight of the cosine at frequency `2(k + 1)`. -/
private def cuspWeight (k : ℕ) : ℝ := 1 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3))

/-- All cosine weights are nonnegative. -/
private theorem cuspWeight_nonneg (k : ℕ) : 0 ≤ cuspWeight k := by
  unfold cuspWeight
  positivity

/-- Each positive-frequency Fourier coefficient is a negative multiple of its weight. -/
private theorem cuspCoeff_natSucc (k : ℕ) :
    cuspCoeff ((k : ℤ) + 1) = -(2 / π) * cuspWeight k := by
  simp only [cuspCoeff, Int.cast_add, Int.cast_natCast, Int.cast_one, cuspWeight]
  have h₃ : (1 - 4 * ((k : ℝ) + 1) ^ 2) = -((2 * k + 1) * (2 * k + 3)) := by ring
  rw [h₃, mul_neg, div_neg_eq_neg_div, neg_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

/-- The Fourier coefficients are even. -/
private theorem cuspCoeff_neg (k : ℤ) : cuspCoeff (-k) = cuspCoeff k := by
  simp only [cuspCoeff, Int.cast_neg, neg_sq]

/-- The positive-frequency weights have a telescoping sum for each tail. -/
private theorem hasSum_cuspWeight_shift (m : ℕ) :
    HasSum (fun k : ℕ ↦ cuspWeight (k + m)) (1 / (2 * (2 * (m : ℝ) + 1))) := by
  let g (k : ℕ) : ℝ := 1 / (2 * (2 * ((k + m : ℕ) : ℝ) + 1))
  have hg (k : ℕ) : cuspWeight (k + m) = g k - g (k + 1) := by
    dsimp only [g, cuspWeight]
    push_cast
    field_simp
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hg' : Tendsto (fun k : ℕ ↦ 2 * (2 * ((k : ℝ) + m) + 1)) atTop atTop := by
      refine tendsto_atTop_mono ?_ ht
      intro k
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hlim0 : Tendsto (fun k : ℕ ↦ (2 * (2 * ((k : ℝ) + m) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hg'
    simpa only [g, one_div, Nat.cast_add] using hlim0
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ cuspWeight_nonneg (k + m)) _).2
  simp_rw [hg, Finset.sum_range_sub']
  simpa only [g, Nat.zero_add, sub_zero] using tendsto_const_nhds.sub hlim

/-- The addition formula expresses a frequency difference as two products. -/
private theorem cosineMode_sub (i j : ℤ) (x : ℝ) :
    cosineMode (i - j) x = cosineMode i x * cosineMode j x + sineMode i x * sineMode j x := by
  simp only [cosineMode, sineMode, Int.cast_sub]
  rw [show (2 * ((i : ℝ) - j) * x) = 2 * (i : ℝ) * x - 2 * (j : ℝ) * x by ring, cos_sub]

/-- The product of two cosine modes is the mean of their sum and difference modes. -/
private theorem cosineMode_mul (i j : ℤ) (x : ℝ) :
    cosineMode i x * cosineMode j x = (cosineMode (i + j) x + cosineMode (i - j) x) / 2 := by
  simp only [cosineMode, Int.cast_add, Int.cast_sub]
  rw [show (2 * ((i : ℝ) + j) * x) = 2 * (i : ℝ) * x + 2 * (j : ℝ) * x by ring,
    show (2 * ((i : ℝ) - j) * x) = 2 * (i : ℝ) * x - 2 * (j : ℝ) * x by ring, cos_add, cos_sub]
  ring

/-- The Fejér kernel for period π, expressed as a sum over pairs of indices. -/
private def cuspFejer (n : ℕ) (x : ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, cosineMode ((i : ℤ) - j) x) / n

/-- The Fejér kernel is a sum of two squares divided by its index. -/
private theorem cuspFejer_nonneg (n : ℕ) (x : ℝ) : 0 ≤ cuspFejer n x := by
  simp_rw [cuspFejer, cosineMode_sub, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← sq]
  positivity

/-- The Fejér kernel is continuous. -/
private theorem continuous_cuspFejer (n : ℕ) : Continuous (cuspFejer n) :=
  (continuous_finsetSum (Finset.range n) fun i _ ↦
    continuous_finsetSum (Finset.range n) fun j _ ↦ continuous_cosineMode ((i : ℤ) - j)).div_const _

/-- At positive index the Fejér kernel integrates to the period length. -/
private theorem integral_cuspFejer (n : ℕ) (hn : 0 < n) :
    (∫ x in (0 : ℝ)..π, cuspFejer n x) = π := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [cuspFejer]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum]
  · have hi (i : ℕ) (hi : i ∈ Finset.range n) :
        (∫ x in (0 : ℝ)..π, ∑ j ∈ Finset.range n, cosineMode ((i : ℤ) - j) x) = π := by
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.sum_eq_single i]
        · simp only [sub_self, cosineMode, Int.cast_zero, mul_zero, zero_mul,
            cos_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
        · intro j _ hj
          exact integral_cosineMode (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hj))
        · exact fun h ↦ False.elim (h hi)
      · exact fun j _ ↦ (continuous_cosineMode ((i : ℤ) - j)).intervalIntegrable _ _
    rw [Finset.sum_congr rfl hi, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hn'
  · exact fun i _ ↦ (continuous_finsetSum (Finset.range n) fun j _ ↦
      continuous_cosineMode ((i : ℤ) - j)).intervalIntegrable _ _

/-- Modulate the Fejér kernel by a cosine of twice its index. -/
private def cuspTest (n : ℕ) (x : ℝ) : ℝ :=
  cosineMode (2 * (n : ℤ)) x * cuspFejer n x

/-- The modulated kernel is continuous. -/
private theorem continuous_cuspTest (n : ℕ) : Continuous (cuspTest n) :=
  (continuous_cosineMode _).mul (continuous_cuspFejer _)

/-- The Fejér kernel dominates the absolute value of its modulation. -/
private theorem abs_cuspTest_le (n : ℕ) (x : ℝ) : |cuspTest n x| ≤ cuspFejer n x := by
  have h := mul_le_mul_of_nonneg_right (abs_cos_le_one (2 * ((2 * (n : ℤ) : ℤ) : ℝ) * x))
    (cuspFejer_nonneg n x)
  simpa only [cuspTest, cosineMode, abs_mul, abs_of_nonneg (cuspFejer_nonneg n x), one_mul,
    Int.cast_mul, Int.cast_ofNat] using h

/-- The modulated pairing is a positive combination of high-frequency cosine pairings. -/
private theorem integral_mul_cuspTest (n : ℕ) {w : ℝ → ℝ} (hw : Continuous w) :
    (∫ x in (0 : ℝ)..π, w x * cuspTest n x) =
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ((∫ x in (0 : ℝ)..π, w x * cosineMode (2 * (n : ℤ) + (i - j)) x) +
         (∫ x in (0 : ℝ)..π, w x * cosineMode (2 * (n : ℤ) - (i - j)) x))) /
           (2 * (n : ℝ)) := by
  let u (k : ℤ) (x : ℝ) := w x * cosineMode k x
  have hu (k : ℤ) : Continuous (u k) := hw.mul (continuous_cosineMode k)
  have he (x : ℝ) : w x * cuspTest n x =
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (u (2 * (n : ℤ) + (i - j)) x + u (2 * (n : ℤ) - (i - j)) x)) /
        (2 * (n : ℝ)) := by
    rw [cuspTest, cuspFejer, ← mul_div_assoc, ← mul_div_assoc, ← div_div]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [u]
    rw [cosineMode_mul, ← mul_div_assoc, mul_add]
  simp_rw [he, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact intervalIntegral.integral_add ((hu _).intervalIntegrable _ _)
        ((hu _).intervalIntegrable _ _)
    · exact fun j _ ↦ ((hu _).add (hu _)).intervalIntegrable _ _
  · exact fun i _ ↦ (continuous_finsetSum _ fun j _ ↦
      (hu _).add (hu _)).intervalIntegrable _ _

/-- Powers of squared sine are orthogonal to higher cosine frequencies. -/
private theorem integral_sin_sq_pow_mul_cosineMode_eq_zero (j : ℕ) {k : ℤ} (h : (j : ℤ) < k) :
    (∫ x in (0 : ℝ)..π, (sin x ^ 2) ^ j * cosineMode k x) = 0 := by
  induction j generalizing k with
  | zero =>
    simpa only [pow_zero, one_mul] using integral_cosineMode (by omega : k ≠ 0)
  | succ j ih =>
    let f (m : ℤ) (x : ℝ) := (sin x ^ 2) ^ j * cosineMode m x
    have hf (m : ℤ) : Continuous (f m) :=
      ((Real.continuous_sin.pow 2).pow j).mul (continuous_cosineMode m)
    have he (x : ℝ) : (sin x ^ 2) ^ (j + 1) * cosineMode k x =
        (f k x - (f (k + 1) x + f (k - 1) x) / 2) / 2 := by
      have hh : sin x ^ 2 = (1 - cosineMode 1 x) / 2 := by
        simp only [cosineMode, Int.cast_one, mul_one, cos_two_mul_eq_one_sub]
        ring
      rw [pow_succ]
      calc
        _ = (sin x ^ 2) ^ j * (((1 - cosineMode 1 x) / 2) * cosineMode k x) := by
          rw [← hh, ← mul_assoc]
        _ = _ := by
          dsimp only [f]
          rw [sub_div, sub_mul, div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div,
            mul_comm (cosineMode 1 x), cosineMode_mul]
          ring
    simp_rw [he, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_div, intervalIntegral.integral_add]
    · dsimp only [f]
      rw [ih (by omega : (j : ℤ) < k), ih (by omega : (j : ℤ) < k + 1),
        ih (by omega : (j : ℤ) < k - 1), add_zero, zero_div, sub_zero, zero_div]
    · exact (hf _).intervalIntegrable _ _
    · exact (hf _).intervalIntegrable _ _
    · exact (hf _).intervalIntegrable _ _
    · exact (((hf _).add (hf _)).div_const _).intervalIntegrable _ _

/-- The even part of a polynomial evaluated at sine. -/
private def cuspEvenPart (p : ℝ[X]) (x : ℝ) : ℝ := (p.eval (sin x) + p.eval (-sin x)) / 2

/-- The angular even part of a polynomial is continuous. -/
private theorem continuous_cuspEvenPart (p : ℝ[X]) : Continuous (cuspEvenPart p) :=
  ((p.continuous.comp Real.continuous_sin).add
    (p.continuous.comp Real.continuous_sin.neg)).div_const _

/-- The even polynomial part is orthogonal to cosine modes above its degree. -/
private theorem integral_cuspEvenPart_mul_cosineMode_eq_zero {p : ℝ[X]} {n : ℕ} {k : ℤ}
    (hp : p.natDegree ≤ n) (hk : (n : ℤ) < k) :
    (∫ x in (0 : ℝ)..π, cuspEvenPart p x * cosineMode k x) = 0 := by
  let v (j : ℕ) (x : ℝ) := ((sin x) ^ j + (-sin x) ^ j) / 2
  have he (x : ℝ) : cuspEvenPart p x * cosineMode k x =
      ∑ j ∈ Finset.range (n + 1), p.coeff j * (v j x * cosineMode k x) := by
    have hEval (t : ℝ) : p.eval t = ∑ j ∈ Finset.range (n + 1), p.coeff j * t ^ j := by
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
      simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    simp only [cuspEvenPart, hEval, div_mul_eq_mul_div, ← Finset.sum_add_distrib,
      Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [v]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    suffices h : (∫ x in (0 : ℝ)..π, v j x * cosineMode k x) = 0 by rw [h, mul_zero]
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    let e := j / 2
    have hejk : (e : ℤ) < k := by omega
    by_cases h : j % 2 = 0
    · have hje : j = 2 * e := by omega
      have hv (x : ℝ) : v j x = (sin x ^ 2) ^ e := by
        dsimp only [v]
        rw [hje, pow_mul, pow_mul, neg_sq]
        ring
      simpa only [hv] using integral_sin_sq_pow_mul_cosineMode_eq_zero e hejk
    · have hje : j = 2 * e + 1 := by omega
      have hv (x : ℝ) : v j x = 0 := by
        dsimp only [v]
        rw [hje, pow_succ, pow_succ, pow_mul, pow_mul, neg_sq]
        ring
      simp only [hv, zero_mul, intervalIntegral.integral_zero]
  · intro j _
    exact (((Real.continuous_sin.pow j).add
      (Real.continuous_sin.neg.pow j)).div_const _ |>.mul
      (continuous_cosineMode k) |>.const_mul _).intervalIntegrable _ _

/-- Both modulated frequencies lie in the same band above the polynomial degree. -/
private theorem cuspTest_frequency_bounds {n i j : ℕ} (hi : i ∈ Finset.range n)
    (hj : j ∈ Finset.range n) :
    ((n : ℤ) < 2 * (n : ℤ) + (i - j) ∧ 2 * (n : ℤ) + (i - j) ≤ 3 * n) ∧
    ((n : ℤ) < 2 * (n : ℤ) - (i - j) ∧ 2 * (n : ℤ) - (i - j) ≤ 3 * n) := by
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  omega

/-- The modulated kernel pairs to zero with every admissible even polynomial part. -/
private theorem integral_cuspEvenPart_mul_cuspTest {p : ℝ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) :
    (∫ x in (0 : ℝ)..π, cuspEvenPart p x * cuspTest n x) = 0 := by
  rw [integral_mul_cuspTest n (continuous_cuspEvenPart p)]
  suffices h : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      ((∫ x in (0 : ℝ)..π, cuspEvenPart p x * cosineMode (2 * (n : ℤ) + (i - j)) x) +
       (∫ x in (0 : ℝ)..π, cuspEvenPart p x * cosineMode (2 * (n : ℤ) - (i - j)) x))) = 0 by
    rw [h, zero_div]
  refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  have h := cuspTest_frequency_bounds hi hj
  rw [integral_cuspEvenPart_mul_cosineMode_eq_zero hp h.1.1,
    integral_cuspEvenPart_mul_cosineMode_eq_zero hp h.2.1, add_zero]

/-- In the modulation band the negative pairings have a uniform magnitude bound. -/
private theorem integral_sin_mul_cosineMode_le {n : ℕ} {k : ℤ} (h : (n : ℤ) < k)
    (hk : k ≤ 3 * (n : ℤ)) :
    (∫ x in (0 : ℝ)..π, sin x * cosineMode k x) ≤ -(1 / (18 * (n : ℝ) ^ 2)) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    have : (1 : ℤ) ≤ k := by omega
    exact_mod_cast this
  have hk2 : (k : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hk
  have hn : (0 : ℝ) < n := by
    have : 0 < n := by omega
    positivity
  have hpos : 0 < 4 * (k : ℝ) ^ 2 - 1 := by nlinarith
  have hle : 4 * (k : ℝ) ^ 2 - 1 ≤ 36 * (n : ℝ) ^ 2 := by
    have hs := pow_le_pow_left₀ (by linarith : 0 ≤ (k : ℝ)) hk2 2
    nlinarith
  rw [integral_sin_mul_cosineMode,
    show (1 - 4 * (k : ℝ) ^ 2) = -(4 * (k : ℝ) ^ 2 - 1) by ring, div_neg_eq_neg_div]
  refine neg_le_neg ?_
  calc
    _ = 2 / (36 * (n : ℝ) ^ 2) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hpos hle

/-- The pairing of sine with the modulation has magnitude at least order `1 / n`. -/
private theorem integral_sin_mul_cuspTest_le {n : ℕ} (hn : 0 < n) :
    (∫ x in (0 : ℝ)..π, sin x * cuspTest n x) ≤ -(1 / (18 * (n : ℝ))) := by
  rw [integral_mul_cuspTest n Real.continuous_sin]
  calc
    _ ≤ (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (-(1 / (18 * (n : ℝ) ^ 2)) + -(1 / (18 * (n : ℝ) ^ 2)))) / (2 * (n : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
      have h := cuspTest_frequency_bounds hi hj
      exact add_le_add (integral_sin_mul_cosineMode_le h.1.1 h.1.2)
        (integral_sin_mul_cosineMode_le h.2.1 h.2.2)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h : (n : ℝ) ≠ 0 := by positivity
      field_simp
      ring

/-- The angular residual for the even part is bounded by the original uniform residual. -/
private theorem abs_sin_sub_cuspEvenPart_le (p : ℝ[X]) {x : ℝ} (hx : x ∈ Icc 0 π) :
    |sin x - cuspEvenPart p x| ≤
      ‖absoluteValueOnApproximationInterval - polynomialOnApproximationInterval p‖ := by
  let g := absoluteValueOnApproximationInterval - polynomialOnApproximationInterval p
  let a : Icc (-1 : ℝ) 1 := ⟨sin x, neg_one_le_sin x, sin_le_one x⟩
  let b : Icc (-1 : ℝ) 1 := ⟨-sin x, by linarith [sin_le_one x], by linarith [neg_one_le_sin x]⟩
  have hsin := sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
  have ha := g.norm_coe_le_norm a
  have hb := g.norm_coe_le_norm b
  simp only [g, a, b, ContinuousMap.sub_apply, Real.norm_eq_abs,
    absoluteValueOnApproximationInterval_apply, polynomialOnApproximationInterval_apply, abs_neg,
    abs_of_nonneg hsin] at ha hb
  rw [cuspEvenPart, show sin x - (p.eval (sin x) + p.eval (-sin x)) / 2 =
    ((sin x - p.eval (sin x)) + (sin x - p.eval (-sin x))) / 2 by ring, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_add_le (sin x - p.eval (sin x)) (sin x - p.eval (-sin x))]

/-- Testing against the modulated kernel bounds the uniform residual from below. -/
private theorem cuspPolynomialError_lower {n : ℕ} (hn : 0 < n) {p : ℝ[X]}
    (hp : p.natDegree ≤ n) :
    (1 / (18 * π)) / (n : ℝ) ≤
      ‖absoluteValueOnApproximationInterval - polynomialOnApproximationInterval p‖ := by
  let E := ‖absoluteValueOnApproximationInterval - polynomialOnApproximationInterval p‖
  let f (x : ℝ) := (sin x - cuspEvenPart p x) * cuspTest n x
  have hf : Continuous f :=
    (Real.continuous_sin.sub (continuous_cuspEvenPart p)).mul (continuous_cuspTest n)
  have he : (∫ x in (0 : ℝ)..π, f x) = ∫ x in (0 : ℝ)..π, sin x * cuspTest n x := by
    simp only [f, sub_mul]
    rw [intervalIntegral.integral_sub, integral_cuspEvenPart_mul_cuspTest hp, sub_zero]
    · exact (Real.continuous_sin.mul (continuous_cuspTest n)).intervalIntegrable _ _
    · exact ((continuous_cuspEvenPart p).mul (continuous_cuspTest n)).intervalIntegrable _ _
  have habs : |∫ x in (0 : ℝ)..π, f x| ≤ E * π := calc
    _ ≤ ∫ x in (0 : ℝ)..π, |f x| := intervalIntegral.abs_integral_le_integral_abs pi_pos.le
    _ ≤ ∫ x in (0 : ℝ)..π, E * cuspFejer n x := by
      apply intervalIntegral.integral_mono_on pi_pos.le (hf.abs.intervalIntegrable _ _)
        (((continuous_cuspFejer n).const_mul E).intervalIntegrable _ _)
      intro x hx
      simp only [f, abs_mul]
      exact mul_le_mul (abs_sin_sub_cuspEvenPart_le p hx) (abs_cuspTest_le n x)
        (abs_nonneg _) (norm_nonneg _)
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_cuspFejer n hn]
  rw [he] at habs
  have hneg : 1 / (18 * (n : ℝ)) ≤ E * π := calc
    _ = -(-(1 / (18 * (n : ℝ)))) := (neg_neg _).symm
    _ ≤ -(∫ x in (0 : ℝ)..π, sin x * cuspTest n x) :=
      neg_le_neg (integral_sin_mul_cuspTest_le hn)
    _ ≤ |∫ x in (0 : ℝ)..π, sin x * cuspTest n x| := neg_le_abs _
    _ ≤ _ := habs
  suffices hbound : (1 / (18 * (n : ℝ))) / π ≤ E by
    convert hbound using 1
    ring
  exact (div_le_iff₀ pi_pos).2 hneg

/-- The cosine modes are even in their frequency index. -/
private theorem cosineMode_neg (k : ℤ) (x : ℝ) : cosineMode (-k) x = cosineMode k x := by
  simp only [cosineMode, Int.cast_neg, mul_neg, neg_mul, cos_neg]

/-- The Fourier coefficients of absolute sine are absolutely summable. -/
private theorem summable_fourierCoeff_absSinCircle : Summable (fourierCoeff absSinCircle) := by
  have hpos : Summable fun k : ℕ ↦ fourierCoeff absSinCircle ((k : ℤ) + 1) := by
    refine Summable.of_norm ?_
    simp only [fourierCoeff_absSinCircle, Complex.norm_real, cuspCoeff_natSucc,
      Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (cuspWeight_nonneg _)]
    simpa only [Nat.add_zero] using
      (hasSum_cuspWeight_shift 0).summable.mul_left |(2 / π : ℝ)|
  exact Summable.of_add_one_of_neg_add_one hpos (by
    simp only [fourierCoeff_absSinCircle, cuspCoeff_neg] at hpos ⊢
    exact hpos)

/-- Pairing opposite Fourier coefficients yields the cosine expansion for absolute sine. -/
private theorem absSin_eq_tsum_cosine (x : ℝ) :
    |sin x| = 2 / π - (4 / π) *
      ∑' k : ℕ, cuspWeight k * cosineMode ((k : ℤ) + 1) x := by
  let f (k : ℤ) : ℝ := cuspCoeff k * cosineMode k x
  have hf : HasSum f |sin x| := by
    have H := Complex.reCLM.hasSum (has_pointwise_sum_fourier_series_of_summable
      summable_fourierCoeff_absSinCircle (x : AddCircle π))
    simpa only [absSinCircle_apply_coe, Complex.reCLM_apply, Complex.ofReal_re,
      fourierCoeff_absSinCircle, smul_eq_mul, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero, fourier_pi_coe, Complex.exp_ofReal_mul_I_re, f, cosineMode] using H
  let g (j : ℕ) : ℝ := f j + f (-(j : ℤ))
  have hg : HasSum g (|sin x| + f 0) := hf.nat_add_neg
  have ht := (hasSum_nat_add_iff' (f := g) 1).2 hg
  have hpair (k : ℕ) : g (k + 1) =
      -(4 / π) * (cuspWeight k * cosineMode ((k : ℤ) + 1) x) := by
    simp only [g, Nat.cast_add, Nat.cast_one, f, cuspCoeff_neg, cosineMode_neg, cuspCoeff_natSucc]
    ring
  have h0 : f 0 = 2 / π := by norm_num [f, cuspCoeff, cosineMode]
  have hg0 : g 0 = f 0 + f 0 := by simp only [g, Nat.cast_zero, neg_zero]
  have h := ht.tsum_eq
  simp only [Finset.sum_range_one, hpair, tsum_mul_left, hg0, h0] at h
  linarith

/-- Chebyshev composition realizes the cosine mode as a polynomial in sine. -/
private def cuspModePolynomial (k : ℕ) : ℝ[X] :=
  (Chebyshev.T ℝ ((k : ℤ) + 1)).comp (1 - C 2 * X ^ 2)

/-- The composed Chebyshev polynomial evaluates to the corresponding cosine mode. -/
private theorem cuspModePolynomial_eval (k : ℕ) (x : ℝ) :
    (cuspModePolynomial k).eval (sin x) = cosineMode ((k : ℤ) + 1) x := by
  simp only [cuspModePolynomial, eval_comp, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
  rw [← cos_two_mul_eq_one_sub, Chebyshev.T_real_cos, cosineMode]
  congr 1
  ring

/-- The mode polynomial has degree at most twice its frequency index. -/
private theorem cuspModePolynomial_natDegree_le (k : ℕ) :
    (cuspModePolynomial k).natDegree ≤ 2 * (k + 1) := by
  have hq : (1 - C 2 * X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
    (natDegree_sub_le 1 _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)))
  have he : ((k : ℤ) + 1).natAbs = k + 1 := by omega
  calc
    _ ≤ (Chebyshev.T ℝ ((k : ℤ) + 1)).natDegree * (1 - C 2 * X ^ 2 : ℝ[X]).natDegree :=
      natDegree_comp_le
    _ ≤ _ := by
      rw [Chebyshev.natDegree_T, he, mul_comm 2 (k + 1)]
      exact Nat.mul_le_mul_left _ hq

/-- The polynomial obtained by truncating the cosine series at a finite index. -/
private def cuspApproxPolynomial (m : ℕ) : ℝ[X] :=
  C (2 / π) - C (4 / π) * ∑ k ∈ Finset.range m, C (cuspWeight k) * cuspModePolynomial k

/-- The polynomial truncation has degree at most twice its index. -/
private theorem cuspApproxPolynomial_natDegree_le (m : ℕ) :
    (cuspApproxPolynomial m).natDegree ≤ 2 * m := by
  unfold cuspApproxPolynomial
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ ?_)
  intro k hk
  exact (natDegree_C_mul_le _ _).trans ((cuspModePolynomial_natDegree_le k).trans
    (Nat.mul_le_mul_left _ (Finset.mem_range.mp hk)))

/-- In angular coordinates the polynomial evaluates to the truncated cosine series. -/
private theorem cuspApproxPolynomial_eval (m : ℕ) (x : ℝ) :
    (cuspApproxPolynomial m).eval (sin x) = 2 / π - (4 / π) *
      ∑ k ∈ Finset.range m, cuspWeight k * cosineMode ((k : ℤ) + 1) x := by
  simp only [cuspApproxPolynomial, eval_sub, eval_mul, eval_C, eval_finsetSum,
    cuspModePolynomial_eval]

/-- Each angular series term is bounded in absolute value by its weight. -/
private theorem norm_cuspWeight_mul_cosine_le (k : ℕ) (x : ℝ) :
    ‖cuspWeight k * cosineMode ((k : ℤ) + 1) x‖ ≤ cuspWeight k := by
  rw [norm_mul, Real.norm_eq_abs (cuspWeight k), abs_of_nonneg (cuspWeight_nonneg k)]
  calc
    _ ≤ cuspWeight k * 1 := mul_le_mul_of_nonneg_left (abs_cos_le_one _) (cuspWeight_nonneg k)
    _ = _ := mul_one _

/-- The telescoping weight tail bounds the pointwise truncation error. -/
private theorem cuspApproxPolynomial_error_at_sin_le (m : ℕ) (x : ℝ) :
    abs (|sin x| - (cuspApproxPolynomial m).eval (sin x)) ≤ (2 / π) / (2 * (m : ℝ) + 1) := by
  let f (k : ℕ) := cuspWeight k * cosineMode ((k : ℤ) + 1) x
  have hs (h : ℕ) : Summable fun k : ℕ ↦ ‖f (k + h)‖ :=
    (hasSum_cuspWeight_shift h).summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_cuspWeight_mul_cosine_le (k + h) x)
  have hs0 : Summable f := Summable.of_norm (by simpa only [Nat.add_zero] using hs 0)
  have hsplit := hs0.sum_add_tsum_nat_add m
  have he : |sin x| - (cuspApproxPolynomial m).eval (sin x) =
      -(4 / π) * ∑' k : ℕ, f (k + m) := by
    rw [cuspApproxPolynomial_eval, absSin_eq_tsum_cosine]
    change 2 / π - (4 / π) * (∑' k, f k) - (2 / π - (4 / π) * ∑ k ∈ Finset.range m, f k) = _
    rw [← hsplit]
    ring
  have htail : |∑' k : ℕ, f (k + m)| ≤ 1 / (2 * (2 * (m : ℝ) + 1)) := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (hs m)).trans ?_
    rw [← (hasSum_cuspWeight_shift m).tsum_eq]
    exact (hs m).tsum_le_tsum (fun k ↦ norm_cuspWeight_mul_cosine_le (k + m) x)
      (hasSum_cuspWeight_shift m).summable
  rw [he, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 4 / π)]
  calc
    _ ≤ (4 / π) * (1 / (2 * (2 * (m : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = _ := by
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring

/-- Choosing the truncation at half the degree gives a uniform upper bound. -/
private theorem cuspPolynomialError_upper {n : ℕ} (hn : 0 < n) :
    bestPolynomialError absoluteValueOnApproximationInterval n ≤ (2 / π) / (n : ℝ) := by
  let m := n / 2
  have hd : (cuspApproxPolynomial m).natDegree ≤ n :=
    (cuspApproxPolynomial_natDegree_le m).trans (by omega)
  refine (bestPolynomialError_le _ _ _ hd).trans
    ((ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_)
  simp only [ContinuousMap.sub_apply, polynomialOnApproximationInterval_apply,
    absoluteValueOnApproximationInterval_apply, Real.norm_eq_abs]
  have h := cuspApproxPolynomial_error_at_sin_le m (arcsin x.1)
  simp only [sin_arcsin' x.2] at h
  have hmn : n ≤ 2 * m + 1 := by omega
  exact h.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast hmn))

/-- At each positive degree bound `n`, the best uniform polynomial approximation error
to absolute value on `[-1,1]` is between `c / n` and `C / n` for positive constants
independent of `n`. -/
theorem absoluteValue_polynomial_approximation :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 0 < n → c / n ≤ bestPolynomialError absoluteValueOnApproximationInterval n ∧
        bestPolynomialError absoluteValueOnApproximationInterval n ≤ C / n := by
  refine ⟨1 / (18 * π), 2 / π, by positivity, by positivity, fun n hn ↦
    ⟨?_, cuspPolynomialError_upper hn⟩⟩
  apply le_csInf
  · exact ⟨‖absoluteValueOnApproximationInterval - polynomialOnApproximationInterval 0‖,
      0, by simp, rfl⟩
  · rintro r ⟨p, hp, rfl⟩
    exact cuspPolynomialError_lower hn hp


end CKMA
