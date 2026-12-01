/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A coefficient majorant for angular exponential perturbations

The coefficient recurrence comes from the oscillator equation after writing the
angle in terms of its sine. The sine and cosine-defect coefficients satisfy
explicit parity product formulas. A telescoping bound on reciprocal factors
shows that both coefficient families increase with the absolute frequency
on the range up to one half.

The common coefficient majorant for `exp (i α t) - 1` has sum at most
`1 - cos (b * (π/2)) + sin (b * (π/2))` when `|α| ≤ b ≤ 1/2`.

## Main result

* `CKMA.exists_hasSum_exp_mul_I_sub_one_majorized`: the angular exponential series
  and its common summable coefficient majorant.
-/

public section

noncomputable section

namespace CKMA

open Filter Set Topology Real
open scoped BigOperators Real

/-- The coefficient recurrence of the oscillator equation in the sine coordinate. -/
private def kadecOscCoeff (α u v : ℝ) : ℕ → ℝ
  | 0 => u
  | 1 => v
  | n + 2 => (((n : ℝ) ^ 2 - α ^ 2) / ((n + 1 : ℝ) * (n + 2 : ℝ))) *
      kadecOscCoeff α u v n

/-- The recurrence bounds all coefficients by the initial coefficient sizes. -/
private theorem abs_kadecOscCoeff_le {α u v : ℝ} (hα : |α| ≤ 1 / 2) :
    ∀ n : ℕ, |kadecOscCoeff α u v n| ≤ max |u| |v| := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact le_max_left _ _
    | 1 => exact le_max_right _ _
    | n + 2 =>
      simp only [kadecOscCoeff, abs_mul, abs_div]
      have hnp : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have hden : 0 < (n + 1 : ℝ) * (n + 2 : ℝ) := by positivity
      have hSq : α ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs α]
        exact pow_le_pow_left₀ (abs_nonneg _) hα 2
      have hf : |(n : ℝ) ^ 2 - α ^ 2| / |(n + 1 : ℝ) * (n + 2 : ℝ)| ≤ 1 := by
        rw [abs_of_pos hden, div_le_iff₀ hden, one_mul, abs_le]
        constructor <;> nlinarith
      simpa only [abs_mul] using
        (mul_le_of_le_one_left (abs_nonneg _) hf).trans (ih n (by omega))

/-- A quadratic factor times a geometric sequence is summable. -/
private theorem summable_kadec_series_envelope {r : ℝ} (hr : |r| < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 2) ^ 2 * r ^ n := by
  have hr' : ‖r‖ < 1 := hr
  have h₂ := summable_pow_mul_geometric_of_norm_lt_one 2 hr'
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hr'
  have h₀ := summable_geometric_of_norm_lt_one hr'
  refine ((h₂.add (h₁.mul_left 4)).add (h₀.mul_left 4)).congr ?_
  intro n
  simp only [pow_one]
  ring

/-- Coefficients of quadratic growth give a summable series in the unit interval. -/
private theorem summable_kadec_series_of_le {a : ℕ → ℝ} {M x : ℝ}
    (ha : ∀ n, |a n| ≤ M * ((n : ℝ) + 2) ^ 2) (hx : |x| < 1) :
    Summable fun n : ℕ ↦ a n * x ^ n := by
  refine Summable.of_norm_bounded
    ((summable_kadec_series_envelope (r := |x|) (by rwa [abs_abs])).mul_left M) ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (abs_nonneg _) _)

/-- Locally uniform derivative bounds justify differentiating a power series. -/
private theorem hasDerivAt_kadec_series {a : ℕ → ℝ} {M x : ℝ} (hM : 0 ≤ M)
    (ha : ∀ n, |a n| ≤ M * ((n : ℝ) + 1)) (hx : |x| < 1) :
    HasDerivAt (fun y : ℝ ↦ ∑' n : ℕ, a n * y ^ n)
      (∑' n : ℕ, ((n : ℝ) + 1) * a (n + 1) * x ^ n) x := by
  let r := (|x| + 1) / 2
  have hxr : |x| < r := by dsimp only [r]; linarith
  have hr : 0 < r := (abs_nonneg _).trans_lt hxr
  have hr1 : r < 1 := by dsimp only [r]; linarith
  let g (n : ℕ) (y : ℝ) := a (n + 1) * y ^ (n + 1)
  let gd (n : ℕ) (y : ℝ) := ((n : ℝ) + 1) * a (n + 1) * y ^ n
  have hsum : Summable fun n : ℕ ↦ M * (((n : ℝ) + 2) ^ 2 * r ^ n) :=
    (summable_kadec_series_envelope (by rwa [abs_of_pos hr])).mul_left M
  have hg (n : ℕ) (y : ℝ) : HasDerivAt (g n) (gd n y) y := by
    have hd := ((hasDerivAt_id y).pow (n + 1)).const_mul (a (n + 1))
    convert hd using 1 <;> simp [g, gd, mul_comm, mul_left_comm]
  have hgd (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (-r) r) :
      ‖gd n y‖ ≤ M * (((n : ℝ) + 2) ^ 2 * r ^ n) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hny : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    have ha' (n : ℕ) : |a (n + 1)| ≤ M * ((n : ℝ) + 2) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using ha (n + 1)
    dsimp only [gd]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1),
      abs_pow]
    calc
      _ ≤ ((n : ℝ) + 1) * (M * ((n : ℝ) + 2)) * r ^ n :=
        mul_le_mul (mul_le_mul_of_nonneg_left (ha' n) (by positivity))
          (pow_le_pow_left₀ (abs_nonneg _) hny n) (pow_nonneg (abs_nonneg _) _)
          (by positivity)
      _ ≤ (M * ((n : ℝ) + 2) ^ 2) * r ^ n := by
        have hprod : ((n : ℝ) + 1) * (M * ((n : ℝ) + 2)) ≤ M * ((n : ℝ) + 2) ^ 2 := by
          nlinarith [mul_nonneg hM (show 0 ≤ (n : ℝ) + 2 by positivity)]
        exact mul_le_mul_of_nonneg_right hprod (pow_nonneg hr.le _)
      _ = _ := mul_assoc _ _ _
  have hz : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hg0 : Summable fun n ↦ g n 0 := by
    simp only [g, zero_pow (Nat.succ_ne_zero _), mul_zero, summable_zero]
  have hxI : x ∈ Ioo (-r) r := abs_lt.mp hxr
  have hd := hasDerivAt_tsum_of_isPreconnected hsum isOpen_Ioo
    (convex_Ioo (-r) r).isPreconnected (fun n y _ ↦ hg n y) hgd hz hg0 hxI
  refine (hd.const_add (a 0)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hxI] with y hy
  have hy' : |y| < 1 := (abs_lt.mpr hy).trans hr1
  have hA : Summable fun n : ℕ ↦ a n * y ^ n := by
    refine summable_kadec_series_of_le (M := M) (fun n ↦ (ha n).trans ?_) hy'
    have h₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (by nlinarith) hM
  have he := hA.sum_add_tsum_nat_add 1
  simpa only [Finset.sum_range_one, pow_zero, mul_one, g] using he.symm

/-- The sum of a real scalar power series. -/
private def kadecPowerSeries (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, a n * x ^ n

/-- Coefficients of the formal derivative. -/
private def kadecDerivCoeff (a : ℕ → ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) * a (n + 1)

/-- The coefficient shift corresponding to multiplication by the variable. -/
private def kadecShiftCoeff (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => a n

/-- The value at zero is the constant coefficient. -/
private theorem kadecPowerSeries_zero (a : ℕ → ℝ) : kadecPowerSeries a 0 = a 0 := by
  rw [kadecPowerSeries, tsum_eq_single 0]
  · simp only [pow_zero, mul_one]
  · exact fun n hn ↦ by rw [zero_pow hn, mul_zero]

/-- Shifting coefficients preserves convergence at the same argument. -/
private theorem summable_kadecShiftCoeff {a : ℕ → ℝ} {x : ℝ}
    (h : Summable fun n : ℕ ↦ a n * x ^ n) :
    Summable fun n : ℕ ↦ kadecShiftCoeff a n * x ^ n := by
  refine (summable_nat_add_iff 1).1 ?_
  simpa only [kadecShiftCoeff, pow_succ, mul_assoc] using h.mul_right x

/-- Shifting coefficients multiplies the value by the argument. -/
private theorem kadecPowerSeries_shift {a : ℕ → ℝ} {x : ℝ}
    (h : Summable fun n : ℕ ↦ a n * x ^ n) :
    kadecPowerSeries (kadecShiftCoeff a) x = x * kadecPowerSeries a x := by
  have he := (summable_kadecShiftCoeff h).sum_add_tsum_nat_add 1
  rw [kadecPowerSeries, ← he, Finset.sum_range_one, kadecShiftCoeff, zero_mul, zero_add,
    kadecPowerSeries, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [kadecShiftCoeff, pow_succ]
  ring

/-- The second derivative coefficients satisfy the defining recurrence. -/
private theorem kadec_secondDerivCoeff (α u v : ℝ) (n : ℕ) :
    kadecDerivCoeff (kadecDerivCoeff (kadecOscCoeff α u v)) n =
      ((n : ℝ) ^ 2 - α ^ 2) * kadecOscCoeff α u v n := by
  simp only [kadecDerivCoeff, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two,
    kadecOscCoeff]
  have h₁ : 0 < (n : ℝ) + 1 := by positivity
  have h₂ : 0 < (n : ℝ) + 2 := by positivity
  field_simp

/-- Differentiating bounded coefficients gives at most linear growth. -/
private theorem kadec_coeff_bound_linear {a : ℕ → ℝ} {M : ℝ}
    (ha : ∀ n, |a n| ≤ M) :
    ∀ n, |kadecDerivCoeff a n| ≤ M * ((n : ℝ) + 1) := by
  intro n
  have hc : 0 ≤ (n : ℝ) + 1 := by positivity
  rw [kadecDerivCoeff, abs_mul, abs_of_nonneg hc, mul_comm M]
  exact mul_le_mul_of_nonneg_left (ha (n + 1)) hc

/-- Differentiating coefficients of linear growth gives at most quadratic growth. -/
private theorem kadec_coeff_bound_quad {a : ℕ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (ha : ∀ n, |a n| ≤ M * ((n : ℝ) + 1)) :
    ∀ n, |kadecDerivCoeff a n| ≤ M * ((n : ℝ) + 2) ^ 2 := by
  intro n
  have hc : 0 ≤ (n : ℝ) + 1 := by positivity
  rw [kadecDerivCoeff, abs_mul, abs_of_nonneg hc]
  calc
    _ ≤ ((n : ℝ) + 1) * (M * ((n : ℝ) + 2)) := by
      apply mul_le_mul_of_nonneg_left _ hc
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using ha (n + 1)
    _ ≤ _ := by
      nlinarith [mul_nonneg hM (show 0 ≤ (n : ℝ) + 2 by positivity)]

/-- The derivative of the sum is the sum with the formal derivative coefficients. -/
private theorem kadec_powerSeries_diff {a : ℕ → ℝ} {M x : ℝ} (hM : 0 ≤ M)
    (ha : ∀ n, |a n| ≤ M * ((n : ℝ) + 1)) (hx : |x| < 1) :
    HasDerivAt (kadecPowerSeries a) (kadecPowerSeries (kadecDerivCoeff a) x) x :=
  hasDerivAt_kadec_series hM ha hx

/-- Summation of the recurrence gives the differential equation in the sine coordinate. -/
private theorem kadec_oscillator_equation {α u v x : ℝ} (hα : |α| ≤ 1 / 2) (hx : |x| < 1) :
    let a := kadecOscCoeff α u v
    let b := kadecDerivCoeff a
    let c := kadecDerivCoeff b
    (1 - x ^ 2) * kadecPowerSeries c x - x * kadecPowerSeries b x +
      α ^ 2 * kadecPowerSeries a x = 0 := by
  intro a b c
  let M := max |u| |v|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have hA0 (n : ℕ) : |a n| ≤ M := abs_kadecOscCoeff_le hα n
  have hA (n : ℕ) : |a n| ≤ M * ((n : ℝ) + 2) ^ 2 :=
    (hA0 n).trans (le_mul_of_one_le_right hM (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
  have hB (n : ℕ) : |b n| ≤ M * ((n : ℝ) + 1) := kadec_coeff_bound_linear hA0 n
  have hB' (n : ℕ) : |b n| ≤ M * ((n : ℝ) + 2) ^ 2 :=
    (hB n).trans (mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hM)
  have hC (n : ℕ) : |c n| ≤ M * ((n : ℝ) + 2) ^ 2 := kadec_coeff_bound_quad hM hB n
  have ha := summable_kadec_series_of_le hA hx
  have hb := summable_kadec_series_of_le hB' hx
  have hc := summable_kadec_series_of_le hC hx
  have hCrel (n : ℕ) : c n = ((n : ℝ) ^ 2 - α ^ 2) * a n :=
    kadec_secondDerivCoeff α u v n
  have hCoeff (n : ℕ) : c n - kadecShiftCoeff (kadecShiftCoeff c) n -
      kadecShiftCoeff b n + α ^ 2 * a n = 0 := by
    rcases n with _ | _ | n
    · simp only [hCrel, kadecShiftCoeff, Nat.cast_zero]
      ring
    · simp only [hCrel, kadecShiftCoeff, b, kadecDerivCoeff, Nat.cast_zero]
      ring
    · simp only [hCrel (n + 2), kadecShiftCoeff, Nat.cast_add, Nat.cast_one, b, c,
        kadecDerivCoeff]
      ring
  have h := ((hc.hasSum.sub (summable_kadecShiftCoeff (summable_kadecShiftCoeff hc)).hasSum).sub
    (summable_kadecShiftCoeff hb).hasSum).add (ha.hasSum.mul_left (α ^ 2))
  have hz : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (kadecPowerSeries c x -
      kadecPowerSeries (kadecShiftCoeff (kadecShiftCoeff c)) x -
      kadecPowerSeries (kadecShiftCoeff b) x + α ^ 2 * kadecPowerSeries a x) := by
    have heq (n : ℕ) : c n * x ^ n - kadecShiftCoeff (kadecShiftCoeff c) n * x ^ n -
        kadecShiftCoeff b n * x ^ n + α ^ 2 * (a n * x ^ n) = 0 := by
      linear_combination x ^ n * hCoeff n
    simpa only [heq, kadecPowerSeries] using h
  have he := hz.unique hasSum_zero
  rw [kadecPowerSeries_shift (summable_kadecShiftCoeff hc), kadecPowerSeries_shift hc,
    kadecPowerSeries_shift hb] at he
  linear_combination he

/-- Sine is strictly between minus one and one in the open half-period. -/
private theorem abs_sin_lt_one_of_mem_kadecInterval {t : ℝ}
    (ht : t ∈ Ioo (-(π / 2)) (π / 2)) : |sin t| < 1 := by
  have hp : (0 : ℝ) < π / 2 := half_pos pi_pos
  have ht' : t ∈ Icc (-(π / 2)) (π / 2) := Ioo_subset_Icc_self ht
  have hL : sin (-(π / 2)) < sin t :=
    strictMonoOn_sin ⟨le_rfl, by linarith⟩ ht' ht.1
  have hR : sin t < sin (π / 2) :=
    strictMonoOn_sin ht' ⟨by linarith, le_rfl⟩ ht.2
  rw [sin_neg, sin_pi_div_two] at hL
  rw [sin_pi_div_two] at hR
  exact abs_lt.mpr ⟨hL, hR⟩

/-- Composition with sine gives the constant-coefficient oscillator system. -/
private theorem kadec_angle_derivatives {α u v t : ℝ} (hα : |α| ≤ 1 / 2)
    (ht : t ∈ Ioo (-(π / 2)) (π / 2)) :
    let a := kadecOscCoeff α u v
    let A (t : ℝ) := kadecPowerSeries a (sin t)
    let V (t : ℝ) := kadecPowerSeries (kadecDerivCoeff a) (sin t) * cos t
    HasDerivAt A (V t) t ∧ HasDerivAt V (-(α ^ 2) * A t) t := by
  intro a A V
  let M := max |u| |v|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have hA0 (n : ℕ) : |a n| ≤ M := abs_kadecOscCoeff_le hα n
  have hA (n : ℕ) : |a n| ≤ M * ((n : ℝ) + 1) :=
    (hA0 n).trans (le_mul_of_one_le_right hM (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hB (n : ℕ) : |kadecDerivCoeff a n| ≤ M * ((n : ℝ) + 1) :=
    kadec_coeff_bound_linear hA0 n
  have hsin := abs_sin_lt_one_of_mem_kadecInterval ht
  have ha := kadec_powerSeries_diff hM hA hsin
  have hb := kadec_powerSeries_diff hM hB hsin
  refine ⟨ha.comp t (Real.hasDerivAt_sin t), ?_⟩
  have hV := (hb.comp t (Real.hasDerivAt_sin t)).mul (Real.hasDerivAt_cos t)
  have he := kadec_oscillator_equation (u := u) (v := v) hα hsin
  convert hV using 1
  · funext r
    rfl
  · dsimp only [A, Function.comp_apply]
    have hosc : (1 - sin t ^ 2) * kadecPowerSeries (kadecDerivCoeff (kadecDerivCoeff a)) (sin t) -
        sin t * kadecPowerSeries (kadecDerivCoeff a) (sin t) +
        α ^ 2 * kadecPowerSeries a (sin t) = 0 := he
    calc
      _ = (1 - sin t ^ 2) * kadecPowerSeries (kadecDerivCoeff (kadecDerivCoeff a)) (sin t) -
          sin t * kadecPowerSeries (kadecDerivCoeff a) (sin t) := by linarith
      _ = _ := by rw [← Real.cos_sq']; ring

/-- A function with vanishing derivative on an open interval is constant there. -/
private theorem kadec_const_of_hasDerivAt_zero {F : ℝ → ℝ} {a b x y : ℝ}
    (hF : ∀ t ∈ Ioo a b, HasDerivAt F 0 t) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    F x = F y :=
  isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
    (fun t ht ↦ (hF t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hF t ht).deriv) hx hy

/-- The conserved energy forces an oscillator with zero initial data to vanish. -/
private theorem kadec_oscillator_unique_zero {D V : ℝ → ℝ} {a b α : ℝ}
    (hD : ∀ t ∈ Ioo a b, HasDerivAt D (V t) t)
    (hV : ∀ t ∈ Ioo a b, HasDerivAt V (-(α ^ 2) * D t) t)
    (hD0 : D 0 = 0) (hV0 : V 0 = 0) (hI : (0 : ℝ) ∈ Ioo a b)
    {t : ℝ} (ht : t ∈ Ioo a b) : D t = 0 := by
  by_cases hα : α = 0
  · have hV' (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt V 0 r := by
      simpa only [hα, zero_pow two_ne_zero, neg_zero, zero_mul] using hV r hr
    have hD' (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt D 0 r := by
      rw [← hV0, ← kadec_const_of_hasDerivAt_zero hV' hr hI]
      exact hD r hr
    exact (kadec_const_of_hasDerivAt_zero hD' ht hI).trans hD0
  let E (r : ℝ) := (V r) ^ 2 + α ^ 2 * (D r) ^ 2
  have hE (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt E 0 r := by
    have he := ((hV r hr).pow 2).add (((hD r hr).pow 2).const_mul (α ^ 2))
    convert he using 1
    ring
  have hz : E t = 0 := by
    rw [kadec_const_of_hasDerivAt_zero hE ht hI]
    simp only [E, hD0, hV0, zero_pow two_ne_zero, mul_zero, add_zero]
  dsimp only [E] at hz
  have hProd := (add_eq_zero_iff_of_nonneg (sq_nonneg (V t)) (by positivity)).mp hz
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hProd.2).resolve_left (pow_ne_zero _ hα))

/-- A linear combination of sine and cosine satisfies the oscillator system. -/
private theorem kadec_wave_derivatives (α u w t : ℝ) :
    let A (r : ℝ) := u * cos (α * r) + w * sin (α * r)
    let V (r : ℝ) := -(u * α) * sin (α * r) + (w * α) * cos (α * r)
    HasDerivAt A (V t) t ∧ HasDerivAt V (-(α ^ 2) * A t) t := by
  intro A V
  have hi := (hasDerivAt_id t).const_mul α
  have hc := (Real.hasDerivAt_cos (α * t)).comp t hi
  have hs := (Real.hasDerivAt_sin (α * t)).comp t hi
  constructor
  · convert (hc.const_mul u).add (hs.const_mul w) using 1
    · funext r
      rfl
    · dsimp only [V]
      ring
  · convert (hs.const_mul (-(u * α))).add (hc.const_mul (w * α)) using 1
    · funext r
      rfl
    · dsimp only [A]
      ring

/-- The power series in sine evaluates to the oscillator with the prescribed data. -/
private theorem kadec_powerSeries_sin_angle {α : ℝ} (hα : |α| ≤ 1 / 2) (u w : ℝ)
    {t : ℝ} (ht : t ∈ Ioo (-(π / 2)) (π / 2)) :
    kadecPowerSeries (kadecOscCoeff α u (α * w)) (sin t) =
      u * cos (α * t) + w * sin (α * t) := by
  let a := kadecOscCoeff α u (α * w)
  let A (r : ℝ) := kadecPowerSeries a (sin r)
  let V (r : ℝ) := kadecPowerSeries (kadecDerivCoeff a) (sin r) * cos r
  let A' (r : ℝ) := u * cos (α * r) + w * sin (α * r)
  let V' (r : ℝ) := -(u * α) * sin (α * r) + (w * α) * cos (α * r)
  let D (r : ℝ) := A r - A' r
  let Q (r : ℝ) := V r - V' r
  have hD (r : ℝ) (hr : r ∈ Ioo (-(π / 2)) (π / 2)) : HasDerivAt D (Q r) r :=
    (kadec_angle_derivatives (u := u) (v := α * w) hα hr).1.sub
      (kadec_wave_derivatives α u w r).1
  have hQ (r : ℝ) (hr : r ∈ Ioo (-(π / 2)) (π / 2)) :
      HasDerivAt Q (-(α ^ 2) * D r) r := by
    have he : HasDerivAt (V - V') (-(α ^ 2) * A r - (-(α ^ 2) * A' r)) r :=
      (kadec_angle_derivatives (u := u) (v := α * w) hα hr).2.sub
        (kadec_wave_derivatives α u w r).2
    rw [← mul_sub] at he
    exact he
  have hD0 : D 0 = 0 := by
    simp only [D, A, A', mul_zero, sin_zero, cos_zero, kadecPowerSeries_zero,
      a, kadecOscCoeff, mul_one, add_zero, sub_self]
  have hQ0 : Q 0 = 0 := by
    simp only [Q, V, V', sin_zero, cos_zero, kadecPowerSeries_zero,
      kadecDerivCoeff, a, kadecOscCoeff, Nat.cast_zero, zero_add, one_mul, mul_one, mul_zero]
    ring
  have h0 : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], half_pos pi_pos⟩
  exact sub_eq_zero.mp (kadec_oscillator_unique_zero hD hQ hD0 hQ0 h0 ht)

/-- A normalized recurrence factor of one parity. -/
private def kadecNormalizedFactor (p j : ℕ) (α : ℝ) : ℝ :=
  ((2 * (j : ℝ) + (p : ℝ)) ^ 2 - α ^ 2) /
    ((2 * (j : ℝ) + (p : ℝ) + 1) * (2 * (j : ℝ) + (p : ℝ) + 2))

/-- A product of successive recurrence factors of one parity. -/
private def kadecNormalizedProduct (p k : ℕ) (α : ℝ) : ℝ :=
  ∏ j ∈ Finset.range k, kadecNormalizedFactor p j α

/-- The coefficients of the cosine defect. -/
private def kadecEvenCoeff (α : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else -kadecOscCoeff α 1 0 n

/-- The coefficients of the sine component. -/
private def kadecOddCoeff (α : ℝ) (n : ℕ) : ℝ := kadecOscCoeff α 0 α n

/-- The sine series has zero even coefficients. -/
private theorem kadec_oscCoeff_sin_zero (α : ℝ) (k : ℕ) :
    kadecOscCoeff α 0 α (2 * k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, kadecOscCoeff, ih, mul_zero]

/-- The cosine series has zero odd coefficients. -/
private theorem kadec_oscCoeff_cos_zero (α : ℝ) (k : ℕ) :
    kadecOscCoeff α 1 0 (2 * k + 1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, kadecOscCoeff, ih, mul_zero]

/-- A sine coefficient of odd index is a normalized product. -/
private theorem kadecOddCoeff_formula (α : ℝ) (k : ℕ) :
    kadecOddCoeff α (2 * k + 1) = α * kadecNormalizedProduct 1 k α := by
  unfold kadecOddCoeff
  induction k with
  | zero => simp [kadecOscCoeff, kadecNormalizedProduct]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, kadecOscCoeff, ih]
    simp only [kadecNormalizedProduct, Finset.prod_range_succ, kadecNormalizedFactor,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring

/-- A positive even cosine index has a negative normalized product. -/
private theorem kadec_oscCoeff_cos_formula (α : ℝ) (k : ℕ) :
    kadecOscCoeff α 1 0 (2 * k + 2) = -(α ^ 2 / 2) * kadecNormalizedProduct 2 k α := by
  induction k with
  | zero => norm_num [kadecOscCoeff, kadecNormalizedProduct]; ring
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, kadecOscCoeff, ih]
    simp only [kadecNormalizedProduct, Finset.prod_range_succ, kadecNormalizedFactor,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- A positive even cosine-defect index has a nonnegative product formula. -/
private theorem kadecEvenCoeff_formula (α : ℝ) (k : ℕ) :
    kadecEvenCoeff α (2 * k + 2) = (α ^ 2 / 2) * kadecNormalizedProduct 2 k α := by
  rw [kadecEvenCoeff, ite_eq_right (by omega), kadec_oscCoeff_cos_formula, neg_mul, neg_neg]

/-- The recurrence numerator at a positive index is positive. -/
private theorem kadec_denominator_pos {p : ℕ} (hp : 1 ≤ p) (j : ℕ) {α : ℝ}
    (hα : |α| ≤ 1 / 2) : 0 < (2 * (j : ℝ) + (p : ℝ)) ^ 2 - α ^ 2 := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hx : (1 : ℝ) ≤ 2 * (j : ℝ) + p := by linarith
  have h₁ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hx 2
  have h₂ : α ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs α]
    exact pow_le_pow_left₀ (abs_nonneg _) hα 2
  linarith

/-- Products of positive-index recurrence factors are nonnegative. -/
private theorem kadecNormalizedProduct_nonneg {p k : ℕ} (hp : 1 ≤ p) {α : ℝ}
    (hα : |α| ≤ 1 / 2) : 0 ≤ kadecNormalizedProduct p k α := by
  unfold kadecNormalizedProduct
  refine Finset.prod_nonneg fun j _ ↦ div_nonneg (kadec_denominator_pos hp j hα).le ?_
  positivity

/-- The deficit of a product in the unit interval is bounded by the summed deficits. -/
private theorem kadec_prod_one_sub_ge_one_sub_sum {ι : Type*}
    (s : Finset ι) (f : ι → ℝ)
    (h₀ : ∀ i ∈ s, 0 ≤ f i) (h₁ : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h₀' j (hj : j ∈ s) := h₀ j (Finset.mem_insert_of_mem hj)
    have h₁' j (hj : j ∈ s) := h₁ j (Finset.mem_insert_of_mem hj)
    have hf := h₀ i (Finset.mem_insert_self _ _)
    have hf' := sub_nonneg.mpr (h₁ i (Finset.mem_insert_self _ _))
    have hsum : 0 ≤ ∑ j ∈ s, f j := Finset.sum_nonneg h₀'
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    calc
      _ ≤ (1 - f i) * (1 - ∑ j ∈ s, f j) := by nlinarith [mul_nonneg hf hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih h₀' h₁') hf'

/-- A telescoping comparison bounds reciprocal recurrence numerators by two. -/
private theorem kadec_sum_inv_le_two {p : ℕ} (hp : 1 ≤ p) (k : ℕ) {a : ℝ}
    (ha : |a| ≤ 1 / 2) :
    (∑ j ∈ Finset.range k, ((2 * (j : ℝ) + (p : ℝ)) ^ 2 - a ^ 2)⁻¹) ≤ 2 := by
  let g (j : ℕ) := ((j : ℝ) + 1 / 2)⁻¹
  have hg (j : ℕ) : ((j : ℝ) + 1 / 2) * ((j : ℝ) + 3 / 2) ≤
      (2 * (j : ℝ) + (p : ℝ)) ^ 2 - a ^ 2 := by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have he : (2 * (j : ℝ) + 1) ^ 2 ≤ (2 * (j : ℝ) + p) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hα : a ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs a]
      exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    nlinarith [sq_nonneg (j : ℝ)]
  calc
    _ ≤ ∑ j ∈ Finset.range k, (((j : ℝ) + 1 / 2) * ((j : ℝ) + 3 / 2))⁻¹ :=
      Finset.sum_le_sum fun j _ ↦ inv_anti₀ (by positivity) (hg j)
    _ = ∑ j ∈ Finset.range k, (g j - g (j + 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [g]
      push_cast
      have h₁ : 0 < (j : ℝ) + 1 / 2 := by positivity
      have h₂ : 0 < (j : ℝ) + 3 / 2 := by positivity
      have he : (j : ℝ) + 1 + 1 / 2 = (j : ℝ) + 3 / 2 := by ring
      rw [he]
      field_simp
      ring
    _ = g 0 - g k := Finset.sum_range_sub' g k
    _ ≤ _ := by
      have h : 0 ≤ g k := by dsimp only [g]; positivity
      have h0 : g 0 = 2 := by norm_num [g]
      linarith

/-- Compare two normalized products by estimating their total relative deficit. -/
private theorem kadec_product_compare {p : ℕ} (hp : 1 ≤ p) (k : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    (1 - 2 * (b ^ 2 - a ^ 2)) * kadecNormalizedProduct p k a ≤
      kadecNormalizedProduct p k b := by
  have ha' : |a| ≤ 1 / 2 := by rw [abs_of_nonneg ha]; exact hab.trans hb
  have hb' : |b| ≤ 1 / 2 := by rwa [abs_of_nonneg (ha.trans hab)]
  let d := b ^ 2 - a ^ 2
  have hd : 0 ≤ d := sub_nonneg.mpr (pow_le_pow_left₀ ha hab 2)
  let f (j : ℕ) := d / ((2 * (j : ℝ) + (p : ℝ)) ^ 2 - a ^ 2)
  have he (j : ℕ) : kadecNormalizedFactor p j b =
      kadecNormalizedFactor p j a * (1 - f j) := by
    have hden := (kadec_denominator_pos hp j ha').ne'
    dsimp only [kadecNormalizedFactor, f, d]
    field_simp
    ring
  have hf₀ (j : ℕ) : 0 ≤ f j := div_nonneg hd (kadec_denominator_pos hp j ha').le
  have hf₁ (j : ℕ) : f j ≤ 1 := by
    apply (div_le_iff₀ (kadec_denominator_pos hp j ha')).2
    rw [one_mul]
    linarith [kadec_denominator_pos hp j hb']
  have hsum : (∑ j ∈ Finset.range k, f j) ≤ 2 * d := by
    simp only [f, div_eq_mul_inv, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (kadec_sum_inv_le_two hp k ha') hd).trans_eq (mul_comm _ _)
  have hprod := (sub_le_sub_left hsum 1).trans
    (kadec_prod_one_sub_ge_one_sub_sum (Finset.range k) f (fun j _ ↦ hf₀ j) (fun j _ ↦ hf₁ j))
  calc
    _ ≤ kadecNormalizedProduct p k a * ∏ j ∈ Finset.range k, (1 - f j) := by
      rw [mul_comm (1 - 2 * _)]
      exact mul_le_mul_of_nonneg_left hprod (kadecNormalizedProduct_nonneg hp ha')
    _ = _ := by
      simp only [kadecNormalizedProduct, ← Finset.prod_mul_distrib, ← he]

/-- Positive odd coefficients increase with the frequency up to one half. -/
private theorem kadec_odd_product_monotone (k : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    a * kadecNormalizedProduct 1 k a ≤ b * kadecNormalizedProduct 1 k b := by
  have hb₀ : 0 ≤ b := ha.trans hab
  have ha' : |a| ≤ 1 / 2 := by rw [abs_of_nonneg ha]; exact hab.trans hb
  have hs : 2 * b * (a + b) ≤ 1 := by
    have hab₁ : a + b ≤ 1 := by linarith
    have hh := mul_le_mul_of_nonneg_left hab₁ (by positivity : 0 ≤ 2 * b)
    linarith
  have hscale : a ≤ b * (1 - 2 * (b ^ 2 - a ^ 2)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hs)]
  calc
    _ ≤ (b * (1 - 2 * (b ^ 2 - a ^ 2))) * kadecNormalizedProduct 1 k a :=
      mul_le_mul_of_nonneg_right hscale (kadecNormalizedProduct_nonneg le_rfl ha')
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (kadec_product_compare le_rfl k ha hab hb) hb₀

/-- Positive even defect coefficients increase with the frequency up to one half. -/
private theorem kadec_even_product_monotone (k : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    (a ^ 2 / 2) * kadecNormalizedProduct 2 k a ≤
      (b ^ 2 / 2) * kadecNormalizedProduct 2 k b := by
  have ha' : |a| ≤ 1 / 2 := by rw [abs_of_nonneg ha]; exact hab.trans hb
  have hSq : b ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (ha.trans hab) hb 2
  have hdiff : 0 ≤ b ^ 2 - a ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ ha hab 2)
  have hscale : a ^ 2 / 2 ≤ (b ^ 2 / 2) * (1 - 2 * (b ^ 2 - a ^ 2)) := by
    nlinarith [mul_nonneg hdiff (by linarith : 0 ≤ 1 - 2 * b ^ 2)]
  have hp : (1 : ℕ) ≤ 2 := by norm_num
  calc
    _ ≤ ((b ^ 2 / 2) * (1 - 2 * (b ^ 2 - a ^ 2))) * kadecNormalizedProduct 2 k a :=
      mul_le_mul_of_nonneg_right hscale (kadecNormalizedProduct_nonneg hp ha')
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (kadec_product_compare hp k ha hab hb) (by positivity)

/-- Each product depends only on the square of the frequency. -/
private theorem kadecNormalizedProduct_abs (p k : ℕ) (a : ℝ) :
    kadecNormalizedProduct p k |a| = kadecNormalizedProduct p k a := by
  simp only [kadecNormalizedProduct, kadecNormalizedFactor, sq_abs]

/-- Both coefficient families admit a common parameter bound in absolute value. -/
private theorem kadecCoeff_abs_le {a b : ℝ} (hab : |a| ≤ b) (hb : b ≤ 1 / 2)
    (n : ℕ) : |kadecEvenCoeff a n| ≤ kadecEvenCoeff b n ∧
      |kadecOddCoeff a n| ≤ kadecOddCoeff b n := by
  rcases n with _ | n
  · simp [kadecEvenCoeff, kadecOddCoeff, kadecOscCoeff]
  have hn : n + 1 = 2 * (n / 2) + 1 ∨ n + 1 = 2 * (n / 2) + 2 := by omega
  rcases hn with h | h
  · rw [h]
    constructor
    · simp [kadecEvenCoeff, kadec_oscCoeff_cos_zero]
    · rw [kadecOddCoeff_formula, kadecOddCoeff_formula, abs_mul,
        abs_of_nonneg (kadecNormalizedProduct_nonneg le_rfl (hab.trans hb))]
      simpa only [kadecNormalizedProduct_abs] using
        kadec_odd_product_monotone (n / 2) (abs_nonneg a) hab hb
  · rw [h]
    constructor
    · rw [kadecEvenCoeff_formula, kadecEvenCoeff_formula,
        abs_of_nonneg (mul_nonneg (by positivity)
          (kadecNormalizedProduct_nonneg (by norm_num) (hab.trans hb)))]
      simpa only [sq_abs, kadecNormalizedProduct_abs] using
        kadec_even_product_monotone (n / 2) (abs_nonneg a) hab hb
    · rw [show 2 * (n / 2) + 2 = 2 * (n / 2 + 1) by omega]
      simp only [kadecOddCoeff, kadec_oscCoeff_sin_zero, abs_zero, le_refl]

/-- The oscillator series is absolutely convergent at arguments of modulus below one. -/
private theorem summable_kadec_oscCoeff {α u v x : ℝ} (hα : |α| ≤ 1 / 2) (hx : |x| < 1) :
    Summable fun n : ℕ ↦ kadecOscCoeff α u v n * x ^ n := by
  let M := max |u| |v|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  apply summable_kadec_series_of_le (M := M) _ hx
  intro n
  exact (abs_kadecOscCoeff_le hα n).trans (le_mul_of_one_le_right hM
    (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))

/-- The odd coefficients sum to sine in the sine coordinate. -/
private theorem hasSum_kadecOddCoeff_sin {α t : ℝ} (hα : |α| ≤ 1 / 2)
    (ht : t ∈ Ioo (-(π / 2)) (π / 2)) :
    HasSum (fun n : ℕ ↦ kadecOddCoeff α n * sin t ^ n) (sin (α * t)) := by
  have he := kadec_powerSeries_sin_angle hα 0 1 ht
  simp only [mul_one, zero_mul, one_mul, zero_add] at he
  rw [← he, kadecPowerSeries]
  exact (summable_kadec_oscCoeff hα (abs_sin_lt_one_of_mem_kadecInterval ht)).hasSum

/-- The even coefficients sum to the cosine defect in the sine coordinate. -/
private theorem hasSum_kadecEvenCoeff_sin {α t : ℝ} (hα : |α| ≤ 1 / 2)
    (ht : t ∈ Ioo (-(π / 2)) (π / 2)) :
    HasSum (fun n : ℕ ↦ kadecEvenCoeff α n * sin t ^ n) (1 - cos (α * t)) := by
  have he := kadec_powerSeries_sin_angle hα 1 0 ht
  simp only [mul_zero, zero_mul, add_zero, one_mul] at he
  have hA := (summable_kadec_oscCoeff (u := 1) (v := 0)
    hα (abs_sin_lt_one_of_mem_kadecInterval ht)).hasSum
  rw [← kadecPowerSeries, he] at hA
  have hδ : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) 1 :=
    hasSum_ite_eq 0 1
  have h := hδ.sub hA
  convert h using 1
  funext n
  by_cases hn : n = 0
  · subst n
    simp [kadecEvenCoeff, kadecOscCoeff]
  · simp only [kadecEvenCoeff, ite_eq_right hn, neg_mul, zero_sub]

/-- Continuity at the endpoint bounds all the partial sums of positive coefficients. -/
private theorem kadec_sum_coeff_le_of_angle (a : ℕ → ℝ) (ha : ∀ n : ℕ, 0 ≤ a n)
    (F : ℝ → ℝ) (hF : Continuous F)
    (hSum : ∀ t ∈ Ioo (-(π / 2)) (π / 2), HasSum (fun n : ℕ ↦ a n * sin t ^ n) (F t)) :
    Summable a ∧ ∑' n : ℕ, a n ≤ F (π / 2) := by
  have hp : 0 < π / 2 := half_pos pi_pos
  have hfinite (s : Finset ℕ) : (∑ n ∈ s, a n) ≤ F (π / 2) := by
    let T := {t : ℝ | (∑ n ∈ s, a n * sin t ^ n) ≤ F t}
    have hClosed : IsClosed T := isClosed_le (continuous_finsetSum _ fun n _ ↦
      (Real.continuous_sin.pow n).const_mul _) hF
    have hsub : Ico (0 : ℝ) (π / 2) ⊆ T := by
      intro t ht
      have ht' : t ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [ht.1], ht.2⟩
      have h := hSum t ht'
      have hs := h.summable.sum_le_tsum s (fun n _ ↦
        mul_nonneg (ha n) (pow_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1
          (by linarith [ht.2, pi_pos])) _))
      rwa [h.tsum_eq] at hs
    have hmem : π / 2 ∈ closure (Ico (0 : ℝ) (π / 2)) := by
      rw [closure_Ico hp.ne]
      exact ⟨hp.le, le_rfl⟩
    have h := closure_minimal hsub hClosed hmem
    simpa only [T, mem_ofPred_eq, sin_pi_div_two, one_pow, mul_one] using h
  have hs := summable_of_sum_le ha hfinite
  exact ⟨hs, hs.tsum_le_of_sum_le hfinite⟩

/-- The two positive coefficient sums are bounded by their half-period values. -/
private theorem sum_kadecCoeffs_le {b : ℝ} (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 2) :
    (Summable (kadecEvenCoeff b) ∧ ∑' n : ℕ, kadecEvenCoeff b n ≤ 1 - cos (b * (π / 2))) ∧
    (Summable (kadecOddCoeff b) ∧ ∑' n : ℕ, kadecOddCoeff b n ≤ sin (b * (π / 2))) := by
  have hb' : |b| ≤ 1 / 2 := by rwa [abs_of_nonneg hb₀]
  have hnon (n : ℕ) := kadecCoeff_abs_le (by rw [abs_of_nonneg hb₀]) hb n
  constructor
  · exact kadec_sum_coeff_le_of_angle _ (fun n ↦ (abs_nonneg _).trans (hnon n).1) _
      (by fun_prop) fun _ ht ↦ hasSum_kadecEvenCoeff_sin hb' ht
  · exact kadec_sum_coeff_le_of_angle _ (fun n ↦ (abs_nonneg _).trans (hnon n).2) _
      (by fun_prop) fun _ ht ↦ hasSum_kadecOddCoeff_sin hb' ht

/-- If `0 ≤ b ≤ 1/2`, the angular exponential difference `exp (i α t) - 1`
has a series in powers of `sin t` for `|t| < π/2`, uniformly for `|α| ≤ b`.
A common summable majorant for the coefficients has sum at most
`1 - cos (b * (π/2)) + sin (b * (π/2))`. -/
theorem exists_hasSum_exp_mul_I_sub_one_majorized {b : ℝ} (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 2) :
    ∃ (d : ℕ → ℝ) (c : ℝ → ℕ → ℂ), (∀ n, 0 ≤ d n) ∧ Summable d ∧
      (∑' n, d n) ≤ 1 - cos (b * (π / 2)) + sin (b * (π / 2)) ∧
      (∀ α : ℝ, |α| ≤ b → ∀ n : ℕ, ‖c α n‖ ≤ d n) ∧
      ∀ α : ℝ, |α| ≤ b → ∀ t ∈ Ioo (-(π / 2)) (π / 2),
        HasSum (fun n : ℕ ↦ c α n * (sin t : ℂ) ^ n)
          (Complex.exp (((α * t : ℝ) : ℂ) * Complex.I) - 1) := by
  let d (n : ℕ) := kadecEvenCoeff b n + kadecOddCoeff b n
  let c (α : ℝ) (n : ℕ) : ℂ :=
    -(kadecEvenCoeff α n : ℂ) + Complex.I * (kadecOddCoeff α n : ℂ)
  have hc : |b| ≤ b := by rw [abs_of_nonneg hb₀]
  obtain ⟨⟨he, he'⟩, ⟨ho, ho'⟩⟩ := sum_kadecCoeffs_le hb₀ hb
  refine ⟨d, c, fun n ↦ ?_, he.add ho, ?_, ?_, ?_⟩
  · have hn := kadecCoeff_abs_le hc hb n
    exact add_nonneg ((abs_nonneg _).trans hn.1) ((abs_nonneg _).trans hn.2)
  · rw [show (∑' n, d n) = (∑' n, kadecEvenCoeff b n) + ∑' n, kadecOddCoeff b n from
      he.tsum_add ho]
    exact add_le_add he' ho'
  · intro α hα n
    have hc' : ‖c α n‖ ≤ |kadecEvenCoeff α n| + |kadecOddCoeff α n| := by
      simpa only [c, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
        using norm_add_le (-(kadecEvenCoeff α n : ℂ)) (Complex.I * (kadecOddCoeff α n : ℂ))
    exact hc'.trans (add_le_add (kadecCoeff_abs_le hα hb n).1 (kadecCoeff_abs_le hα hb n).2)
  · intro α hα t ht
    have hE := Complex.ofRealCLM.hasSum (hasSum_kadecEvenCoeff_sin (hα.trans hb) ht)
    have hO := Complex.ofRealCLM.hasSum (hasSum_kadecOddCoeff_sin (hα.trans hb) ht)
    have hSum := hE.neg.add (hO.mul_left Complex.I)
    convert hSum using 1
    · funext n
      simp only [c, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    · rw [Complex.exp_ofReal_mul_I]
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_sub, Complex.ofReal_one]
      ring


end CKMA
