/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CKMA.Analysis.Complex.Univalent.Area
import CKMA.Analysis.Complex.Univalent.CirclePairing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SquareRoots
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Koebe's quarter and derivative distortion theorems

The odd square-root transform and the area theorem bound the second Taylor
coefficient of a normalized univalent function. Applying this estimate to an
omitted-value transform yields the quarter theorem. Applying it at each point
after composing with a disk automorphism bounds the logarithmic derivative of
the derivative of the original map and gives the sharp distortion estimates.

Adapted from Bastiaan J. Braams's `lean-CA/ComplexAnalysis/Koebe.lean`,
`KoebeDistortion.lean` and `KoebeGrowth.lean`. The holomorphic branches
and disk automorphism identities use TauCeti.
-/

public noncomputable section

open Complex Function Set Metric Filter MeasureTheory intervalIntegral
open scoped Topology ComplexConjugate ENNReal Real

namespace CKMA

section Koebe

variable {f : ℂ → ℂ}

/-- The divided difference `f z / z` of a normalized injective map is holomorphic and
nonvanishing on the disc. -/
theorem dslope_ne_zero_of_injOn_zero
    (hinj : InjOn f (ball 0 1)) (hf0 : f 0 = 0) (hf1 : deriv f 0 = 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, hf1]
    exact one_ne_zero
  · rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hf0, sub_zero]
    refine div_ne_zero (fun h ↦ hz0 ?_) hz0
    exact hinj hz (mem_ball_self one_pos) (h.trans hf0.symm)

/-- The normalized odd square-root transform is injective on the disk. -/
private theorem injOn_sqrt_transform {q : ℂ → ℂ} (hinj : InjOn f (ball 0 1))
    (hf0 : f 0 = 0) (hqsq : ∀ z ∈ ball (0 : ℂ) 1, q z ^ 2 = dslope f 0 z)
    (hqne : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0) :
    InjOn (fun z ↦ z * q (z ^ 2)) (ball 0 1) := by
  -- `F z = z q (z²)` is odd with `F² = f (z²)`, hence injective
  have hsq : ∀ z ∈ ball (0 : ℂ) 1, z ^ 2 ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_pow]
    have := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have hFsq : ∀ z ∈ ball (0 : ℂ) 1, (z * q (z ^ 2)) ^ 2 = f (z ^ 2) := fun z hz ↦ by
    rw [mul_pow, hqsq _ (hsq z hz)]
    by_cases hz0 : z = 0
    · simp [hz0, hf0]
    · rw [dslope_of_ne _ (pow_ne_zero 2 hz0), slope_def_field, sub_zero, hf0, sub_zero,
        mul_div_cancel₀ _ (pow_ne_zero 2 hz0)]
  intro z₁ hz₁ z₂ hz₂ he
  have h2 : z₁ ^ 2 = z₂ ^ 2 := hinj (hsq z₁ hz₁) (hsq z₂ hz₂)
    (by rw [← hFsq z₁ hz₁, ← hFsq z₂ hz₂]; exact congrArg (· ^ 2) he)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
  · exact h
  · -- `F` is odd, so `F z₂ = -F z₂ = 0`, forcing `z₂ = 0`
    simp only [h, neg_sq, neg_mul] at he
    have hF : z₂ * q (z₂ ^ 2) = 0 := by linear_combination -he / 2
    rcases mul_eq_zero.mp hF with hz | hz
    · rw [h, hz, neg_zero]
    · exact absurd hz (hqne _ (hsq z₂ hz₂))

/-- **The square-root transform.** For `f` holomorphic and injective on the unit disc with
`f 0 = 0` and `f' 0 = 1` there is a holomorphic nonvanishing `q` with `q 0 = 1`,
whose square is the divided difference of `f` at zero, with `q' 0 = a₂ / 2`.
The odd function `z ↦ z * q (z ^ 2)` is injective on the disc. -/
private theorem exists_sqrt_transform_with_sq (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) (hf0 : f 0 = 0) (hf1 : deriv f 0 = 1) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 1) ∧ q 0 = 1 ∧ (∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0) ∧
      deriv q 0 = taylorCoefficient f 2 / 2 ∧ InjOn (fun z ↦ z * q (z ^ 2)) (ball 0 1) ∧
        ∀ z ∈ ball (0 : ℂ) 1, q z ^ 2 = dslope f 0 z := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hU : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds h0
  -- a holomorphic square root of the divided difference `p = dslope f 0`
  have hp0 : ∀ z ∈ ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦
    dslope_ne_zero_of_injOn_zero hinj hf0 hf1 hz
  have hp00 : dslope f 0 0 = 1 := by rw [dslope_same, hf1]
  have hroots := ((convex_ball (0 : ℂ) 1).isSimplyConnected
    (nonempty_ball.mpr one_pos)).hasHolomorphicSquareRoots isOpen_ball
  obtain ⟨q₀, hq₀, hq₀sq⟩ := hroots.exists_differentiableOn_sq_eq
    ((differentiableOn_dslope hU).mpr hf) (by
      rintro ⟨z, hz, hz₀⟩
      exact hp0 z hz hz₀)
  -- normalize the root so that `q 0 = 1`
  have hq₀0 : q₀ 0 ^ 2 = 1 := (hq₀sq h0).trans hp00
  set q : ℂ → ℂ := fun z ↦ q₀ 0 * q₀ z
  have hqd : DifferentiableOn ℂ q (ball 0 1) :=
    (differentiableOn_const _).mul hq₀
  have hqsq : ∀ z ∈ ball (0 : ℂ) 1, q z ^ 2 = dslope f 0 z := fun z hz ↦ by
    simp only [q, mul_pow, hq₀0, one_mul, hq₀sq hz]
  have hq0 : q 0 = 1 := by simp only [q, ← sq, hq₀0]
  have hqne : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0 := fun z hz h ↦ by
    have := hqsq z hz
    rw [h, zero_pow two_ne_zero] at this
    exact hp0 z hz this.symm
  have hq' : deriv q 0 = taylorCoefficient f 2 / 2 := by
    have hqa : HasDerivAt q (deriv q 0) 0 := ((hqd 0 h0).differentiableAt hU).hasDerivAt
    have h1 : deriv (fun z ↦ q z ^ 2) 0 = 2 * deriv q 0 := by
      rw [(hqa.fun_pow 2).deriv, hq0]
      norm_num
    have h2 : deriv (fun z ↦ q z ^ 2) 0 = taylorCoefficient f 2 := by
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hU hqsq), ← taylorCoefficient_one,
        taylorCoefficient_dslope_zero hf one_pos 1]
    rw [← h2, h1]
    ring
  exact ⟨q, hqd, hq0, hqne, hq', injOn_sqrt_transform hinj hf0 hqsq hqne, hqsq⟩

/-- A normalized square-root transform gives an odd holomorphic injection. -/
theorem exists_sqrt_transform (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) (hf0 : f 0 = 0) (hf1 : deriv f 0 = 1) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 1) ∧ q 0 = 1 ∧ (∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0) ∧
      deriv q 0 = taylorCoefficient f 2 / 2 ∧ InjOn (fun z ↦ z * q (z ^ 2)) (ball 0 1) := by
  obtain ⟨q, hqd, hq0, hqne, hq', hFinj, _⟩ := exists_sqrt_transform_with_sq hf hinj hf0 hf1
  exact ⟨q, hqd, hq0, hqne, hq', hFinj⟩

/-- **The reciprocal of the square-root transform is of class `Σ`.** If `q` is holomorphic and
nonvanishing on the disc with `q 0 = 1` and `F z = z * q (z ^ 2)` is injective, then
`1 / F z = z⁻¹ + h z` for a holomorphic `h` whose first Taylor coefficient is `-q' 0`. -/
private theorem exists_sigma_of_sqrt_transform_eq_inv {q : ℂ → ℂ}
    (hqd : DifferentiableOn ℂ q (ball 0 1))
    (hq0 : q 0 = 1) (hqne : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0)
    (hFinj : InjOn (fun z ↦ z * q (z ^ 2)) (ball 0 1)) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧
      InjOn (fun z ↦ z⁻¹ + h z) (ball 0 1 \ {0}) ∧ taylorCoefficient h 1 = -deriv q 0 ∧
        h 0 = 0 ∧ ∀ z ∈ ball (0 : ℂ) 1 \ {0}, z⁻¹ + h z = (z * q (z ^ 2))⁻¹ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hU : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds h0
  have hsq : ∀ z ∈ ball (0 : ℂ) 1, z ^ 2 ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_pow]
    have := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  set u : ℂ → ℂ := fun w ↦ (q w)⁻¹ - 1
  have hu0 : u 0 = 0 := by simp [u, hq0]
  set D : ℂ → ℂ := dslope u 0
  have hDd : DifferentiableOn ℂ D (ball 0 1) :=
    (differentiableOn_dslope hU).mpr ((hqd.inv hqne).sub (differentiableOn_const _))
  have hg : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, z⁻¹ + z * D (z ^ 2) = (z * q (z ^ 2))⁻¹ := by
    rintro z ⟨hz, hz0⟩
    have hq' := hqne _ (hsq z hz)
    have hz0' : z ≠ 0 := hz0
    simp only [D, u, dslope_of_ne _ (pow_ne_zero 2 hz0'), slope_def_field, sub_zero, hu0]
    field_simp
    ring
  refine ⟨fun z ↦ z * D (z ^ 2), differentiableOn_id.mul (hDd.comp (differentiableOn_pow 2) hsq),
    ?_, ?_, by simp, hg⟩
  · intro z₁ hz₁ z₂ hz₂ he
    simp only [hg z₁ hz₁, hg z₂ hz₂, inv_inj] at he
    exact hFinj hz₁.1 hz₂.1 he
  · have hDa : HasDerivAt D (deriv D 0) 0 := ((hDd 0 h0).differentiableAt hU).hasDerivAt
    have hmul : HasDerivAt (fun z : ℂ ↦ z * D (z ^ 2))
        (1 * D (0 ^ 2) + 0 * (deriv D 0 * ((2 : ℕ) * (0 : ℂ) ^ (2 - 1)))) 0 :=
      (hasDerivAt_id' 0).mul (hDa.comp_of_eq 0 (hasDerivAt_pow 2 0) (by simp))
    rw [taylorCoefficient_one, hmul.deriv]
    have hqa : HasDerivAt q (deriv q 0) 0 := ((hqd 0 h0).differentiableAt hU).hasDerivAt
    have hinv : HasDerivAt (fun w ↦ (q w)⁻¹ - 1) (-(deriv q 0) / q 0 ^ 2) 0 :=
      (hqa.inv (hqne 0 h0)).sub_const 1
    simp [D, u, dslope_same, hinv.deriv, hq0]

/-- The reciprocal odd transform has a holomorphic correction to the simple pole. -/
theorem exists_sigma_of_sqrt_transform {q : ℂ → ℂ} (hqd : DifferentiableOn ℂ q (ball 0 1))
    (hq0 : q 0 = 1) (hqne : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0)
    (hFinj : InjOn (fun z ↦ z * q (z ^ 2)) (ball 0 1)) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧
      InjOn (fun z ↦ z⁻¹ + h z) (ball 0 1 \ {0}) ∧ taylorCoefficient h 1 = -deriv q 0 := by
  obtain ⟨h, hd, hi, h1, _, _⟩ := exists_sigma_of_sqrt_transform_eq_inv hqd hq0 hqne hFinj
  exact ⟨h, hd, hi, h1⟩

/-- **Bieberbach's theorem**: for `f` holomorphic and injective on the unit disc with `f 0 = 0`
and `f' 0 = 1`, the second Taylor coefficient satisfies `‖a₂‖ ≤ 2`. -/
theorem norm_taylorCoefficient_two_le (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1))
    (hf0 : f 0 = 0) (hf1 : deriv f 0 = 1) : ‖taylorCoefficient f 2‖ ≤ 2 := by
  obtain ⟨q, hqd, hq0, hqne, hq', hFinj⟩ := exists_sqrt_transform hf hinj hf0 hf1
  obtain ⟨h, hhd, hinj', hh1⟩ := exists_sigma_of_sqrt_transform hqd hq0 hqne hFinj
  have := norm_taylorCoefficient_one_le hhd hinj'
  rw [hh1, hq', norm_neg, norm_div, norm_ofNat] at this
  linarith

/-- **Bieberbach's theorem** in terms of the second derivative: `‖f'' 0‖ ≤ 4`. -/
theorem norm_iteratedDeriv_two_le (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) (hf0 : f 0 = 0) (hf1 : deriv f 0 = 1) :
    ‖iteratedDeriv 2 f 0‖ ≤ 4 := by
  have := norm_taylorCoefficient_two_le hf hinj hf0 hf1
  rw [taylorCoefficient, norm_mul, norm_inv, norm_natCast, Nat.factorial_two,
    Nat.cast_ofNat] at this
  linarith

/-- Equality in the first coefficient bound for class Σ forces all the higher Taylor
coefficients of the holomorphic part to vanish. -/
private theorem taylorCoefficient_eq_zero_of_norm_taylorCoefficient_one_eq_one {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1))
    (hinj : InjOn (fun z ↦ z⁻¹ + h z) (ball 0 1 \ {0}))
    (h1 : ‖taylorCoefficient h 1‖ = 1) {n : ℕ} (hn : 1 < n) :
    taylorCoefficient h n = 0 := by
  let c (k : ℕ) := (k : ℝ) * ‖taylorCoefficient h k‖ ^ 2
  have H := ((summable_mul_norm_taylorCoefficient_sq hh hinj).sum_le_tsum {1, n}
    (fun k _ ↦ by positivity)).trans (tsum_mul_norm_taylorCoefficient_sq_le hh hinj)
  have hsum : c 1 + c n ≤ 1 := by
    rw [Finset.sum_insert (by simpa using hn.ne), Finset.sum_singleton] at H
    exact H
  have h10 : c 1 = 1 := by simp only [c, h1, Nat.cast_one, one_pow, one_mul]
  rw [h10] at hsum
  have hc : (n : ℝ) * ‖taylorCoefficient h n‖ ^ 2 ≤ 0 := by
    change c n ≤ 0
    linarith only [hsum]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans hn)
  have hz : ‖taylorCoefficient h n‖ = 0 := by
    have hsq := nonpos_of_mul_nonpos_right hc hn'
    nlinarith [norm_nonneg (taylorCoefficient h n)]
  exact norm_eq_zero.mp hz

/-- A holomorphic function with only the first Taylor coefficient is linear on the disk. -/
private theorem eq_taylorCoefficient_one_mul_of_coeffs {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (h0 : h 0 = 0)
    (hcoeff : ∀ n : ℕ, 1 < n → taylorCoefficient h n = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    h z = taylorCoefficient h 1 * z := by
  have hs : HasSum (fun n : ℕ ↦ taylorCoefficient h n * z ^ n) (h z) := by
    convert Complex.hasSum_taylorSeries_on_ball hh hz using 2 with n
    simp only [taylorCoefficient, sub_zero, smul_eq_mul]
    ring
  rw [← hs.tsum_eq, tsum_eq_single 1]
  · rw [pow_one]
  intro n hn
  by_cases hn0 : n = 0
  · simp [hn0, h0]
  · rw [hcoeff n (by omega), zero_mul]

/-- The area equality for an extremal second coefficient identifies the reciprocal
square root transform with the normalized linear factor. -/
private theorem inv_eq_one_sub_mul_of_sigma_eq_linear {q h : ℂ → ℂ}
    (hq0 : q 0 = 1) {c : ℂ}
    (hh : ∀ z ∈ ball (0 : ℂ) 1, h z = -c * z)
    (hrec : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, z⁻¹ + h z = (z * q (z ^ 2))⁻¹)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : (q w)⁻¹ = 1 - c * w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [hq0]
  obtain ⟨z, he⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) (by decide)
  have hz0 : z ≠ 0 := fun h ↦ hw0 (by rw [← he, h]; norm_num)
  have hz : z ∈ ball (0 : ℂ) 1 := by
    have H := mem_ball_zero_iff.1 hw
    rw [← he, norm_pow] at H
    exact mem_ball_zero_iff.2 (by nlinarith [norm_nonneg z])
  have H := hrec z ⟨hz, hz0⟩
  rw [hh z hz, mul_inv_rev, he] at H
  calc
    (q w)⁻¹ = z * ((q w)⁻¹ * z⁻¹) := by field_simp [hz0]
    _ = z * (z⁻¹ + -c * z) := congrArg (z * ·) H.symm
    _ = 1 - c * w := by rw [← he]; field_simp [hz0]; ring

/-- Equality in Bieberbach's second coefficient bound characterizes the rotations of the
Koebe function. -/
theorem eqOn_of_norm_taylorCoefficient_two_eq_two {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1))
    (hf0 : f 0 = 0) (hf1 : deriv f 0 = 1) (h2 : ‖taylorCoefficient f 2‖ = 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun z ↦ z / (1 - c * z) ^ 2) (ball 0 1) := by
  obtain ⟨q, hqd, hq0, hqne, hq', hFinj, hqsq⟩ := exists_sqrt_transform_with_sq hf hinj hf0 hf1
  obtain ⟨h, hhd, hinj', hh1, hh0, hrec⟩ := exists_sigma_of_sqrt_transform_eq_inv hqd hq0 hqne hFinj
  let c := deriv q 0
  have hc : ‖c‖ = 1 := by
    rw [show c = _ from hq', norm_div, h2, norm_ofNat]
    norm_num
  have hh1' : ‖taylorCoefficient h 1‖ = 1 := by rw [hh1, norm_neg, hc]
  have hcoeff : ∀ n : ℕ, 1 < n → taylorCoefficient h n = 0 := fun n hn ↦
    taylorCoefficient_eq_zero_of_norm_taylorCoefficient_one_eq_one hhd hinj' hh1' hn
  have hlin : ∀ z ∈ ball (0 : ℂ) 1, h z = -c * z := fun z hz ↦
    (eq_taylorCoefficient_one_mul_of_coeffs hhd hh0 hcoeff hz).trans (congrArg (· * z) hh1)
  refine ⟨c, hc, fun w hw ↦ ?_⟩
  have hqr : (q w)⁻¹ = 1 - c * w := inv_eq_one_sub_mul_of_sigma_eq_linear hq0 hlin hrec hw
  change f w = w / (1 - c * w) ^ 2
  have hfw : f w = w * q w ^ 2 := by
    have H := sub_smul_dslope_of_zero hf0 w
    simpa only [sub_zero, smul_eq_mul, ← hqsq w hw] using H.symm
  rw [hfw, ← hqr, inv_pow, div_inv_eq_mul]

/-- The quadratic coefficient of the correction term in the omitted-value transform. -/
private theorem taylorCoefficient_omittedValueCorrection {v : ℂ → ℂ} {w : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hf0 : f 0 = 0) (hf1 : deriv f 0 = 1)
    (hvd : DifferentiableOn ℂ v (ball 0 1)) (hv0 : v 0 = 1) :
    taylorCoefficient (fun z ↦ f z ^ 2 * v z / w) 2 = 1 / w := by
  have hU : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  set K : ℂ → ℂ := fun z ↦ dslope f 0 z ^ 2 * v z / w with hK_def
  have hKd : DifferentiableOn ℂ K (ball 0 1) :=
    ((((differentiableOn_dslope hU).mpr hf).pow 2).mul hvd).div_const w
  have hGK : (fun z ↦ f z ^ 2 * v z / w) = fun z ↦ z ^ 2 * K z := by
    funext z
    have hz : f z = z * dslope f 0 z := by
      have := sub_smul_dslope f 0 z
      rw [sub_zero, hf0, sub_zero, smul_eq_mul] at this
      exact this.symm
    simp only [hK_def]
    rw [hz]
    ring
  have := taylorCoefficient_pow_mul hKd one_pos 2 0
  rw [zero_add, taylorCoefficient_zero] at this
  rw [hGK, this, hK_def]
  dsimp only
  rw [dslope_same, hf1, hv0]
  ring

/-- A normalized schlicht function omitting `w` has a normalized schlicht transform
whose second coefficient is shifted by `1 / w`. -/
private theorem exists_omittedValueTransform (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) (hf0 : f 0 = 0) (hf1 : deriv f 0 = 1) {w : ℂ}
    (hwf : w ∉ f '' ball 0 1) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ InjOn F (ball 0 1) ∧
      F 0 = 0 ∧ deriv F 0 = 1 ∧ taylorCoefficient F 2 = taylorCoefficient f 2 + 1 / w := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hU : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds h0
  have hw0 : w ≠ 0 := fun h ↦ hwf ⟨0, h0, by rw [hf0, h]⟩
  have hfw : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ w := fun z hz h ↦ hwf ⟨z, hz, h⟩
  -- the transformed map `F = f / (1 - f / w) = f + f² v / w`
  set v : ℂ → ℂ := fun z ↦ (1 - f z / w)⁻¹ with hv_def
  have hvne : ∀ z ∈ ball (0 : ℂ) 1, 1 - f z / w ≠ 0 := fun z hz h ↦ by
    apply hfw z hz
    have : f z / w = 1 := by linear_combination -h
    rwa [div_eq_one_iff_eq hw0] at this
  have hvd : DifferentiableOn ℂ v (ball 0 1) :=
    ((differentiableOn_const _).sub (hf.div_const w)).inv hvne
  have hv0 : v 0 = 1 := by
    rw [hv_def]
    simp [hf0]
  set G : ℂ → ℂ := fun z ↦ f z ^ 2 * v z / w with hG_def
  set F : ℂ → ℂ := fun z ↦ f z + G z with hF_def
  have hGd : DifferentiableOn ℂ G (ball 0 1) := ((hf.pow 2).mul hvd).div_const w
  have hFd : DifferentiableOn ℂ F (ball 0 1) := hf.add hGd
  have hFmul : ∀ z ∈ ball (0 : ℂ) 1, F z = f z * v z := by
    intro z hz
    have hv1 : (1 - f z / w)⁻¹ * (1 - f z / w) = 1 := inv_mul_cancel₀ (hvne z hz)
    simp only [hF_def, hG_def, hv_def]
    linear_combination (-(f z)) * hv1
  have hF0 : F 0 = 0 := by rw [hFmul 0 h0, hf0, zero_mul]
  have hF1 : deriv F 0 = 1 := by
    have hev : F =ᶠ[𝓝 0] fun z ↦ f z * v z := by
      filter_upwards [hU] with z hz
      exact hFmul z hz
    rw [hev.deriv_eq]
    have hfa : HasDerivAt f (deriv f 0) 0 := ((hf 0 h0).differentiableAt hU).hasDerivAt
    have hva : HasDerivAt v (deriv v 0) 0 := ((hvd 0 h0).differentiableAt hU).hasDerivAt
    have hmul : HasDerivAt (fun z ↦ f z * v z) (deriv f 0 * v 0 + f 0 * deriv v 0) 0 :=
      hfa.mul hva
    rw [hmul.deriv, hf0, hv0, hf1]
    ring
  have hFinj : InjOn F (ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ he
    rw [hFmul z₁ hz₁, hFmul z₂ hz₂] at he
    simp only [hv_def, ← div_eq_mul_inv] at he
    have hcross := (div_eq_div_iff (hvne z₁ hz₁) (hvne z₂ hz₂)).mp he
    exact hinj hz₁ hz₂ (by linear_combination hcross)
  -- the second coefficient of `F` is `a₂ + 1 / w`
  have hF2 : taylorCoefficient F 2 = taylorCoefficient f 2 + 1 / w := by
    rw [hF_def, taylorCoefficient_add hf hGd one_pos 2]
    exact congrArg (taylorCoefficient f 2 + ·)
      (taylorCoefficient_omittedValueCorrection hf hf0 hf1 hvd hv0)
  exact ⟨F, hFd, hFinj, hF0, hF1, hF2⟩

/-- **The Koebe one-quarter theorem**: the image of the unit disc under a holomorphic injective
map `f` with `f 0 = 0` and `f' 0 = 1` contains the disc of radius `1 / 4`. -/
theorem ball_subset_image_of_injOn (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) (hf0 : f 0 = 0) (hf1 : deriv f 0 = 1) :
    ball (0 : ℂ) (1 / 4) ⊆ f '' ball 0 1 := by
  intro w hw
  by_contra hwf
  have hw0 : w ≠ 0 := fun h ↦ hwf ⟨0, mem_ball_self one_pos, hf0.trans h.symm⟩
  obtain ⟨F, hFd, hFinj, hF0, hF1, hF2⟩ := exists_omittedValueTransform hf hinj hf0 hf1 hwf
  -- Bieberbach's bound for `F` and for `f`
  have hB := norm_taylorCoefficient_two_le hFd hFinj hF0 hF1
  have hA := norm_taylorCoefficient_two_le hf hinj hf0 hf1
  rw [hF2] at hB
  have h4 : ‖1 / w‖ ≤ 4 := by
    have := norm_sub_le (taylorCoefficient f 2 + 1 / w) (taylorCoefficient f 2)
    rw [add_sub_cancel_left] at this
    linarith
  rw [norm_div, norm_one, one_div] at h4
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hw' : ‖w‖ < 1 / 4 := mem_ball_zero_iff.mp hw
  have h5 : (1 : ℝ) ≤ ‖w‖ * 4 := by
    calc (1 : ℝ) = ‖w‖ * ‖w‖⁻¹ := (mul_inv_cancel₀ hwpos.ne').symm
      _ ≤ ‖w‖ * 4 := by gcongr
  linarith

end Koebe

section KoebeDistortion
open TauCeti

variable {f : ℂ → ℂ}

/-- The scalar Möbius map sending a disk point to zero. -/
private def koebeDiscMobius (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

/-- The derivative of the scalar disc Möbius map. -/
private theorem deriv_koebeDiscMobius {a z : ℂ} (hz : 1 - conj a * z ≠ 0) :
    deriv (koebeDiscMobius a) z = (1 - (normSq a : ℂ)) / (1 - conj a * z) ^ 2 := by
  have h : deriv (koebeDiscMobius a) z = _ :=
    (TauCeti.hasDerivAt_unitDiscMoebiusFormula a z hz).deriv
  rw [h, Complex.normSq_eq_conj_mul_self]

/-- **The second derivative of a disc Möbius transformation at `0`**, as a `HasDerivAt`
statement for `deriv (koebeDiscMobius a)` itself. -/
private theorem hasDerivAt_deriv_koebeDiscMobius_zero (a : ℂ) :
    HasDerivAt (deriv (koebeDiscMobius a)) (2 * conj a * (1 - (normSq a : ℂ))) 0 := by
  have hopen : IsOpen {w : ℂ | 1 - conj a * w ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have h0 : (0 : ℂ) ∈ {w : ℂ | 1 - conj a * w ≠ 0} := by simp
  have hev : deriv (koebeDiscMobius a) =ᶠ[𝓝 (0 : ℂ)]
      fun w ↦ (1 - (normSq a : ℂ)) / (1 - conj a * w) ^ 2 := by
    filter_upwards [hopen.mem_nhds h0] with w hw
    exact deriv_koebeDiscMobius hw
  -- differentiate the explicit rational formula at `0`
  have hp : HasDerivAt (fun w : ℂ ↦ 1 - conj a * w) (-conj a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (conj a)).const_sub 1
  have hq : HasDerivAt (fun w : ℂ ↦ (1 - conj a * w) ^ 2) (2 * (-conj a)) 0 := by
    simpa using hp.fun_pow 2
  refine (((hasDerivAt_const (0 : ℂ) (1 - (normSq a : ℂ))).div hq (by simp)).congr_deriv ?_)
    |>.congr_of_eventuallyEq hev
  simp
  ring

/-- **Bieberbach's bound without normalization.** For `φ` holomorphic and injective on the unit
disc, `‖φ'' 0 / φ' 0‖ ≤ 4`: apply Bieberbach's theorem to `(φ - φ 0) / φ' 0`. -/
theorem norm_deriv_deriv_div_deriv_le_four {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hinj : InjOn φ (ball 0 1)) : ‖deriv (deriv φ) 0 / deriv φ 0‖ ≤ 4 := by
  have hd0 : deriv φ 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hφ isOpen_ball hinj (mem_ball_self one_pos)
  set F : ℂ → ℂ := fun z ↦ (φ z - φ 0) / deriv φ 0
  have hderivF : deriv F = fun z ↦ deriv φ z / deriv φ 0 := by
    funext z
    simp only [F, deriv_div_const, deriv_sub_const]
  have hFinj : InjOn F (ball 0 1) := fun z₁ h₁ z₂ h₂ he ↦
    hinj h₁ h₂ (sub_left_inj.mp ((div_left_inj₀ hd0).mp he))
  have hB := norm_taylorCoefficient_two_le ((hφ.sub_const _).div_const _) hFinj (by simp)
    (by rw [hderivF]; exact div_self hd0)
  rw [taylorCoefficient, iteratedDeriv_succ, iteratedDeriv_one, hderivF, deriv_div_const, norm_mul,
    norm_inv, Nat.factorial_two, Nat.cast_ofNat, norm_ofNat] at hB
  linarith

/-- **The pre-Schwarzian bound.** For `f` holomorphic and injective on the unit disc,
`‖(1 - ‖z‖ ^ 2) * f'' z / f' z - 2 * conj z‖ ≤ 4`. No normalization of `f` at `0` is needed:
the bound is Bieberbach's bound `norm_deriv_deriv_div_deriv_le_four` for the composite of `f`
with the disc automorphism `ψ = koebeDiscMobius (-z)` sending `0` to `z`. -/
theorem norm_one_sub_normSq_mul_deriv_deriv_div_deriv_sub_two_conj_le
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    ‖(1 - (normSq z₀ : ℂ)) * deriv (deriv f) z₀ / deriv f z₀ - 2 * conj z₀‖ ≤ 4 := by
  have hU : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hfan : AnalyticOnNhd ℂ f (ball 0 1) := hf.analyticOnNhd hU
  have hnz₀ : ‖-z₀‖ < 1 := by simpa using hz₀
  set ψ : ℂ → ℂ := koebeDiscMobius (-z₀)
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnz₀
  have hψmaps : MapsTo ψ (ball 0 1) (ball 0 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnz₀
  have hψ0 : ψ 0 = z₀ := by simp [ψ, koebeDiscMobius]
  have hψinj : InjOn ψ (ball 0 1) :=
    (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hnz₀).injOn
  have hψ' : deriv ψ 0 = 1 - normSq z₀ := by
    dsimp only [ψ]
    rw [deriv_koebeDiscMobius (by simp)]
    simp
  have hψ'' : HasDerivAt (deriv ψ) (-2 * conj z₀ * (1 - normSq z₀)) 0 := by
    convert hasDerivAt_deriv_koebeDiscMobius_zero (-z₀) using 1
    simp
  have hnorm : (1 - (normSq z₀ : ℂ)) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero, sub_ne_zero, normSq_eq_norm_sq]
    exact (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz₀) two_ne_zero).ne'
  -- the chain rule for `φ = f ∘ ψ` and its derivative
  have hderivφ : ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun z ↦ f (ψ z)) z = deriv f (ψ z) * deriv ψ z := fun z hz ↦
    ((hfan _ (hψmaps hz)).differentiableAt.hasDerivAt.comp z
      (hψd.differentiableAt (hU.mem_nhds hz)).hasDerivAt).deriv
  have hφ' : deriv (fun z ↦ f (ψ z)) 0 = deriv f z₀ * (1 - normSq z₀) := by
    rw [hderivφ 0 h0, hψ0, hψ']
  have hφ'' : deriv (deriv fun z ↦ f (ψ z)) 0 = deriv (deriv f) z₀ * (1 - normSq z₀) ^ 2 +
      deriv f z₀ * (-2 * conj z₀ * (1 - normSq z₀)) := by
    have hcomp : HasDerivAt (fun z ↦ deriv f (ψ z)) (deriv (deriv f) z₀ * deriv ψ 0) 0 :=
      (hfan.deriv z₀ hz₀).differentiableAt.hasDerivAt.comp_of_eq 0
        (hψd.differentiableAt (hU.mem_nhds h0)).hasDerivAt hψ0.symm
    rw [((hcomp.mul hψ'').congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds h0) hderivφ)).deriv, hψ0, hψ']
    ring
  have hB := norm_deriv_deriv_div_deriv_le_four (φ := fun z ↦ f (ψ z)) (hf.comp hψd hψmaps)
    fun z₁ h₁ z₂ h₂ he ↦ hψinj h₁ h₂ (hinj (hψmaps h₁) (hψmaps h₂) he)
  rw [hφ', hφ''] at hB
  have hfz₀ := TauCeti.deriv_ne_zero_of_injOn hf hU hinj hz₀
  convert hB using 2
  field_simp
  ring


variable {f : ℂ → ℂ}

/-! ### Antiderivatives -/

/-- The antiderivative for the upper distortion bound. -/
def distortionUpperAnti (t : ℝ) : ℝ := Real.log (1 + t) - 3 * Real.log (1 - t)

/-- The antiderivative for the lower distortion bound. -/
def distortionLowerAnti (t : ℝ) : ℝ := Real.log (1 - t) - 3 * Real.log (1 + t)

/-- On `(-1, 1)`, the upper distortion antiderivative has derivative `(2 * t + 4) / (1 - t ^ 2)`. -/
theorem hasDerivAt_distortionUpperAnti {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt distortionUpperAnti ((2 * t + 4) / (1 - t ^ 2)) t := by
  have hp : (1 : ℝ) + t ≠ 0 := by linarith
  have hm : (1 : ℝ) - t ≠ 0 := by linarith
  have hq : (1 : ℝ) - t ^ 2 ≠ 0 := by nlinarith
  refine ((((hasDerivAt_id' t).const_add 1).log hp).sub
    ((((hasDerivAt_id' t).const_sub 1).log hm).const_mul 3)).congr_deriv ?_
  field_simp
  ring

/-- On `(-1, 1)`, the lower distortion antiderivative has derivative `(2 * t - 4) / (1 - t ^ 2)`. -/
theorem hasDerivAt_distortionLowerAnti {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt distortionLowerAnti ((2 * t - 4) / (1 - t ^ 2)) t := by
  have hp : (1 : ℝ) + t ≠ 0 := by linarith
  have hm : (1 : ℝ) - t ≠ 0 := by linarith
  have hq : (1 : ℝ) - t ^ 2 ≠ 0 := by nlinarith
  refine ((((hasDerivAt_id' t).const_sub 1).log hm).sub
    ((((hasDerivAt_id' t).const_add 1).log hp).const_mul 3)).congr_deriv ?_
  field_simp
  ring

/-- Exponentiating the lower distortion antiderivative gives the rational distortion bound. -/
theorem exp_distortionLowerAnti {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.exp (distortionLowerAnti r) = (1 - r) / (1 + r) ^ 3 := by
  rw [distortionLowerAnti, Real.exp_sub, Real.exp_log (by linarith),
    show (3 : ℝ) * Real.log (1 + r) = Real.log ((1 + r) ^ 3) by simp [Real.log_pow],
    Real.exp_log (by positivity)]

/-- Exponentiating the upper distortion antiderivative gives the rational distortion bound. -/
theorem exp_distortionUpperAnti {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.exp (distortionUpperAnti r) = (1 + r) / (1 - r) ^ 3 := by
  have : 0 < 1 - r := by linarith
  rw [distortionUpperAnti, Real.exp_sub, Real.exp_log (by linarith),
    show (3 : ℝ) * Real.log (1 - r) = Real.log ((1 - r) ^ 3) by simp [Real.log_pow],
    Real.exp_log (by positivity)]

/-! ### Rays in the disc -/

/-- A point `t * u` on the ray through a unit vector `u` has norm `t` for `t ≥ 0`. -/
theorem norm_ofReal_mul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t : ℂ) * u‖ = t := by
  rw [norm_mul, norm_real, hu, mul_one, Real.norm_of_nonneg ht]

/-- A point `t * u` with `0 ≤ t < 1` on the ray through a unit vector `u` lies in the unit
disc. -/
theorem ofReal_mul_mem_ball {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, norm_ofReal_mul_of_norm_eq_one hu ht0]

/-- The chain rule along the ray `t ↦ t * u`. -/
theorem hasDerivAt_comp_ofReal_mul {g : ℂ → ℂ} {u : ℂ} {t : ℝ}
    (hg : DifferentiableAt ℂ g ((t : ℂ) * u)) :
    HasDerivAt (fun s : ℝ ↦ g ((s : ℂ) * u)) (deriv g ((t : ℂ) * u) * u) t := by
  have h1 : HasDerivAt (fun s : ℂ ↦ s * u) u (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).mul_const u
  exact (hg.hasDerivAt.comp (t : ℂ) h1).comp_ofReal

/-- The pre-Schwarzian estimate bounds the real logarithmic derivative in every unit
radial direction inside the disc. -/
private theorem radial_logDeriv_bounds (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) {u : ℂ} (hu : ‖u‖ = 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (2 * t - 4) / (1 - t ^ 2) ≤
        ((deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u)) * u).re ∧
      ((deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u)) * u).re ≤
        (2 * t + 4) / (1 - t ^ 2) := by
  set q := deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u)
  have hpre := norm_one_sub_normSq_mul_deriv_deriv_div_deriv_sub_two_conj_le hf hinj
    (ofReal_mul_mem_ball hu ht0 ht1)
  rw [mul_div_assoc] at hpre
  have hconj : conj ((t : ℂ) * u) * u = (t : ℂ) := by
    rw [map_mul, conj_ofReal, mul_assoc, mul_comm (conj u) u, mul_conj', hu]
    push_cast; ring
  have hnormsq : normSq ((t : ℂ) * u) = t ^ 2 := by
    rw [normSq_eq_norm_sq, norm_ofReal_mul_of_norm_eq_one hu ht0]
  have hrewrite : ((1 - (normSq ((t : ℂ) * u) : ℂ)) * q - 2 * conj ((t : ℂ) * u)) * u =
      (1 - ((t : ℝ) ^ 2 : ℂ)) * (q * u) - 2 * t := by
    rw [hnormsq]
    push_cast
    linear_combination (-2 : ℂ) * hconj
  have hRe : ((1 - ((t : ℝ) ^ 2 : ℂ)) * (q * u) - 2 * t).re = (1 - t ^ 2) * (q * u).re - 2 * t := by
    simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sq]
  have hbound : |(1 - t ^ 2) * (q * u).re - 2 * t| ≤ 4 := by
    rw [← hRe]
    refine (abs_re_le_norm _).trans ?_
    rw [← hrewrite, norm_mul, hu, mul_one]
    exact hpre
  rw [abs_le] at hbound
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  constructor
  · rw [div_le_iff₀ hpos]; nlinarith [hbound.1]
  · rw [le_div_iff₀ hpos]; nlinarith [hbound.2]

/-! ### The Koebe distortion theorem -/

/-- Pointwise radial derivative bounds yield the corresponding bounds for its integral
from zero to the chosen radius, by comparison with explicit antiderivatives. -/
private theorem distortionLogBounds {r : ℝ} {G D : ℝ → ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hG0 : G 0 = 0) (hG : ∀ t ∈ Icc 0 r, HasDerivAt G (D t) t)
    (hD : ∀ t ∈ Icc 0 r, (2 * t - 4) / (1 - t ^ 2) ≤ D t ∧ D t ≤ (2 * t + 4) / (1 - t ^ 2)) :
    distortionLowerAnti r ≤ G r ∧ G r ≤ distortionUpperAnti r := by
  have hGc : ContinuousOn G (Icc 0 r) := fun t ht ↦ (hG t ht).continuousAt.continuousWithinAt
  have hanti : ∀ t ∈ Icc (0 : ℝ) r, -1 < t ∧ t < 1 := fun t ht ↦
    ⟨by linarith [ht.1], ht.2.trans_lt hr1⟩
  have hUp : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt distortionUpperAnti ((2 * t + 4) / (1 - t ^ 2)) t :=
    fun t ht ↦ hasDerivAt_distortionUpperAnti (hanti t ht).1 (hanti t ht).2
  have hLo : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt distortionLowerAnti ((2 * t - 4) / (1 - t ^ 2)) t :=
    fun t ht ↦ hasDerivAt_distortionLowerAnti (hanti t ht).1 (hanti t ht).2
  have hrmem : r ∈ Icc (0 : ℝ) r := ⟨hr0, le_rfl⟩
  -- compare with the explicit antiderivatives
  have hupper : G r ≤ distortionUpperAnti r :=
    image_le_of_deriv_right_le_deriv_boundary hGc
      (fun t ht ↦ (hG t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [hG0, distortionUpperAnti])
      (fun t ht ↦ (hUp t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hUp t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht ↦ (hD t (Ico_subset_Icc_self ht)).2) hrmem
  have hlower : distortionLowerAnti r ≤ G r :=
    image_le_of_deriv_right_le_deriv_boundary
      (fun t ht ↦ (hLo t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hLo t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [hG0, distortionLowerAnti]) hGc
      (fun t ht ↦ (hG t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht ↦ (hD t (Ico_subset_Icc_self ht)).1) hrmem
  exact ⟨hlower, hupper⟩

/-- **The Koebe distortion theorem.** For `f` holomorphic and injective on the disc with
`f' 0 = 1`, `‖f' z‖` is bounded between `(1 - ‖z‖) / (1 + ‖z‖) ^ 3` and
`(1 + ‖z‖) / (1 - ‖z‖) ^ 3`. -/
theorem distortion_le_of_class_S (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) (hf1 : deriv f 0 = 1) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    (1 - ‖z₀‖) / (1 + ‖z₀‖) ^ 3 ≤ ‖deriv f z₀‖ ∧
      ‖deriv f z₀‖ ≤ (1 + ‖z₀‖) / (1 - ‖z₀‖) ^ 3 := by
  set r : ℝ := ‖z₀‖
  have hr0 : 0 ≤ r := norm_nonneg z₀
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz₀
  have hU : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
  have hderivfan : AnalyticOnNhd ℂ (deriv f) (ball 0 1) := (hf.analyticOnNhd hU).deriv
  have hderivne : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0 := fun z hz ↦
    TauCeti.deriv_ne_zero_of_injOn hf hU hinj hz
  -- a holomorphic logarithm `L` of `f'` with `L 0 = 0`
  obtain ⟨L, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    ((convex_ball (0 : ℂ) 1).isSimplyConnected (nonempty_ball.mpr one_pos)) hU
    hderivfan.differentiableOn (by rintro ⟨z, hz, hz₀⟩; exact hderivne z hz hz₀)
  have hLan := hLd.analyticOnNhd hU
  -- the ray through `z₀`
  set u : ℂ := Complex.exp (arg z₀ * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I _
  have hzru : (r : ℂ) * u = z₀ := norm_mul_exp_arg_mul_I z₀
  have hmem : ∀ t ∈ Icc (0 : ℝ) r, (t : ℂ) * u ∈ ball (0 : ℂ) 1 := fun t ht ↦
    ofReal_mul_mem_ball hu ht.1 (ht.2.trans_lt hr1)
  -- `G t = Re L (t u)` has the radial logarithmic derivative as derivative
  set G : ℝ → ℝ := fun t ↦ (L ((t : ℂ) * u)).re
  set D : ℝ → ℝ := fun t ↦ (deriv L ((t : ℂ) * u) * u).re
  have hG : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt G (D t) t := fun t ht ↦
    reCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_comp_ofReal_mul (hLan _ (hmem t ht)).differentiableAt)
  have hD : ∀ t ∈ Icc (0 : ℝ) r,
      (2 * t - 4) / (1 - t ^ 2) ≤ D t ∧ D t ≤ (2 * t + 4) / (1 - t ^ 2) := by
    intro t ht
    simp only [D]
    rw [TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp hU hLd hLeq (hmem t ht), logDeriv_apply]
    exact radial_logDeriv_bounds hf hinj hu ht.1 (ht.2.trans_lt hr1)
  have hG0 : G 0 = 0 := by
    have heq := congrArg norm (hLeq (mem_ball_self one_pos))
    exact Real.exp_injective (by
      simpa only [Function.comp_apply, norm_exp, hf1, norm_one, G, ofReal_zero, zero_mul,
        Real.exp_zero] using heq)
  obtain ⟨hlower, hupper⟩ := distortionLogBounds hr0 hr1 hG0 hG hD
  -- `G r = log ‖f' z₀‖`
  have hGr : G r = Real.log ‖deriv f z₀‖ := by
    simp only [G, hzru, ← hLeq hz₀, Function.comp_apply, norm_exp, Real.log_exp]
  rw [hGr] at hupper hlower
  have hf'pos : 0 < ‖deriv f z₀‖ := norm_pos_iff.mpr (hderivne z₀ hz₀)
  rw [← exp_distortionLowerAnti hr0 hr1, ← exp_distortionUpperAnti hr0 hr1,
    ← Real.exp_log hf'pos]
  exact ⟨Real.exp_le_exp.mpr hlower, Real.exp_le_exp.mpr hupper⟩


end KoebeDistortion

end CKMA
