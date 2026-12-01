/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Approximation.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.Ring.GeomSum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Bernstein's inequality for trigonometric polynomials

The Riesz interpolation formula expresses the derivative as a finite combination of translates.
Its weights have total absolute value equal to the degree. Translation invariance of the period
seminorm and the triangle inequality give the sharp derivative bound for every `1 ≤ p ≤ ∞`.

## Main results

* `CKMA.eLpNorm_periodic_add`: translation invariance for continuous periodic functions.
* `CKMA.bernstein_trigonometric_of_one_le`: the sharp derivative bound for `1 ≤ p ≤ ∞`.

## References

* M. Riesz, *Eine trigonometrische Interpolationsformel und einige Ungleichungen für Polynome*,
  Jahresbericht der Deutschen Mathematiker-Vereinigung 23 (1914), 354–368.
-/

public section

noncomputable section

namespace CKMA
open Finset MeasureTheory Set
open scoped BigOperators ENNReal

private def trigPhase (k : ℤ) (x : ℝ) : ℂ := Complex.exp (Complex.I * k * x)

private lemma trigPhase_eq (k : ℤ) (x : ℝ) :
    trigPhase k x = Complex.exp (Complex.I * k * x) := rfl

private lemma trigPhase_add (k l : ℤ) (x : ℝ) :
    trigPhase (k + l) x = trigPhase k x * trigPhase l x := by
  simp only [trigPhase, ← Complex.exp_add, Int.cast_add]
  congr 1
  ring

private lemma trigPhase_add_right (k : ℤ) (x y : ℝ) :
    trigPhase k (x + y) = trigPhase k x * trigPhase k y := by
  simp [trigPhase, mul_add, Complex.exp_add]

private lemma trigPhase_nat (k : ℕ) (x : ℝ) :
    trigPhase k x = trigPhase 1 x ^ k := by
  rw [trigPhase, trigPhase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma trigPhase_neg (k : ℤ) (x : ℝ) :
    trigPhase (-k) x = (trigPhase k x)⁻¹ := by
  rw [trigPhase, trigPhase, ← Complex.exp_neg]
  push_cast
  ring_nf

private lemma norm_trigPhase (k : ℤ) (x : ℝ) : ‖trigPhase k x‖ = 1 := by
  simp [trigPhase, Complex.norm_exp, Complex.mul_re]

private def rieszNode (m j : ℕ) : ℝ := ((2 * (j : ℝ) + 1) / m) * Real.pi

private lemma rieszNode_split (m j : ℕ) :
    rieszNode m j = Real.pi / m + (j : ℝ) * (2 * Real.pi / m) := by
  simp only [rieszNode, div_eq_mul_inv]
  ring

private lemma trigPhase_nsmul (k : ℤ) (j : ℕ) (x : ℝ) :
    trigPhase k ((j : ℝ) * x) = trigPhase k x ^ j := by
  rw [trigPhase, trigPhase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma trigPhase_period (k : ℤ) : trigPhase k (2 * Real.pi) = 1 := by
  convert Complex.exp_int_mul_two_pi_mul_I k using 1
  rw [trigPhase]
  congr 1
  push_cast
  ring

private lemma trigPhase_step_pow (m : ℕ) (hm : m ≠ 0) (k : ℤ) :
    trigPhase k (2 * Real.pi / m) ^ m = 1 := by
  rw [← trigPhase_nsmul, show (m : ℝ) * (2 * Real.pi / m) = 2 * Real.pi by
    field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast hm], trigPhase_period]

private lemma trigPhase_step_ne_one {m : ℕ} (hm : m ≠ 0) {d : ℤ}
    (hd : d ≠ 0) (habs : |d| < m) :
    trigPhase d (2 * Real.pi / m) ≠ 1 := by
  intro h
  obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h
  have hdq : d = (m : ℤ) * q := by
    apply (@Int.cast_inj ℂ _ _).mp
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have hπc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    linear_combination (norm := (push_cast; field [hmc, hπc, Complex.I_ne_zero]))
      hq * (m / (2 * (Real.pi : ℂ) * Complex.I))
  have hq0 : q ≠ 0 := by
    intro e
    simp [e] at hdq
    exact hd hdq
  rw [hdq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℤ))] at habs
  have hmul := mul_le_mul_of_nonneg_left (Int.one_le_abs hq0) (by positivity : 0 ≤ (m : ℤ))
  omega

private lemma sum_trigPhase_rieszNode {m : ℕ} (hm : m ≠ 0) {d : ℤ}
    (hd : |d| < m) :
    (∑ j ∈ range m, trigPhase d (rieszNode m j)) = if d = 0 then (m : ℂ) else 0 := by
  by_cases h : d = 0
  · simp [h, trigPhase]
  · have hs : (∑ j ∈ range m, trigPhase d (2 * Real.pi / m) ^ j) = 0 := by
      exact (mul_eq_zero.mp ((geom_sum_mul _ _).trans
        (by simp [trigPhase_step_pow m hm d]))).resolve_right
        (sub_ne_zero.mpr (trigPhase_step_ne_one hm h hd))
    simp_rw [rieszNode_split, trigPhase_add_right, trigPhase_nsmul, ← mul_sum, hs,
      mul_zero, ite_eq_right h]

private lemma rieszNode_pow (m : ℕ) (hm : m ≠ 0) (j : ℕ) :
    trigPhase 1 (rieszNode m j) ^ m = -1 := by
  rw [← trigPhase_nsmul]
  have hangle : (m : ℝ) * rieszNode m j = Real.pi + (j : ℝ) * (2 * Real.pi) := by
    unfold rieszNode
    field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast hm]
    ring
  rw [hangle, trigPhase_add_right, trigPhase_nsmul, trigPhase_period, one_pow, mul_one]
  simpa [trigPhase, mul_comm] using Complex.exp_pi_mul_I

private def rieszWeight (n j : ℕ) : ℂ :=
  Complex.I * trigPhase n (rieszNode (2 * n) j) / ((2 * n : ℕ) : ℂ) *
    ∑ l ∈ range (2 * n), ((l : ℂ) - n) * trigPhase (- (l : ℤ)) (rieszNode (2 * n) j)

private lemma riesz_moment {n : ℕ} (hn : n ≠ 0) {k : ℤ} (hlo : -(n : ℤ) ≤ k)
    (hhi : k < n) :
    (∑ j ∈ range (2 * n), rieszWeight n j * trigPhase k (rieszNode (2 * n) j)) =
      Complex.I * k := by
  have hm : 2 * n ≠ 0 := by positivity
  have hmn : ((2 * n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hm
  let L : ℕ := (k + n).toNat
  have hL : (L : ℤ) = k + n := Int.toNat_of_nonneg (by omega)
  have hLm : L < 2 * n := by omega
  calc
    _ = (Complex.I / ((2 * n : ℕ) : ℂ)) *
        ∑ l ∈ range (2 * n), ((l : ℂ) - n) *
          ∑ j ∈ range (2 * n), trigPhase ((L : ℤ) - l) (rieszNode (2 * n) j) := by
      simp only [mul_sum, rieszWeight]
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [sum_mul]
      apply sum_congr rfl
      intro l hl
      rw [show (L : ℤ) - l = (k + n) + -(l : ℤ) by omega, trigPhase_add, trigPhase_add]
      ring
    _ = (Complex.I / ((2 * n : ℕ) : ℂ)) * (((L : ℂ) - n) * ((2 * n : ℕ) : ℂ)) := by
      congr 1
      rw [sum_eq_single L]
      · rw [sum_trigPhase_rieszNode hm (by simpa using Nat.pos_of_ne_zero hm), ite_eq_left (sub_self _)]
      · intro l hl hlL
        have hsmall : |(L : ℤ) - l| < (2 * n : ℕ) := by
          have := mem_range.mp hl
          rw [abs_lt]
          omega
        have hne : (L : ℤ) - l ≠ 0 := by omega
        simp [sum_trigPhase_rieszNode hm hsmall, hne]
      · exact fun h => (h (mem_range.mpr hLm)).elim
    _ = _ := by
      have hLc : (L : ℂ) = (k : ℂ) + n := by exact_mod_cast hL
      rw [hLc]
      field_simp; ring

private lemma riesz_moment_closed {n : ℕ} (hn : n ≠ 0) {k : ℤ}
    (hlo : -(n : ℤ) ≤ k) (hhi : k ≤ n) :
    (∑ j ∈ range (2 * n), rieszWeight n j * trigPhase k (rieszNode (2 * n) j)) =
      Complex.I * k := by
  rcases hhi.eq_or_lt with rfl | hlt
  · have hm : 2 * n ≠ 0 := by positivity
    have hflip (j : ℕ) : trigPhase (n : ℤ) (rieszNode (2 * n) j) =
        -trigPhase (-(n : ℤ)) (rieszNode (2 * n) j) := by
      calc
        _ = trigPhase ((2 * n : ℕ) : ℤ) (rieszNode (2 * n) j) *
              trigPhase (-(n : ℤ)) (rieszNode (2 * n) j) := by
          rw [← trigPhase_add]
          congr 1
          omega
        _ = _ := by rw [trigPhase_nat, rieszNode_pow _ hm]; ring
    simp_rw [hflip, mul_neg, sum_neg_distrib,
      riesz_moment hn (le_refl (-(n : ℤ))) (by omega : -(n : ℤ) < n)]
    push_cast
    ring
  · exact riesz_moment hn hlo hlt

private lemma riesz_arith_geom (m : ℕ) (w : ℂ) :
    (∑ l ∈ range (m + 1), (l : ℂ) * w ^ l) * (1 - w) =
      (∑ l ∈ range (m + 1), w ^ l) - 1 - (m : ℂ) * w ^ (m + 1) := by
  rw [mul_sub, mul_one]
  conv_lhs =>
    congr
    · rw [sum_range_succ']
    · rw [sum_range_succ, add_mul, sum_mul]
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, pow_zero, add_zero, Nat.cast_succ]
  rw [sub_eq_iff_eq_add]
  have hsum : (∑ x ∈ range m, ((x : ℂ) + 1) * w ^ (x + 1)) =
      (∑ x ∈ range m, (x : ℂ) * w ^ x * w) + ∑ x ∈ range m, w ^ (x + 1) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rw [pow_succ]
    ring
  rw [hsum, pow_succ w m]
  ring

private lemma riesz_arith_geom_centered {n : ℕ} (hn : n ≠ 0) {w : ℂ}
    (hw : w ^ (2 * n) = -1) :
    (∑ l ∈ range (2 * n), ((l : ℂ) - n) * w ^ l) * (1 - w) ^ 2 = 2 * w := by
  have hsuccessor : 2 * n - 1 + 1 = 2 * n := by omega
  have hm : ((2 * n - 1 : ℕ) : ℂ) = 2 * (n : ℂ) - 1 := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    ring
  have hA := riesz_arith_geom (2 * n - 1) w
  rw [hsuccessor, hw, hm] at hA
  have hG : (∑ l ∈ range (2 * n), w ^ l) * (1 - w) = 2 := by
    linear_combination -(geom_sum_mul w (2 * n)) - hw
  have hS : (∑ l ∈ range (2 * n), ((l : ℂ) - n) * w ^ l) * (1 - w) =
      (∑ l ∈ range (2 * n), w ^ l) - 2 := by
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
    linear_combination hA - n * hG
  linear_combination hS * (1 - w) + hG

private lemma riesz_arith_geom_eq {n : ℕ} (hn : n ≠ 0) {w : ℂ}
    (hw : w ^ (2 * n) = -1) (hunit : ‖w‖ = 1) :
    (∑ l ∈ range (2 * n), ((l : ℂ) - n) * w ^ l) =
      -2 / (‖1 - w‖ : ℂ) ^ 2 := by
  have hw1 : w ≠ 1 := by intro h; norm_num [h] at hw
  have hw0 : w ≠ 0 := by intro h; simp [h, show 2 * n ≠ 0 by positivity] at hw
  have hnorm : (1 - w) ^ 2 = -w * (‖1 - w‖ : ℂ) ^ 2 := by
    rw [← Complex.mul_conj', map_sub, map_one, ← Complex.inv_eq_conj hunit]
    field_simp; ring
  have h0 : (‖1 - w‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw1.symm)
  have h := riesz_arith_geom_centered hn hw
  rw [hnorm] at h
  apply (eq_div_iff (pow_ne_zero _ h0)).mpr
  apply mul_left_cancel₀ hw0
  linear_combination -h

set_option maxHeartbeats 600000 in
private lemma riesz_weight_top_mode {n : ℕ} (hn : n ≠ 0) (j : ℕ) :
    rieszWeight n j * trigPhase n (rieszNode (2 * n) j) =
      Complex.I * ((2 / (((2 * n : ℕ) : ℝ) *
        ‖1 - (trigPhase 1 (rieszNode (2 * n) j))⁻¹‖ ^ 2) : ℝ) : ℂ) := by
  have hm : 2 * n ≠ 0 := by positivity
  have hmc : ((2 * n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hm
  let z := trigPhase 1 (rieszNode (2 * n) j)
  have hz : z ^ (2 * n) = -1 := rieszNode_pow _ hm _
  have hw : (z⁻¹) ^ (2 * n) = -1 := by rw [inv_pow, hz]; simp
  have hnorm : ‖z⁻¹‖ = 1 := by simp [z, norm_trigPhase]
  have hnorm0 : (‖1 - z⁻¹‖ : ℂ) ≠ 0 := by
    have hne : z⁻¹ ≠ 1 := by intro h; norm_num [h] at hw
    exact_mod_cast norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)
  simp only [rieszWeight, trigPhase_nat, trigPhase_neg, ← inv_pow]
  change Complex.I * z ^ n / _ * (∑ l ∈ range (2 * n), ((l : ℂ) - n) * (z⁻¹) ^ l) *
      z ^ n = _
  rw [riesz_arith_geom_eq hn hw hnorm]
  push_cast
  change Complex.I * z ^ n / (2 * (n : ℂ)) * (-2 / (‖1 - z⁻¹‖ : ℂ) ^ 2) * z ^ n =
    Complex.I * (2 / (2 * (n : ℂ) * (‖1 - z⁻¹‖ : ℂ) ^ 2))
  rw [show z ^ (2 * n) = z ^ n * z ^ n by rw [two_mul, pow_add]] at hz
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  set D : ℂ := (‖1 - z⁻¹‖ : ℂ) ^ 2
  have hD : D ≠ 0 := pow_ne_zero _ hnorm0
  have hcoef : Complex.I * z ^ n / (2 * (n : ℂ)) * (-2 / D) * z ^ n =
      (z ^ n * z ^ n) * (-1) * (Complex.I * (2 / (2 * (n : ℂ) * D))) := by
    field_simp [hnc, hD]
  rw [hcoef, hz]
  ring

private lemma sum_norm_rieszWeight {n : ℕ} (hn : n ≠ 0) :
    (∑ j ∈ range (2 * n), ‖rieszWeight n j‖) = n := by
  have h := congrArg Complex.im (riesz_moment_closed hn
    (by omega : -(n : ℤ) ≤ n) (le_refl (n : ℤ)))
  have hsum : (∑ j ∈ range (2 * n), ‖rieszWeight n j‖) =
      ∑ j ∈ range (2 * n), (rieszWeight n j * trigPhase n (rieszNode (2 * n) j)).im := by
    apply sum_congr rfl
    intro j hj
    rw [← mul_one ‖rieszWeight n j‖, ← norm_trigPhase n (rieszNode (2 * n) j),
      ← norm_mul, riesz_weight_top_mode hn]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul,
      zero_add]
  rw [hsum]
  change (∑ j ∈ range (2 * n), Complex.imLm (rieszWeight n j *
    trigPhase n (rieszNode (2 * n) j))) = _
  rw [← map_sum]
  change (∑ j ∈ range (2 * n), rieszWeight n j * trigPhase n (rieszNode (2 * n) j)).im = _
  rw [h, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  norm_cast

theorem eLpNorm_periodic_add (f : ℝ → ℂ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (h : ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ f (x + h)) p trigonometricPeriodMeasure =
      eLpNorm f p trigonometricPeriodMeasure := by
  let T : ℝ := 2 * Real.pi
  let hT : Fact (0 < T) := ⟨by dsimp [T]; positivity⟩
  let g : AddCircle T → ℂ := hper.lift
  have hg : Continuous g := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    change Continuous (fun x : ℝ ↦ g (x : AddCircle T))
    simpa only [g, Function.Periodic.lift_coe] using hf
  have hmk : MeasurePreserving ((↑) : ℝ → AddCircle T) trigonometricPeriodMeasure volume :=
    measurePreserving_trigonometricPeriod_coe
  have heq : f = g ∘ ((↑) : ℝ → AddCircle T) := by
    funext x
    simp [g, Function.Periodic.lift_coe]
  have hshift : (fun x ↦ f (x + h)) =
      (g ∘ (fun z : AddCircle T ↦ z + (h : AddCircle T))) ∘ ((↑) : ℝ → AddCircle T) := by
    funext x
    simpa only [Function.comp_apply, ← QuotientAddGroup.mk_add] using congrFun heq (x + h)
  calc
    _ = eLpNorm (g ∘ (fun z : AddCircle T ↦ z + (h : AddCircle T))) p volume := by
      rw [hshift]
      exact eLpNorm_comp_measurePreserving
        (hg.comp (continuous_id.add continuous_const)).aestronglyMeasurable hmk
    _ = eLpNorm g p volume := eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
      (measurePreserving_add_right volume _)
    _ = _ := by
      rw [heq]
      exact (eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hmk).symm

lemma continuous_trigonometricPolynomial (n : ℕ) (a : ℤ → ℂ) :
    Continuous (trigonometricPolynomial n a) := by
  unfold trigonometricPolynomial
  fun_prop

lemma periodic_trigonometricPolynomial (n : ℕ) (a : ℤ → ℂ) :
    Function.Periodic (trigonometricPolynomial n a) (2 * Real.pi) := by
  intro x
  simp only [trigonometricPolynomial, ← trigPhase_eq, trigPhase_add_right, trigPhase_period, mul_one]

private lemma hasDerivAt_trigPhase (k : ℤ) (x : ℝ) :
    HasDerivAt (trigPhase k) (Complex.I * k * trigPhase k x) x := by
  have hc : HasDerivAt (fun z : ℂ ↦ Complex.exp (Complex.I * k * z))
      (Complex.I * k * Complex.exp (Complex.I * k * x)) (x : ℂ) := by
    have H := (Complex.hasDerivAt_exp (Complex.I * k * x)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).const_mul (Complex.I * k))
    simpa only [Function.comp_def, id_eq, mul_one,
      mul_comm (Complex.exp (Complex.I * k * x))] using H
  exact hc.comp_ofReal

/-- Differentiation multiplies each Fourier mode by its angular frequency times `I`. -/
lemma deriv_trigonometricPolynomial (n : ℕ) (a : ℤ → ℂ) :
    deriv (trigonometricPolynomial n a) =
      trigonometricPolynomial n (fun k ↦ Complex.I * k * a k) := by
  funext x
  apply HasDerivAt.deriv
  unfold trigonometricPolynomial
  have h := HasDerivAt.fun_sum (u := Icc (-(n : ℤ)) n)
    (fun k _ ↦ (hasDerivAt_trigPhase k x).const_mul (a k))
  convert h using 1
  · rfl
  · apply sum_congr rfl
    intro k hk
    unfold trigPhase
    ring

private lemma deriv_eq_riesz_sum {n : ℕ} (hn : n ≠ 0) (a : ℤ → ℂ) :
    deriv (trigonometricPolynomial n a) =
      ∑ j ∈ range (2 * n), rieszWeight n j •
        (fun x ↦ trigonometricPolynomial n a (x + rieszNode (2 * n) j)) := by
  funext x
  rw [deriv_trigonometricPolynomial]
  have hsum : (∑ j ∈ range (2 * n), rieszWeight n j •
        (fun x ↦ trigonometricPolynomial n a (x + rieszNode (2 * n) j))) x =
      ∑ j ∈ range (2 * n), rieszWeight n j *
        trigonometricPolynomial n a (x + rieszNode (2 * n) j) :=
    Finset.sum_apply x (range (2 * n)) (fun j ↦ rieszWeight n j •
      (fun x ↦ trigonometricPolynomial n a (x + rieszNode (2 * n) j)))
  rw [hsum]
  simp only [trigonometricPolynomial, ← trigPhase_eq]
  simp_rw [trigPhase_add_right, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have hmoment := riesz_moment_closed hn (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
  rw [← hmoment, sum_mul, sum_mul]
  apply sum_congr rfl
  intro j hj
  ring

lemma eLpNorm_deriv_trigonometricPolynomial (n : ℕ) (a : ℤ → ℂ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (deriv (trigonometricPolynomial n a)) p trigonometricPeriodMeasure ≤
      (n : ℝ≥0∞) * eLpNorm (trigonometricPolynomial n a) p trigonometricPeriodMeasure := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hzero : trigonometricPolynomial 0 (fun k ↦ Complex.I * k * a k) = 0 := by
      funext x
      simp [trigonometricPolynomial]
    simp [deriv_trigonometricPolynomial, hzero]
  rw [deriv_eq_riesz_sum hn]
  refine (eLpNorm_sum_le hp).trans_eq ?_
  simp_rw [eLpNorm_const_smul, eLpNorm_periodic_add (trigonometricPolynomial n a)
    (continuous_trigonometricPolynomial n a) (periodic_trigonometricPolynomial n a), ← sum_mul]
  congr 1
  have hnorm (j : ℕ) :
      ‖rieszWeight n j‖ₑ = ENNReal.ofReal ‖rieszWeight n j‖ := by
    simp
  simp_rw [hnorm, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _), sum_norm_rieszWeight hn]
  simp

/-- Sharp Bernstein derivative inequality in the Banach range `1 ≤ p ≤ ∞`. -/
theorem bernstein_trigonometric_of_one_le (n r : ℕ) (a : ℤ → ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (iteratedDeriv r (trigonometricPolynomial n a)) p trigonometricPeriodMeasure ≤
      (n : ℝ≥0∞) ^ r * eLpNorm (trigonometricPolynomial n a) p trigonometricPeriodMeasure := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
      rw [iteratedDeriv_succ', deriv_trigonometricPolynomial]
      refine (ih _).trans ?_
      calc
        _ ≤ (n : ℝ≥0∞) ^ r *
            ((n : ℝ≥0∞) * eLpNorm (trigonometricPolynomial n a) p trigonometricPeriodMeasure) :=
          mul_le_mul_right (by simpa only [deriv_trigonometricPolynomial] using
            eLpNorm_deriv_trigonometricPolynomial n a hp) _
        _ = _ := by rw [← mul_assoc, ← pow_succ]

lemma memLp_trigonometricPeriod {f : ℝ → ℂ} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p trigonometricPeriodMeasure := by
  let hμ : IsFiniteMeasure trigonometricPeriodMeasure := by
    unfold trigonometricPeriodMeasure
    infer_instance
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-Real.pi) Real.pi) hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  exact (ae_restrict_mem measurableSet_Icc).mono hC

private lemma trigonometricPolynomial_translate (n : ℕ) (a : ℤ → ℂ) (t : ℝ) :
    (fun x ↦ trigonometricPolynomial n a (x + t)) =
      trigonometricPolynomial n (fun k ↦ a k * trigPhase k t) := by
  funext x
  simp only [trigonometricPolynomial, ← trigPhase_eq]
  apply sum_congr rfl
  intro k hk
  rw [trigPhase_add_right]
  ring

/-- The first difference of a trigonometric polynomial is bounded by the step length times
the period norm of its derivative. -/
lemma eLpNorm_translationDifference_trigonometricPolynomial_le_deriv
    (n : ℕ) (a : ℤ → ℂ) (h : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (translationDifference h (trigonometricPolynomial n a)) p trigonometricPeriodMeasure ≤
      ENNReal.ofReal |h| *
        eLpNorm (deriv (trigonometricPolynomial n a)) p trigonometricPeriodMeasure := by
  let hP : Fact (1 ≤ p) := ⟨hp⟩
  let μ := trigonometricPeriodMeasure
  let P := trigonometricPolynomial n a
  let a' : ℤ → ℂ := fun k ↦ Complex.I * k * a k
  have hD : deriv P = trigonometricPolynomial n a' := deriv_trigonometricPolynomial n a
  have hPt (t : ℝ) : MemLp (fun x ↦ P (x + t)) p μ :=
    memLp_trigonometricPeriod ((continuous_trigonometricPolynomial n a).comp
      (continuous_id.add continuous_const)) _
  have hDt (t : ℝ) : MemLp (fun x ↦ deriv P (x + t)) p μ := by
    rw [hD]
    exact memLp_trigonometricPeriod ((continuous_trigonometricPolynomial n a').comp
      (continuous_id.add continuous_const)) _
  have hu (k : ℤ) : MemLp (trigPhase k) p μ :=
    memLp_trigonometricPeriod (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_trigPhase k x).continuousAt) _
  let u (k : ℤ) : Lp ℂ p μ := (hu k).toLp (trigPhase k)
  let L (b : ℤ → ℂ) : Lp ℂ p μ := ∑ k ∈ Icc (-(n : ℤ)) n, b k • u k
  have hL (b : ℤ → ℂ) :
      (memLp_trigonometricPeriod (continuous_trigonometricPolynomial n b) p).toLp
        (trigonometricPolynomial n b) = L b := by
    exact (memLp_trigonometricPeriod (continuous_trigonometricPolynomial n b) p).toLp_finsetSum
      (fun k ↦ (hu k).const_smul (b k))
  let F (t : ℝ) : Lp ℂ p μ := L (fun k ↦ a k * trigPhase k t)
  let F' (t : ℝ) : Lp ℂ p μ := L (fun k ↦ a' k * trigPhase k t)
  have heval (t : ℝ) : F t = (hPt t).toLp (fun x ↦ P (x + t)) := by
    rw [show F t = L (fun k ↦ a k * trigPhase k t) from rfl, ← hL]
    apply MemLp.toLp_congr
    exact Filter.EventuallyEq.of_eq (trigonometricPolynomial_translate n a t).symm
  have heval' (t : ℝ) : F' t = (hDt t).toLp (fun x ↦ deriv P (x + t)) := by
    rw [show F' t = L (fun k ↦ a' k * trigPhase k t) from rfl, ← hL]
    apply MemLp.toLp_congr
    exact Filter.EventuallyEq.of_eq (hD ▸ (trigonometricPolynomial_translate n a' t).symm)
  have hdiff (t : ℝ) : HasDerivAt F (F' t) t := by
    unfold F F' L
    apply HasDerivAt.fun_sum
    intro k hk
    have H := ((hasDerivAt_trigPhase k t).const_mul (a k)).smul_const (u k)
    convert H using 2
    unfold a'
    ring
  have hF' (t : ℝ) : ‖F' t‖ = (eLpNorm (deriv P) p μ).toReal := by
    rw [heval', Lp.norm_toLp, hD]
    exact congrArg ENNReal.toReal (eLpNorm_periodic_add (trigonometricPolynomial n a')
      (continuous_trigonometricPolynomial n a') (periodic_trigonometricPolynomial n a') t p)
  have hMv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.univ)
    (fun t _ ↦ (hdiff t).differentiableAt)
    (fun t _ ↦ le_of_eq ((congrArg norm (hdiff t).deriv).trans (hF' t)))
    convex_univ (Set.mem_univ (0 : ℝ)) (Set.mem_univ h)
  have hh : MemLp (translationDifference h P) p μ :=
    (hPt h).sub (memLp_trigonometricPeriod (continuous_trigonometricPolynomial n a) p)
  have hzero : F 0 =
      (memLp_trigonometricPeriod (continuous_trigonometricPolynomial n a) p).toLp P := by
    rw [heval]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun x ↦ by simp
  have hsub : F h - F 0 = hh.toLp (translationDifference h P) := by
    rw [heval, hzero]
    exact (MemLp.toLp_sub _ _).symm
  rw [hsub, Lp.norm_toLp, sub_zero, Real.norm_eq_abs, mul_comm] at hMv
  change eLpNorm (translationDifference h P) p μ ≤ ENNReal.ofReal |h| * eLpNorm (deriv P) p μ
  have hfin : ENNReal.ofReal |h| * eLpNorm (deriv P) p μ ≠ ∞ := by
    rw [hD]
    finiteness [MemLp.eLpNorm_ne_top (memLp_trigonometricPeriod
      (continuous_trigonometricPolynomial n a') p)]
  refine (ENNReal.toReal_le_toReal hh.eLpNorm_ne_top hfin).mp ?_
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] using hMv

lemma eLpNorm_translationDifference_trigonometricPolynomial
    (n : ℕ) (a : ℤ → ℂ) (h : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (translationDifference h (trigonometricPolynomial n a)) p trigonometricPeriodMeasure ≤
      (ENNReal.ofReal |h| * n) *
        eLpNorm (trigonometricPolynomial n a) p trigonometricPeriodMeasure := by
  refine (eLpNorm_translationDifference_trigonometricPolynomial_le_deriv n a h hp).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right (eLpNorm_deriv_trigonometricPolynomial n a hp) _

/-- A translation difference preserves the trigonometric degree. -/
lemma translationDifference_trigonometricPolynomial (n : ℕ) (a : ℤ → ℂ) (h : ℝ) :
    translationDifference h (trigonometricPolynomial n a) =
      trigonometricPolynomial n (fun k ↦ a k * (Complex.exp (Complex.I * k * h) - 1)) := by
  funext x
  simp only [translationDifference_apply, trigonometricPolynomial, ← trigPhase_eq,
    trigPhase_add_right, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  ring

/-- Iterated translation differences are bounded by the corresponding power of the degree
times the step length. -/
theorem eLpNorm_iterate_translationDifference_trigonometricPolynomial
    (n r : ℕ) (a : ℤ → ℂ) (h : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (((translationDifference h)^[r]) (trigonometricPolynomial n a))
        p trigonometricPeriodMeasure ≤
      (ENNReal.ofReal |h| * n) ^ r *
        eLpNorm (trigonometricPolynomial n a) p trigonometricPeriodMeasure := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
      rw [Function.iterate_succ_apply, translationDifference_trigonometricPolynomial]
      refine (ih _).trans ?_
      calc
        _ ≤ (ENNReal.ofReal |h| * n) ^ r *
            ((ENNReal.ofReal |h| * n) *
              eLpNorm (trigonometricPolynomial n a) p trigonometricPeriodMeasure) :=
          mul_le_mul_right (by simpa only [translationDifference_trigonometricPolynomial] using
            eLpNorm_translationDifference_trigonometricPolynomial n a h hp) _
        _ = _ := by rw [← mul_assoc, ← pow_succ]

end CKMA
