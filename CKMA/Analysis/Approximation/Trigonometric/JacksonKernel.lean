/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Approximation.Trigonometric.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Fourier.Fejer

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
/-!
# Fejér powers for the trigonometric Jackson estimate

The `s`-th power of a Fejér kernel of order `m` has degree at most `s (m - 1)`.
A lower bound near the origin and a rational upper bound over one period give a uniform
weighted moment estimate after normalizing the mass.
-/

public section

noncomputable section

namespace CKMA
open Finset MeasureTheory AddCircle
open scoped BigOperators ENNReal Interval

local notation "𝕋" => AddCircle (2 * Real.pi)

/-- A character of the angular circle evaluates to its usual exponential on the real line. -/
lemma fourier_period_coe (k : ℤ) (h : ℝ) :
    fourier k (h : 𝕋) = Complex.exp (Complex.I * k * h) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

private lemma finite_fourier_polynomial {ι : Type*} (s : Finset ι) (n : ℕ)
    (b : ι → ℂ) (k : ι → ℤ)
    (hk : ∀ i ∈ s, k i ∈ Icc (-(n : ℤ)) n) :
    ∃ a : ℤ → ℂ, ∀ x : 𝕋, (∑ i ∈ s, b i * fourier (k i) x) =
      ∑ j ∈ Icc (-(n : ℤ)) n, a j * fourier j x := by
  refine ⟨fun j ↦ ∑ i ∈ s, if k i = j then b i else 0, fun x ↦ ?_⟩
  classical
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem (k i) (hk i hi)]
  · simp
  · intro j hj hji
    simp [Ne.symm hji]

/-- A power of a Fejér kernel has Fourier support in `[-s (m - 1), s (m - 1)]`. -/
lemma exists_fourier_expansion_fejer_power (m s : ℕ) :
    ∃ a : ℤ → ℂ, ∀ x : 𝕋, ((TauCeti.fejerKernel m x : ℂ) ^ s) =
      ∑ k ∈ Icc (-((s * (m - 1) : ℕ) : ℤ)) (s * (m - 1) : ℕ), a k * fourier k x := by
  have hex : ∃ a : ℤ → ℂ, ∀ x : 𝕋, (TauCeti.fejerKernel m x : ℂ) =
      ∑ k ∈ Icc (-(m - 1 : ℕ) : ℤ) (m - 1 : ℕ), a k * fourier k x := by
    obtain ⟨a, ha⟩ := finite_fourier_polynomial (range m ×ˢ range m) (m - 1)
      (fun _ ↦ (m : ℂ)⁻¹) (fun ij ↦ (ij.1 : ℤ) - ij.2) (by
        intro ⟨i, j⟩ hij
        have hmem := mem_product.mp hij
        have hi := mem_range.mp hmem.1
        have hj := mem_range.mp hmem.2
        exact mem_Icc.mpr ⟨by omega, by omega⟩)
    refine ⟨a, fun x ↦ ?_⟩
    simp only [TauCeti.ofReal_fejerKernel, ← ha, mul_sum]
    rw [← sum_product']
  obtain ⟨a, ha⟩ := hex
  induction s with
  | zero =>
    exact ⟨fun _ ↦ 1, fun x ↦ by simp⟩
  | succ s ih =>
    obtain ⟨b, hb⟩ := ih
    let B := Icc (-((s * (m - 1) : ℕ) : ℤ)) (s * (m - 1) : ℕ)
    let A := Icc (-(m - 1 : ℕ) : ℤ) (m - 1 : ℕ)
    obtain ⟨c, hc⟩ := finite_fourier_polynomial (B ×ˢ A) ((s + 1) * (m - 1))
      (fun ij ↦ b ij.1 * a ij.2) (fun ij ↦ ij.1 + ij.2) (by
        intro ⟨i, j⟩ hij
        have hi := mem_Icc.mp (mem_product.mp hij).1
        have hj := mem_Icc.mp (mem_product.mp hij).2
        exact mem_Icc.mpr ⟨by push_cast [Nat.succ_mul]; omega, by push_cast [Nat.succ_mul]; omega⟩)
    refine ⟨c, fun x ↦ ?_⟩
    rw [pow_succ, hb, ha, ← hc x]
    rw [sum_mul]
    simp only [mul_sum]
    rw [← sum_product']
    apply sum_congr rfl
    intro ij hij
    rw [fourier_add]
    ring

private lemma fejer_le_degree (m : ℕ) (x : 𝕋) :
    TauCeti.fejerKernel m x ≤ m := by
  by_cases hm : m = 0
  · simp [hm]
  have hnorm : ‖∑ j ∈ range m, fourier (j : ℤ) x‖ ≤ m := by
    refine (norm_sum_le _ _).trans_eq ?_
    have H (k : ℤ) : ‖fourier k x‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
    simp only [H, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [TauCeti.fejerKernel_def]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (by positivity)).trans_eq ?_
  field_simp

private lemma sin_half_lower {h : ℝ} (hh : |h| ≤ Real.pi) :
    2 * |h| / Real.pi ≤ ‖Complex.exp (Complex.I * h) - 1‖ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have hnonneg (x : ℝ) (hx : 0 ≤ x) (hxp : x ≤ Real.pi) :
      2 * x / Real.pi ≤ |2 * Real.sin (x / 2)| := by
    have H := Real.mul_le_sin (by positivity : 0 ≤ x / 2) (by linarith : x / 2 ≤ Real.pi / 2)
    calc
      _ = 2 * (2 / Real.pi * (x / 2)) := by ring
      _ ≤ 2 * Real.sin (x / 2) := mul_le_mul_of_nonneg_left H (by norm_num)
      _ ≤ _ := le_abs_self _
  by_cases hh0 : 0 ≤ h
  · rw [abs_of_nonneg hh0] at hh ⊢
    exact hnonneg h hh0 hh
  · have hh0' : h ≤ 0 := le_of_not_ge hh0
    rw [abs_of_nonpos hh0'] at hh ⊢
    rw [show h / 2 = -(-h / 2) by ring, Real.sin_neg,
      show 2 * -Real.sin (-h / 2) = -(2 * Real.sin (-h / 2)) by ring, abs_neg]
    exact hnonneg (-h) (neg_nonneg.mpr hh0') hh

private lemma fejer_le_inv_sq {m : ℕ} (hm : 0 < m) {h : ℝ}
    (hh : |h| ≤ Real.pi) (h0 : h ≠ 0) :
    TauCeti.fejerKernel m (h : 𝕋) ≤ Real.pi ^ 2 / ((m : ℝ) * h ^ 2) := by
  have hnorm : 0 < ‖fourier 1 (h : 𝕋) - 1‖ := by
    rw [fourier_period_coe, Int.cast_one, mul_one]
    exact (by positivity : 0 < 2 * |h| / Real.pi).trans_le (sin_half_lower hh)
  have he : fourier 1 (h : 𝕋) ≠ 1 := fun H ↦ by simp [H] at hnorm
  refine (TauCeti.fejerKernel_le m _ he).trans ?_
  have hsq : (2 * |h| / Real.pi) ^ 2 ≤ ‖fourier 1 (h : 𝕋) - 1‖ ^ 2 := by
    rw [fourier_period_coe, Int.cast_one, mul_one]
    exact pow_le_pow_left₀ (by positivity) (sin_half_lower hh) _
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq).trans_eq ?_
  rw [div_pow, mul_pow, sq_abs]
  field_simp; ring

set_option maxHeartbeats 600000 in
private lemma fejer_lower_near_zero {m : ℕ} (hm : 0 < m) {h : ℝ}
    (hh : |h| ≤ (m : ℝ)⁻¹) :
    (m : ℝ) / Real.pi ^ 2 ≤ TauCeti.fejerKernel m (h : 𝕋) := by
  by_cases h0 : h = 0
  · subst h
    rw [show ((0 : ℝ) : 𝕋) = 0 from QuotientAddGroup.mk_zero _, TauCeti.fejerKernel_apply_zero]
    exact div_le_self (by positivity) (one_le_pow₀ (by nlinarith [Real.two_le_pi]))
  have hmp : (0 : ℝ) < m := by positivity
  have hprod : |(m : ℝ) * h| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hmp.le]
    exact (mul_le_mul_of_nonneg_left hh hmp.le).trans_eq (mul_inv_cancel₀ hmp.ne')
  have h₁ : ‖fourier 1 (h : 𝕋) - 1‖ ≤ |h| := by
    rw [fourier_period_coe, Int.cast_one, mul_one]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have h₂ : 2 * |(m : ℝ) * h| / Real.pi ≤ ‖fourier (m : ℤ) (h : 𝕋) - 1‖ := by
    rw [fourier_period_coe, Int.cast_natCast, mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    exact sin_half_lower (hprod.trans (by linarith [Real.two_le_pi]))
  have h₃ := TauCeti.fejerKernel_mul_norm_sq m (h : 𝕋)
  have h₄ : (m : ℝ) / Real.pi ^ 2 * h ^ 2 ≤
      (m : ℝ)⁻¹ * (2 * |(m : ℝ) * h| / Real.pi) ^ 2 := by
    rw [abs_mul, abs_of_nonneg hmp.le, div_pow, mul_pow, mul_pow, sq_abs]
    have H : 0 ≤ (m : ℝ) * h ^ 2 / Real.pi ^ 2 := by positivity
    have H' : (m : ℝ)⁻¹ * (2 ^ 2 * (m ^ 2 * h ^ 2) / Real.pi ^ 2) =
        4 * ((m : ℝ) * h ^ 2 / Real.pi ^ 2) := by
      norm_num
      field_simp
    rw [H', show (m : ℝ) / Real.pi ^ 2 * h ^ 2 = (m : ℝ) * h ^ 2 / Real.pi ^ 2 by ring]
    linarith
  apply le_of_mul_le_mul_right ?_ (sq_pos_of_ne_zero h0)
  calc
    _ ≤ (m : ℝ)⁻¹ * (2 * |(m : ℝ) * h| / Real.pi) ^ 2 := h₄
    _ ≤ (m : ℝ)⁻¹ * ‖fourier (m : ℤ) (h : 𝕋) - 1‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity)
    _ = TauCeti.fejerKernel m (h : 𝕋) * ‖fourier 1 (h : 𝕋) - 1‖ ^ 2 := h₃.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
      (TauCeti.fejerKernel_nonneg _ _)

private lemma fejer_le_rational {m : ℕ} (hm : 0 < m) {h : ℝ} (hh : |h| ≤ Real.pi) :
    TauCeti.fejerKernel m (h : 𝕋) ≤
      (2 * Real.pi ^ 2 * (m : ℝ)) / (1 + ((m : ℝ) * h) ^ 2) := by
  let y : ℝ := ((m : ℝ) * h) ^ 2
  have hy : 0 ≤ y := sq_nonneg _
  have hm0 : (0 : ℝ) < m := by positivity
  have hpi : (1 : ℝ) ≤ Real.pi ^ 2 := one_le_pow₀ (by linarith [Real.two_le_pi])
  apply (le_div_iff₀ (by positivity : 0 < 1 + y)).mpr
  change TauCeti.fejerKernel m (h : 𝕋) * (1 + y) ≤ _
  by_cases hb : y ≤ 1
  · have H : (m : ℝ) * (1 + y) ≤ (m : ℝ) * (2 * Real.pi ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hm0.le
    exact (mul_le_mul_of_nonneg_right (fejer_le_degree m _) (by positivity)).trans
      (H.trans_eq (by ring))
  · have hy' : 1 < y := lt_of_not_ge hb
    have hne : h ≠ 0 := by intro h0; norm_num [y, h0] at hy'
    have hTail :
        TauCeti.fejerKernel m (h : 𝕋) ≤ Real.pi ^ 2 * (m : ℝ) / y :=
      (fejer_le_inv_sq hm hh hne).trans_eq (by dsimp [y]; field_simp)
    calc
      _ ≤ (Real.pi ^ 2 * (m : ℝ) / y) * (1 + y) :=
        mul_le_mul_of_nonneg_right hTail (by positivity)
      _ ≤ (Real.pi ^ 2 * (m : ℝ) / y) * (2 * y) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp

private lemma one_add_degree_mul_abs_le {n m s : ℕ} (hs : 0 < s) (hnm : n ≤ s * m)
    (h : ℝ) : 1 + (n : ℝ) * |h| ≤
      2 * (s : ℝ) * (1 + ((m : ℝ) * h) ^ 2) := by
  have h₁ : (n : ℝ) ≤ (s : ℝ) * m := by exact_mod_cast hnm
  have h₂ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h₃ : (m : ℝ) * |h| ≤ 1 + ((m : ℝ) * h) ^ 2 := by
    have hsq := sq_nonneg ((m : ℝ) * |h| - 1 / 2)
    rw [sub_sq, mul_pow, sq_abs] at hsq
    nlinarith [sq_nonneg ((m : ℝ) * h)]
  calc
    _ ≤ 1 + (s : ℝ) * ((m : ℝ) * |h|) :=
      add_le_add le_rfl ((mul_le_mul_of_nonneg_right h₁ (abs_nonneg h)).trans_eq (by ring))
    _ ≤ (s : ℝ) + (s : ℝ) * (1 + ((m : ℝ) * h) ^ 2) :=
      add_le_add h₂ (mul_le_mul_of_nonneg_left h₃ (by positivity))
    _ ≤ _ := by
      have hnonneg : 0 ≤ (s : ℝ) * ((m : ℝ) * h) ^ 2 := by positivity
      nlinarith

private lemma weighted_fejer_power_pointwise {n m r : ℕ} (hm : 0 < m)
    (hnm : n ≤ (r + 1) * m) {h : ℝ} (hh : |h| ≤ Real.pi) :
    (1 + (n : ℝ) * |h|) ^ r * TauCeti.fejerKernel m (h : 𝕋) ^ (r + 1) ≤
      ((2 * ((r + 1 : ℕ) : ℝ)) ^ r * (2 * Real.pi ^ 2) ^ (r + 1) *
        (m : ℝ) ^ (r + 1)) * (1 + ((m : ℝ) * h) ^ 2)⁻¹ := by
  let D : ℝ := 1 + ((m : ℝ) * h) ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  calc
    _ ≤ (2 * ((r + 1 : ℕ) : ℝ) * D) ^ r *
        (2 * Real.pi ^ 2 * (m : ℝ) / D) ^ (r + 1) := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity)
        (one_add_degree_mul_abs_le (by omega) hnm h) _) (pow_le_pow_left₀
          (TauCeti.fejerKernel_nonneg _ _) (fejer_le_rational hm hh) _)
        (by positivity [TauCeti.fejerKernel_nonneg m (h : 𝕋)]) (by positivity)
    _ = _ := by
      change _ = _ * D⁻¹
      rw [div_pow, mul_pow (2 * ((r + 1 : ℕ) : ℝ)), pow_succ D]
      have hD' : D ^ r ≠ 0 := pow_ne_zero _ hD.ne'
      rw [mul_pow (2 * Real.pi ^ 2)]
      field_simp

private lemma integral_period_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ h, f h ∂trigonometricPeriodMeasure = ∫ h in -Real.pi..Real.pi, f h := by
  rw [trigonometricPeriodMeasure_def, intervalIntegral.integral_of_le (by
    linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma integral_period_inv_one_add_sq_le {m : ℕ} (hm : 0 < m) :
    (∫ h, (1 + ((m : ℝ) * h) ^ 2)⁻¹ ∂trigonometricPeriodMeasure) ≤ Real.pi / m := by
  have hm0 : (0 : ℝ) < m := by positivity
  rw [integral_period_eq_intervalIntegral, intervalIntegral.integral_comp_mul_left
    (f := fun y : ℝ ↦ (1 + y ^ 2)⁻¹) hm0.ne', integral_inv_one_add_sq, smul_eq_mul]
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [Real.arctan_lt_pi_div_two ((m : ℝ) * Real.pi),
    Real.neg_pi_div_two_lt_arctan ((m : ℝ) * -Real.pi)]

/-- The mass of a Fejér power is bounded below using `[-1/m, 1/m]`. -/
lemma fejer_power_mass_lower {m : ℕ} (hm : 0 < m) (r : ℕ) :
    2 * (m : ℝ) ^ r / (Real.pi ^ 2) ^ (r + 1) ≤
      ∫ h, TauCeti.fejerKernel m (h : 𝕋) ^ (r + 1) ∂trigonometricPeriodMeasure := by
  let f : ℝ → ℝ := fun h ↦ TauCeti.fejerKernel m (h : 𝕋) ^ (r + 1)
  have hfcont : Continuous f := ((TauCeti.continuous_fejerKernel m).comp
    (AddCircle.continuous_mk' (2 * Real.pi))).pow _
  have hm0 : (0 : ℝ) < m := by positivity
  let t : ℝ := (m : ℝ)⁻¹
  have ht : 0 < t := by positivity
  have htpi : t ≤ Real.pi := (inv_le_one_of_one_le₀ (by exact_mod_cast hm)).trans
    (by linarith [Real.two_le_pi])
  have hs : Set.Icc (-t) t ⊆ Set.Icc (-Real.pi) Real.pi :=
    Set.Icc_subset_Icc (by linarith) htpi
  let k : ℝ := ((m : ℝ) / Real.pi ^ 2) ^ (r + 1)
  have hcalc : 2 * (m : ℝ) ^ r / (Real.pi ^ 2) ^ (r + 1) =
      ∫ h in Set.Icc (-t) t, (fun _ : ℝ ↦ k) h := by
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    dsimp [t, k]
    rw [div_pow, pow_succ (m : ℝ)]
    field_simp; ring
  change _ ≤ ∫ h, f h ∂trigonometricPeriodMeasure
  rw [hcalc]
  refine (integral_mono_ae (integrable_const _) (hfcont.continuousOn.integrableOn_compact
    isCompact_Icc) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with h hh
    exact pow_le_pow_left₀ (by positivity) (fejer_lower_near_zero hm
      (abs_le.mpr ⟨hh.1, hh.2⟩)) _
  · apply setIntegral_mono_set (hfcont.continuousOn.integrableOn_compact isCompact_Icc)
    · exact Filter.Eventually.of_forall fun h ↦ pow_nonneg (TauCeti.fejerKernel_nonneg _ _) _
    · exact Filter.Eventually.of_forall hs

/-- A power of a Fejér kernel has a bounded weighted moment after normalization. -/
lemma weighted_fejer_power_integral_le (r n : ℕ) {m : ℕ} (hm : 0 < m)
    (hnm : n ≤ (r + 1) * m) :
    (∫ h, (1 + (n : ℝ) * |h|) ^ r * TauCeti.fejerKernel m (h : 𝕋) ^ (r + 1)
      ∂trigonometricPeriodMeasure) ≤
      ((2 * ((r + 1 : ℕ) : ℝ)) ^ r * (2 * Real.pi ^ 2) ^ (r + 1) *
        Real.pi * (Real.pi ^ 2) ^ (r + 1)) *
        ∫ h, TauCeti.fejerKernel m (h : 𝕋) ^ (r + 1) ∂trigonometricPeriodMeasure := by
  let A : ℝ := (2 * ((r + 1 : ℕ) : ℝ)) ^ r * (2 * Real.pi ^ 2) ^ (r + 1)
  let f : ℝ → ℝ := fun h ↦ TauCeti.fejerKernel m (h : 𝕋) ^ (r + 1)
  have hfcont : Continuous f := ((TauCeti.continuous_fejerKernel m).comp
    (AddCircle.continuous_mk' (2 * Real.pi))).pow _
  have hW : Continuous (fun h : ℝ ↦ (1 + (n : ℝ) * |h|) ^ r * f h) := by fun_prop
  have hDen : Continuous (fun h : ℝ ↦ 1 + ((m : ℝ) * h) ^ 2) := by fun_prop
  have hR : Continuous (fun h : ℝ ↦ (1 + ((m : ℝ) * h) ^ 2)⁻¹) :=
    hDen.inv₀ (fun h ↦ by positivity)
  suffices H : (∫ h, (1 + (n : ℝ) * |h|) ^ r * f h ∂trigonometricPeriodMeasure)
      ≤ A * Real.pi * (m : ℝ) ^ r by
    refine H.trans ?_
    have hM := fejer_power_mass_lower hm r
    have H' := mul_le_mul_of_nonneg_left hM (show 0 ≤ A * Real.pi *
        (Real.pi ^ 2) ^ (r + 1) by dsimp [A]; positivity)
    change _ ≤ (A * Real.pi * (Real.pi ^ 2) ^ (r + 1)) * _
    refine _root_.le_trans ?_ H'
    have hpos : 0 ≤ A * Real.pi * (m : ℝ) ^ r := by dsimp [A]; positivity
    calc
      _ ≤ 2 * (A * Real.pi * (m : ℝ) ^ r) := by linarith
      _ = _ := by
        have hπ : (Real.pi ^ 2) ^ (r + 1) ≠ 0 := by positivity
        field_simp
  calc
    _ ≤ ∫ h, (A * (m : ℝ) ^ (r + 1)) * (1 + ((m : ℝ) * h) ^ 2)⁻¹
        ∂trigonometricPeriodMeasure := by
      refine integral_mono_ae (hW.continuousOn.integrableOn_compact isCompact_Icc)
        ((continuous_const.mul hR).continuousOn.integrableOn_compact isCompact_Icc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with h hh
      exact weighted_fejer_power_pointwise hm hnm (abs_le.mpr ⟨hh.1, hh.2⟩)
    _ ≤ (A * (m : ℝ) ^ (r + 1)) * (Real.pi / m) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_period_inv_one_add_sq_le hm) (by dsimp [A]; positivity)
    _ = _ := by
      rw [pow_succ (m : ℝ)]
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      field_simp


end CKMA
