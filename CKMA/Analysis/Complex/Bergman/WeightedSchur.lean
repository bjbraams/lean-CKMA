/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Weighted Schur estimate

Weighted Hölder inequality in a kernel section and Tonelli's theorem transfer
the two section bounds of a positive kernel to an integral bound for its action
on a measurable function. The weights in the target and source variables may
differ.
-/

public noncomputable section

open Function Filter MeasureTheory
open scoped ENNReal

namespace CKMA

/-- Weighted Hölder estimate for a single nonnegative kernel section. -/
private theorem lintegral_mul_rpow_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {p q : ℝ} (hpq : p.HolderConjugate q) {k F v : Y → ℝ≥0∞}
    (hk : Measurable k) (hF : Measurable F) (hv : Measurable v)
    (hv0 : ∀ y, v y ≠ 0) (hvtop : ∀ y, v y ≠ ∞) :
    (∫⁻ y, k y * F y ∂ν) ^ p ≤
      (∫⁻ y, k y * (F y / v y) ^ p ∂ν) * (∫⁻ y, k y * v y ^ q ∂ν) ^ (p / q) := by
  have hp : 0 ≤ p := hpq.nonneg
  have hq : 0 ≤ q := hpq.symm.nonneg
  have hp' : p * p⁻¹ = 1 := mul_inv_cancel₀ hpq.pos.ne'
  have hq' : q * q⁻¹ = 1 := mul_inv_cancel₀ hpq.symm.pos.ne'
  have hmul (y : Y) :
      (k y * (F y / v y) ^ p) ^ p⁻¹ * (k y * v y ^ q) ^ q⁻¹ = k y * F y := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp),
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, hp', hq', ENNReal.rpow_one, ENNReal.rpow_one, mul_mul_mul_comm,
      ← ENNReal.rpow_add_of_nonneg _ _ (inv_nonneg.mpr hp) (inv_nonneg.mpr hq),
      hpq.inv_add_inv_eq_one, ENNReal.rpow_one, ENNReal.div_mul_cancel (hv0 y) (hvtop y)]
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := ν)
    (f := fun y ↦ k y * (F y / v y) ^ p) (g := fun y ↦ k y * v y ^ q)
    ((hk.mul ((hF.div hv).pow_const p)).aemeasurable)
    ((hk.mul (hv.pow_const q)).aemeasurable)
    (inv_nonneg.mpr hp) (inv_nonneg.mpr hq) hpq.inv_add_inv_eq_one
  simp_rw [hmul] at h
  have hpow := ENNReal.rpow_le_rpow h hp
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_comm p⁻¹ p, hp', ENNReal.rpow_one, mul_comm q⁻¹ p, ← div_eq_mul_inv] at hpow

/-- The weighted Schur estimate for a nonnegative measurable kernel and conjugate exponents. -/
theorem lintegral_rpow_lintegral_mul_le_of_weight {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] {p q : ℝ} (hpq : p.HolderConjugate q)
    {K : X → Y → ℝ≥0∞} (hK : Measurable (uncurry K))
    {u : X → ℝ≥0∞} {v : Y → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v)
    (hv0 : ∀ y, v y ≠ 0) (hvtop : ∀ y, v y ≠ ∞) {A B : ℝ≥0∞}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, K x y * v y ^ q ∂ν ≤ A * u x ^ q)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, K x y * u x ^ p ∂μ ≤ B * v y ^ p)
    {F : Y → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, (∫⁻ y, K x y * F y ∂ν) ^ p ∂μ ≤
      A ^ (p / q) * B * ∫⁻ y, F y ^ p ∂ν := by
  let G : Y → ℝ≥0∞ := fun y ↦ (F y / v y) ^ p
  have hG : Measurable G := (hF.div hv).pow_const p
  have hGv (y : Y) : v y ^ p * G y = F y ^ p := by
    dsimp only [G]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hpq.nonneg, mul_comm,
      ENNReal.div_mul_cancel (hv0 y) (hvtop y)]
  have hpow : 0 ≤ p / q := div_nonneg hpq.nonneg hpq.symm.nonneg
  have hq : q * (p / q) = p := by field_simp [hpq.symm.pos.ne']
  have hrow (x : X) : Measurable (K x) := hK.comp measurable_prodMk_left
  have hcol (y : Y) : Measurable (fun x ↦ K x y) := hK.comp measurable_prodMk_right
  have hrowG : Measurable (fun x ↦ ∫⁻ y, K x y * G y ∂ν) :=
    (hK.mul (hG.comp measurable_snd)).lintegral_prod_right'
  have hm : Measurable (fun z : X × Y ↦ (K z.1 z.2 * u z.1 ^ p) * G z.2) :=
    (hK.mul ((hu.pow_const p).comp measurable_fst)).mul (hG.comp measurable_snd)
  calc
    _ ≤ ∫⁻ x, A ^ (p / q) * ((∫⁻ y, K x y * G y ∂ν) * u x ^ p) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hA] with x hx
      refine (lintegral_mul_rpow_le hpq (hrow x) hF hv hv0 hvtop).trans ?_
      have huPower : (A * u x ^ q) ^ (p / q) = A ^ (p / q) * u x ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hpow, ← ENNReal.rpow_mul, hq]
      rw [← mul_left_comm, ← huPower]
      exact mul_le_mul_right (ENNReal.rpow_le_rpow hx hpow) _
    _ = A ^ (p / q) * ∫⁻ x, (∫⁻ y, K x y * G y ∂ν) * u x ^ p ∂μ :=
      lintegral_const_mul _ (hrowG.mul (hu.pow_const p))
    _ = A ^ (p / q) * ∫⁻ y, (∫⁻ x, K x y * u x ^ p ∂μ) * G y ∂ν := by
      congr 1
      calc
        _ = ∫⁻ x, ∫⁻ y, (K x y * u x ^ p) * G y ∂ν ∂μ := by
          apply lintegral_congr
          intro x
          rw [← lintegral_mul_const (μ := ν) (f := fun y ↦ K x y * G y)
            (u x ^ p) ((hrow x).mul hG)]
          exact lintegral_congr fun y ↦ mul_right_comm (K x y) (G y) (u x ^ p)
        _ = ∫⁻ y, ∫⁻ x, (K x y * u x ^ p) * G y ∂μ ∂ν :=
          (lintegral_prod _ hm.aemeasurable).symm.trans (lintegral_prod_symm _ hm.aemeasurable)
        _ = _ := lintegral_congr fun y ↦
          lintegral_mul_const (f := fun x ↦ K x y * u x ^ p) _ ((hcol y).mul (hu.pow_const p))
    _ ≤ A ^ (p / q) * ∫⁻ y, B * F y ^ p ∂ν := by
      apply mul_le_mul_right
      apply lintegral_mono_ae
      filter_upwards [hB] with y hy
      simpa only [mul_assoc, hGv y] using mul_le_mul_left hy (G y)
    _ = _ := by rw [lintegral_const_mul _ (hF.pow_const p), ← mul_assoc]

end CKMA
