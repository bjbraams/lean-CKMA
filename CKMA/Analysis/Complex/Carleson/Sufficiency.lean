/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Carleson.Basic

import CKMA.Analysis.Complex.Carleson.PoissonMaximal
import CKMA.Analysis.Complex.Hardy.Majorant
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Sufficiency of the Carleson box bound

The half-power of the Hardy modulus has a Poisson majorant with square
integrable angular data. Its level sets are estimated by the maximal
function using Carleson boxes. Integrating the estimates and applying the
strong L² maximal inequality gives the embedding bound for every positive
finite exponent.

Source: GAPS 42.20.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace CKMA

local notation "σ" => normalizedAngularMeasure

/-- Layer cake transfers a bound on all strict superlevel measures to a bound on the squared
integrals. -/
private theorem lintegral_sq_le_of_superlevel_le {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {F : X → ℝ≥0∞} {G : Y → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) {C : ℝ≥0∞}
    (h : ∀ u > (0 : ℝ), μ {x | ENNReal.ofReal u < F x} ≤
      C * ν {y | ENNReal.ofReal u < G y}) :
    (∫⁻ x, F x ^ 2 ∂μ) ≤ C * ∫⁻ y, G y ^ 2 ∂ν := by
  let A (t : ℝ) := μ {x | ENNReal.ofReal t < F x}
  let B (t : ℝ) := ν {y | ENNReal.ofReal t < G y}
  have hB : Measurable B := Antitone.measurable fun s t hst ↦
    measure_mono fun y hy ↦ (ENNReal.ofReal_le_ofReal hst).trans_lt hy
  have hW : Measurable (fun t ↦ B t * ENNReal.ofReal t) :=
    hB.fun_mul ENNReal.measurable_ofReal
  have hsub : (∫⁻ t in Ioi 0, A t * ENNReal.ofReal t) ≤
      C * ∫⁻ t in Ioi 0, B t * ENNReal.ofReal t := by
    rw [← lintegral_const_mul _ hW]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← mul_assoc]
    exact mul_le_mul_left (h t ht) _
  simp only [← ENNReal.rpow_two, TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul
    μ hF.aemeasurable two_pos, TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul
    ν hG.aemeasurable two_pos, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  rw [← mul_left_comm (ENNReal.ofReal 2) C]
  exact mul_le_mul_right hsub _

/-- A fixed constant in the pointwise comparison of the Poisson extension with the angular
maximal function. -/
private def poissonMaximalConstant : ℝ≥0∞ := ENNReal.ofReal (32 * (1 + π) ^ 2)

/-- The comparison constant is nonzero. -/
private theorem poissonMaximalConstant_ne_zero : poissonMaximalConstant ≠ 0 :=
  ENNReal.ofReal_ne_zero_iff.mpr (by positivity)

/-- The comparison constant is finite. -/
private theorem poissonMaximalConstant_ne_top : poissonMaximalConstant ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-- The angular maximal function of the three-period extension has squared integral bounded
by the normalized angular squared norm. -/
private theorem lintegral_sq_maximalFunction_angularDataInThreePeriods_le {h : ℝ → ℝ}
    (hh : Measurable h) :
    (∫⁻ t, (TauCeti.maximalFunction volume (angularDataInThreePeriods h) t) ^ 2) ≤
      (TauCeti.maximalFunctionConst (Module.finrank ℝ ℝ) 2 *
        (12 * ENNReal.ofReal (2 * π))) *
        ∫⁻ t, (ENNReal.ofReal ‖h t‖) ^ 2 ∂σ := by
  have hm : AEMeasurable (angularDataInThreePeriods h) volume :=
    (measurable_angularDataInThreePeriods hh).aemeasurable
  have hmax := TauCeti.lintegral_rpow_maximalFunction_le volume
    (f := angularDataInThreePeriods h) (by simpa only [eNorm_eq_self] using hm)
    (by norm_num : (1 : ℝ) < 2)
  simp only [ENNReal.rpow_two, eNorm_eq_self] at hmax
  exact hmax.trans ((mul_le_mul_right (lintegral_angularDataInThreePeriods_sq_le hh) _).trans_eq
    (mul_assoc _ _ _).symm)

/-- The half-power of the Hardy function, after a fixed rescaling and extension by zero,
is bounded by the angular maximal function at every point of each shadow. -/
private theorem exists_measurable_scaled_halfPower {f : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : DifferentiableOn ℂ f complexUnitDisk)
    {h : ℝ → ℝ} (hm : Measurable h) (hi : Integrable h σ)
    (hmajor : ∀ z ∈ complexUnitDisk,
      ‖f z‖ ^ (p / 2) ≤ ∫ s, angularPoissonKernel z s * h s ∂σ) :
    ∃ F : ℂ → ℝ≥0∞, Measurable F ∧ (∀ z ∉ complexUnitDisk, F z = 0) ∧
      (∀ z ∈ complexUnitDisk, poissonMaximalConstant ^ 2 * F z ^ 2 = (ENNReal.ofReal ‖f z‖) ^ p) ∧
      ∀ z ∈ complexUnitDisk, ∀ t ∈ ball (carlesonAngle z) (1 - ‖z‖),
        F z ≤ TauCeti.maximalFunction volume (angularDataInThreePeriods h) t := by
  classical
  let g := complexUnitDisk.piecewise f (fun _ ↦ (0 : ℂ))
  have hg : Measurable g :=
    hf.continuousOn.measurable_piecewise continuousOn_const measurableSet_ball
  let K := poissonMaximalConstant
  let F : ℂ → ℝ≥0∞ := fun z ↦ K⁻¹ * (ENNReal.ofReal ‖g z‖) ^ (p / 2)
  have hFm : Measurable F :=
    ((ENNReal.measurable_ofReal.comp hg.norm).pow_const (p / 2)).const_mul _
  have hK0 : K ≠ 0 := poissonMaximalConstant_ne_zero
  have hKtop : K ≠ ∞ := poissonMaximalConstant_ne_top
  refine ⟨F, hFm, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz t ht ↦ ?_⟩
  · simp [F, g, hz, ENNReal.zero_rpow_of_pos (half_pos hp)]
  · have hKG : K * F z = (ENNReal.ofReal ‖f z‖) ^ (p / 2) := by
      simp only [F, g, piecewise_eq_of_mem _ _ _ hz, ← mul_assoc,
        ENNReal.mul_inv_cancel hK0 hKtop, one_mul]
    rw [← mul_pow, hKG, ← ENNReal.rpow_mul_natCast]
    norm_num
  have hP := (angularPoissonKernel_properties hz).2
  have hnorm : (ENNReal.ofReal ‖f z‖) ^ (p / 2) ≤
      ∫⁻ s, ENNReal.ofReal (angularPoissonKernel z s) * ENNReal.ofReal ‖h s‖ ∂σ := by
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (half_pos hp).le]
    refine (ENNReal.ofReal_le_ofReal (hmajor z hz)).trans ?_
    have hb := ENNReal.ofReal_le_ofReal
      (le_abs_self (∫ s, angularPoissonKernel z s * h s ∂σ))
    rw [← Real.norm_eq_abs, ofReal_norm] at hb
    refine hb.trans ((eNorm_integral_le_lintegral_eNorm _).trans_eq ?_)
    exact lintegral_congr fun s ↦ by
      rw [← ofReal_norm, norm_mul, Real.norm_of_nonneg (hP s).1, ENNReal.ofReal_mul (hP s).1]
  have hres : (ENNReal.ofReal ‖f z‖) ^ (p / 2) ≤ K *
      TauCeti.maximalFunction volume (angularDataInThreePeriods h) t :=
    hnorm.trans (lintegral_angularPoissonKernel_mul_le_maximalFunction hm hi hz ht)
  simpa only [F, g, piecewise_eq_of_mem _ _ _ hz, ← mul_assoc,
    ENNReal.inv_mul_cancel hK0 hKtop, one_mul] using mul_le_mul_right hres K⁻¹

/-- The coefficient obtained by the covering and maximal-function inequalities. -/
private def hardyBoxEmbeddingConstant (C : ℝ) : ℝ≥0∞ :=
  poissonMaximalConstant ^ 2 * ENNReal.ofReal (4 * C) *
    (TauCeti.maximalFunctionConst (Module.finrank ℝ ℝ) 2 * (12 * ENNReal.ofReal (2 * π)))

/-- The box bound implies the unweighted Hardy embedding estimate, with the angular maximal
function controlling the level sets of the half-power of the modulus. -/
private theorem lintegral_hardy_norm_rpow_le_of_box_bound {μ : Measure ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hs : μ complexUnitDiskᶜ = 0)
    (hbox : ∀ θ ℓ : ℝ, 0 < ℓ → μ (carlesonBox θ ℓ) ≤ ENNReal.ofReal (C * ℓ))
    {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ} (hf : MemHardyClass p f) :
    (∫⁻ z, (ENNReal.ofReal ‖f z‖) ^ p ∂μ) ≤
      hardyBoxEmbeddingConstant C * (hardyGauge p f) ^ p := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  obtain ⟨h, hh, hhLp, hNorm, hmajor⟩ := exists_poisson_majorant_bound_of_memHardyClass hp hf
  obtain ⟨F, hFm, hF0, hFpow, hFmax⟩ := exists_measurable_scaled_halfPower hp hf.1 hh
    (hhLp.integrable (by norm_num)) hmajor
  let M := TauCeti.maximalFunction volume (angularDataInThreePeriods h)
  have hm : Measurable M := TauCeti.measurable_maximalFunction _ _
  have hSuper (u : ℝ) (hu : 0 < u) : μ {z | ENNReal.ofReal u < F z} ≤
      ENNReal.ofReal (4 * C) * volume {t | ENNReal.ofReal u < M t} := by
    have hDisk : {z | ENNReal.ofReal u < F z} ⊆ complexUnitDisk := by
      intro z hz
      by_contra hn
      have hz' : ENNReal.ofReal u < F z := hz
      rw [hF0 z hn] at hz'
      exact not_lt_zero hz'
    refine measure_le_of_carlesonBox_bound_of_shadow hC hbox hDisk (fun z hz t ht ↦ ?_)
    exact (show ENNReal.ofReal u < F z from hz).trans_le (hFmax z (hDisk hz) t ht)
  have hL := lintegral_sq_le_of_superlevel_le hFm hm hSuper
  have hInt : (∫⁻ z, (ENNReal.ofReal ‖f z‖) ^ p ∂μ) =
      poissonMaximalConstant ^ 2 * ∫⁻ z, F z ^ 2 ∂μ := by
    have hA : ∀ᵐ z ∂μ, z ∈ complexUnitDisk := ae_iff.2 hs
    rw [← lintegral_const_mul _ (hFm.pow_const (2 : ℕ))]
    exact lintegral_congr_ae (hA.mono fun z hz ↦ (hFpow z hz).symm)
  rw [← hardyGauge_rpow hp] at hNorm
  calc
    _ = _ := hInt
    _ ≤ poissonMaximalConstant ^ 2 * (ENNReal.ofReal (4 * C) * ∫⁻ t, M t ^ 2) :=
      mul_le_mul_right hL _
    _ ≤ poissonMaximalConstant ^ 2 * (ENNReal.ofReal (4 * C) *
        ((TauCeti.maximalFunctionConst (Module.finrank ℝ ℝ) 2 * (12 * ENNReal.ofReal (2 * π))) *
          (hardyGauge p f) ^ p)) := by
      gcongr
      exact (lintegral_sq_maximalFunction_angularDataInThreePeriods_le hh).trans
        (mul_le_mul_right hNorm _)
    _ = _ := by simp only [hardyBoxEmbeddingConstant, mul_assoc]

/-- Add the finite total mass to the constant so the box bound holds for every positive length.
This includes the inflated boxes that reach past the center. -/
private theorem exists_carlesonBox_bound_all_lengths {μ : Measure ℂ} (h : IsDiskCarlesonMeasure μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ ℓ : ℝ, 0 < ℓ → μ (carlesonBox θ ℓ) ≤ ENNReal.ofReal (C * ℓ) := by
  obtain ⟨hfin, _, C, hC, hbox⟩ := isDiskCarlesonMeasure_iff.1 h
  let B := max C (μ.real univ)
  have hCB : C ≤ B := le_max_left _ _
  have hB : 0 < B := hC.trans_le hCB
  refine ⟨B, hB, fun θ ℓ hℓ ↦ ?_⟩
  by_cases hℓ₁ : ℓ ≤ 1
  · exact (hbox θ ℓ hℓ hℓ₁).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCB hℓ.le))
  have htotal : μ.real univ ≤ B * ℓ := (le_max_right _ _).trans
    (le_mul_of_one_le_right hB.le (le_of_not_ge hℓ₁))
  calc
    _ ≤ μ univ := measure_mono (subset_univ _)
    _ = ENNReal.ofReal (μ.real univ) := (ENNReal.ofReal_toReal
      (measure_ne_top μ univ)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal htotal

/-- Measures carried by the disk with a common bound on all boxes have a common bound
on their Hardy embeddings. -/
theorem exists_hardy_embedding_constant_of_box_bound {C : ℝ} (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {μ : Measure ℂ}, μ complexUnitDiskᶜ = 0 →
      (∀ θ ℓ : ℝ, 0 < ℓ → μ (carlesonBox θ ℓ) ≤ ENNReal.ofReal (C * ℓ)) →
      ∀ {p : ℝ}, 0 < p → ∀ {f : ℂ → ℂ}, MemHardyClass p f →
        (∫⁻ z, (ENNReal.ofReal ‖f z‖) ^ p ∂μ) ≤ ENNReal.ofReal D * (hardyGauge p f) ^ p := by
  let D := hardyBoxEmbeddingConstant C
  have hD : D ≠ ∞ := by
    have h := TauCeti.maximalFunctionConst_ne_top (Module.finrank ℝ ℝ) 2
    have hp := poissonMaximalConstant_ne_top
    dsimp only [D, hardyBoxEmbeddingConstant]
    finiteness
  refine ⟨D.toReal + 1, by positivity, ?_⟩
  intro μ hs hbox p hp f hf
  have hd : D ≤ ENNReal.ofReal (D.toReal + 1) := by
    calc
      D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by simp)
  exact (lintegral_hardy_norm_rpow_le_of_box_bound hC hs hbox hp hf).trans
    (mul_le_mul_left hd _)

/-- The sufficient condition in Carleson's embedding theorem for finite positive exponents. -/
theorem hardy_embedding_of_isDiskCarlesonMeasure {μ : Measure ℂ} {p : ℝ} (hp : 0 < p)
    (hμ : IsDiskCarlesonMeasure μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ, MemHardyClass p f →
      (∫⁻ z, (ENNReal.ofReal ‖f z‖) ^ p ∂μ) ≤ ENNReal.ofReal C * (hardyGauge p f) ^ p := by
  obtain ⟨C, hC, hbox⟩ := exists_carlesonBox_bound_all_lengths hμ
  obtain ⟨D, hD, hDemb⟩ := exists_hardy_embedding_constant_of_box_bound hC.le
  exact ⟨D, hD, fun _ hf ↦ hDemb (isDiskCarlesonMeasure_iff.1 hμ).2.1 hbox hp hf⟩

end CKMA
