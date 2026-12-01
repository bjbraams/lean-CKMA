/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Carleson.Basic

import CKMA.Analysis.Complex.Hardy.Poisson
import CKMA.Analysis.Complex.Hardy.Submean
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Necessity of the Carleson box bound

Testing the embedding on constants and on functions vanishing on the disk
bounds the total mass and locates its support. The Hardy power of a
holomorphic kernel test is an inverse squared denominator. Its radial
integral follows from the mass-one Poisson formula.

Source: GAPS 42.20.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace CKMA

local notation "σ" => normalizedAngularMeasure

/-- A function constant on the open disk has the Hardy gauge given by the modulus of that
constant. -/
private theorem memHardyClass_and_hardyGauge_rpow_of_eqOn_const {p : ℝ} (hp : 0 < p)
    {f : ℂ → ℂ} {c : ℂ} (h : EqOn f (fun _ ↦ c) complexUnitDisk) :
    MemHardyClass p f ∧ (hardyGauge p f) ^ p = (ENNReal.ofReal ‖c‖) ^ p := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  have hrad {r : ℝ} (hr : r ∈ Ico 0 1) :
      hardyRadialMean p f r = (ENNReal.ofReal ‖c‖) ^ p := by
    have hr' (t : ℝ) : f ((r : ℂ) * unitCirclePoint t) = c :=
      h (mul_mem_complexUnitDisk_of_mem_closedBall hr (mem_closedBall_zero_iff.2
        (norm_unitCirclePoint t).le))
    simp only [hardyRadialMean_def, hr', lintegral_const, measure_univ, mul_one]
  have hpow : (hardyGauge p f) ^ p = (ENNReal.ofReal ‖c‖) ^ p := by
    rw [hardyGauge_rpow hp]
    exact (iSup_le fun r ↦ iSup_le fun hr ↦ (hrad hr).le).antisymm
      (le_iSup_of_le 0 (le_iSup_of_le (show (0 : ℝ) ≤ 0 ∧ 0 < 1 from ⟨le_rfl, one_pos⟩)
        (hrad (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, one_pos⟩)).ge))
  refine ⟨⟨(differentiableOn_const c).congr h, ?_⟩, hpow⟩
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos hp] at hpow
  exact (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top) hpow.symm

/-- The embedding bound implies finiteness of the measure and vanishing mass off the disk. -/
private theorem finite_and_supported_of_hardy_embedding {μ : Measure ℂ} {p : ℝ}
    (hp : 0 < p) {C : ℝ}
    (hemb : ∀ f : ℂ → ℂ, MemHardyClass p f →
      (∫⁻ z, (ENNReal.ofReal ‖f z‖) ^ p ∂μ) ≤ ENNReal.ofReal C * (hardyGauge p f) ^ p) :
    IsFiniteMeasure μ ∧ μ complexUnitDiskᶜ = 0 := by
  have hs : MeasurableSet complexUnitDiskᶜ := measurableSet_ball.compl
  refine ⟨?_, ?_⟩
  · have ⟨hm, hg⟩ := memHardyClass_and_hardyGauge_rpow_of_eqOn_const hp
      (f := fun _ : ℂ ↦ (1 : ℂ)) (c := 1) (fun _ _ ↦ rfl)
    have h := hemb _ hm
    simp only [norm_one, ENNReal.ofReal_one, ENNReal.one_rpow, lintegral_const, one_mul, hg,
      mul_one] at h
    exact ⟨h.trans_lt ENNReal.ofReal_lt_top⟩
  let f := complexUnitDiskᶜ.indicator (fun _ : ℂ ↦ (1 : ℂ))
  have h0 : EqOn f (fun _ ↦ (0 : ℂ)) complexUnitDisk := fun z hz ↦
    indicator_of_notMem (notMem_compl_iff.2 hz) _
  have ⟨hm, hg⟩ := memHardyClass_and_hardyGauge_rpow_of_eqOn_const hp h0
  have heq : (fun z ↦ (ENNReal.ofReal ‖f z‖) ^ p) =
      complexUnitDiskᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext z
    by_cases hz : z ∈ complexUnitDiskᶜ
    · simp [f, hz]
    · simp [f, hz, ENNReal.zero_rpow_of_pos hp]
  have h := hemb f hm
  rw [heq, lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ, one_mul,
    hg, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp, mul_zero] at h
  exact le_antisymm h bot_le

/-- The normalized holomorphic test function for the Carleson box estimate. -/
private def hardyBoxTest (p : ℝ) (a z : ℂ) : ℂ :=
  (1 - conj a * z) ^ ((-(2 / p) : ℝ) : ℂ)

/-- Taking a positive Hardy power of the test function gives an inverse squared denominator. -/
private theorem ofReal_norm_hardyBoxTest_rpow {p : ℝ} (hp : 0 < p) (a z : ℂ) :
    (ENNReal.ofReal ‖hardyBoxTest p a z‖) ^ p =
      ENNReal.ofReal (‖1 - conj a * z‖ ^ 2)⁻¹ := by
  rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  dsimp only [hardyBoxTest]
  rw [Complex.norm_cpow_real, ← Real.rpow_mul (norm_nonneg _), neg_mul, div_mul_cancel₀ _ hp.ne',
    Real.rpow_neg (norm_nonneg _), Real.rpow_two]

/-- The denominator of the test function lies in the slit plane on the open disk. -/
private theorem differentiableOn_hardyBoxTest (p : ℝ) {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (hardyBoxTest p a) complexUnitDisk := by
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - conj a * z) complexUnitDisk := by fun_prop
  refine hd.cpow_const fun z hz ↦ Or.inl ?_
  have hnorm := Complex.re_le_norm (conj a * z)
  rw [norm_mul, norm_conj] at hnorm
  have hprod := mul_le_of_le_one_right (norm_nonneg a) (mem_ball_zero_iff.1 hz).le
  simp only [sub_re, one_re]
  linarith

/-- On a radial circle, the kernel denominator is the distance from the angle point to the
radially scaled parameter. -/
theorem norm_one_sub_conj_mul_radial (a : ℂ) (r t : ℝ) :
    ‖1 - conj a * ((r : ℂ) * unitCirclePoint t)‖ = ‖unitCirclePoint t - (r : ℂ) * a‖ := by
  have hu : conj (unitCirclePoint t) * unitCirclePoint t = 1 := by
    rw [mul_comm, Complex.mul_conj, normSq_eq_norm_sq, norm_unitCirclePoint, one_pow, ofReal_one]
  calc
    _ = ‖conj (1 - conj a * ((r : ℂ) * unitCirclePoint t)) * unitCirclePoint t‖ := by
      rw [norm_mul, norm_unitCirclePoint, mul_one, norm_conj]
    _ = _ := by
      simp only [map_sub, map_one, map_mul, conj_conj, conj_ofReal, sub_mul, one_mul]
      rw [show a * ((r : ℂ) * conj (unitCirclePoint t)) * unitCirclePoint t =
        ((r : ℂ) * a) * (conj (unitCirclePoint t) * unitCirclePoint t) by ring, hu, mul_one]

/-- Integration of the inverse squared denominator follows from mass one of the Poisson kernel. -/
private theorem hardyRadialMean_hardyBoxTest {p : ℝ} (hp : 0 < p) {a : ℂ} (ha : ‖a‖ < 1)
    {r : ℝ} (hr : r ∈ Ico 0 1) :
    hardyRadialMean p (hardyBoxTest p a) r = ENNReal.ofReal (1 - ‖(r : ℂ) * a‖ ^ 2)⁻¹ := by
  let b := (r : ℂ) * a
  have ha' : a ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 ha.le
  have hb : b ∈ complexUnitDisk := mul_mem_complexUnitDisk_of_mem_closedBall hr ha'
  have hb₀ : ‖b‖ < 1 := mem_ball_zero_iff.1 hb
  have hB : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have hpoint (t : ℝ) : (ENNReal.ofReal ‖hardyBoxTest p a ((r : ℂ) * unitCirclePoint t)‖) ^ p =
      ENNReal.ofReal (1 - ‖b‖ ^ 2)⁻¹ * ENNReal.ofReal (angularPoissonKernel b t) := by
    rw [ofReal_norm_hardyBoxTest_rpow hp a, norm_one_sub_conj_mul_radial,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hB.le), angularPoissonKernel_def, div_eq_mul_inv,
      ← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul]
  have hm : Measurable (fun t ↦ ENNReal.ofReal (angularPoissonKernel b t)) :=
    ENNReal.measurable_ofReal.comp (angularPoissonKernel_properties hb).1.measurable
  rw [hardyRadialMean_def, lintegral_congr hpoint, lintegral_const_mul _ hm,
    lintegral_angularPoissonKernel hb, mul_one]

/-- The Hardy energy of the test function is bounded by the inverse squared-radius deficit. -/
private theorem memHardyClass_and_hardyGauge_rpow_le_hardyBoxTest {p : ℝ} (hp : 0 < p)
    {a : ℂ} (ha : ‖a‖ < 1) :
    MemHardyClass p (hardyBoxTest p a) ∧ (hardyGauge p (hardyBoxTest p a)) ^ p ≤
      ENNReal.ofReal (1 - ‖a‖ ^ 2)⁻¹ := by
  have hA : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hmean {r : ℝ} (hr : r ∈ Ico 0 1) :
      hardyRadialMean p (hardyBoxTest p a) r ≤ ENNReal.ofReal (1 - ‖a‖ ^ 2)⁻¹ := by
    rw [hardyRadialMean_hardyBoxTest hp ha hr]
    apply ENNReal.ofReal_le_ofReal
    have hn : ‖(r : ℂ) * a‖ ≤ ‖a‖ := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hr.2.le
    have hle : 1 - ‖a‖ ^ 2 ≤ 1 - ‖(r : ℂ) * a‖ ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg ((r : ℂ) * a)) hn 2]
    exact (inv_le_inv₀ (hA.trans_le hle) hA).2 hle
  have hG : (hardyGauge p (hardyBoxTest p a)) ^ p ≤ ENNReal.ofReal (1 - ‖a‖ ^ 2)⁻¹ := by
    rw [hardyGauge_rpow hp]
    exact iSup_le fun _ ↦ iSup_le fun hr ↦ hmean hr
  refine ⟨⟨differentiableOn_hardyBoxTest p ha, ?_⟩, hG⟩
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos hp] at hG
  exact (hG.trans_lt ENNReal.ofReal_lt_top).false

end CKMA
namespace CKMA

/-- Chord distance is bounded by the difference of the angular coordinates. -/
theorem norm_unitCirclePoint_sub_le_abs_sub (s t : ℝ) :
    ‖unitCirclePoint s - unitCirclePoint t‖ ≤ |s - t| := by
  rw [norm_unitCirclePoint_sub]
  calc
    _ ≤ 2 * |(s - t) / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs two_pos.le
    _ = _ := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring

/-- The box test denominator is at most a fixed multiple of the box length. -/
private theorem norm_boxDenominator_le {θ ℓ : ℝ} (hℓ1 : ℓ ≤ 1)
    {z : ℂ} (hz : z ∈ carlesonBox θ ℓ) :
    ‖1 - conj ((↑(1 - ℓ) : ℂ) * unitCirclePoint θ) * z‖ ≤ (2 * π + 2) * ℓ := by
  obtain ⟨r, t, hr, hr1, ht, htℓ, rfl⟩ := mem_carlesonBox.1 hz
  let a := (↑(1 - ℓ) : ℂ) * unitCirclePoint θ
  have heq : unitCirclePoint t - (r : ℂ) * a =
      (unitCirclePoint t - unitCirclePoint θ) +
        ((↑(1 - r * (1 - ℓ)) : ℂ) * unitCirclePoint θ) := by
    simp only [a, ofReal_sub, ofReal_one, ofReal_mul]
    ring
  have hchord : ‖unitCirclePoint t - unitCirclePoint θ‖ ≤ 2 * π * ℓ := by
    refine (norm_unitCirclePoint_sub_le_abs_sub t θ).trans ?_
    rw [abs_of_nonneg (sub_nonneg.2 ht)]
    linarith
  have hgap : 0 ≤ 1 - r * (1 - ℓ) := by
    have hr0 : 0 ≤ r := (sub_nonneg.2 hℓ1).trans hr.le
    have hle := mul_le_of_le_one_right hr0 (by linarith : 1 - ℓ ≤ 1)
    linarith
  have hgap_le : 1 - r * (1 - ℓ) ≤ 2 * ℓ := by
    have hle := mul_le_of_le_one_right (sub_nonneg.2 hr1.le) (by linarith : 1 - ℓ ≤ 1)
    linarith
  rw [norm_one_sub_conj_mul_radial, heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_unitCirclePoint, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg hgap]
  linarith

/-- The Hardy embedding inequality forces a Carleson box bound, by testing at the corresponding
interior circle point. -/
private theorem measure_carlesonBox_le_of_hardy_embedding {μ : Measure ℂ} {p : ℝ}
    (hp : 0 < p) {C : ℝ} (hC : 0 < C)
    (hemb : ∀ f : ℂ → ℂ, MemHardyClass p f →
      (∫⁻ z, (ENNReal.ofReal ‖f z‖) ^ p ∂μ) ≤ ENNReal.ofReal C * (hardyGauge p f) ^ p)
    {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    μ (carlesonBox θ ℓ) ≤ ENNReal.ofReal ((2 * π + 2) ^ 2 * C * ℓ) := by
  let a := (↑(1 - ℓ) : ℂ) * unitCirclePoint θ
  let D := 2 * π + 2
  let U := (D * ℓ) ^ 2
  have hD : 0 < D := by dsimp only [D]; positivity
  have hU : 0 < U := sq_pos_of_pos (mul_pos hD hℓ)
  have han : ‖a‖ = 1 - ℓ := by
    rw [show a = (↑(1 - ℓ) : ℂ) * unitCirclePoint θ from rfl, norm_mul, norm_unitCirclePoint,
      mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hℓ1)]
  have ha : ‖a‖ < 1 := by rw [han]; linarith
  let F (z : ℂ) := (ENNReal.ofReal ‖hardyBoxTest p a z‖) ^ p
  have hFm : Measurable F := by
    simp_rw [F, ofReal_norm_hardyBoxTest_rpow hp]
    exact ENNReal.measurable_ofReal.comp (by fun_prop)
  have hbox : carlesonBox θ ℓ ⊆ {z | ENNReal.ofReal U⁻¹ ≤ F z} := by
    intro z hz
    obtain ⟨r, t, hr, hr1, _, _, hzr⟩ := mem_carlesonBox.1 hz
    have hz1 : ‖z‖ ≤ 1 := by
      rw [hzr, norm_mul, norm_unitCirclePoint, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_nonneg ((sub_nonneg.2 hℓ1).trans hr.le)]
      exact hr1.le
    have hpos : 0 < ‖1 - conj a * z‖ := norm_pos_iff.2
      (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1 ha)
    change ENNReal.ofReal U⁻¹ ≤ F z
    dsimp only [F]
    rw [ofReal_norm_hardyBoxTest_rpow hp]
    apply ENNReal.ofReal_le_ofReal
    exact (inv_le_inv₀ hU (sq_pos_of_pos hpos)).2
      (pow_le_pow_left₀ hpos.le (norm_boxDenominator_le hℓ1 hz) 2)
  obtain ⟨hF, hFn⟩ := memHardyClass_and_hardyGauge_rpow_le_hardyBoxTest hp ha
  have hA : ℓ ≤ 1 - ‖a‖ ^ 2 := by
    rw [han]
    nlinarith [mul_nonneg hℓ.le (sub_nonneg.2 hℓ1)]
  have hL : ENNReal.ofReal U⁻¹ * μ (carlesonBox θ ℓ) ≤ ENNReal.ofReal C * ENNReal.ofReal ℓ⁻¹ :=
    ((mul_le_mul_right (measure_mono hbox) _).trans (mul_meas_ge_le_lintegral hFm _)).trans
      ((hemb _ hF).trans (mul_le_mul_right (hFn.trans (ENNReal.ofReal_le_ofReal
        ((inv_le_inv₀ (hℓ.trans_le hA) hℓ).2 hA))) _))
  calc
    _ = ENNReal.ofReal U * (ENNReal.ofReal U⁻¹ * μ (carlesonBox θ ℓ)) := by
      rw [ENNReal.ofReal_inv_of_pos hU, ← mul_assoc, ENNReal.mul_inv_cancel
        (ENNReal.ofReal_ne_zero_iff.mpr hU) ENNReal.ofReal_ne_top, one_mul]
    _ ≤ ENNReal.ofReal U * (ENNReal.ofReal C * ENNReal.ofReal ℓ⁻¹) := mul_le_mul_right hL _
    _ = _ := by
      rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul hU.le]
      congr 1
      dsimp only [U, D]
      field_simp [hℓ.ne']

/-- The necessary condition in Carleson's embedding theorem. -/
theorem isDiskCarlesonMeasure_of_hardy_embedding {μ : Measure ℂ} {p : ℝ} (hp : 0 < p)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ, MemHardyClass p f →
      (∫⁻ z, (ENNReal.ofReal ‖f z‖) ^ p ∂μ) ≤ ENNReal.ofReal C * (hardyGauge p f) ^ p) :
    IsDiskCarlesonMeasure μ := by
  obtain ⟨C, hC, hCemb⟩ := h
  obtain ⟨hfin, hsupp⟩ := finite_and_supported_of_hardy_embedding hp hCemb
  refine isDiskCarlesonMeasure_iff.2
    ⟨hfin, hsupp, (2 * π + 2) ^ 2 * C, by positivity, ?_⟩
  intro θ ℓ hℓ hℓ1
  exact measure_carlesonBox_le_of_hardy_embedding hp hC hCemb hℓ hℓ1

end CKMA
