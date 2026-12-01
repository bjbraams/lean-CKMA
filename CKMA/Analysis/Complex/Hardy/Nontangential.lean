/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Hardy.Poisson
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Average

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Nontangential Poisson limits at Lebesgue points

A linear bound for the mass of intervals centered at a Lebesgue point controls
the local inverse-square kernel integral. The proof integrates the derivative
density of the kernel and applies Tonelli's theorem. For angles outside a fixed
neighborhood, chord separation bounds the Poisson contribution by a constant
times the radial distance to the boundary.

Source: GAPS 42.1. The almost everywhere Lebesgue-point property uses Mathlib's
`IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub`.
-/

public noncomputable section

open Complex Filter Function Metric Set Topology MeasureTheory
open scoped ENNReal ComplexConjugate Real

namespace CKMA

/-- Almost every angle is a Lebesgue point, expressed using centered closed balls for the
Lebesgue measure on the real angular parameter. -/
theorem ae_tendsto_average_norm_sub_angle {g : ℝ → ℂ} (hg : LocallyIntegrable g volume) :
    ∀ᵐ t ∂normalizedAngularMeasure,
      Tendsto (fun r : ℝ ↦ ⨍ s in closedBall t r, ‖g s - g t‖)
        (𝓝[>] 0) (𝓝 0) := by
  apply normalizedAngularMeasure_absolutelyContinuous.ae_le
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hg 1] with t ht
  refine ht (fun _ : ℝ ↦ t) id (tendsto_id) ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
  simpa only [id_eq, one_mul, mem_closedBall, dist_self] using hr.le

/-- The volume of a real closed ball of radius r ≥ 0 is 2r. -/
private theorem volume_real_closedBall_eq {t r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure ℝ).real (closedBall t r) = 2 * r := by
  rw [Measure.real_def, Real.closedBall_eq_Icc, Real.volume_Icc]
  have h : t + r - (t - r) = 2 * r := by ring
  rw [h, ENNReal.toReal_ofReal (by positivity)]

/-- At a Lebesgue point, the local integral of the deviation from the point value is bounded by
any prescribed positive constant times the radius, on sufficiently small intervals. -/
theorem exists_linIntegral_norm_sub_closedBall_le {g : ℝ → ℂ} (hg : LocallyIntegrable g volume)
    {t : ℝ} (ht : Tendsto (fun r : ℝ ↦ ⨍ s in closedBall t r, ‖g s - g t‖)
      (𝓝[>] 0) (𝓝 0)) {k : ℝ} (hk : 0 < k) :
    ∃ η > 0, ∀ s, 0 < s → s ≤ η →
      (∫⁻ u in closedBall t s, ENNReal.ofReal ‖g u - g t‖ ∂normalizedAngularMeasure) ≤
        ENNReal.ofReal (k * s) := by
  have hsmall := ht.eventually_lt_const (mul_pos hk Real.pi_pos)
  rw [eventually_nhdsWithin_iff] at hsmall
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨r / 2, half_pos hr, fun s hs hsr ↦ ?_⟩
  have hsI : s ∈ ball (0 : ℝ) r := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hs.le]
    exact hsr.trans_lt (half_lt_self hr)
  have hAvg := hball hsI hs
  rw [average_eq, Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def,
    volume_real_closedBall_eq hs.le, smul_eq_mul, ← div_eq_inv_mul] at hAvg
  have hReal := (div_lt_iff₀ (mul_pos two_pos hs)).mp hAvg
  have hdiff := (hg.sub (locallyIntegrable_const (g t))).integrableOn_isCompact
    (isCompact_closedBall t s)
  have hI : IntegrableOn (fun u ↦ ‖g u - g t‖) (closedBall t s) volume := hdiff.norm
  have hIv : ∫⁻ u in closedBall t s, ENNReal.ofReal ‖g u - g t‖ ≤
      ENNReal.ofReal ((2 * π) * (k * s)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun u ↦ norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    exact hReal.le.trans_eq (by ring)
  rw [normalizedAngularMeasure_def, Measure.restrict_smul, lintegral_smul_measure]
  have hμ : ((volume : Measure ℝ).restrict (Ioc 0 (2 * π))).restrict (closedBall t s) ≤
      volume.restrict (closedBall t s) := Measure.restrict_mono subset_rfl Measure.restrict_le_self
  refine (mul_le_mul_right ((lintegral_mono' hμ (fun _ ↦ le_rfl)).trans hIv)
    ((ENNReal.ofReal (2 * π))⁻¹)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π), ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
      ENNReal.ofReal_ne_top, one_mul]

/-- A measurable bounded function on the real line is locally integrable. -/
theorem locallyIntegrable_of_measurable_norm_le {g : ℝ → ℂ} (hg : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ s, ‖g s‖ ≤ M) : LocallyIntegrable g volume := by
  refine (locallyIntegrable_const M).mono hg.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_of_nonneg hM]
  exact hb s


/-- The nonnegative integral of a shifted negative power over a positive half-line. -/
private theorem lintegral_Ioi_ofReal_add_rpow {s d b : ℝ} (hd : 0 < d + s) (hb : b < -1) :
    ∫⁻ t in Ioi s, ENNReal.ofReal ((d + t) ^ b) =
      ENNReal.ofReal (-(d + s) ^ (b + 1) / (b + 1)) := by
  have hm := measurePreserving_add_left (volume : Measure ℝ) d
  have hpre : (fun t : ℝ ↦ d + t) ⁻¹' Ioi (d + s) = Ioi s := by
    ext x
    simp only [mem_preimage, mem_Ioi, add_lt_add_iff_left]
  have hmeas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ b)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const b)
  rw [← hpre, hm.setLIntegral_comp_preimage measurableSet_Ioi hmeas,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hb hd)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact Real.rpow_nonneg (hd.le.trans hx.le) _),
    integral_Ioi_rpow_of_lt hb hd]

/-- A negative integer exponent is the reciprocal of the corresponding natural power. -/
private theorem rpow_neg_natCast_eq_inv_pow (x : ℝ) (n : ℕ) :
    x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := by
  rw [Real.rpow_neg_natCast, zpow_neg, zpow_natCast]

/-- The derivative-density of the one-dimensional inverse-square kernel integrates to the
kernel value at the lower endpoint. -/
theorem lintegral_Ioi_poissonInverseSq_deriv {d s : ℝ} (hd : 0 < d) (hs : 0 ≤ s) :
    ∫⁻ u in Ioi s, ENNReal.ofReal (2 * d / (d + u) ^ 3) =
      ENNReal.ofReal (d / (d + s) ^ 2) := by
  have h3 := lintegral_Ioi_ofReal_add_rpow (s := s) (d := d) (b := -3)
    (add_pos_of_pos_of_nonneg hd hs) (by norm_num)
  have he3 (x : ℝ) : x ^ (-3 : ℝ) = (x ^ 3)⁻¹ := by
    simpa only [Nat.cast_ofNat] using rpow_neg_natCast_eq_inv_pow x 3
  have he2 (x : ℝ) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
    simpa only [Nat.cast_ofNat] using rpow_neg_natCast_eq_inv_pow x 2
  rw [show (-3 : ℝ) + 1 = -2 by norm_num] at h3
  simp_rw [he3, he2] at h3
  simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * d)]
  have hm : Measurable (fun u : ℝ ↦ ENNReal.ofReal (((d + u) ^ 3)⁻¹)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [lintegral_const_mul _ hm, h3, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * d)]
  congr 1
  ring

/-- The positive half-line integral of the one-dimensional rescaled inverse-square kernel is
one. -/
theorem lintegral_Ioi_poissonInverseSq {d : ℝ} (hd : 0 < d) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (d / (d + u) ^ 2) = 1 := by
  have hb := lintegral_Ioi_ofReal_add_rpow (s := 0) (d := d) (b := -2)
    (by simpa only [add_zero] using hd) (by norm_num)
  have he2 (x : ℝ) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ :=
    by simpa only [Nat.cast_ofNat] using rpow_neg_natCast_eq_inv_pow x 2
  have he1 (x : ℝ) : x ^ (-1 : ℝ) = x⁻¹ :=
    by simpa only [Nat.cast_one, pow_one] using rpow_neg_natCast_eq_inv_pow x 1
  rw [show (-2 : ℝ) + 1 = -1 by norm_num] at hb
  simp only [he2, he1, add_zero] at hb
  norm_num at hb
  simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul hd.le]
  have hm : Measurable (fun u : ℝ ↦ ENNReal.ofReal (((d + u) ^ 2)⁻¹)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [lintegral_const_mul _ hm, hb, ← ENNReal.ofReal_mul hd.le, mul_inv_cancel₀ hd.ne',
    ENNReal.ofReal_one]

/-- A linear bound on the measure of centered intervals controls the integral of a uniformly
rescaled inverse-square kernel. -/
theorem lintegral_poissonInverseSq_le_of_measure_ball_le
    {ν : Measure ℝ} [SFinite ν] {d t k : ℝ} (hd : 0 < d) (hk : 0 ≤ k)
    (hb : ∀ s > 0, ν (ball t s) ≤ ENNReal.ofReal (k * s)) :
    ∫⁻ x, ENNReal.ofReal (d / (d + |x - t|) ^ 2) ∂ν ≤ ENNReal.ofReal (2 * k) := by
  let D := fun u : ℝ ↦ ENNReal.ofReal (2 * d / (d + u) ^ 3)
  let H := fun p : ℝ × ℝ ↦ if |p.1 - t| < p.2 then D p.2 else 0
  have hDm : Measurable D := ENNReal.measurable_ofReal.comp (by fun_prop)
  have hAbs : Measurable (fun p : ℝ × ℝ ↦ |p.1 - t|) :=
    continuous_abs.measurable.comp (measurable_fst.sub measurable_const)
  have hHm : Measurable H :=
    Measurable.ite (measurableSet_lt hAbs measurable_snd)
      (hDm.comp measurable_snd) measurable_const
  have hrow (x : ℝ) : ∫⁻ u, H (x, u) = ENNReal.ofReal (d / (d + |x - t|) ^ 2) := by
    have heq : (fun u ↦ H (x, u)) = (Ioi |x - t|).indicator D := by
      funext u
      rfl
    rw [heq, lintegral_indicator measurableSet_Ioi]
    exact lintegral_Ioi_poissonInverseSq_deriv hd (abs_nonneg _)
  have hcol (u : ℝ) : ∫⁻ x, H (x, u) ∂ν = D u * ν (ball t u) := by
    have heq : (fun x ↦ H (x, u)) = (ball t u).indicator (fun _ ↦ D u) := by
      funext x
      simp only [H, indicator, mem_ball, Real.dist_eq]
    rw [heq, lintegral_indicator measurableSet_ball, lintegral_const,
      Measure.restrict_apply_univ]
  rw [← lintegral_congr hrow, ← lintegral_prod _ hHm.aemeasurable,
    lintegral_prod_symm _ hHm.aemeasurable]
  simp_rw [hcol]
  let K := fun u : ℝ ↦ ENNReal.ofReal (d / (d + u) ^ 2)
  have hKm : Measurable K := ENNReal.measurable_ofReal.comp (by fun_prop)
  calc
    _ ≤ ∫⁻ u, (Ioi (0 : ℝ)).indicator (fun u ↦ ENNReal.ofReal (2 * k) * K u) u := by
      apply lintegral_mono
      intro u
      by_cases hu : 0 < u
      · rw [indicator_of_mem hu]
        refine (mul_le_mul_right (hb u hu) (D u)).trans ?_
        have hω : 0 < d + u := add_pos hd hu
        have hcut : (2 * d / (d + u) ^ 3) * (k * u) ≤ (2 * k) * (d / (d + u) ^ 2) := by
          calc
            _ ≤ (2 * d / (d + u) ^ 3) * (k * (d + u)) := by gcongr; linarith
            _ = _ := by field_simp [hω.ne']
        dsimp only [D, K]
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * d / (d + u) ^ 3),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * k)]
        exact ENNReal.ofReal_le_ofReal hcut
      · dsimp only
        rw [indicator_of_notMem hu, ball_eq_empty.mpr (le_of_not_gt hu), measure_empty, mul_zero]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioi,
        lintegral_const_mul _ hKm, lintegral_Ioi_poissonInverseSq hd, mul_one]


/-- The measure obtained by cutting a density off on a ball has linear ball growth if the
uncut density has this bound on small balls. -/
private theorem withDensity_indicator_ball_growth {μ : Measure ℝ} {a : ℝ → ℝ≥0∞}
    {t r k : ℝ} (hr : 0 < r) (hk : 0 ≤ k)
    (hsmall : ∀ j, 0 < j → j ≤ r → ∫⁻ u in closedBall t j, a u ∂μ ≤ ENNReal.ofReal (k * j)) :
    ∀ j > 0, (μ.withDensity ((ball t r).indicator a)) (ball t j) ≤ ENNReal.ofReal (k * j) := by
  intro j hj
  rw [withDensity_apply _ measurableSet_ball, lintegral_indicator measurableSet_ball,
    Measure.restrict_restrict measurableSet_ball]
  have hset : ball t r ∩ ball t j = ball t (min r j) := by
    ext x
    simp only [mem_inter_iff, mem_ball, lt_min_iff]
  rw [hset]
  calc
    _ ≤ ∫⁻ u in closedBall t (min r j), a u ∂μ := lintegral_mono_set ball_subset_closedBall
    _ ≤ ENNReal.ofReal (k * min r j) := hsmall _ (lt_min hr hj) (min_le_left _ _)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_right _ _) hk)

/-- Integration of the angular kernel over a small interval uses the local linear mass bound
at its center. -/
private theorem lintegral_angularPoissonKernel_mul_near_le {a : ℝ → ℝ≥0∞}
    (ham : Measurable a) (hafin : ∫⁻ u, a u ∂normalizedAngularMeasure ≠ ∞)
    {A : ℝ} (hA : 0 ≤ A) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {t r k : ℝ}
    (hzA : ‖z - unitCirclePoint t‖ ≤ A * (1 - ‖z‖))
    (hr : 0 < r) (hrπ : r ≤ π) (hk : 0 ≤ k)
    (hsmall : ∀ j, 0 < j → j ≤ r →
      ∫⁻ u in closedBall t j, a u ∂normalizedAngularMeasure ≤ ENNReal.ofReal (k * j)) :
    ∫⁻ u in ball t r, ENNReal.ofReal (angularPoissonKernel z u) * a u ∂normalizedAngularMeasure ≤
      ENNReal.ofReal ((2 * (1 + (π / 2) * (1 + A)) ^ 2) * (2 * k)) := by
  let L := (ball t r).indicator a
  let ν := normalizedAngularMeasure.withDensity L
  have hL : ∫⁻ u, L u ∂normalizedAngularMeasure ≤ ∫⁻ u, a u ∂normalizedAngularMeasure :=
    lintegral_mono (indicator_le_self' fun _ _ ↦ zero_le)
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity (hL.trans_lt (lt_top_iff_ne_top.mpr hafin)).ne
  let C := 2 * (1 + (π / 2) * (1 + A)) ^ 2
  let d := 1 - ‖z‖
  let K := fun u : ℝ ↦ ENNReal.ofReal (angularPoissonKernel z u)
  have hKm : Measurable K :=
    ENNReal.measurable_ofReal.comp (angularPoissonKernel_properties hz).1.measurable
  have hd : 0 < d := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hball : ∀ᵐ u ∂ν, u ∈ ball t r := by
    rw [ae_iff]
    have hcomp : ν ((ball t r)ᶜ) = 0 := by
      dsimp only [ν, L]
      rw [withDensity_apply _ measurableSet_ball.compl, lintegral_indicator measurableSet_ball,
        Measure.restrict_restrict measurableSet_ball, inter_compl_self, Measure.restrict_empty,
        lintegral_zero_measure]
    exact hcomp
  have heq : ∫⁻ u in ball t r, K u * a u ∂normalizedAngularMeasure = ∫⁻ u, K u ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (ham.indicator measurableSet_ball) hKm,
      ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ ball t r
    · simp only [Pi.mul_apply, indicator_of_mem hu, mul_comm]
    · simp only [Pi.mul_apply, indicator_of_notMem hu, zero_mul]
  have hφ : Measurable (fun u : ℝ ↦ ENNReal.ofReal (d / (d + |u - t|) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [heq]
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal C * ENNReal.ofReal (d / (d + |u - t|) ^ 2) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hball] with u hu
      have hut : |u - t| < r := by simpa only [mem_ball, Real.dist_eq] using hu
      have hangle : |u - t| ≤ π := hut.le.trans hrπ
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C)]
      exact ENNReal.ofReal_le_ofReal (angularPoissonKernel_le_inverseSq hA hz hzA hangle)
    _ = ENNReal.ofReal C * ∫⁻ u, ENNReal.ofReal (d / (d + |u - t|) ^ 2) ∂ν :=
      lintegral_const_mul _ hφ
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (2 * k) :=
      mul_le_mul_right (lintegral_poissonInverseSq_le_of_measure_ball_le hd hk
        (withDensity_indicator_ball_growth hr hk hsmall)) _
    _ = _ := (ENNReal.ofReal_mul (by positivity : 0 ≤ C)).symm

/-- On the far part of the angular period, integration of the kernel is bounded by the radial
gap times the bound on the data. -/
private theorem lintegral_angularPoissonKernel_mul_far_le {a : ℝ → ℝ≥0∞}
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {t r c M : ℝ} (hc : 0 < c)
    (hzC : ‖z - unitCirclePoint t‖ ≤ c / 2)
    (hfar : ∀ s ∈ Icc (0 : ℝ) (2 * π), s ∉ ball t r → c ≤ ‖unitCirclePoint s - unitCirclePoint t‖)
    (haB : ∀ s, a s ≤ ENNReal.ofReal M) :
    ∫⁻ u in (ball t r)ᶜ, ENNReal.ofReal (angularPoissonKernel z u) * a u
      ∂normalizedAngularMeasure ≤ ENNReal.ofReal ((2 * (1 - ‖z‖) / (c / 2) ^ 2) * M) := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  let B := 2 * (1 - ‖z‖) / (c / 2) ^ 2
  have hB : 0 ≤ B := div_nonneg
    (mul_nonneg two_pos.le (sub_nonneg.mpr (mem_ball_zero_iff.mp hz).le)) (sq_nonneg _)
  have hpt : ∀ᵐ u ∂normalizedAngularMeasure.restrict (ball t r)ᶜ,
      ENNReal.ofReal (angularPoissonKernel z u) * a u ≤ ENNReal.ofReal (B * M) := by
    filter_upwards [ae_restrict_mem measurableSet_ball.compl,
      ae_restrict_of_ae ae_mem_period_normalizedAngularMeasure] with u hu huI
    rw [ENNReal.ofReal_mul hB]
    have hP := ENNReal.ofReal_le_ofReal (angularPoissonKernel_le_of_le_chord hz hc hzC
      (hfar u (Ioc_subset_Icc_self huI) hu))
    exact (mul_le_mul_left hP (a u)).trans (mul_le_mul_right (haB u) _)
  calc
    _ ≤ ∫⁻ _ in (ball t r)ᶜ, ENNReal.ofReal (B * M) ∂normalizedAngularMeasure :=
      lintegral_mono_ae hpt
    _ ≤ ∫⁻ _, ENNReal.ofReal (B * M) ∂normalizedAngularMeasure :=
      lintegral_mono' Measure.restrict_le_self (fun _ ↦ le_rfl)
    _ = _ := by simp only [lintegral_const, measure_univ, mul_one, B]

/-- The kernel times a bounded measurable boundary function is integrable. -/
private theorem integrable_angularPoissonKernel_smul {g : ℝ → ℂ}
    (hg : Measurable g) {M : ℝ} (hb : ∀ᵐ u ∂normalizedAngularMeasure, ‖g u‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun u ↦ angularPoissonKernel z u • g u) normalizedAngularMeasure := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  obtain ⟨hK, hB⟩ := angularPoissonKernel_properties hz
  have hm : Measurable (fun u ↦ angularPoissonKernel z u • g u) := hK.measurable.smul hg
  refine (memLp_top_of_bound hm.stronglyMeasurable.aestronglyMeasurable
    ((1 / (1 - ‖z‖) ^ 2) * M) ?_).integrable le_top
  filter_upwards [hb] with u hu
  rw [norm_smul, Real.norm_of_nonneg (hB u).1]
  exact mul_le_mul (hB u).2 hu (norm_nonneg _) (by positivity)

/-- The difference between the Poisson extension and a boundary value is bounded by the
weighted integral of their pointwise boundary deviation. -/
private theorem eNorm_poissonIntegral_sub_le {g : ℝ → ℂ} (hg : Measurable g)
    {M : ℝ} (hb : ∀ u, ‖g u‖ ≤ M) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (t : ℝ) :
    ‖(∫ u, angularPoissonKernel z u • g u ∂normalizedAngularMeasure) - g t‖ₑ ≤
      ∫⁻ u, ENNReal.ofReal (angularPoissonKernel z u) * ENNReal.ofReal ‖g u - g t‖
        ∂normalizedAngularMeasure := by
  have hconst : ∫ u, angularPoissonKernel z u • g t ∂normalizedAngularMeasure = g t := by
    rw [integral_smul_const, integral_angularPoissonKernel hz, one_smul]
  have hI := integrable_angularPoissonKernel_smul hg (.of_forall hb) hz
  have hc := integrable_angularPoissonKernel_smul (g := fun _ ↦ g t)
    measurable_const (.of_forall fun _ ↦ le_rfl) hz
  have heq : (∫ u, angularPoissonKernel z u • g u ∂normalizedAngularMeasure) - g t =
      ∫ u, angularPoissonKernel z u • (g u - g t) ∂normalizedAngularMeasure := by
    conv_lhs => rw [← hconst]
    rw [← integral_sub hI hc]
    simp only [smul_sub]
  rw [heq]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  refine lintegral_congr fun u ↦ ?_
  rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg ((angularPoissonKernel_properties hz).2 u).1,
    ENNReal.ofReal_mul ((angularPoissonKernel_properties hz).2 u).1]

/-- A small angular ball at a Lebesgue point makes the near Poisson contribution arbitrarily
small, and the rest of the period stays a positive chord distance away. -/
private theorem exists_angular_cutoff_of_lebesguePoint {g : ℝ → ℂ} (hg : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ u, ‖g u‖ ≤ M) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (2 * π))
    (havg : Tendsto (fun r : ℝ ↦ ⨍ s in closedBall t r, ‖g s - g t‖)
      (𝓝[>] 0) (𝓝 0)) {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ r c : ℝ, 0 < c ∧
      (∀ s ∈ Icc (0 : ℝ) (2 * π), s ∉ ball t r → c ≤ ‖unitCirclePoint s - unitCirclePoint t‖) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ‖z - unitCirclePoint t‖ ≤ A * (1 - ‖z‖) →
        (∫⁻ s in ball t r, ENNReal.ofReal (angularPoissonKernel z s) *
            ENNReal.ofReal ‖g s - g t‖ ∂normalizedAngularMeasure) ≤ ENNReal.ofReal (ε / 2) := by
  let μ := normalizedAngularMeasure
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedAngularMeasure
  let a := fun u : ℝ ↦ ENNReal.ofReal ‖g u - g t‖
  have ha : Measurable a := ENNReal.measurable_ofReal.comp ((hg.sub measurable_const).norm)
  have hB (u : ℝ) : a u ≤ ENNReal.ofReal (2 * M) :=
    ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith [hb u, hb t]))
  have hfin : ∫⁻ u, a u ∂μ ≠ ∞ := by
    refine ((lintegral_mono hB).trans_lt ?_).ne
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  let C := 2 * (1 + (π / 2) * (1 + A)) ^ 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let k := ε / (4 * (C + 1))
  have hk : 0 < k := div_pos hε (by positivity)
  have hkB : C * (2 * k) ≤ ε / 2 := by
    dsimp only [k]
    have hId : C * (2 * (ε / (4 * (C + 1)))) = ε / 2 * (C / (C + 1)) := by
      have hC1 : C + 1 ≠ 0 := by positivity
      field_simp [hC1]
      ring
    rw [hId]
    exact mul_le_of_le_one_right (half_pos hε).le ((div_le_iff₀ (by positivity)).mpr (by linarith))
  obtain ⟨η, hη, hsmall⟩ := exists_linIntegral_norm_sub_closedBall_le
    (locallyIntegrable_of_measurable_norm_le hg hM hb) havg hk
  let r := min η (min π t)
  have hr : 0 < r := lt_min hη (lt_min Real.pi_pos ht.1)
  have hrη : r ≤ η := min_le_left _ _
  have hrπ : r ≤ π := (min_le_right _ _).trans (min_le_left _ _)
  have hrt : r ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c, hc, hfar⟩ := exists_pos_le_norm_unitCirclePoint_sub_of_notMem_ball ht hr hrt
  refine ⟨r, c, hc, hfar, fun z hz hzA ↦ ?_⟩
  exact (lintegral_angularPoissonKernel_mul_near_le ha hfin hA hz hzA hr hrπ hk.le
    (fun j hj hjr ↦ hsmall j hj (hjr.trans hrη))).trans (ENNReal.ofReal_le_ofReal hkB)

/-- At every interior Lebesgue point of bounded angular data, the Poisson integral has the
nontangential limit equal to the data value. -/
theorem hasNontangentialLimit_poissonIntegral_at_lebesguePoint {g : ℝ → ℂ} (hg : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ u, ‖g u‖ ≤ M) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (2 * π))
    (havg : Tendsto (fun r : ℝ ↦ ⨍ s in closedBall t r, ‖g s - g t‖)
      (𝓝[>] 0) (𝓝 0)) :
    HasNontangentialLimit (fun z ↦ ∫ u, angularPoissonKernel z u • g u ∂normalizedAngularMeasure)
      (unitCirclePoint t) (g t) := by
  rw [hasNontangentialLimit_iff]
  intro A hA
  let a := fun u : ℝ ↦ ENNReal.ofReal ‖g u - g t‖
  have hB (u : ℝ) : a u ≤ ENNReal.ofReal (2 * M) :=
    ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith [hb u, hb t]))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, c, hc, hfar, hnear⟩ := exists_angular_cutoff_of_lebesguePoint hg hM hb ht havg
    (zero_lt_one.trans hA).le hε
  let F : ℂ → ℝ := fun z ↦ (2 * (1 - ‖z‖) / (c / 2) ^ 2) * (2 * M)
  have hFc : Continuous F := by dsimp only [F]; fun_prop
  have hF0 : F (unitCirclePoint t) = 0 := by simp [F, norm_unitCirclePoint]
  have hFlim : ∀ᶠ z in 𝓝 (unitCirclePoint t), F z < ε / 2 := by
    have hFt := hFc.tendsto (unitCirclePoint t)
    rw [hF0] at hFt
    exact hFt.eventually_lt_const (half_pos hε)
  have hcnear : ∀ᶠ z in 𝓝 (unitCirclePoint t), z ∈ closedBall (unitCirclePoint t) (c / 2) :=
    closedBall_mem_nhds _ (half_pos hc)
  filter_upwards [self_mem_nhdsWithin,
    hFlim.filter_mono nhdsWithin_le_nhds, hcnear.filter_mono nhdsWithin_le_nhds]
    with z hz hFz hzC
  have hz' : z ∈ ball (0 : ℂ) 1 := hz.1
  have hzA : ‖z - unitCirclePoint t‖ ≤ A * (1 - ‖z‖) := hz.2
  have hzC' : ‖z - unitCirclePoint t‖ ≤ c / 2 := by
    simpa only [mem_closedBall, dist_eq_norm] using hzC
  have hfar' := lintegral_angularPoissonKernel_mul_far_le hz' hc hzC' hfar hB
  have he := eNorm_poissonIntegral_sub_le hg hb hz' t
  rw [← lintegral_add_compl _ measurableSet_ball (s := ball t r)] at he
  have hle := he.trans (add_le_add (hnear z hz' hzA) hfar')
  have hsum : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (F z) < ENNReal.ofReal ε := by
    have hFz0 : 0 ≤ F z := by
      dsimp only [F]
      exact mul_nonneg (div_nonneg (mul_nonneg two_pos.le
        (sub_nonneg.mpr (mem_ball_zero_iff.mp hz').le)) (sq_nonneg _)) (mul_nonneg two_pos.le hM)
    rw [← ENNReal.ofReal_add (half_pos hε).le hFz0]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)
  rw [dist_eq_norm]
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
  rw [ofReal_norm]
  exact hle.trans_lt hsum

/-- A radius approaches the circle inside every Stolz region of aperture greater than one. -/
theorem tendsto_radial_nhdsWithin_stolzRegion (t : ℝ) {A : ℝ} (hA : 1 < A) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * unitCirclePoint t) (𝓝[<] 1)
      (𝓝[{z ∈ complexUnitDisk | ‖z - unitCirclePoint t‖ ≤ A * (1 - ‖z‖)}]
        (unitCirclePoint t)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : Continuous (fun r : ℝ ↦ (r : ℂ) * unitCirclePoint t) :=
      continuous_ofReal.mul continuous_const
    simpa only [ofReal_one, one_mul] using
      (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  have hn : ‖(r : ℂ) * unitCirclePoint t‖ = r := by
    rw [norm_mul, norm_unitCirclePoint, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
  have hd : ‖(r : ℂ) * unitCirclePoint t - unitCirclePoint t‖ = 1 - r := by
    calc
      _ = ‖((r : ℂ) - 1) * unitCirclePoint t‖ := by rw [sub_mul, one_mul]
      _ = 1 - r := by
        rw [norm_mul, norm_unitCirclePoint, mul_one, ← Complex.ofReal_one, ← ofReal_sub,
          norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.2 hr.2)]
        ring
  exact ⟨mem_ball_zero_iff.mpr (by rw [hn]; exact hr.2), by
    rw [hd, hn]
    exact le_mul_of_one_le_left (sub_nonneg.2 hr.2.le) hA.le⟩

/-- The radial boundary limit follows from the nontangential boundary limit. -/
theorem HasNontangentialLimit.radial {f : ℂ → ℂ} {g : ℂ} {t : ℝ}
    (h : HasNontangentialLimit f (unitCirclePoint t) g) :
    Tendsto (fun r : ℝ ↦ f ((r : ℂ) * unitCirclePoint t)) (𝓝[<] 1) (𝓝 g) :=
  (h 2 one_lt_two).comp (tendsto_radial_nhdsWithin_stolzRegion t one_lt_two)

end CKMA
