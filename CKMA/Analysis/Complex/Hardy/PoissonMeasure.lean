/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Hardy.Poisson
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import CKMA.Analysis.Complex.Hardy.Nontangential
import CKMA.Analysis.Complex.Hardy.PoissonRadial
import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# Boundary limits of Poisson integrals of angular measures

Small centered interval densities control Poisson integrals in Stolz regions. This gives
radial boundary limits for singular measures and for integrable real angular data.

Source: GAPS 42.7.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace CKMA

local notation "D" => complexUnitDisk
local notation "σ" => normalizedAngularMeasure
local notation "J" => Ioc (0 : ℝ) (2 * Real.pi)

/-- Restricting to the cutoff ball makes the local linear mass growth a bound on all
centered balls. -/
private theorem restrict_ball_growth {ν : Measure ℝ} {t r k : ℝ} (hr : 0 < r) (hk : 0 ≤ k)
    (hsmall : ∀ s, 0 < s → s ≤ r → ν (closedBall t s) ≤ ENNReal.ofReal (k * s)) :
    ∀ s > 0, ν.restrict (ball t r) (ball t s) ≤ ENNReal.ofReal (k * s) := by
  intro s hs
  rw [Measure.restrict_apply measurableSet_ball]
  have he : ball t s ∩ ball t r = ball t (min s r) := by
    ext x
    simp only [mem_inter_iff, mem_ball, lt_min_iff]
  rw [he]
  exact ((measure_mono ball_subset_closedBall).trans
    (hsmall (min s r) (lt_min hs hr) (min_le_right _ _))).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_left _ _) hk))

/-- The angular Poisson kernel integrated over a small interval is bounded by the local
linear mass growth of the finite measure at its center. -/
private theorem lintegral_angularPoissonKernel_near_le {ν : Measure ℝ} [IsFiniteMeasure ν]
    {A : ℝ} (hA : 0 ≤ A) {z : ℂ} (hz : z ∈ D) {t r k : ℝ}
    (hzA : ‖z - unitCirclePoint t‖ ≤ A * (1 - ‖z‖))
    (hr : 0 < r) (hrπ : r ≤ π) (hk : 0 ≤ k)
    (hsmall : ∀ s, 0 < s → s ≤ r → ν (closedBall t s) ≤ ENNReal.ofReal (k * s)) :
    ∫⁻ u in ball t r, ENNReal.ofReal (angularPoissonKernel z u) ∂ν ≤
      ENNReal.ofReal ((2 * (1 + (π / 2) * (1 + A)) ^ 2) * (2 * k)) := by
  let C := 2 * (1 + (π / 2) * (1 + A)) ^ 2
  let d := 1 - ‖z‖
  let N := ν.restrict (ball t r)
  have hd : 0 < d := sub_pos.2 (mem_ball_zero_iff.1 hz)
  have hm : Measurable (fun u : ℝ ↦ ENNReal.ofReal (d / (d + |u - t|) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal C * ENNReal.ofReal (d / (d + |u - t|) ^ 2) ∂N := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := ν) (@measurableSet_ball ℝ _ _ _ t r)] with u hu
      have hut : |u - t| < r := by simpa only [mem_ball, Real.dist_eq] using hu
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C)]
      exact ENNReal.ofReal_le_ofReal
        (angularPoissonKernel_le_inverseSq hA hz hzA (hut.le.trans hrπ))
    _ = ENNReal.ofReal C * ∫⁻ u, ENNReal.ofReal (d / (d + |u - t|) ^ 2) ∂N :=
      lintegral_const_mul _ hm
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (2 * k) :=
      mul_le_mul_right (lintegral_poissonInverseSq_le_of_measure_ball_le hd hk
        (restrict_ball_growth hr hk hsmall)) _
    _ = _ := (ENNReal.ofReal_mul (by positivity : 0 ≤ C)).symm

/-- On the part of the angular period separated from the limiting point, the kernel
integral is bounded by the gap times the total mass. -/
private theorem lintegral_angularPoissonKernel_far_le {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hs : ν Jᶜ = 0) {z : ℂ} (hz : z ∈ D) {t r c : ℝ} (hc : 0 < c)
    (hzC : ‖z - unitCirclePoint t‖ ≤ c / 2)
    (hfar : ∀ s ∈ Icc (0 : ℝ) (2 * π), s ∉ ball t r → c ≤ ‖unitCirclePoint s - unitCirclePoint t‖) :
    ∫⁻ u in (ball t r)ᶜ, ENNReal.ofReal (angularPoissonKernel z u) ∂ν ≤
      ENNReal.ofReal ((2 * (1 - ‖z‖) / (c / 2) ^ 2) * ν.real univ) := by
  let B := 2 * (1 - ‖z‖) / (c / 2) ^ 2
  have hB : 0 ≤ B := div_nonneg
    (mul_nonneg two_pos.le (sub_nonneg.2 (mem_ball_zero_iff.1 hz).le)) (sq_nonneg _)
  have hx : ∀ᵐ u ∂ν, u ∈ J := by
    rw [ae_iff]
    exact hs
  calc
    _ ≤ ∫⁻ _ in (ball t r)ᶜ, ENNReal.ofReal B ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_ball.compl, ae_restrict_of_ae hx] with u hu huI
      exact ENNReal.ofReal_le_ofReal
        (angularPoissonKernel_le_of_le_chord hz hc hzC (hfar u (Ioc_subset_Icc_self huI) hu))
    _ ≤ ∫⁻ _, ENNReal.ofReal B ∂ν := lintegral_mono' Measure.restrict_le_self (fun _ ↦ le_rfl)
    _ = _ := by
      rw [lintegral_const, Measure.real_def, ENNReal.ofReal_mul hB,
        ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]

/-- A sufficiently small radial defect bounds the far part by a quarter of the error. -/
private theorem angularPoisson_far_bound_le_quarter {ν : Measure ℝ} {z : ℂ} (hz : z ∈ D)
    {c ε : ℝ} (hc : 0 < c)
    (hgap : 1 - ‖z‖ ≤ ε * (c / 2) ^ 2 / (8 * (ν.real univ + 1))) :
    (2 * (1 - ‖z‖) / (c / 2) ^ 2) * ν.real univ ≤ ε / 4 := by
  let M := ν.real univ + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  have hB : 0 ≤ 2 * (1 - ‖z‖) / (c / 2) ^ 2 :=
    div_nonneg (mul_nonneg two_pos.le (sub_nonneg.2 (mem_ball_zero_iff.1 hz).le)) (sq_nonneg _)
  calc
    _ ≤ (2 * (1 - ‖z‖) / (c / 2) ^ 2) * M :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hB
    _ ≤ (2 * (ε * (c / 2) ^ 2 / (8 * M)) / (c / 2) ^ 2) * M := by gcongr
    _ = _ := by
      field_simp [hc.ne', hM.ne']
      ring

/-- At every interior angle where the measure has zero linear density, its Poisson
integral tends to zero nontangentially. -/
theorem tendsto_angularPoissonIntegral_measure_of_zero_density
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hs : ν Jᶜ = 0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (2 * π))
    (hdensity : ∀ k > 0, ∃ r > 0, ∀ s, 0 < s → s ≤ r →
      ν (closedBall t s) ≤ ENNReal.ofReal (k * s))
    {A : ℝ} (hA : 1 < A) :
    Tendsto (fun z ↦ ∫ u, angularPoissonKernel z u ∂ν)
      (𝓝[{z ∈ D | ‖z - unitCirclePoint t‖ ≤ A * (1 - ‖z‖)}] (unitCirclePoint t)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := 2 * (1 + (π / 2) * (1 + A)) ^ 2
  have hC : 0 < C := by dsimp only [C]; positivity
  let k := ε / (8 * C)
  have hk : 0 < k := div_pos hε (by positivity)
  obtain ⟨r₀, hr₀, hsmall⟩ := hdensity k hk
  let r := min r₀ (min π t)
  have hr : 0 < r := lt_min hr₀ (lt_min Real.pi_pos ht.1)
  have hrπ : r ≤ π := (min_le_right _ _).trans (min_le_left _ _)
  have hrt : r ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c, hc, hfar⟩ := exists_pos_le_norm_unitCirclePoint_sub_of_notMem_ball ht hr hrt
  let M := ν.real univ + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  let η := min (c / 2) (ε * (c / 2) ^ 2 / (8 * M))
  have hη : 0 < η := lt_min (half_pos hc) (by positivity)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (unitCirclePoint t) hη)] with z hz hηz
  obtain ⟨hzD, hzA⟩ := hz
  have hdist : ‖z - unitCirclePoint t‖ < η := by
    simpa only [mem_ball, dist_eq_norm] using hηz
  have hzC := hdist.le.trans (min_le_left _ _)
  have hnear := lintegral_angularPoissonKernel_near_le
    (ν := ν) (zero_le_one.trans hA.le) hzD hzA hr hrπ hk.le
    (fun s hs' hsr ↦ hsmall s hs' (hsr.trans (min_le_left _ _)))
  have haway := lintegral_angularPoissonKernel_far_le (ν := ν) hs hzD hc hzC hfar
  have hsum : ∫⁻ u, ENNReal.ofReal (angularPoissonKernel z u) ∂ν ≤ ENNReal.ofReal (ε / 2) := by
    have hgap : 1 - ‖z‖ ≤ ε * (c / 2) ^ 2 / (8 * M) := by
      refine (one_sub_norm_le_norm_unitCirclePoint_sub z t).trans ?_
      rw [norm_sub_rev]
      exact hdist.le.trans (min_le_right _ _)
    have hF := angularPoisson_far_bound_le_quarter hzD hc hgap
    have hN : C * (2 * k) = ε / 4 := by
      dsimp only [k]
      field_simp [hC.ne']
      norm_num
    rw [← lintegral_add_compl _ measurableSet_ball]
    exact (add_le_add (hnear.trans_eq (congrArg ENNReal.ofReal hN))
      (haway.trans (ENNReal.ofReal_le_ofReal hF))).trans_eq
        (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf)
  have hi : Integrable (angularPoissonKernel z) ν :=
    (memLp_top_of_bound (angularPoissonKernel_properties hzD).1.aestronglyMeasurable _
      (ae_of_all _ fun u ↦ by
        rcases (angularPoissonKernel_properties hzD).2 u with ⟨hu₀, huB⟩
        simpa only [Real.norm_of_nonneg hu₀] using huB)).integrable le_top
  have hnon : ∀ᵐ u ∂ν, 0 ≤ angularPoissonKernel z u :=
    ae_of_all _ fun u ↦ (angularPoissonKernel_properties hzD).2 u |>.1
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnon] at hsum
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg_of_ae hnon)]
  exact ((ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ε / 2)).1 hsum).trans_lt
    (half_lt_self hε)

/-- On a closed ball contained in the chosen period the angular measure is its length divided
by the period. -/
private theorem normalizedAngularMeasure_closedBall_eq {t s : ℝ}
    (hsub : closedBall t s ⊆ J) :
    σ (closedBall t s) = ENNReal.ofReal (s / π) := by
  rw [normalizedAngularMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply
    measurableSet_closedBall, inter_eq_left.2 hsub, Real.closedBall_eq_Icc, Real.volume_Icc]
  rw [show t + s - (t - s) = 2 * s by ring, ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- At almost every angle the mass of a singular measure in a small interval is of smaller
order than the interval length. -/
theorem ae_zero_angular_density_of_mutuallySingular {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hs : ν.MutuallySingular σ) :
    ∀ᵐ t ∂σ, ∀ k > 0, ∃ r > 0, ∀ s, 0 < s → s ≤ r →
      ν (closedBall t s) ≤ ENNReal.ofReal (k * s) := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν σ, hs.rnDeriv_ae_eq_zero,
    ae_mem_open_period_normalizedAngularMeasure] with t ht ht0 htJ
  intro k hk
  have htD : Tendsto (fun s : ℝ ↦ ν (closedBall t s) / σ (closedBall t s)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ht0, Pi.zero_apply] using ht
  have hsmall := htD.eventually_lt_const (ENNReal.ofReal_pos.2 (mul_pos hk Real.pi_pos))
  rw [eventually_nhdsWithin_iff] at hsmall
  obtain ⟨r₀, hr₀, hb⟩ := Metric.mem_nhds_iff.1 hsmall
  obtain ⟨r₁, hr₁, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_Ioo.mem_nhds htJ)
  refine ⟨min (r₀ / 2) r₁, lt_min (half_pos hr₀) hr₁, fun s hs₀ hsr ↦ ?_⟩
  have hσ := normalizedAngularMeasure_closedBall_eq
    ((closedBall_subset_closedBall (hsr.trans (min_le_right _ _))).trans
      (hsub.trans Ioo_subset_Ioc_self))
  have hsI : s ∈ ball (0 : ℝ) r₀ := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hs₀.le]
    exact (hsr.trans (min_le_left _ _)).trans_lt (half_lt_self hr₀)
  have hR := (hb hsI hs₀).le
  have hσ₀ : σ (closedBall t s) ≠ 0 := by
    rw [hσ]
    exact (ENNReal.ofReal_pos.2 (div_pos hs₀ Real.pi_pos)).ne'
  calc
    _ = ν (closedBall t s) / σ (closedBall t s) * σ (closedBall t s) :=
      (ENNReal.div_mul_cancel hσ₀ (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (k * π) * ENNReal.ofReal (s / π) := hσ ▸ mul_le_mul_left hR _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hk.le Real.pi_pos.le)]
      congr 1
      field_simp [Real.pi_ne_zero]

/-- The angular Poisson integral of a singular measure tends radially to zero almost
everywhere with respect to angular measure. -/
theorem ae_tendsto_radial_angularPoissonIntegral_singular {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hs : ν Jᶜ = 0) (hsing : ν.MutuallySingular σ) :
    ∀ᵐ t ∂σ, Tendsto (fun r : ℝ ↦ ∫ u, angularPoissonKernel ((r : ℂ) * unitCirclePoint t) u ∂ν)
      (𝓝[<] 1) (𝓝 0) := by
  filter_upwards [ae_zero_angular_density_of_mutuallySingular hsing,
    ae_mem_open_period_normalizedAngularMeasure] with t ht htJ
  have hA : (1 : ℝ) < 2 := by norm_num
  exact (tendsto_angularPoissonIntegral_measure_of_zero_density hs htJ ht hA).comp
    (tendsto_radial_nhdsWithin_stolzRegion t hA)

/-- Normalized angular integration of an integrable function is integration on one period
up to a fixed nonzero scale, so its extension by zero is integrable on the line. -/
private theorem integrable_indicator_period_of_integrable {g : ℝ → ℂ}
    (hg : Integrable g σ) : Integrable ((J).indicator g) volume := by
  apply (integrable_indicator_iff measurableSet_Ioc).2
  rw [normalizedAngularMeasure_def, integrable_smul_measure
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne')] at hg
  exact hg

/-- At almost every angle the absolute deviation of integrable angular data from its point
value has zero linear density. -/
theorem ae_zero_angular_density_abs_sub {g : ℝ → ℝ} (hg : Integrable g σ) :
    ∀ᵐ t ∂σ, ∀ k > 0, ∃ r > 0, ∀ s, 0 < s → s ≤ r →
      (∫⁻ u in closedBall t s, ENNReal.ofReal |g u - g t| ∂σ) ≤ ENNReal.ofReal (k * s) := by
  let G := (J).indicator (fun t ↦ (g t : ℂ))
  have hG : Integrable G volume := integrable_indicator_period_of_integrable hg.ofReal
  have he : G =ᵐ[σ] fun s ↦ (g s : ℂ) := by
    filter_upwards [ae_mem_period_normalizedAngularMeasure] with s hs
    exact indicator_of_mem hs _
  filter_upwards [ae_tendsto_average_norm_sub_angle hG.locallyIntegrable, he] with t ht heq
  intro k hk
  obtain ⟨r, hr, hball⟩ :=
    exists_linIntegral_norm_sub_closedBall_le hG.locallyIntegrable ht hk
  refine ⟨r, hr, fun s hs hsr ↦ ?_⟩
  have hinder : (∫⁻ u in closedBall t s, ENNReal.ofReal |g u - g t| ∂σ) =
      ∫⁻ u in closedBall t s, ENNReal.ofReal ‖G u - G t‖ ∂σ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with u hu
    rw [hu, heq, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hinder]
  exact hball s hs hsr

/-- The nonnegative angular density given by an absolute deviation has finite mass. -/
private theorem isFiniteMeasure_withDensity_abs_sub {g : ℝ → ℝ} (hg : Integrable g σ)
    (t : ℝ) : IsFiniteMeasure ((σ).withDensity fun u ↦ ENNReal.ofReal |g u - g t|) := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  have hdiff : Integrable (fun u ↦ g u - g t) σ := hg.sub (integrable_const _)
  have h : ∫⁻ u, ENNReal.ofReal |g u - g t| ∂σ ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff.abs (.of_forall fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_ne_top
  exact isFiniteMeasure_withDensity h

/-- The error in the Poisson extension is bounded by the kernel integrated against the
nonnegative measure of absolute deviations. -/
private theorem abs_angularPoissonIntegral_sub_le {g : ℝ → ℝ} (hg : Integrable g σ)
    (hgm : Measurable g) {z : ℂ} (hz : z ∈ D) (t : ℝ) :
    |(∫ u, angularPoissonKernel z u * g u ∂σ) - g t| ≤
      ∫ u, angularPoissonKernel z u ∂((σ).withDensity fun u ↦ ENNReal.ofReal |g u - g t|) := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  let K := angularPoissonKernel z
  have hK : Integrable K σ :=
    (memLp_top_of_bound (angularPoissonKernel_properties hz).1.aestronglyMeasurable _
      (ae_of_all _ fun u ↦ by
        obtain ⟨h₁, h₂⟩ := (angularPoissonKernel_properties hz).2 u
        simpa only [Real.norm_of_nonneg h₁] using h₂)).integrable le_top
  have hmul := integrable_angularPoissonKernel_mul hg hz
  have hnorm : (fun u ↦ ‖K u * (g u - g t)‖) = fun u ↦ |g u - g t| * K u := by
    funext u
    rw [norm_mul, Real.norm_of_nonneg ((angularPoissonKernel_properties hz).2 u).1,
      Real.norm_eq_abs, mul_comm]
  have hEq : (∫ u, K u * (g u - g t) ∂σ) = (∫ u, K u * g u ∂σ) - g t := by
    simp_rw [mul_sub]
    rw [integral_sub hmul (hK.mul_const _), integral_mul_const, integral_angularPoissonKernel hz,
      one_mul]
  have hm : Measurable (fun u ↦ ENNReal.ofReal |g u - g t|) :=
    ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp (hgm.sub measurable_const)))
  rw [← hEq, ← Real.norm_eq_abs, integral_withDensity_eq_integral_toReal_smul hm
    (by filter_upwards with u using ENNReal.ofReal_lt_top)]
  calc
    ‖∫ u, K u * (g u - g t) ∂σ‖ ≤ ∫ u, ‖K u * (g u - g t)‖ ∂σ :=
      norm_integral_le_integral_norm _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with u
      rw [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
      exact congrFun hnorm u

/-- The angular Poisson extension of integrable real data converges radially to the data
almost everywhere. -/
theorem ae_tendsto_radial_angularPoissonIntegral_of_integrable {g : ℝ → ℝ}
    (hgm : Measurable g) (hg : Integrable g σ) :
    ∀ᵐ t ∂σ, Tendsto (fun r : ℝ ↦ ∫ u, angularPoissonKernel ((r : ℂ) * unitCirclePoint t) u *
      g u ∂σ) (𝓝[<] 1) (𝓝 (g t)) := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  filter_upwards [ae_zero_angular_density_abs_sub hg, ae_mem_open_period_normalizedAngularMeasure]
    with t ht htJ
  let a (u : ℝ) := ENNReal.ofReal |g u - g t|
  let N := (σ).withDensity a
  let _ : IsFiniteMeasure N := isFiniteMeasure_withDensity_abs_sub hg t
  have hN : N Jᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Ioc.compl]
    have hσ : σ Jᶜ = 0 := by
      have h := ae_iff.1 ae_mem_period_normalizedAngularMeasure
      exact h
    rw [Measure.restrict_eq_zero.2 hσ, lintegral_zero_measure]
  have hdensity : ∀ k > 0, ∃ r > 0, ∀ s, 0 < s → s ≤ r →
      N (closedBall t s) ≤ ENNReal.ofReal (k * s) := by
    intro k hk
    obtain ⟨r, hr, hbd⟩ := ht k hk
    refine ⟨r, hr, fun s hs hsr ↦ ?_⟩
    rw [withDensity_apply _ measurableSet_closedBall]
    exact hbd s hs hsr
  have hA : (1 : ℝ) < 2 := by norm_num
  have hT := (tendsto_angularPoissonIntegral_measure_of_zero_density hN htJ hdensity hA).comp
    (tendsto_radial_nhdsWithin_stolzRegion t hA)
  rw [Metric.tendsto_nhds] at hT ⊢
  intro ε hε
  filter_upwards [hT ε hε, Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hεr hr
  have hz : ((r : ℂ) * unitCirclePoint t) ∈ D := by
    rw [mem_ball_zero_iff, norm_mul, norm_unitCirclePoint, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le]
    exact hr.2
  rw [Real.dist_eq]
  exact (abs_angularPoissonIntegral_sub_le hg hgm hz t).trans_lt
    ((le_abs_self _).trans_lt (by
      simpa only [Real.dist_eq, sub_zero, Function.comp_apply] using hεr))

end CKMA
