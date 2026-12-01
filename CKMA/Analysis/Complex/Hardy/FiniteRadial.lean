/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Hardy.Poisson

import CKMA.Analysis.Complex.Hardy.Majorant
import CKMA.Analysis.Complex.Hardy.PoissonRadial
import CKMA.Analysis.Complex.Hardy.Submean
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Radial convergence in finite Hardy classes

A half-power Poisson majorant with L² boundary data guarantees that the full
powered radial norms are uniformly integrable. Vitali convergence applied
to the powered differences yields radial Lᵖ convergence for every positive
exponent. The Poisson sub-mean inequality makes the radial means increasing.

Source: GAPS 42.1.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace CKMA

local notation "μ" => normalizedAngularMeasure

/-- Uniform integrability of real-valued functions is preserved by multiplication by a fixed
real scalar. -/
private theorem unifIntegrable_real_const_smul {ι : Type*} {F : ι → ℝ → ℝ}
    (hF : UnifIntegrable F 1 μ) (C : ℝ) :
    UnifIntegrable (fun i ↦ C • F i) 1 μ := by
  let V (ε : ℝ≥0∞) := ⨆ (i : ι) (s : Set ℝ) (_ : μ s ≤ ε),
    eLpNorm (F i) 1 (Measure.restrict μ s)
  have ht : Tendsto V (𝓝 0) (𝓝 0) := hF
  have hh : Tendsto (fun ε ↦ ‖C‖ₑ * V ε) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul ht (.inr (by finiteness))
  refine tendsto_nhds_bot_mono hh (Eventually.of_forall fun ε ↦ ?_)
  simp only [iSup_le_iff]
  intro i s hs
  rw [eLpNorm_const_smul]
  apply mul_le_mul_right
  exact le_iSup_of_le i (le_iSup_of_le s
    (le_iSup_of_le (f := fun _ : μ s ≤ ε ↦ eLpNorm (F i) 1 (Measure.restrict μ s)) hs le_rfl))

/-- A positive real power of a difference of norms is bounded by the sum of the powers with a
constant depending only on the exponent. -/
private theorem norm_sub_rpow_le {p : ℝ} (hp : 0 < p) (a b : ℂ) :
    ‖a - b‖ ^ p ≤ 2 ^ p * (‖a‖ ^ p + ‖b‖ ^ p) := by
  have hmax : ‖a‖ + ‖b‖ ≤ 2 * max ‖a‖ ‖b‖ := by
    linarith [le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖]
  refine (Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le a b).trans hmax) hp.le).trans ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_max_of_le_left (norm_nonneg a))]
  rcases le_total ‖a‖ ‖b‖ with hab | hba
  · rw [max_eq_right hab]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)
  · rw [max_eq_left hba]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)

/-- Vitali's theorem applied to norm powers gives convergence in the finite exponent, even
when that exponent is below one. -/
private theorem tendsto_eLpNorm_sub_of_unifIntegrable_norm_rpow {p : ℝ} (hp : 0 < p)
    {F : ℕ → ℝ → ℂ} {g : ℝ → ℂ} (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hg : MemLp g (ENNReal.ofReal p) μ)
    (hui : UnifIntegrable (fun n t ↦ ‖F n t‖ ^ p) 1 μ)
    (hlim : ∀ᵐ t ∂μ, Tendsto (fun n ↦ F n t) atTop (𝓝 (g t))) :
    Tendsto (fun n ↦ eLpNorm (F n - g) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  let U (n : ℕ) (t : ℝ) := ‖F n t‖ ^ p
  let V (t : ℝ) := ‖g t‖ ^ p
  let W (n : ℕ) (t : ℝ) := ‖F n t - g t‖ ^ p
  have hg1 : MemLp V 1 μ := by
    simpa only [ENNReal.toReal_ofReal hp.le] using
      hg.norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  have hUV := unifIntegrable_real_const_smul
    (hui.add (unifIntegrable_const (show (1 : ℝ≥0∞) ≤ 1 from le_rfl) ENNReal.one_ne_top hg1))
    (2 ^ p)
  have hWm (n : ℕ) : AEStronglyMeasurable (W n) μ :=
    (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable
      ((hF n).sub hg.aestronglyMeasurable).norm
  have hWi : UnifIntegrable W 1 μ := hUV.ae_mono hWm (fun n ↦ ae_of_all _ fun t ↦ by
    have hW0 : 0 ≤ W n t := Real.rpow_nonneg (norm_nonneg _) _
    have h0 : 0 ≤ (2 : ℝ) ^ p * (U n t + V t) := by
      exact mul_nonneg (by positivity) (add_nonneg
        (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
    change ‖W n t‖ₑ ≤ ‖((2 : ℝ) ^ p * (U n t + V t))‖ₑ
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg hW0, Real.norm_of_nonneg h0]
    exact ENNReal.ofReal_le_ofReal (norm_sub_rpow_le hp (F n t) (g t)))
  have ht : ∀ᵐ t ∂μ, Tendsto (fun n ↦ W n t) atTop (𝓝 0) := by
    filter_upwards [hlim] with t ht
    simpa only [Function.comp_def, W, sub_self, norm_zero, Real.zero_rpow hp.ne'] using
      ((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp
        (ht.sub_const (g t)).norm)
  have hL1 := tendsto_Lp_finite_of_tendsto_ae (show (1 : ℝ≥0∞) ≤ 1 from le_rfl)
    ENNReal.one_ne_top hWm (MemLp.zero : MemLp (0 : ℝ → ℝ) 1 μ) hWi ht
  have hL1' : Tendsto (fun n ↦ eLpNorm (F n - g) (ENNReal.ofReal p) μ ^ p)
      atTop (𝓝 0) := by
    refine hL1.congr fun n ↦ ?_
    simpa only [sub_zero, W, Pi.sub_apply, one_mul] using
      (eLpNorm_norm_rpow (p := 1) (F n - g) ((hF n).sub hg.aestronglyMeasurable) hp)
  simpa only [Function.comp_def, ENNReal.rpow_rpow_inv hp.ne',
    ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)] using
      (ENNReal.continuous_rpow_const (y := p⁻¹)).continuousAt.tendsto.comp hL1'

/-- Convergence in L¹ of the powers implies convergence of their L¹ norms. -/
private theorem tendsto_eLpNorm_one_of_unifIntegrable {U : ℕ → ℝ → ℝ} {V : ℝ → ℝ}
    (hU : ∀ n, MemLp (U n) 1 μ) (hV : MemLp V 1 μ)
    (hui : UnifIntegrable U 1 μ) (hlim : ∀ᵐ t ∂μ, Tendsto (fun n ↦ U n t) atTop (𝓝 (V t))) :
    Tendsto (fun n ↦ eLpNorm (U n) 1 μ) atTop (𝓝 (eLpNorm V 1 μ)) := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  let x (n : ℕ) := (hU n).toLp (U n)
  let y := hV.toLp V
  have hx : Tendsto x atTop (𝓝 y) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [x, y, Lp.edist_toLp_toLp] using tendsto_Lp_finite_of_tendsto_ae
      (show (1 : ℝ≥0∞) ≤ 1 from le_rfl) ENNReal.one_ne_top
      (fun n ↦ (hU n).aestronglyMeasurable) hV hui hlim
  simpa only [x, y, Lp.edist_toLp_zero] using hx.edist
    (tendsto_const_nhds (x := (0 : Lp ℝ 1 μ)))

/-- A positive radial mean equals the L¹ norm of the corresponding power of the radial modulus. -/
private theorem hardyRadialMean_eq_eLpNorm_one {f : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : MemHardyClass p f) {r : ℝ} (hr : r ∈ Ico 0 1) :
    hardyRadialMean p f r =
      eLpNorm (fun t ↦ ‖f ((r : ℂ) * unitCirclePoint t)‖ ^ p) 1 μ := by
  have hi := integrable_norm_rpow_radial hp hf hr
  rw [hardyRadialMean_eq_ofReal_integral hp hf hr,
    eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  refine congrArg ENNReal.ofReal (MeasureTheory.integral_congr_ae (ae_of_all _ fun t ↦ ?_))
  exact (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)).symm

/-- Pointwise boundary convergence and the finite Hardy gauge give Lᵖ membership of the trace. -/
private theorem memLp_of_hardy_radial_ae {f : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : MemHardyClass p f) {g : ℝ → ℂ} (hg : Measurable g)
    (hlim : ∀ᵐ t ∂μ, Tendsto (fun r : ℝ ↦ f ((r : ℂ) * unitCirclePoint t))
      (𝓝[<] 1) (𝓝 (g t))) :
    MemLp g (ENNReal.ofReal p) μ := by
  obtain ⟨r, _, hr, hrt⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  have hr' : Tendsto r atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrt
      (Eventually.of_forall fun n ↦ (hr n).2)
  let U (n : ℕ) (t : ℝ) := ‖f ((r n : ℂ) * unitCirclePoint t)‖ ^ p
  let V (t : ℝ) := ‖g t‖ ^ p
  have hU (n : ℕ) : AEStronglyMeasurable (U n) μ :=
    (integrable_norm_rpow_radial hp hf (Ioo_subset_Ico_self (hr n))).aestronglyMeasurable
  have hV : AEStronglyMeasurable V μ :=
    (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable hg.aestronglyMeasurable.norm
  let S := ⨆ (r : ℝ) (_hr : 0 ≤ r ∧ r < 1), hardyRadialMean p f r
  have hbound (n : ℕ) : eLpNorm (U n) 1 μ ≤ S := by
    have hn' := Ioo_subset_Ico_self (hr n)
    rw [← hardyRadialMean_eq_eLpNorm_one hp hf hn']
    exact le_iSup_of_le (r n) (le_iSup_of_le hn' le_rfl)
  have hLV : ∀ᵐ t ∂μ, Tendsto (fun n ↦ U n t) atTop (𝓝 (V t)) := by
    filter_upwards [hlim] with t ht
    simpa only [U, V, Function.comp_def] using
      ((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp
        (ht.comp hr').norm)
  have hNorm := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbound) hU hV hLV
  have hVp : MemLp V 1 μ := memLp_iff.2 (hNorm.trans_lt
    (lt_top_iff_ne_top.2 (iSup_hardyRadialMean_ne_top hp hf)))
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  apply (memLp_norm_rpow_iff (p := ENNReal.ofReal p) hg.aestronglyMeasurable
    hp0 ENNReal.ofReal_ne_top).1
  simpa only [ENNReal.toReal_ofReal hp.le, ENNReal.div_self hp0 ENNReal.ofReal_ne_top] using hVp

/-- A half-power Poisson majorant gives uniform integrability of the full radial powers by
weighted Cauchy–Schwarz. -/
private theorem unifIntegrable_hardyRadial_rpow_of_poisson_majorant {f : ℂ → ℂ} {p : ℝ}
    (hp : 0 < p) (hf : MemHardyClass p f) {h : ℝ → ℝ} (hh : MemLp h 2 μ)
    (hmajor : ∀ z ∈ complexUnitDisk,
      ‖f z‖ ^ (p / 2) ≤ ∫ t, angularPoissonKernel z t * h t ∂μ) :
    UnifIntegrable (fun r : Ico (0 : ℝ) 1 ↦ fun t ↦
      ‖f ((r.1 : ℂ) * unitCirclePoint t)‖ ^ p) 1 μ := by
  refine (unifIntegrable_angularPoissonIntegral_radial hh.integrable_sq
    (fun _ ↦ sq_nonneg _)).ae_mono
      (fun r ↦ (integrable_norm_rpow_radial hp hf r.2).aestronglyMeasurable) ?_
  intro r
  refine ae_of_all _ fun t ↦ ?_
  let z := (r.1 : ℂ) * unitCirclePoint t
  have hz : z ∈ complexUnitDisk :=
    mul_mem_complexUnitDisk_of_mem_closedBall r.2
      (mem_closedBall_zero_iff.2 (norm_unitCirclePoint t).le)
  have hL : 0 ≤ ‖f z‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  have hR : 0 ≤ ∫ u, angularPoissonKernel z u * h u ^ 2 ∂μ := by
    exact integral_nonneg fun u ↦
      mul_nonneg ((angularPoissonKernel_properties hz).2 u).1 (sq_nonneg _)
  have hpow : ‖f z‖ ^ p = (‖f z‖ ^ (p / 2)) ^ 2 := by
    rw [← Real.rpow_mul_natCast (norm_nonneg _) (p / 2) (2 : ℕ)]
    norm_num
  change ‖(‖f z‖ ^ p : ℝ)‖ₑ ≤ ‖(∫ u, angularPoissonKernel z u * h u ^ 2 ∂μ)‖ₑ
  rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg hL, Real.norm_of_nonneg hR, hpow]
  exact ENNReal.ofReal_le_ofReal
    ((pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) (hmajor z hz) 2).trans
      (sq_integral_angularPoissonKernel_mul_le hh hz))

/-- Since radii close to one from below lie in the interior radius interval, a left limit can
be checked on sequences taking values in that interval. -/
private theorem tendsto_nhdsLT_one_of_seq_tendsto_Ico {X : Type*} [TopologicalSpace X]
    {F : ℝ → X} {L : X}
    (h : ∀ r : ℕ → ℝ, (∀ n, r n ∈ Ico 0 1) → Tendsto r atTop (𝓝[<] 1) →
      Tendsto (F ∘ r) atTop (𝓝 L)) :
    Tendsto F (𝓝[<] 1) (𝓝 L) := by
  apply tendsto_of_seq_tendsto
  intro r hr
  let ρ (n : ℕ) := if r n ∈ Ico 0 1 then r n else 0
  have hρ (n : ℕ) : ρ n ∈ Ico (0 : ℝ) 1 := by
    dsimp only [ρ]
    split_ifs with hc
    · exact hc
    · exact ⟨le_rfl, zero_lt_one⟩
  have heq : r =ᶠ[atTop] ρ := by
    filter_upwards [hr.eventually (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1))] with n hn
    exact (ite_eq_left (Ioo_subset_Ico_self hn)).symm
  exact (h ρ hρ (hr.congr' heq)).congr' (heq.symm.fun_comp F)

/-- A finite Hardy function with an almost everywhere radial trace has convergence of its
radial means and convergence to that trace in the finite exponent. -/
theorem tendsto_hardyRadialMean_and_eLpNorm_sub_of_radial_limit {f : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : MemHardyClass p f) {h : ℝ → ℝ} (hLp : MemLp h 2 μ)
    (hmajor : ∀ z ∈ complexUnitDisk,
      ‖f z‖ ^ (p / 2) ≤ ∫ t, angularPoissonKernel z t * h t ∂μ)
    {g : ℝ → ℂ} (hg : Measurable g)
    (hlim : ∀ᵐ t ∂μ, Tendsto (fun r : ℝ ↦ f ((r : ℂ) * unitCirclePoint t))
      (𝓝[<] 1) (𝓝 (g t))) :
    MemLp g (ENNReal.ofReal p) μ ∧
      Tendsto (hardyRadialMean p f) (𝓝[<] 1) (𝓝 (eLpNorm g (ENNReal.ofReal p) μ ^ p)) ∧
      Tendsto (fun r : ℝ ↦ eLpNorm (fun t ↦ f ((r : ℂ) * unitCirclePoint t) - g t)
        (ENNReal.ofReal p) μ) (𝓝[<] 1) (𝓝 0) := by
  have hUI := unifIntegrable_hardyRadial_rpow_of_poisson_majorant hp hf hLp hmajor
  have hgLp := memLp_of_hardy_radial_ae hp hf hg hlim
  have hgp : MemLp (fun t ↦ ‖g t‖ ^ p) 1 μ := by
    simpa only [ENNReal.toReal_ofReal hp.le] using
      hgLp.norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  refine ⟨hgLp, tendsto_nhdsLT_one_of_seq_tendsto_Ico (fun r hr hrt ↦ ?_),
    tendsto_nhdsLT_one_of_seq_tendsto_Ico (fun r hr hrt ↦ ?_)⟩
  · have hLpU (n : ℕ) : MemLp (fun t ↦ ‖f ((r n : ℂ) * unitCirclePoint t)‖ ^ p) 1 μ :=
      memLp_one_iff_integrable.2 (integrable_norm_rpow_radial hp hf (hr n))
    have ht := tendsto_eLpNorm_one_of_unifIntegrable hLpU hgp
      (hUI.comp (fun n ↦ (⟨r n, hr n⟩ : Ico (0 : ℝ) 1))) ?_
    · rw [eLpNorm_norm_rpow g hg.aestronglyMeasurable hp, one_mul] at ht
      exact ht.congr (fun n ↦ (hardyRadialMean_eq_eLpNorm_one hp hf (hr n)).symm)
    filter_upwards [hlim] with t ht
    simpa only [Function.comp_def] using
      ((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp (ht.comp hrt).norm)
  · apply tendsto_eLpNorm_sub_of_unifIntegrable_norm_rpow hp (fun n ↦
      (continuous_radial_of_differentiableOn hf.1 (hr n)).aestronglyMeasurable) hgLp
      (hUI.comp (fun n ↦ (⟨r n, hr n⟩ : Ico (0 : ℝ) 1)))
    exact hlim.mono fun t ht ↦ ht.comp hrt

/-- Radial means of a holomorphic function increase with the radius, by the Poisson sub-mean
inequality and the preservation of the angular integral. -/
theorem monotoneOn_hardyRadialMean_of_differentiableOn {f : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : DifferentiableOn ℂ f complexUnitDisk) : MonotoneOn (hardyRadialMean p f) (Ico 0 1) := by
  intro r hr s hs hrs
  rcases hrs.eq_or_lt with rfl | hrs
  · exact le_rfl
  have hs₀ : 0 < s := hr.1.trans_lt hrs
  let c := r / s
  have hc : c ∈ Ico 0 1 := ⟨div_nonneg hr.1 hs₀.le, (div_lt_one hs₀).2 hrs⟩
  have hmul : (s : ℂ) * (c : ℂ) = r := by
    rw [← Complex.ofReal_mul, mul_comm, div_mul_cancel₀ _ hs₀.ne']
  let Q (u : ℝ) := ‖f ((s : ℂ) * unitCirclePoint u)‖ ^ p
  have hQ : Integrable Q μ := integrable_norm_rpow_radial_of_differentiableOn hp hf hs
  have hpoint (t : ℝ) : ‖f ((r : ℂ) * unitCirclePoint t)‖ ^ p ≤
      ∫ u, angularPoissonKernel ((c : ℂ) * unitCirclePoint t) u * Q u ∂μ := by
    have hz : (c : ℂ) * unitCirclePoint t ∈ complexUnitDisk :=
      mul_mem_complexUnitDisk_of_mem_closedBall hc
        (mem_closedBall_zero_iff.2 (norm_unitCirclePoint t).le)
    simpa only [← mul_assoc, hmul, Q] using
      norm_radial_rpow_le_angularPoissonIntegral hf hp hs hz
  rw [hardyRadialMean_eq_ofReal_integral_of_differentiableOn hp hf hr,
    hardyRadialMean_eq_ofReal_integral_of_differentiableOn hp hf hs]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ t, ∫ u, angularPoissonKernel ((c : ℂ) * unitCirclePoint t) u * Q u ∂μ ∂μ :=
      integral_mono (integrable_norm_rpow_radial_of_differentiableOn hp hf hr)
        (integrable_angularPoissonIntegral_radial hQ hc) hpoint
    _ = _ := integral_integral_angularPoissonKernel_mul_radial hQ hc

/-- The radial means of a finite Hardy function increase with the radius. -/
theorem monotoneOn_hardyRadialMean {f : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : MemHardyClass p f) : MonotoneOn (hardyRadialMean p f) (Ico 0 1) :=
  monotoneOn_hardyRadialMean_of_differentiableOn hp hf.1

/-- The limit of the increasing radial means at radius one determines the Hardy gauge. -/
theorem hardyGauge_eq_of_tendsto_hardyRadialMean {f : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : MemHardyClass p f) {L : ℝ≥0∞}
    (hlim : Tendsto (hardyRadialMean p f) (𝓝[<] 1) (𝓝 (L ^ p))) :
    hardyGauge p f = L := by
  let S := ⨆ (r : ℝ) (_hr : 0 ≤ r ∧ r < 1), hardyRadialMean p f r
  have hS : S = L ^ p := by
    apply le_antisymm
    · refine iSup_le fun r ↦ iSup_le fun hr ↦ ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hr.2] with s hs
      exact monotoneOn_hardyRadialMean hp hf hr ⟨hr.1.trans hs.1.le, hs.2⟩ hs.1.le
    · refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
      exact le_iSup_of_le r (le_iSup_of_le (Ioo_subset_Ico_self hr) le_rfl)
  rw [hardyGauge_def, show (⨆ (r : ℝ) (_hr : 0 ≤ r ∧ r < 1), hardyRadialMean p f r) = L ^ p from hS,
    one_div, ENNReal.rpow_rpow_inv hp.ne']

end CKMA
