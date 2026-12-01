/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Hardy.Basic
public import Mathlib.Analysis.Analytic.Order

import CKMA.Analysis.Complex.Hardy.Majorant
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Jensen bound for the zeros of Hardy functions

The angular Hardy gauge bounds the Jensen sum. In particular every finite subset of
zeros has uniformly bounded sum of the radial defects counted with multiplicity.

Source: GAPS 42.7.
-/

public noncomputable section

open Complex Filter Function MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ENNReal BigOperators

namespace CKMA

local notation "D" => complexUnitDisk
local notation "σ" => normalizedAngularMeasure

/-- A nonzero analytic function on the connected disk has finite analytic order everywhere
in the disk. -/
theorem analyticOrderAt_ne_top_of_nonzero_disk {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f D) (hne : ∃ w ∈ D, f w ≠ 0) {z : ℂ} (hz : z ∈ D) :
    analyticOrderAt f z ≠ ⊤ := by
  obtain ⟨w, hw, hfw⟩ := hne
  intro ht
  exact hfw ((hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected hz (analyticOrderAt_eq_top.1 ht) hw)

/-- On a closed ball inside the disk, the divisor records the nonnegative analytic
multiplicity. -/
private theorem divisor_eq_analyticOrderNatAt_on_closedBall {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f D) (hne : ∃ w ∈ D, f w ≠ 0) {r : ℝ} (hr : r < 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) :
    divisor f (closedBall 0 r) z = (analyticOrderNatAt f z : ℤ) := by
  have hsub : closedBall (0 : ℂ) r ⊆ D := closedBall_subset_ball hr
  have ha := hf.analyticOnNhd isOpen_ball
  rw [divisor_apply (ha.mono hsub).meromorphicOn hz, (ha z (hsub hz)).meromorphicOrderAt_eq]
  have h := analyticOrderAt_ne_top_of_nonzero_disk hf hne (hsub hz)
  exact by rw [← ENat.natCast_toNat h]; rfl

/-- The circle average of a positive power of the radial norm is the real radial mean. -/
private theorem circleAverage_norm_rpow_eq_hardyRadialMean_toReal {f : ℂ → ℂ}
    {p : ℝ} (hp : 0 < p) (hf : MemHardyClass p f) {r : ℝ} (hr : r ∈ Ico 0 1) :
    circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r = (hardyRadialMean p f r).toReal := by
  rw [hardyRadialMean_eq_ofReal_integral hp hf hr,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    integral_normalizedAngularMeasure, circleAverage_def]
  simp only [circleMap, unitCirclePoint_def, zero_add]

/-- A positive radial power bounds the logarithmic circle mean uniformly on the disk. -/
private theorem circleAverage_log_norm_le_hardyGauge_rpow {f : ℂ → ℂ} {p : ℝ}
    (hp : 0 < p) (hf : MemHardyClass p f) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    circleAverage (fun z ↦ Real.log ‖f z‖) 0 r ≤
      p⁻¹ * ((hardyGauge p f) ^ p).toReal := by
  have hsub : sphere (0 : ℂ) |r| ⊆ D := by
    rw [abs_of_pos hr.1]
    exact sphere_subset_closedBall.trans (closedBall_subset_ball hr.2)
  have hlog : CircleIntegrable (fun z ↦ Real.log ‖f z‖) 0 r :=
    ((hf.1.analyticOnNhd isOpen_ball).mono hsub).meromorphicOn.circleIntegrable_log_norm
  have hPow : CircleIntegrable (fun z ↦ ‖f z‖ ^ p) 0 r :=
    ((hf.1.continuousOn.mono hsub).norm.rpow_const (fun _ _ ↦ Or.inr hp.le)).circleIntegrable'
  have hrad : hardyRadialMean p f r ≤ (hardyGauge p f) ^ p := by
    rw [hardyGauge_rpow hp]
    exact le_iSup_of_le r (le_iSup_of_le ⟨hr.1.le, hr.2⟩ le_rfl)
  have hfin : (hardyGauge p f) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le hf.2
  calc
    _ ≤ circleAverage (fun z ↦ p⁻¹ * ‖f z‖ ^ p) 0 r := by
      apply circleAverage_mono hlog (hPow.const_smul (a := p⁻¹))
      intro z _
      rcases eq_or_ne (f z) 0 with hz | hz
      · simp [hz, Real.zero_rpow hp.ne']
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hz) p)
      rw [Real.log_rpow (norm_pos_iff.2 hz)] at h
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← div_eq_inv_mul, le_div_iff₀ hp, mul_comm (Real.log _)]
      linarith
    _ = p⁻¹ * (hardyRadialMean p f r).toReal := by
      rw [← circleAverage_norm_rpow_eq_hardyRadialMean_toReal hp hf (Ioo_subset_Ico_self hr)]
      exact circleAverage_fun_smul (𝕜 := ℝ) (a := p⁻¹) (f := fun z ↦ ‖f z‖ ^ p)
    _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin hrad) (inv_nonneg.2 hp.le)

/-- The finite Jensen sum counts multiplicities and is bounded by the Hardy gauge and the
first nonvanishing coefficient at the origin. -/
private theorem sum_analyticOrderNatAt_mul_log_radius_le {f : ℂ → ℂ} {p : ℝ}
    (hp : 0 < p) (hf : MemHardyClass p f) (hne : ∃ z ∈ D, f z ≠ 0)
    {r : ℝ} (hr : r ∈ Icc (1 / 2 : ℝ) 1) (hr₁ : r < 1)
    (S : Finset ℂ) (hS : ∀ z ∈ S, z ∈ closedBall (0 : ℂ) r) :
    ∑ z ∈ S, (analyticOrderNatAt f z : ℝ) * Real.log (r * ‖z‖⁻¹) ≤
      p⁻¹ * ((hardyGauge p f) ^ p).toReal +
        (analyticOrderNatAt f 0 : ℝ) * Real.log 2 +
          |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
  classical
  have hr₀ : 0 < r := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hr.1
  let d := divisor f (closedBall (0 : ℂ) r)
  let W z := (d z : ℝ) * Real.log (r * ‖z‖⁻¹)
  have hd := d.finiteSupport (isCompact_closedBall _ _)
  have hW : W.support ⊆ d.support := by
    intro z hz
    by_contra hn
    have he : d z = 0 := by
      simpa only [mem_support, not_not] using hn
    simp [W, he] at hz
  have hnon (z : ℂ) : 0 ≤ W z := by
    by_cases hz : d z = 0
    · simp [W, hz]
    have hzc : z ∈ closedBall (0 : ℂ) r := d.supportWithinDomain hz
    have hm : 0 ≤ (d z : ℝ) := by
      rw [divisor_eq_analyticOrderNatAt_on_closedBall hf.1 hne hr₁ hzc]
      positivity
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [W]
    have hzr : ‖z‖ ≤ r := mem_closedBall_zero_iff.1 hzc
    have hnorm := norm_pos_iff.2 hz0
    exact mul_nonneg hm (Real.log_nonneg (by
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ hnorm).2 (by simpa only [one_mul] using hzr)))
  have hsum : ∑ z ∈ S, (analyticOrderNatAt f z : ℝ) * Real.log (r * ‖z‖⁻¹) ≤ ∑ᶠ z, W z := by
    have hEq : (∑ z ∈ S, (analyticOrderNatAt f z : ℝ) * Real.log (r * ‖z‖⁻¹)) = ∑ z ∈ S, W z := by
      apply Finset.sum_congr rfl
      intro z hz
      dsimp only [W, d]
      rw [divisor_eq_analyticOrderNatAt_on_closedBall hf.1 hne hr₁ (hS z hz), Int.cast_natCast]
    rw [hEq, finsum_eq_sum_of_support_subset (s := S ∪ hd.toFinset)]
    · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun z _ _ ↦ hnon z
    · exact hW.trans (by simp)
  have hM : MeromorphicOn f (closedBall 0 |r|) :=
    ((hf.1.analyticOnNhd isOpen_ball).mono (by
      simpa only [abs_of_pos hr₀] using closedBall_subset_ball hr₁)).meromorphicOn
  have hJ := hM.circleAverage_log_norm hr₀.ne'
  rw [abs_of_pos hr₀, divisor_eq_analyticOrderNatAt_on_closedBall hf.1 hne hr₁
    (mem_closedBall_self hr₀.le), Int.cast_natCast] at hJ
  have hbound := circleAverage_log_norm_le_hardyGauge_rpow hp hf ⟨hr₀, hr₁⟩
  rw [hJ] at hbound
  simp only [zero_sub, norm_neg] at hbound
  have hlog : -Real.log 2 ≤ Real.log r := by
    rw [← Real.log_inv, ← one_div]
    exact Real.log_le_log (by positivity) hr.1
  have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt f 0))
  refine hsum.trans ?_
  dsimp only [W, d]
  linarith [neg_le_abs (Real.log ‖meromorphicTrailingCoeffAt f 0‖)]

/-- Finite portions of the zero divisor satisfy the uniform Blaschke weight bound. -/
theorem exists_sum_analyticOrderNatAt_mul_radial_defect_le {f : ℂ → ℂ} {p : ℝ}
    (hp : 0 < p) (hf : MemHardyClass p f) (hne : ∃ z ∈ D, f z ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset ℂ, (∀ z ∈ S, z ∈ D) →
      ∑ z ∈ S, (analyticOrderNatAt f z : ℝ) * (1 - ‖z‖) ≤ C := by
  classical
  let M := p⁻¹ * ((hardyGauge p f) ^ p).toReal +
    (analyticOrderNatAt f 0 : ℝ) * Real.log 2 + |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  refine ⟨(analyticOrderNatAt f 0 : ℝ) + M, by dsimp only [M]; positivity, fun S hS ↦ ?_⟩
  let F (z : ℂ) (r : ℝ) := (analyticOrderNatAt f z : ℝ) * Real.log (r * ‖z‖⁻¹)
  have hF (z : ℂ) : ContinuousAt (F z) 1 := by
    rcases eq_or_ne z 0 with rfl | hz
    · simpa only [F, norm_zero, inv_zero, mul_zero, Real.log_zero] using
        (continuousAt_const (y := (0 : ℝ)) (x := (1 : ℝ)))
    · have hcont : Continuous fun r : ℝ ↦ r * ‖z‖⁻¹ := continuous_id.mul continuous_const
      have hne' : (1 : ℝ) * ‖z‖⁻¹ ≠ 0 := by simp [norm_ne_zero_iff.2 hz]
      exact (hcont.continuousAt.log hne').const_mul _
  have hLim : Tendsto (fun r : ℝ ↦ ∑ z ∈ S, F z r) (𝓝[<] 1) (𝓝 (∑ z ∈ S, F z 1)) :=
    tendsto_finsetSum _ (fun z _ ↦ (hF z).tendsto.mono_left nhdsWithin_le_nhds)
  have hbd : ∑ z ∈ S, F z 1 ≤ M := by
    apply le_of_tendsto hLim
    have hS' : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ z ∈ S, ‖z‖ ≤ r :=
      (eventually_all_finset S).2 fun z hz ↦
        (show ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo ‖z‖ 1 from
          Ioo_mem_nhdsLT (mem_ball_zero_iff.1 (hS z hz))).mono fun _ hw ↦ hw.1.le
    filter_upwards [hS', Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr hrr
    exact sum_analyticOrderNatAt_mul_log_radius_le hp hf hne ⟨hrr.1.le, hrr.2.le⟩ hrr.2 S
      (fun z hz ↦ mem_closedBall_zero_iff.2 (hr z hz))
  calc
    _ ≤ ∑ z ∈ S, ((if z = 0 then (analyticOrderNatAt f 0 : ℝ) else 0) + F z 1) := by
      apply Finset.sum_le_sum
      intro z _
      rcases eq_or_ne z 0 with rfl | hz
      · simp [F]
      have h := Real.log_le_sub_one_of_pos (norm_pos_iff.2 hz)
      simp only [hz, ite_false, zero_add, F, one_mul, Real.log_inv]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ (analyticOrderNatAt f 0 : ℝ) + M := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      by_cases h0 : (0 : ℂ) ∈ S
      · simp only [h0, ite_true]
        exact add_le_add le_rfl hbd
      · simp only [h0, ite_false, zero_add]
        exact hbd.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

end CKMA
