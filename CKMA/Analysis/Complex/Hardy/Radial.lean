/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Hardy.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import CKMA.Analysis.Complex.Univalent.CirclePairing
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Radial square means of bounded holomorphic functions

Circle pairing gives the Parseval identity for radial restrictions and their
differences. The uniform disk bound implies square summability of the Taylor
coefficients. The difference identity then gives radial convergence in
`L²` along a sequence, with an almost everywhere convergent subsequence.

Source: GAPS 42.1. The proof uses the circle pairing in
`CKMA.Analysis.Complex.Univalent.CirclePairing` and TauCeti's squared `L²` norm formula.
-/

public noncomputable section

open Complex Filter Function Metric Set Topology MeasureTheory
open scoped ENNReal ComplexConjugate Real

namespace CKMA

/-- Composition with a complex scaling multiplies the Taylor coefficient by the corresponding
power of the scale. -/
theorem taylorCoefficient_comp_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) (n : ℕ) :
    taylorCoefficient (fun z ↦ f (c * z)) n = taylorCoefficient f n * c ^ n := by
  let u : ℂ →L[ℂ] ℂ := c • ContinuousLinearMap.id ℂ ℂ
  have hu : u 0 = 0 := map_zero u
  have hup (z : ℂ) : u z = c * z := rfl
  have hf0 := hf.hasFPowerSeriesAt
  rw [← hu] at hf0
  have h := hf0.compContinuousLinearMap
  have heq := h.eq_formalMultilinearSeries h.analyticAt.hasFPowerSeriesAt
  have hn := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p n (fun _ ↦ 1)) heq
  simpa only [FormalMultilinearSeries.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_def, hup, mul_one,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_pow,
    taylorCoefficient_eq_div, mul_zero] using hn.symm

/-- Taylor coefficients are additive under subtraction of analytic functions. -/
theorem taylorCoefficient_sub_of_analyticAt {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    taylorCoefficient (fun z ↦ f z - g z) n = taylorCoefficient f n - taylorCoefficient g n := by
  have h := hf.hasFPowerSeriesAt.sub hg.hasFPowerSeriesAt
  have heq := h.eq_formalMultilinearSeries h.analyticAt.hasFPowerSeriesAt
  have hn := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p n (fun _ ↦ 1)) heq
  have hsub (p q : FormalMultilinearSeries ℂ ℂ ℂ) :
      (p - q) n (fun _ ↦ 1) = p n (fun _ ↦ 1) - q n (fun _ ↦ 1) := rfl
  simpa only [hsub, Pi.sub_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    one_pow, mul_one,
    taylorCoefficient_eq_div] using hn.symm

/-- Unweighted Parseval on a circle contained in a holomorphic disk, with normalized angular
measure. -/
theorem hasSum_norm_taylorCoefficient_sq_mul_pow_radial {f : ℂ → ℂ} {r R : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hr : 0 < r) (hrR : r < R) :
    HasSum (fun n : ℕ ↦ ‖taylorCoefficient f n‖ ^ 2 * r ^ (2 * n))
      (∫ t, ‖f ((r : ℂ) * unitCirclePoint t)‖ ^ 2 ∂normalizedAngularMeasure) := by
  let G := fun t : ℝ ↦ f (circleMap 0 r t)
  have hG : Continuous G := hf.continuousOn.comp_continuous (continuous_circleMap 0 r)
    (circleMap_zero_mem_ball hr.le hrR)
  have hF := hf.mono (closedBall_subset_ball hrR)
  have h := hasSum_conj_taylorCoefficient_mul_integral hf hr.le hrR hG
  have hc (n : ℕ) :
      ∫ θ in (0 : ℝ)..2 * π, Complex.exp (-(n * (θ * I))) * G θ =
        2 * π * r ^ n * taylorCoefficient f n := integral_exp_neg_mul_circleMap hF hr n
  have heq : (fun θ ↦ conj (f (circleMap 0 r θ)) * G θ) =
      fun θ ↦ Complex.ofReal (‖G θ‖ ^ 2) := by
    funext θ
    rw [ofReal_pow]
    exact Complex.conj_mul' (G θ)
  rw [heq, intervalIntegral.integral_ofReal] at h
  simp_rw [hc] at h
  let C : ℂ := 2 * π
  have hC : C ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hs := h.mul_left C⁻¹
  apply Complex.hasSum_ofReal.mp
  have hG_eq (t : ℝ) : G t = f ((r : ℂ) * unitCirclePoint t) := by
    simp only [G, circleMap_zero_eq, unitCirclePoint_def]
  rw [integral_normalizedAngularMeasure, smul_eq_mul]
  simp only [ofReal_mul, ofReal_inv, ofReal_ofNat, ← hG_eq]
  refine hs.congr_fun fun n ↦ ?_
  have hterm :
      C⁻¹ * (conj (taylorCoefficient f n) * (r : ℂ) ^ n *
        (C * (r : ℂ) ^ n * taylorCoefficient f n)) =
        (C⁻¹ * C) * (conj (taylorCoefficient f n) * taylorCoefficient f n) * (r : ℂ) ^ (2 * n) := by
    rw [pow_mul]
    ring
  rw [hterm, inv_mul_cancel₀ hC, one_mul, Complex.conj_mul']
  push_cast
  rfl

/-- The radial square mean is at most the square of any pointwise disk bound. -/
theorem integral_norm_radial_sq_le {f : ℂ → ℂ} {M r : ℝ}
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hr : 0 ≤ r) (hr1 : r < 1) :
    ∫ t, ‖f ((r : ℂ) * unitCirclePoint t)‖ ^ 2 ∂normalizedAngularMeasure ≤ M ^ 2 := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  have hmem (t : ℝ) : (r : ℂ) * unitCirclePoint t ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_unitCirclePoint, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]
    exact hr1
  have hc : Continuous fun t : ℝ ↦ f ((r : ℂ) * unitCirclePoint t) :=
    hf.continuousOn.comp_continuous (by unfold unitCirclePoint; fun_prop) hmem
  have hF : MemLp (fun t : ℝ ↦ f ((r : ℂ) * unitCirclePoint t)) 2 normalizedAngularMeasure :=
    (memLp_top_of_bound hc.aestronglyMeasurable M (ae_of_all _ fun t ↦ hb _ (hmem t))).mono_exponent
      le_top
  have hint := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  refine (integral_mono hint (integrable_const (M ^ 2))
    (fun t ↦ pow_le_pow_left₀ (norm_nonneg _) (hb _ (hmem t)) 2)).trans_eq ?_
  simp

/-- A bounded analytic disk function has square-summable Taylor coefficients. -/
theorem summable_norm_taylorCoefficient_sq_of_memHardyInfinity {f : ℂ → ℂ}
    (hf : MemHardyInfinity f) : Summable fun n : ℕ ↦ ‖taylorCoefficient f n‖ ^ 2 := by
  let M := (diskSupGauge f).toReal
  have hb (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : ‖f z‖ ≤ M :=
    norm_le_diskSupGauge_toReal hf.2 hz
  obtain ⟨r, hmono, hr, hrt⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  apply summable_of_sum_range_le (fun n ↦ sq_nonneg _) (c := M ^ 2)
  intro N
  have hsub (i : ℕ) : ∑ j ∈ Finset.range N,
      ‖taylorCoefficient f j‖ ^ 2 * r i ^ (2 * j) ≤ M ^ 2 := by
    have hs := hasSum_norm_taylorCoefficient_sq_mul_pow_radial hf.1 (hr i).1 (hr i).2
    have hle := hs.summable.sum_le_tsum (Finset.range N)
      (fun j _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hr i).1.le _))
    rw [hs.tsum_eq] at hle
    exact hle.trans (integral_norm_radial_sq_le hb hf.1 (hr i).1.le (hr i).2)
  have ht : Tendsto (fun i ↦ ∑ j ∈ Finset.range N, ‖taylorCoefficient f j‖ ^ 2 * r i ^ (2 * j))
      atTop (𝓝 (∑ j ∈ Finset.range N, ‖taylorCoefficient f j‖ ^ 2)) := by
    apply tendsto_finsetSum
    intro j _
    simpa only [one_pow, mul_one] using (hrt.pow (2 * j)).const_mul (‖taylorCoefficient f j‖ ^ 2)
  exact le_of_tendsto ht (Eventually.of_forall hsub)


/-- The difference of two radial restrictions is holomorphic on a disk of radius bigger than
one. -/
private theorem exists_differentiableOn_radial_sub {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r s : ℝ} (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1)
    (hr1 : r < 1) (hs1 : s < 1) :
    ∃ R > 1, DifferentiableOn ℂ (fun z ↦ f ((r : ℂ) * z)) (ball 0 R) ∧
      DifferentiableOn ℂ (fun z ↦ f ((s : ℂ) * z)) (ball 0 R) := by
  let d := max r s
  let R := 2 / (1 + d)
  have hd : 0 ≤ d := hr.1.trans (le_max_left _ _)
  have hd1 : d < 1 := max_lt hr1 hs1
  have hR : 1 < R := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hmap (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ d) :
      MapsTo (fun z : ℂ ↦ (c : ℂ) * z) (ball 0 R) (ball 0 1) := by
    intro z hz
    have hnorm := mem_ball_zero_iff.mp hz
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
    calc
      c * ‖z‖ ≤ d * R := mul_le_mul hc hnorm.le (norm_nonneg _) hd
      _ = 2 * d / (1 + d) := by dsimp only [R]; ring
      _ < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hcomp (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ d) :
      DifferentiableOn ℂ (fun z ↦ f ((c : ℂ) * z)) (ball 0 R) :=
    hf.comp (by fun_prop) (hmap c hc0 hc)
  exact ⟨R, hR, hcomp r hr.1 (le_max_left _ _), hcomp s hs.1 (le_max_right _ _)⟩

/-- Parseval for the difference between two radial restrictions. -/
theorem hasSum_norm_taylorCoefficient_sq_mul_pow_sub_radial {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r s : ℝ} (hr : r ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) :
    HasSum (fun n : ℕ ↦ ‖taylorCoefficient f n‖ ^ 2 * (r ^ n - s ^ n) ^ 2)
      (∫ t, ‖f ((r : ℂ) * unitCirclePoint t) - f ((s : ℂ) * unitCirclePoint t)‖ ^ 2
        ∂normalizedAngularMeasure) := by
  obtain ⟨R, hR, hfr, hfs⟩ := exists_differentiableOn_radial_sub hf
    ⟨hr.1.le, hr.2.le⟩ ⟨hs.1.le, hs.2.le⟩ hr.2 hs.2
  have hfr0 := hfr.analyticOnNhd isOpen_ball 0 (mem_ball_self (zero_lt_one.trans hR))
  have hfs0 := hfs.analyticOnNhd isOpen_ball 0 (mem_ball_self (zero_lt_one.trans hR))
  have hf0 := hf.analyticOnNhd isOpen_ball 0 (mem_ball_self one_pos)
  have hcoeff (n : ℕ) :
      taylorCoefficient (fun z ↦ f ((r : ℂ) * z) - f ((s : ℂ) * z)) n =
        taylorCoefficient f n * ((r : ℂ) ^ n - (s : ℂ) ^ n) := by
    rw [taylorCoefficient_sub_of_analyticAt hfr0 hfs0, taylorCoefficient_comp_mul hf0,
      taylorCoefficient_comp_mul hf0, mul_sub]
  have hsum := hasSum_norm_taylorCoefficient_sq_mul_pow_radial (r := 1) (hfr.sub hfs) one_pos hR
  simpa only [ofReal_one, one_mul, one_pow, mul_one, Pi.sub_def, hcoeff, norm_mul, mul_pow,
    ← ofReal_pow, ← ofReal_sub, norm_real, Real.norm_eq_abs, sq_abs] using hsum

/-- A fixed radial restriction inside the disk is continuous and has the inherited bound. -/
theorem continuous_radial_and_norm_le {f : ℂ → ℂ} (hf : MemHardyInfinity f)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    Continuous (fun t ↦ f ((r : ℂ) * unitCirclePoint t)) ∧
      ∀ t, ‖f ((r : ℂ) * unitCirclePoint t)‖ ≤ (diskSupGauge f).toReal := by
  have hmem (t : ℝ) : (r : ℂ) * unitCirclePoint t ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_unitCirclePoint, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr.1.le]
    exact hr.2
  exact ⟨hf.1.continuousOn.comp_continuous (by unfold unitCirclePoint; fun_prop) hmem,
    fun t ↦ norm_le_diskSupGauge_toReal hf.2 (hmem t)⟩

/-- A radial difference formula gives an L² limit of the radial restrictions along radii tending
to one. -/
theorem exists_tendsto_Lp_radial_of_memHardyInfinity {f : ℂ → ℂ} (hf : MemHardyInfinity f) :
    ∃ r : ℕ → ℝ, (∀ n, r n ∈ Ioo 0 1) ∧ Tendsto r atTop (𝓝 1) ∧
      ∃ u : ℕ → Lp ℂ 2 normalizedAngularMeasure,
        (∀ n, (u n : ℝ → ℂ) =ᵐ[normalizedAngularMeasure]
          fun t ↦ f ((r n : ℂ) * unitCirclePoint t)) ∧
        ∃ g : Lp ℂ 2 normalizedAngularMeasure, Tendsto u atTop (𝓝 g) := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  obtain ⟨r, _, hr, hrt⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  let F n := fun t ↦ f ((r n : ℂ) * unitCirclePoint t)
  have hF n : MemLp (F n) 2 normalizedAngularMeasure := by
    obtain ⟨hc, hb⟩ := continuous_radial_and_norm_le hf (hr n)
    exact (memLp_top_of_bound hc.aestronglyMeasurable _ (ae_of_all _ hb)).mono_exponent le_top
  let u n := (hF n).toLp (F n)
  have hu n : (u n : ℝ → ℂ) =ᵐ[normalizedAngularMeasure] F n := (hF n).coeFn_toLp
  refine ⟨r, hr, hrt, u, hu, ?_⟩
  have hnorm (n m : ℕ) : ‖u n - u m‖ ^ 2 =
      ∑' j : ℕ, ‖taylorCoefficient f j‖ ^ 2 * (r n ^ j - r m ^ j) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have heq := (Lp.coeFn_sub (u n) (u m)).trans ((hu n).sub (hu m))
    calc
      _ = ∫ t, ‖F n t - F m t‖ ^ 2 ∂normalizedAngularMeasure := integral_congr_ae
        (heq.fun_comp (fun z : ℂ ↦ ‖z‖ ^ 2))
      _ = _ := (hasSum_norm_taylorCoefficient_sq_mul_pow_sub_radial hf.1 (hr n) (hr m)).tsum_eq.symm
  have hc : CauchySeq u := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    let S := fun p : ℕ × ℕ ↦ ∑' j : ℕ, ‖taylorCoefficient f j‖ ^ 2 *
      (r p.1 ^ j - r p.2 ^ j) ^ 2
    have hs : Tendsto S (atTop ×ˢ atTop) (𝓝 0) := by
      have hFirst : Tendsto (fun p : ℕ × ℕ ↦ r p.1) (atTop ×ˢ atTop) (𝓝 1) :=
        hrt.comp tendsto_fst
      have hSecond : Tendsto (fun p : ℕ × ℕ ↦ r p.2) (atTop ×ˢ atTop) (𝓝 1) :=
        hrt.comp tendsto_snd
      have hterm (j : ℕ) : Tendsto (fun p : ℕ × ℕ ↦ ‖taylorCoefficient f j‖ ^ 2 *
          (r p.1 ^ j - r p.2 ^ j) ^ 2) (atTop ×ˢ atTop) (𝓝 0) := by
        simpa only [one_pow, sub_self, zero_pow two_ne_zero, mul_zero] using
          ((((hFirst.pow j).sub (hSecond.pow j)).pow 2).const_mul (‖taylorCoefficient f j‖ ^ 2))
      have hsum := tendsto_tsum_of_dominated_convergence
        (summable_norm_taylorCoefficient_sq_of_memHardyInfinity hf) hterm
      rw [tsum_zero] at hsum
      refine hsum (.of_forall fun p j ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right (sq_nonneg _) ?_
      have h₁ := pow_le_one₀ (hr p.1).1.le (hr p.1).2.le (n := j)
      have h₂ := pow_le_one₀ (hr p.2).1.le (hr p.2).2.le (n := j)
      have ha : |r p.1 ^ j - r p.2 ^ j| ≤ 1 := abs_le.mpr
        ⟨by linarith [pow_nonneg (hr p.1).1.le j], by linarith [pow_nonneg (hr p.2).1.le j]⟩
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hs
    rw [Real.sqrt_zero] at h
    refine h.congr fun p ↦ ?_
    dsimp only [Function.comp_apply, S]
    rw [← hnorm p.1 p.2, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  exact cauchySeq_tendsto_of_complete hc

/-- Some radial sequence converges almost everywhere to measurable boundary data for a
bounded holomorphic disk function. -/
theorem exists_seq_tendsto_ae_radial_of_memHardyInfinity {f : ℂ → ℂ} (hf : MemHardyInfinity f) :
    ∃ r : ℕ → ℝ, (∀ n, r n ∈ Ioo 0 1) ∧ Tendsto r atTop (𝓝 1) ∧
      ∃ g : ℝ → ℂ, Measurable g ∧ (∀ t ∉ Ioc (0 : ℝ) (2 * π), g t = 0) ∧
        (∀ᵐ t ∂normalizedAngularMeasure, ‖g t‖ ≤ (diskSupGauge f).toReal) ∧
        ∀ᵐ t ∂normalizedAngularMeasure,
          Tendsto (fun n ↦ f ((r n : ℂ) * unitCirclePoint t)) atTop (𝓝 (g t)) := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  obtain ⟨r, hr, hrt, u, hu, G, hG⟩ := exists_tendsto_Lp_radial_of_memHardyInfinity hf
  let g₀ := (Lp.aestronglyMeasurable G).mk G
  let g := (Ioc (0 : ℝ) (2 * π)).indicator g₀
  have hg₀ : Measurable g₀ := (Lp.aestronglyMeasurable G).stronglyMeasurable_mk.measurable
  have hg : Measurable g := hg₀.indicator measurableSet_Ioc
  have hGg : (G : ℝ → ℂ) =ᵐ[normalizedAngularMeasure] g := by
    filter_upwards [(Lp.aestronglyMeasurable G).ae_eq_mk, ae_mem_period_normalizedAngularMeasure]
      with t ht htI
    dsimp only [g]
    rw [indicator_of_mem htI]
    exact ht
  obtain ⟨σ, hσ, hpt⟩ := (tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae
  let F n := fun t ↦ f ((r (σ n) : ℂ) * unitCirclePoint t)
  have hu' : ∀ᵐ t ∂normalizedAngularMeasure, ∀ n : ℕ, (u n : ℝ → ℂ) t = f ((r n : ℂ) *
      unitCirclePoint t) := ae_all_iff.mpr hu
  have hF : ∀ᵐ t ∂normalizedAngularMeasure, Tendsto (fun n ↦ F n t) atTop (𝓝 (g t)) := by
    filter_upwards [hpt, hu', hGg] with t ht hu'' hGt
    rw [hGt] at ht
    exact ht.congr (fun n ↦ hu'' (σ n))
  have hb : ∀ᵐ t ∂normalizedAngularMeasure, ‖g t‖ ≤ (diskSupGauge f).toReal := by
    filter_upwards [hF] with t ht
    exact le_of_tendsto_of_tendsto (continuous_norm.continuousAt.tendsto.comp ht)
      tendsto_const_nhds (.of_forall fun n ↦ (continuous_radial_and_norm_le hf (hr (σ n))).2 t)
  exact ⟨r ∘ σ, fun n ↦ hr (σ n), hrt.comp hσ.tendsto_atTop,
    g, hg, fun t ht ↦ indicator_of_notMem ht _, hb, hF⟩

end CKMA
