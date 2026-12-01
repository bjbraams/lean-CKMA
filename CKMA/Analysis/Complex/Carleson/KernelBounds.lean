/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Carleson.KernelMeasure
public import Mathlib.MeasureTheory.Function.L2Space

import CKMA.Analysis.Complex.Hardy
import CKMA.Analysis.Complex.Hardy.Nontangential
import CKMA.Analysis.Complex.Hardy.Submean
import Mathlib.Analysis.Complex.MeanValue
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Norm bounds for finite families of Hardy kernels

The reproducing identity identifies kernel evaluations with angular L² inner
products. Carleson embedding gives an upper bound on the kernel Gram matrix,
and normalized deleted Blaschke products give the biorthogonal dual family and
a lower bound.

## Main results

* `CKMA.inner_angularTraceL2_hardyKernel`: the reproducing identity.
* `CKMA.norm_sum_smul_angularTraceL2_hardyKernel_sq_le`: the upper synthesis bound.
* `CKMA.norm_sum_smul_angularTraceL2_hardyKernel_sq_ge`: the lower synthesis bound.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Real

namespace CKMA

local notation "σ" => normalizedAngularMeasure
local notation "D" => complexUnitDisk
local notation "Dclosed" => closedBall (0 : ℂ) 1

/-- The normalized Hardy reproducing kernel on the unit disk. -/
def hardyKernel (a z : ℂ) : ℂ := (↑(√(hardyKernelWeight a)) : ℂ) / (1 - conj a * z)

/-- The normalized kernel is the square-root weight times the Cauchy kernel. -/
theorem hardyKernel_def (a z : ℂ) :
    hardyKernel a z = (↑(√(hardyKernelWeight a)) : ℂ) / (1 - conj a * z) := by
  rw [hardyKernel]

/-- Holomorphy on the closed disk gives Hardy membership for every positive finite exponent. -/
theorem memHardyClass_of_differentiableOn_closedBall {p : ℝ} (hp : 0 < p)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Dclosed) : MemHardyClass p f := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  have hmean (r : ℝ) (hr : 0 ≤ r ∧ r < 1) : hardyRadialMean p f r ≤ (ENNReal.ofReal B) ^ p := by
    have hconstant : (∫⁻ _ : ℝ, (ENNReal.ofReal B) ^ p ∂σ) = (ENNReal.ofReal B) ^ p := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [hardyRadialMean_def, ← hconstant]
    apply lintegral_mono
    intro t
    have hr' : ‖(r : ℂ) * unitCirclePoint t‖ = r := by
      rw [norm_mul, norm_unitCirclePoint, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    have hn : (r : ℂ) * unitCirclePoint t ∈ Dclosed := mem_closedBall_zero_iff.2 (by
      rw [hr']
      exact hr.2.le)
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hB _ hn)) hp.le
  refine ⟨hf.mono ball_subset_closedBall, fun htop ↦ ?_⟩
  have hfin : (hardyGauge p f) ^ p ≤ (ENNReal.ofReal B) ^ p := by
    rw [hardyGauge_rpow hp]
    exact iSup_le fun r ↦ iSup_le fun hr ↦ hmean r hr
  rw [htop, ENNReal.top_rpow_of_pos hp] at hfin
  exact (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
    (top_le_iff.1 hfin)

/-- Continuity on the closed disk gives a square-integrable angular restriction. -/
theorem memLp_angularTrace {f : ℂ → ℂ} (hf : ContinuousOn f Dclosed) :
    MemLp (fun t ↦ f (unitCirclePoint t)) 2 σ := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
  have hmem (t : ℝ) : unitCirclePoint t ∈ Dclosed :=
    mem_closedBall_zero_iff.2 (norm_unitCirclePoint t).le
  have hc : Continuous (fun t ↦ f (unitCirclePoint t)) :=
    hf.comp_continuous (by unfold unitCirclePoint; fun_prop) hmem
  exact (memLp_top_of_bound hc.aestronglyMeasurable B
    (ae_of_all _ fun t ↦ hB _ (hmem t))).mono_exponent le_top

/-- The L² class on the normalized angular period given by a continuous disk function. -/
def angularTraceL2 (f : ℂ → ℂ) (hf : ContinuousOn f Dclosed) : Lp ℂ 2 σ :=
  (memLp_angularTrace hf).toLp (fun t ↦ f (unitCirclePoint t))

/-- The angular trace is the L² class of the restriction to the unit circle. -/
theorem angularTraceL2_def (f : ℂ → ℂ) (hf : ContinuousOn f Dclosed) :
    angularTraceL2 f hf = (memLp_angularTrace hf).toLp (fun t ↦ f (unitCirclePoint t)) := by
  rw [angularTraceL2]

/-- The angular trace class is represented by the restriction to the unit circle. -/
theorem coeFn_angularTraceL2 {f : ℂ → ℂ} (hf : ContinuousOn f Dclosed) :
    (angularTraceL2 f hf : ℝ → ℂ) =ᵐ[σ] fun t ↦ f (unitCirclePoint t) :=
  (memLp_angularTrace hf).coeFn_toLp

/-- The radial boundary limits of a continuous closed-disk function agree with its angular
restriction. -/
private theorem tendsto_radial_of_continuousOn_closedBall {f : ℂ → ℂ}
    (hf : ContinuousOn f Dclosed) (t : ℝ) :
    Tendsto (fun r : ℝ ↦ f ((r : ℂ) * unitCirclePoint t)) (𝓝[<] 1) (𝓝 (f (unitCirclePoint t))) := by
  have hmem : unitCirclePoint t ∈ Dclosed :=
    mem_closedBall_zero_iff.2 (norm_unitCirclePoint t).le
  refine (hf _ hmem).tendsto.comp ?_
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : Continuous (fun r : ℝ ↦ (r : ℂ) * unitCirclePoint t) :=
      continuous_ofReal.mul continuous_const
    simpa only [ofReal_one, one_mul] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  apply mem_closedBall_zero_iff.2
  rw [norm_mul, norm_unitCirclePoint, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
  exact hr.2.le

/-- The squared Hardy gauge of a function holomorphic on the closed disk is the squared norm
of its angular restriction. -/
theorem hardyGauge_two_sq_eq_ofReal_norm_angularTraceL2 {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Dclosed) :
    (hardyGauge 2 f) ^ (2 : ℝ) = ENNReal.ofReal ‖angularTraceL2 f hf.continuousOn‖ ^ 2 := by
  obtain ⟨g, _, _, hnt, hGauge, _⟩ :=
    hardy_boundary_realization (show (0 : ℝ) < 2 by norm_num)
      (memHardyClass_of_differentiableOn_closedBall (by norm_num : (0 : ℝ) < 2) hf)
  have heq : g =ᵐ[σ] fun t ↦ f (unitCirclePoint t) := hnt.mono fun t ht ↦
    tendsto_nhds_unique ht.radial (tendsto_radial_of_continuousOn_closedBall hf.continuousOn t)
  have hN : eLpNorm (fun t ↦ f (unitCirclePoint t)) 2 σ =
      ENNReal.ofReal ‖angularTraceL2 f hf.continuousOn‖ := by
    rw [← Lp.edist_toLp_zero _ (memLp_angularTrace hf.continuousOn)]
    simp only [edist_zero_right, ofReal_norm]
    rfl
  have hG : hardyGauge 2 f = eLpNorm g 2 σ := by
    simpa only [ENNReal.ofReal_ofNat] using hGauge
  have hE : eLpNorm g 2 σ = eLpNorm (fun t ↦ f (unitCirclePoint t)) 2 σ :=
    eLpNorm_congr_ae heq
  simpa only [ENNReal.rpow_two] using
    congrArg (fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)) ((hG.trans hE).trans hN)

/-- The normalized Hardy kernel is holomorphic throughout the closed disk. -/
theorem differentiableOn_hardyKernel {a : ℂ} (ha : a ∈ D) :
    DifferentiableOn ℂ (hardyKernel a) Dclosed := by
  have hnum : DifferentiableOn ℂ (fun _ : ℂ ↦ (↑(√(hardyKernelWeight a)) : ℂ)) Dclosed :=
    differentiableOn_const _
  have hden : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - conj a * z) Dclosed := by fun_prop
  exact hnum.div hden fun z hz ↦
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.1 hz) (mem_ball_zero_iff.1 ha)

/-- Conjugating the boundary kernel gives the Cauchy mean-value factor times its normalized
weight. -/
private theorem conj_hardyKernel_unitCirclePoint (a : ℂ) (t : ℝ) :
    conj (hardyKernel a (unitCirclePoint t)) =
      (↑(√(hardyKernelWeight a)) : ℂ) * (unitCirclePoint t / (unitCirclePoint t - a)) := by
  let u := unitCirclePoint t
  have hu : ‖u‖ = 1 := norm_unitCirclePoint t
  have hun : u ≠ 0 := norm_pos_iff.1 (hu ▸ one_pos)
  have H : (conj (1 - conj a * u)) * u = u - a := by
    have hunit : conj u * u = 1 := by
      rw [mul_comm, Complex.mul_conj, normSq_eq_norm_sq, hu, one_pow, ofReal_one]
    rw [map_sub, map_one, map_mul, conj_conj, sub_mul, one_mul, mul_assoc, hunit, mul_one]
  have hquot : u / ((conj (1 - conj a * u)) * u) = 1 / conj (1 - conj a * u) := by
    calc
      _ = (1 * u) / (conj (1 - conj a * u) * u) := by rw [one_mul]
      _ = _ := mul_div_mul_right _ _ hun
  change conj (hardyKernel a u) = (↑(√(hardyKernelWeight a)) : ℂ) * (u / (u - a))
  rw [← H, hardyKernel, map_div₀, conj_ofReal, hquot]
  simp only [div_eq_mul_inv, one_mul]

/-- The angular version of the Cauchy mean-value formula. -/
private theorem integral_unitCirclePoint_div_sub_mul_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Dclosed) {a : ℂ} (ha : a ∈ D) :
    ∫ t, (unitCirclePoint t / (unitCirclePoint t - a)) * f (unitCirclePoint t) ∂σ = f a := by
  have hd : DiffContOnCl ℂ f (ball (0 : ℂ) |(1 : ℝ)|) := by
    rw [abs_one]
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball _ one_ne_zero]
  have h := hd.circleAverage_smul_div (by simpa only [abs_one] using ha)
  rw [integral_normalizedAngularMeasure, ← h]
  simp only [Real.circleAverage_def, circleMap, unitCirclePoint_def, zero_add, ofReal_one,
    one_mul, sub_zero, smul_eq_mul]

/-- The inner product of a normalized Hardy kernel and a holomorphic angular restriction
evaluates the function at the kernel point, with the square-root kernel weight. -/
theorem inner_angularTraceL2_hardyKernel {a : ℂ} (ha : a ∈ D) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Dclosed) :
    ⟪angularTraceL2 (hardyKernel a) (differentiableOn_hardyKernel ha).continuousOn,
      angularTraceL2 f hf.continuousOn⟫_ℂ = (↑(√(hardyKernelWeight a)) : ℂ) * f a := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ t, conj (hardyKernel a (unitCirclePoint t)) * f (unitCirclePoint t) ∂σ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [coeFn_angularTraceL2 (differentiableOn_hardyKernel ha).continuousOn,
        coeFn_angularTraceL2 hf.continuousOn] with t h₁ h₂
      rw [h₁, h₂]
      simp only [RCLike.inner_apply]
      exact mul_comm _ _
    _ = _ := by
      simp only [conj_hardyKernel_unitCirclePoint a, mul_assoc]
      rw [integral_const_mul, integral_unitCirclePoint_div_sub_mul_eq hf ha]

/-- Cancel the square root of the common nonnegative factor in a Cauchy–Schwarz estimate. -/
private theorem le_of_le_sqrt_mul_sqrt_self {x T : ℝ} (hx : 0 ≤ x) (hT : 0 ≤ T)
    (h : x ≤ √T * √x) : x ≤ T := by
  rcases hx.eq_or_lt with h0 | hp
  · rw [← h0]
    exact hT
  have hs := pow_le_pow_left₀ hx h 2
  rw [mul_pow, Real.sq_sqrt hT, Real.sq_sqrt hx, pow_two] at hs
  exact le_of_mul_le_mul_right hs hp

section Inner

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The sum of the coefficient products is bounded by the product of their square norms. -/
private theorem norm_sum_conj_mul_le_sqrt_sum_sq_mul_sqrt_sum_sq (a b : ι → ℂ) :
    ‖∑ i, conj (a i) * b i‖ ≤ (√(∑ i, ‖a i‖ ^ 2)) * (√(∑ i, ‖b i‖ ^ 2)) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_conj]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- A Bessel estimate at a linear combination of vectors bounds the squared norm of that
combination by the squared norm of its coefficients. -/
theorem norm_sum_smul_sq_le_of_inner_bound (v : ι → H) (c : ι → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∑ i, ‖⟪v i, ∑ j, c j • v j⟫_ℂ‖ ^ 2 ≤ A * ‖∑ j, c j • v j‖ ^ 2) :
    ‖∑ i, c i • v i‖ ^ 2 ≤ A * ∑ i, ‖c i‖ ^ 2 := by
  let x : H := ∑ i, c i • v i
  let q : ℝ := ∑ i, ‖c i‖ ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hx : ‖x‖ ^ 2 = ‖∑ i, conj (c i) * ⟪v i, x⟫_ℂ‖ := by
    have H : ⟪x, x⟫_ℂ = ∑ i, conj (c i) * ⟪v i, x⟫_ℂ := by
      conv_lhs => lhs; dsimp only [x]
      simp only [sum_inner, inner_smul_left]
    rw [← H, inner_self_eq_norm_sq_to_K, norm_pow]
    have hn : ‖(‖x‖ : ℂ)‖ = ‖x‖ := by simp
    change ‖x‖ ^ 2 = ‖(‖x‖ : ℂ)‖ ^ 2
    rw [hn]
  change ‖x‖ ^ 2 ≤ A * q
  apply le_of_le_sqrt_mul_sqrt_self (sq_nonneg _) (mul_nonneg hA hq)
  calc
    ‖x‖ ^ 2 ≤ √q * √(∑ i, ‖⟪v i, x⟫_ℂ‖ ^ 2) := by
      rw [hx]
      exact norm_sum_conj_mul_le_sqrt_sum_sq_mul_sqrt_sum_sq c (fun i ↦ ⟪v i, x⟫_ℂ)
    _ ≤ √q * √(A * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hA, Real.sqrt_mul hA]
      ring

/-- A bound for the synthesis of a family of vectors also bounds the sum of squared inner
products with the family. -/
theorem sum_norm_inner_sq_le_of_norm_sum_smul_sq_le (v : ι → H) {A : ℝ} (hA : 0 ≤ A)
    (hv : ∀ c : ι → ℂ, ‖∑ i, c i • v i‖ ^ 2 ≤ A * ∑ i, ‖c i‖ ^ 2)
    (x : H) :
    ∑ i, ‖⟪v i, x⟫_ℂ‖ ^ 2 ≤ A * ‖x‖ ^ 2 := by
  let c (i : ι) := ⟪v i, x⟫_ℂ
  let y : H := ∑ i, c i • v i
  let q := ∑ i, ‖c i‖ ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum : ⟪y, x⟫_ℂ = (q : ℂ) := by
    simp only [y, q, sum_inner, inner_smul_left, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    change conj (c i) * c i = ↑(‖c i‖ ^ 2)
    rw [← normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
  have hnorm : q ≤ ‖y‖ * ‖x‖ := by
    have H := norm_inner_le_norm (𝕜 := ℂ) y x
    rwa [hsum, norm_real, Real.norm_eq_abs, abs_of_nonneg hq] at H
  have hy : ‖y‖ ≤ √(A * q) := Real.le_sqrt_of_sq_le (hv c)
  change q ≤ A * ‖x‖ ^ 2
  apply le_of_le_sqrt_mul_sqrt_self hq (by positivity)
  calc
    q ≤ √(A * q) * ‖x‖ := hnorm.trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
    _ = _ := by
      rw [Real.sqrt_mul hA, Real.sqrt_mul hA, Real.sqrt_sq (norm_nonneg _)]
      ring

end Inner

/-- Finite linear combinations of angular restrictions agree with the angular restrictions
of the corresponding combinations. -/
theorem angularTraceL2_sum_mul {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ)
    (hf : ∀ i, ContinuousOn (f i) Dclosed) (c : ι → ℂ)
    (hc : ContinuousOn (fun z ↦ ∑ i, c i * f i z) Dclosed) :
    angularTraceL2 (fun z ↦ ∑ i, c i * f i z) hc = ∑ i, c i • angularTraceL2 (f i) (hf i) := by
  let v (i : ι) := angularTraceL2 (f i) (hf i)
  apply Lp.ext
  have ha : ∀ᵐ t ∂σ, ∀ i : ι, (v i : ℝ → ℂ) t = f i (unitCirclePoint t) :=
    ae_all_iff.2 fun i ↦ coeFn_angularTraceL2 (hf i)
  have hc' : ∀ᵐ t ∂σ, ∀ i : ι, ((c i • v i : Lp ℂ 2 σ) : ℝ → ℂ) t = c i * (v i : ℝ → ℂ) t :=
    ae_all_iff.2 fun i ↦ Lp.coeFn_smul (c i) (v i)
  filter_upwards [coeFn_angularTraceL2 hc, ha, hc',
    Lp.coeFn_finsetSum Finset.univ (fun i ↦ c i • v i)] with t ht ht₁ ht₂ ht₃
  rw [ht, ht₃, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [ht₂ i, ht₁ i]

/-- Holomorphy on the closed disk is preserved by finite linear combinations. -/
theorem differentiableOn_finsetSum_mul_disk {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ)
    (hf : ∀ i, DifferentiableOn ℂ (f i) Dclosed) (c : ι → ℂ) :
    DifferentiableOn ℂ (fun z ↦ ∑ i, c i * f i z) Dclosed := by
  have hd : DifferentiableOn ℂ (∑ i, fun z ↦ c i * f i z) Dclosed :=
    DifferentiableOn.sum (fun i _ ↦ (differentiableOn_const (c i)).mul (hf i))
  have heq : (∑ i, fun z ↦ c i * f i z) = (fun z ↦ ∑ i, c i * f i z) := by
    funext z
    exact Finset.sum_apply z _ _
  rwa [← heq]

/-- The squared inner product with a normalized kernel is the squared evaluation multiplied
by the kernel weight. -/
private theorem norm_inner_angularTraceL2_hardyKernel_sq {a : ℂ} (ha : a ∈ D)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Dclosed) :
    ‖⟪angularTraceL2 (hardyKernel a) (differentiableOn_hardyKernel ha).continuousOn,
      angularTraceL2 f hf.continuousOn⟫_ℂ‖ ^ 2 = hardyKernelWeight a * ‖f a‖ ^ 2 := by
  rw [inner_angularTraceL2_hardyKernel ha hf, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hardyKernelWeight_pos ha).le]

/-- The Hardy embedding inequality for the weighted nodes bounds the squared inner products
of their kernels with any holomorphic angular restriction. -/
private theorem sum_norm_inner_angularTraceL2_hardyKernel_sq_le {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (ha : ∀ i, a i ∈ D) {C : ℝ} (hC : 0 ≤ C)
    (hEmb : ∀ f : ℂ → ℂ, MemHardyClass 2 f →
      (∫⁻ z, (ENNReal.ofReal ‖f z‖) ^ (2 : ℝ) ∂hardyKernelMeasure a) ≤
        ENNReal.ofReal C * (hardyGauge 2 f) ^ (2 : ℝ))
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Dclosed) :
    (∑ i, ‖⟪angularTraceL2 (hardyKernel (a i)) (differentiableOn_hardyKernel (ha i)).continuousOn,
      angularTraceL2 f hf.continuousOn⟫_ℂ‖ ^ 2) ≤ C * ‖angularTraceL2 f hf.continuousOn‖ ^ 2 := by
  have hp : (0 : ℝ) < 2 := by norm_num
  have h := hEmb f (memHardyClass_of_differentiableOn_closedBall hp hf)
  rw [lintegral_hardyKernelMeasure, hardyGauge_two_sq_eq_ofReal_norm_angularTraceL2 hf] at h
  have hL (i : ι) :
      ENNReal.ofReal (hardyKernelWeight (a i)) * (ENNReal.ofReal ‖f (a i)‖) ^ (2 : ℝ) =
      ENNReal.ofReal (hardyKernelWeight (a i) * ‖f (a i)‖ ^ 2) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2,
      ← ENNReal.ofReal_mul (hardyKernelWeight_pos (ha i)).le]
  simp only [hL] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (f := fun i ↦ hardyKernelWeight (a i) * ‖f (a i)‖ ^ 2)
    (fun i _ ↦ mul_nonneg (hardyKernelWeight_pos (ha i)).le (sq_nonneg _)),
    ← ENNReal.ofReal_pow (norm_nonneg _) 2, ← ENNReal.ofReal_mul hC] at h
  simp only [norm_inner_angularTraceL2_hardyKernel_sq (ha _) hf]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- The embedding bound of the weighted finite measure bounds the squared norm of every
linear combination of its normalized Hardy kernels. -/
theorem norm_sum_smul_angularTraceL2_hardyKernel_sq_le {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (ha : ∀ i, a i ∈ D) {C : ℝ} (hC : 0 ≤ C)
    (hEmb : ∀ f : ℂ → ℂ, MemHardyClass 2 f →
      (∫⁻ z, (ENNReal.ofReal ‖f z‖) ^ (2 : ℝ) ∂hardyKernelMeasure a) ≤
        ENNReal.ofReal C * (hardyGauge 2 f) ^ (2 : ℝ)) (c : ι → ℂ) :
    ‖∑ i, c i • angularTraceL2 (hardyKernel (a i))
        (differentiableOn_hardyKernel (ha i)).continuousOn‖ ^ 2 ≤ C * ∑ i, ‖c i‖ ^ 2 := by
  let k (i : ι) := hardyKernel (a i)
  have hk (i : ι) : DifferentiableOn ℂ (k i) Dclosed := differentiableOn_hardyKernel (ha i)
  let f (z : ℂ) := ∑ i, c i * k i z
  have hf : DifferentiableOn ℂ f Dclosed := differentiableOn_finsetSum_mul_disk k hk c
  have ht := angularTraceL2_sum_mul k (fun i ↦ (hk i).continuousOn) c hf.continuousOn
  have hb := sum_norm_inner_angularTraceL2_hardyKernel_sq_le a ha hC hEmb hf
  rw [ht] at hb
  exact norm_sum_smul_sq_le_of_inner_bound _ c hC hb

/-- Scalar disk automorphism factor used in the finite Blaschke products. -/
private def hardyKernelMobius (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

/-- The finite Blaschke product of the selected disk nodes. -/
private def finiteHardyBlaschke {ι : Type*} (a : ι → ℂ) (S : Finset ι) (z : ℂ) : ℂ :=
  ∏ j ∈ S, hardyKernelMobius (a j) z

/-- A disk factor is holomorphic on the closed disk when its center is an interior point. -/
private theorem differentiableOn_hardyKernelMobius {a : ℂ} (ha : a ∈ D) :
    DifferentiableOn ℂ (hardyKernelMobius a) Dclosed := by
  have hn : DifferentiableOn ℂ (fun z : ℂ ↦ z - a) Dclosed := differentiableOn_id.sub_const _
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - conj a * z) Dclosed := by fun_prop
  exact hn.div hd fun z hz ↦ TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.1 hz) (mem_ball_zero_iff.1 ha)

/-- A finite Blaschke product is holomorphic throughout the closed disk. -/
private theorem differentiableOn_finiteHardyBlaschke {ι : Type*} (a : ι → ℂ)
    (ha : ∀ i, a i ∈ D) (S : Finset ι) :
    DifferentiableOn ℂ (finiteHardyBlaschke a S) Dclosed := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : finiteHardyBlaschke a ∅ = fun _ ↦ 1 := funext fun _ ↦
      Finset.prod_empty
    rw [heq]
    exact differentiableOn_const _
  | insert j S hj ih =>
    have heq : finiteHardyBlaschke a (insert j S) =
        hardyKernelMobius (a j) * finiteHardyBlaschke a S := by
      funext z
      simp only [finiteHardyBlaschke, Finset.prod_insert hj, Pi.mul_apply]
    rw [heq]
    exact (differentiableOn_hardyKernelMobius (ha j)).mul ih

/-- A finite Blaschke product has modulus one on the unit circle. -/
private theorem norm_finiteHardyBlaschke_unitCirclePoint {ι : Type*} (a : ι → ℂ)
    (ha : ∀ i, a i ∈ D) (S : Finset ι) (t : ℝ) :
    ‖finiteHardyBlaschke a S (unitCirclePoint t)‖ = 1 := by
  have hnorm (j : ι) : ‖hardyKernelMobius (a j) (unitCirclePoint t)‖ = 1 := by
    have h := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (unitCirclePoint t) (a j)
    simp only [norm_unitCirclePoint, one_pow, sub_self, zero_mul] at h
    have heq : ‖unitCirclePoint t - a j‖ = ‖1 - conj (a j) * unitCirclePoint t‖ := by
      have h₂ := (sub_eq_zero.1 h).symm
      exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h₂.le)
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h₂.ge)
    rw [hardyKernelMobius, norm_div, heq, div_self]
    exact norm_ne_zero_iff.2
      (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (norm_unitCirclePoint t).le
        (mem_ball_zero_iff.1 (ha j)))
  simp only [finiteHardyBlaschke, norm_prod, hnorm, Finset.prod_const_one]

section Dual

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Blaschke product with its own node removed normalizes a dual Hardy kernel. -/
private def hardyDualKernel (a : ι → ℂ) (i : ι) (z : ℂ) : ℂ :=
  finiteHardyBlaschke a (Finset.univ.erase i) z /
    finiteHardyBlaschke a (Finset.univ.erase i) (a i) * hardyKernel (a i) z

/-- The values of the deleted product are bounded below by the finite separation product
at the corresponding node. -/
private theorem norm_deletedHardyBlaschke_ge {a : ι → ℂ} {δ : ℝ}
    (hsep : ∀ i, δ ≤ ∏ j ∈ Finset.univ.erase i, pseudohyperbolicDistance (a i) (a j)) (i : ι) :
    δ ≤ ‖finiteHardyBlaschke a (Finset.univ.erase i) (a i)‖ := by
  simpa only [finiteHardyBlaschke, norm_prod, hardyKernelMobius, pseudohyperbolicDistance_def]
    using hsep i

/-- The dual kernel is holomorphic on the closed disk. -/
private theorem differentiableOn_hardyDualKernel {a : ι → ℂ} (ha : ∀ i, a i ∈ D) (i : ι) :
    DifferentiableOn ℂ (hardyDualKernel a i) Dclosed :=
  ((differentiableOn_finiteHardyBlaschke a ha _).div_const _).mul
    (differentiableOn_hardyKernel (ha i))

/-- The value of the normalized kernel at its node is the inverse square-root of the
kernel weight. -/
private theorem sqrt_mul_hardyKernel_self {z : ℂ} (hz : z ∈ D) :
    (↑(√(hardyKernelWeight z)) : ℂ) * hardyKernel z z = 1 := by
  have hden : 1 - conj z * z = (↑(hardyKernelWeight z) : ℂ) := by
    rw [mul_comm (conj z), Complex.mul_conj, normSq_eq_norm_sq,
      ← Complex.ofReal_one, ← ofReal_sub, hardyKernelWeight_def]
  rw [hardyKernel, hden, ← mul_div_assoc, ← ofReal_mul, ← pow_two,
    Real.sq_sqrt (hardyKernelWeight_pos hz).le, div_self]
  exact ofReal_ne_zero.2 (hardyKernelWeight_pos hz).ne'

/-- The dual kernels give the Kronecker evaluation values at the finite nodes. -/
private theorem hardyDualKernel_eval {a : ι → ℂ} (ha : ∀ i, a i ∈ D)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i, δ ≤ ∏ j ∈ Finset.univ.erase i, pseudohyperbolicDistance (a i) (a j))
    (i j : ι) : (↑(√(hardyKernelWeight (a j))) : ℂ) * hardyDualKernel a i (a j) =
      if i = j then 1 else 0 := by
  rcases eq_or_ne i j with rfl | hij
  · have hn := norm_pos_iff.1 (hδ.trans_le (norm_deletedHardyBlaschke_ge hsep i))
    rw [hardyDualKernel, div_self hn, one_mul, ite_eq_left rfl]
    exact sqrt_mul_hardyKernel_self (ha i)
  have heq : finiteHardyBlaschke a (Finset.univ.erase i) (a j) = 0 := by
    unfold finiteHardyBlaschke
    apply Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩)
    simp [hardyKernelMobius]
  simp [hardyDualKernel, heq, hij]

/-- On the boundary, a dual kernel is a unimodular factor times the conjugate of the original
kernel divided by the deleted product at its node. -/
private theorem hardyDualKernel_unitCirclePoint {a : ι → ℂ}
    (ha : ∀ i, a i ∈ D) (i : ι) (t : ℝ) :
    hardyDualKernel a i (unitCirclePoint t) =
      ((finiteHardyBlaschke a Finset.univ (unitCirclePoint t)) / unitCirclePoint t) *
        (conj (hardyKernel (a i) (unitCirclePoint t)) /
          finiteHardyBlaschke a (Finset.univ.erase i) (a i)) := by
  let u := unitCirclePoint t
  let z := a i
  have hu : ‖u‖ = 1 := norm_unitCirclePoint t
  have hB : finiteHardyBlaschke a Finset.univ u =
      hardyKernelMobius z u * finiteHardyBlaschke a (Finset.univ.erase i) u :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ hardyKernelMobius (a j) u) (Finset.mem_univ i)).symm
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
  have huz : u - z ≠ 0 := sub_ne_zero.2 fun he ↦ by
    have h : ‖z‖ < 1 := mem_ball_zero_iff.1 (ha i)
    exact (by rw [← he, hu] at h; exact lt_irrefl _ h)
  have hn : 1 - conj z * u ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hu.le
      (mem_ball_zero_iff.1 (ha i))
  have hk : conj (hardyKernel z u) = (↑(√(hardyKernelWeight z)) : ℂ) * (u / (u - z)) :=
    conj_hardyKernel_unitCirclePoint z t
  change hardyDualKernel a i u =
    (finiteHardyBlaschke a Finset.univ u / u) *
      (conj (hardyKernel z u) / finiteHardyBlaschke a (Finset.univ.erase i) z)
  by_cases hBN : finiteHardyBlaschke a (Finset.univ.erase i) z = 0
  · simp [hardyDualKernel, z] at hBN ⊢
    simp [hBN]
  rw [hB, hk]
  change finiteHardyBlaschke a (Finset.univ.erase i) u /
      finiteHardyBlaschke a (Finset.univ.erase i) z *
        ((↑(√(hardyKernelWeight z)) : ℂ) / (1 - conj z * u)) =
    (((u - z) / (1 - conj z * u)) * finiteHardyBlaschke a (Finset.univ.erase i) u / u) *
      (((↑(√(hardyKernelWeight z)) : ℂ) * (u / (u - z))) /
        finiteHardyBlaschke a (Finset.univ.erase i) z)
  field_simp [hu0, huz, hn, hBN]

end Dual

section Lower

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At each angle the sum of dual kernels has the same modulus as an explicitly rescaled
sum of the original kernels. -/
private theorem norm_sum_mul_hardyDualKernel_unitCirclePoint {a : ι → ℂ}
    (ha : ∀ i, a i ∈ D) (c : ι → ℂ) (t : ℝ) :
    ‖∑ i, c i * hardyDualKernel a i (unitCirclePoint t)‖ =
      ‖∑ i, conj (c i / finiteHardyBlaschke a (Finset.univ.erase i) (a i)) *
        hardyKernel (a i) (unitCirclePoint t)‖ := by
  let u := unitCirclePoint t
  let B := finiteHardyBlaschke a Finset.univ u / u
  let d (i : ι) := finiteHardyBlaschke a (Finset.univ.erase i) (a i)
  have hB : ‖B‖ = 1 := by
    dsimp only [B, u]
    rw [norm_div, norm_unitCirclePoint, norm_finiteHardyBlaschke_unitCirclePoint a ha, div_one]
  have hEq : (∑ i, c i * hardyDualKernel a i u) =
      B * conj (∑ i, conj (c i / d i) * hardyKernel (a i) u) := by
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [u, hardyDualKernel_unitCirclePoint ha, map_mul, conj_conj, B, d]
    ring
  change ‖∑ i, c i * hardyDualKernel a i u‖ = ‖∑ i, conj (c i / d i) * hardyKernel (a i) u‖
  rw [hEq, norm_mul, hB, one_mul, norm_conj]

/-- Two continuous angular restrictions with pointwise equal moduli have equal squared L²
norms. -/
private theorem norm_angularTraceL2_sq_eq_of_norm_eq {f g : ℂ → ℂ} (hf : ContinuousOn f Dclosed)
    (hg : ContinuousOn g Dclosed)
    (h : ∀ t, ‖f (unitCirclePoint t)‖ = ‖g (unitCirclePoint t)‖) :
    ‖angularTraceL2 f hf‖ ^ 2 = ‖angularTraceL2 g hg‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [coeFn_angularTraceL2 hf, coeFn_angularTraceL2 hg] with t ht ht'
  simp only [ht, ht', h t]

/-- The upper kernel estimate controls the squared norm of all combinations of the duals,
with the constant enlarged by the inverse squared separation. -/
private theorem norm_sum_smul_angularTraceL2_hardyDualKernel_sq_le {a : ι → ℂ}
    (ha : ∀ i, a i ∈ D) {δ A : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A)
    (hsep : ∀ i, δ ≤ ∏ j ∈ Finset.univ.erase i, pseudohyperbolicDistance (a i) (a j))
    (hupper : ∀ c : ι → ℂ, ‖∑ i, c i • angularTraceL2 (hardyKernel (a i))
        (differentiableOn_hardyKernel (ha i)).continuousOn‖ ^ 2 ≤ A * ∑ i, ‖c i‖ ^ 2)
    (c : ι → ℂ) :
    ‖∑ i, c i • angularTraceL2 (hardyDualKernel a i)
        (differentiableOn_hardyDualKernel ha i).continuousOn‖ ^ 2 ≤
      (A / δ ^ 2) * ∑ i, ‖c i‖ ^ 2 := by
  let e (i : ι) := conj (c i / finiteHardyBlaschke a (Finset.univ.erase i) (a i))
  have hd (i : ι) : DifferentiableOn ℂ (hardyDualKernel a i) Dclosed :=
    differentiableOn_hardyDualKernel ha i
  have hk (i : ι) : DifferentiableOn ℂ (hardyKernel (a i)) Dclosed :=
    differentiableOn_hardyKernel (ha i)
  have hF := differentiableOn_finsetSum_mul_disk (hardyDualKernel a) hd c
  have hG := differentiableOn_finsetSum_mul_disk (fun i ↦ hardyKernel (a i)) hk e
  have hNorm := norm_angularTraceL2_sq_eq_of_norm_eq hF.continuousOn hG.continuousOn
    (norm_sum_mul_hardyDualKernel_unitCirclePoint ha c)
  rw [angularTraceL2_sum_mul _ (fun i ↦ (hd i).continuousOn) _ hF.continuousOn,
    angularTraceL2_sum_mul _ (fun i ↦ (hk i).continuousOn) _ hG.continuousOn] at hNorm
  have he (i : ι) : ‖e i‖ ^ 2 ≤ (δ ^ 2)⁻¹ * ‖c i‖ ^ 2 := by
    dsimp only [e]
    rw [norm_conj, norm_div, div_pow, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hδ)
      (pow_le_pow_left₀ hδ.le (norm_deletedHardyBlaschke_ge hsep i) 2)
  calc
    _ = _ := hNorm
    _ ≤ A * ∑ i, ‖e i‖ ^ 2 := hupper e
    _ ≤ A * ∑ i, (δ ^ 2)⁻¹ * ‖c i‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ he i) hA
    _ = _ := by rw [← Finset.mul_sum, div_eq_mul_inv, mul_assoc]

/-- The normalized Hardy kernels and the dual evaluations are biorthogonal. -/
private theorem inner_angularTraceL2_hardyDualKernel_hardyKernel {a : ι → ℂ}
    (ha : ∀ i, a i ∈ D) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i, δ ≤ ∏ j ∈ Finset.univ.erase i, pseudohyperbolicDistance (a i) (a j))
    (i j : ι) :
    ⟪angularTraceL2 (hardyDualKernel a i) (differentiableOn_hardyDualKernel ha i).continuousOn,
      angularTraceL2 (hardyKernel (a j)) (differentiableOn_hardyKernel (ha j)).continuousOn⟫_ℂ =
      if i = j then 1 else 0 := by
  rw [← inner_conj_symm, inner_angularTraceL2_hardyKernel (ha j)
    (differentiableOn_hardyDualKernel ha i), hardyDualKernel_eval ha hδ hsep i j]
  split_ifs <;> simp

/-- Finite separation and an upper kernel bound imply the corresponding lower kernel bound. -/
theorem norm_sum_smul_angularTraceL2_hardyKernel_sq_ge {a : ι → ℂ}
    (ha : ∀ i, a i ∈ D) {δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A)
    (hsep : ∀ i, δ ≤ ∏ j ∈ Finset.univ.erase i, pseudohyperbolicDistance (a i) (a j))
    (hupper : ∀ c : ι → ℂ, ‖∑ i, c i • angularTraceL2 (hardyKernel (a i))
        (differentiableOn_hardyKernel (ha i)).continuousOn‖ ^ 2 ≤ A * ∑ i, ‖c i‖ ^ 2)
    (c : ι → ℂ) :
    (δ ^ 2 / A) * ∑ i, ‖c i‖ ^ 2 ≤
      ‖∑ i, c i • angularTraceL2 (hardyKernel (a i))
        (differentiableOn_hardyKernel (ha i)).continuousOn‖ ^ 2 := by
  let k (i : ι) := angularTraceL2 (hardyKernel (a i))
    (differentiableOn_hardyKernel (ha i)).continuousOn
  let d (i : ι) := angularTraceL2 (hardyDualKernel a i)
    (differentiableOn_hardyDualKernel ha i).continuousOn
  let x : Lp ℂ 2 σ := ∑ i, c i • k i
  have hinner (i : ι) : ⟪d i, x⟫_ℂ = c i := by
    dsimp only [x]
    simp only [inner_sum, inner_smul_right]
    have h (j : ι) : ⟪d i, k j⟫_ℂ = if i = j then 1 else 0 :=
      inner_angularTraceL2_hardyDualKernel_hardyKernel ha hδ hsep i j
    simp_rw [h, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  have h := sum_norm_inner_sq_le_of_norm_sum_smul_sq_le d (by positivity : 0 ≤ A / δ ^ 2)
    (norm_sum_smul_angularTraceL2_hardyDualKernel_sq_le ha hδ hA.le hsep hupper) x
  simp only [hinner] at h
  have hS := mul_le_mul_of_nonneg_right h (sq_nonneg δ)
  rw [mul_right_comm, div_mul_cancel₀ _ (sq_pos_of_pos hδ).ne'] at hS
  change (δ ^ 2 / A) * ∑ i, ‖c i‖ ^ 2 ≤ ‖x‖ ^ 2
  calc
    _ = ((∑ i, ‖c i‖ ^ 2) * δ ^ 2) / A := by ring
    _ ≤ _ := (div_le_iff₀ hA).2 (by simpa only [mul_comm A] using hS)

end Lower

end CKMA
