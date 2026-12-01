/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Bergman.Monomial

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Absolute Bergman kernel bounds on weighted disks

The absolute Bergman kernel is the squared modulus of a holomorphic binomial
kernel. Integration expands its weighted square norm into the sum of its Taylor
coefficients squared times the monomial square norms. A telescoping product
bounds the ratio to the coefficients of the binomial series of the target radial
weight. Incorporating that weight into the measure gives the estimates for
Schur's test.

Source: GAPS 42.52.
-/

public noncomputable section

open Complex Filter Function Set Metric MeasureTheory
open scoped Topology ComplexConjugate ENNReal

namespace CKMA

/-- The coefficient of the binomial series with a positive parameter is positive. -/
theorem multichoose_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < Ring.multichoose a n := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  exact (pos_of_mul_pos_right (h.symm ▸ ascPochhammer_pos n a ha) (by positivity))

/-- The successive ratio of the coefficients of the binomial series. -/
theorem multichoose_succ (a : ℝ) (n : ℕ) :
    Ring.multichoose a (n + 1) = Ring.multichoose a n * ((a + n) / (n + 1)) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a (n + 1)
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval,
    ascPochhammer_succ_eval, ← Polynomial.ascPochhammer_smeval_eq_eval,
    ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, nsmul_eq_mul, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ] at h
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [← mul_div_assoc]
  apply (eq_div_iff_mul_eq hn').2
  apply (mul_right_inj' hn).1
  linear_combination h

/-- The complex binomial series with real coefficients. -/
theorem hasSum_multichoose_mul_pow_complex (a : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ Complex.ofReal (Ring.multichoose a n) * z ^ n) ((1 - z) ^ (-(a : ℂ))) := by
  have hmem : z ∈ eball (0 : ℂ) (1 : ℝ≥0∞) := by
    simpa only [mem_eball, eDist_eq_eNorm_sub, sub_zero, ← ENNReal.coe_one, eNorm_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one] using hz
  have h := (one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (a : ℂ)).hasSum hmem
  have hmap (n : ℕ) : Complex.ofReal (Ring.multichoose a n) = Ring.multichoose (↑a) n :=
    Ring.map_multichoose Complex.ofRealHom a n
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq,
    ← Ring.multichoose_eq, ← hmap,
    smul_eq_mul, zero_add, one_div, cpow_neg] using h

/-- The real binomial series evaluated at a point of absolute value less than one. -/
theorem hasSum_multichoose_mul_pow_real (a : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ Ring.multichoose a n * r ^ n) ((1 - r) ^ (-a)) := by
  have hmem : r ∈ eball (0 : ℝ) (1 : ℝ≥0∞) := by
    simpa only [mem_eball, eDist_eq_eNorm_sub, sub_zero, ← ENNReal.coe_one, eNorm_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs] using hr
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum hmem
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, ← Ring.multichoose_eq, smul_eq_mul,
    zero_add, one_div, Real.rpow_neg (by linarith [(abs_lt.mp hr).2] : 0 ≤ 1 - r)] using h

/-- Comparison of one factor in the coefficient ratio with a telescoping exponential. -/
private theorem one_add_sq_div_mul_le_exp {a b d : ℝ} (hb : 1 ≤ b) (hd : 0 < d)
    (hd1 : d ≤ 1) (n : ℕ) :
    1 + (a - d) ^ 2 / (((n : ℝ) + b) * ((n : ℝ) + d)) ≤
      Real.exp ((2 * (a - d) ^ 2 / d) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
  let M : ℝ := 2 * (a - d) ^ 2 / d
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hle : d * (((n : ℝ) + 1) * ((n : ℝ) + 2)) / 2 ≤
      ((n : ℝ) + b) * ((n : ℝ) + d) := calc
    _ = (d * ((n : ℝ) + 1)) * (((n : ℝ) + 2) / 2) := by ring
    _ ≤ ((n : ℝ) + d) * ((n : ℝ) + b) := by
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · nlinarith [mul_nonneg hn (sub_nonneg.mpr hd1)]
      · linarith
    _ = _ := mul_comm _ _
  have hh : (a - d) ^ 2 / (((n : ℝ) + b) * ((n : ℝ) + d)) ≤
      M / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    rw [show M / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
      (a - d) ^ 2 / (d * (((n : ℝ) + 1) * ((n : ℝ) + 2)) / 2) by
        dsimp only [M]
        field_simp]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hle
  linarith [Real.add_one_le_exp (M / (((n : ℝ) + 1) * ((n : ℝ) + 2)))]

/-- The ratio of square binomial coefficients to the product with the same total parameter
has uniformly bounded partial products. -/
theorem exists_multichoose_sq_le {a b d : ℝ} (hb : 1 ≤ b)
    (hd : 0 < d) (hd1 : d ≤ 1) (havg : a + a = b + d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      Ring.multichoose a n ^ 2 ≤ C * (Ring.multichoose b n * Ring.multichoose d n) := by
  let R : ℕ → ℝ := fun n ↦ Ring.multichoose a n ^ 2 /
    (Ring.multichoose b n * Ring.multichoose d n)
  let M : ℝ := 2 * (a - d) ^ 2 / d
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hR n : R (n + 1) =
      R n * (1 + (a - d) ^ 2 / (((n : ℝ) + b) * ((n : ℝ) + d))) := by
    have hb' : 0 < b := lt_of_lt_of_le zero_lt_one hb
    have hbn := (multichoose_pos hb' n).ne'
    have hdn := (multichoose_pos hd n).ne'
    have hx : (n : ℝ) + b ≠ 0 := by positivity
    have hy : (n : ℝ) + d ≠ 0 := by positivity
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [R]
    rw [multichoose_succ a n, multichoose_succ b n, multichoose_succ d n]
    field_simp
    rw [show b = 2 * a - d by linarith]
    ring
  have hbound n : R n ≤ Real.exp (M * (1 - ((n : ℝ) + 1)⁻¹)) := by
    induction n with
    | zero => simp [R]
    | succ n ih =>
      rw [hR]
      have hb' : 0 < b := lt_of_lt_of_le zero_lt_one hb
      have hR0 : 0 ≤ R n := div_nonneg (sq_nonneg _)
        (mul_nonneg (multichoose_pos hb' n).le (multichoose_pos hd n).le)
      have hfactor : 1 + (a - d) ^ 2 / (((n : ℝ) + b) * ((n : ℝ) + d)) ≤
          Real.exp (M / (((n : ℝ) + 1) * ((n : ℝ) + 2))) :=
        one_add_sq_div_mul_le_exp hb hd hd1 n
      refine (mul_le_mul ih hfactor (by positivity) (Real.exp_nonneg _)).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      push_cast
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn' : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      have hn'' : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
  refine ⟨Real.exp M, Real.exp_pos _, fun n ↦ ?_⟩
  have hb' : 0 < b := lt_of_lt_of_le zero_lt_one hb
  refine (div_le_iff₀ (mul_pos (multichoose_pos hb' n) (multichoose_pos hd n))).mp ?_
  refine (hbound n).trans (Real.exp_le_exp.mpr ?_)
  exact mul_le_of_le_one_right hM (sub_le_self _ (by positivity))
/-- The normalized Bergman measure is a probability measure for an integrable weight. -/
theorem isProbabilityMeasure_bergmanMeasure {α : ℝ} (hα : -1 < α) :
    IsProbabilityMeasure (bergmanMeasure α) := by
  have hbase : Real.Gamma (α + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h := integral_norm_monomial_sq hα 0
  simp only [pow_zero, norm_one, one_pow, Nat.cast_zero, zero_add, Nat.factorial_zero,
    Nat.cast_one, mul_one, div_self hbase, integral_const, smul_eq_mul, Measure.real_def] at h
  have hfin : bergmanMeasure α univ ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at h
    exact zero_ne_one h
  exact ⟨by rw [← ENNReal.ofReal_toReal hfin, h, ENNReal.ofReal_one]⟩

/-- The weighted disk measure gives almost every point norm less than one. -/
theorem ae_norm_lt_one_bergmanMeasure (α : ℝ) : ∀ᵐ w ∂bergmanMeasure α, ‖w‖ < 1 := by
  rw [ae_iff]
  simpa only [not_lt] using bergmanMeasure_compl_ball α

/-- Principal complex powers with fixed exponent are Borel measurable. -/
theorem measurable_cpow_const (a : ℂ) : Measurable (fun z : ℂ ↦ z ^ a) := by
  simp only [Complex.cpow_def]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (continuous_exp.measurable.comp (Complex.measurable_log.mul_const a))

/-- The binomial kernel in the variable `w` is holomorphic on the unit disk. -/
theorem differentiableOn_one_sub_const_mul_cpow {c : ℂ} (hc : ‖c‖ ≤ 1) (a : ℂ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ (1 - c * w) ^ a) (ball 0 1) := by
  have hlin : Differentiable ℂ (fun w : ℂ ↦ 1 - c * w) := by fun_prop
  refine hlin.differentiableOn.cpow_const (fun w hw ↦ ?_)
  have hw' := mem_ball_zero_iff.mp hw
  have h : ‖c * w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg w) hc).trans_lt hw'
  simpa only [norm_neg, sub_eq_add_neg] using
    (mem_slitPlane_of_norm_lt_one (z := -(c * w)) (by rwa [norm_neg]))

/-- The Taylor coefficients of the complex binomial kernel after linear rescaling. -/
theorem taylorCoefficient_one_sub_const_mul_cpow (a : ℝ) (c : ℂ) (n : ℕ) :
    taylorCoefficient (fun w : ℂ ↦ (1 - c * w) ^ (-(a : ℂ))) n =
      Complex.ofReal (Ring.multichoose a n) * c ^ n := by
  let u : ℂ →L[ℂ] ℂ := c • ContinuousLinearMap.id ℂ ℂ
  have hu : u 0 = 0 := map_zero u
  have hup (w : ℂ) : u w = c * w := rfl
  have h := (one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (a : ℂ)).hasFPowerSeriesAt
  rw [← hu] at h
  have hcomp := h.compContinuousLinearMap
  have hf : HasFPowerSeriesAt
      (fun w : ℂ ↦ (1 - c * w) ^ (-(a : ℂ)))
      ((FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ Ring.choose ((a : ℂ) + n - 1) n)).compContinuousLinearMap u) 0 := by
    simpa only [Function.comp_def, one_div, cpow_neg, hup] using hcomp
  have heq := hf.eq_formalMultilinearSeries hf.analyticAt.hasFPowerSeriesAt
  have hn := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p n (fun _ ↦ 1)) heq
  have hmap : Complex.ofReal (Ring.multichoose a n) = Ring.multichoose (↑a) n :=
    Ring.map_multichoose Complex.ofRealHom a n
  simpa only [FormalMultilinearSeries.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_def, hup, mul_one,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_pow,
    ← Ring.multichoose_eq, ← hmap, taylorCoefficient_def,
    div_eq_mul_inv, mul_comm ((n.factorial : ℂ)⁻¹)] using hn.symm

/-- The binomial kernel of parameter `a > 0` is bounded on the disk when the rescaling
parameter has norm less than one. -/
theorem norm_one_sub_const_mul_cpow_le {a : ℝ} (ha : 0 < a) {c w : ℂ}
    (hc : ‖c‖ < 1) (hw : ‖w‖ < 1) :
    ‖(1 - c * w) ^ (-(a : ℂ))‖ ≤ (1 - ‖c‖) ^ (-a) := by
  have hx : ‖c * w‖ ≤ ‖c‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg c) hw.le
  have hh : 1 - ‖c‖ ≤ ‖1 - c * w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (c * w)
    rw [norm_one] at h
    linarith
  rw [← ofReal_neg, norm_cpow_real]
  exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hc) hh (by linarith)

/-- Bounded holomorphic binomial kernels are square-integrable for the weighted disk measure. -/
theorem memLp_binomialKernel {α : ℝ} (hα : -1 < α) {a : ℝ} (ha : 0 < a)
    {c : ℂ} (hc : ‖c‖ < 1) :
    MemLp (fun w : ℂ ↦ (1 - c * w) ^ (-(a : ℂ))) 2 (bergmanMeasure α) := by
  let _ : IsProbabilityMeasure (bergmanMeasure α) := isProbabilityMeasure_bergmanMeasure hα
  have hlin : Measurable (fun w : ℂ ↦ 1 - c * w) := by fun_prop
  have hm := (measurable_cpow_const (-(a : ℂ))).comp hlin
  apply MemLp.mono_exponent
    (memLp_top_of_bound hm.stronglyMeasurable.aestronglyMeasurable ((1 - ‖c‖) ^ (-a)) ?_) le_top
  filter_upwards [ae_norm_lt_one_bergmanMeasure α] with w hw
  exact norm_one_sub_const_mul_cpow_le ha hc hw

/-- Integrating the square of the binomial kernel multiplies its squared Taylor coefficients by
the corresponding monomial norms. -/
theorem hasSum_integral_normSq_binomialKernel {α : ℝ} (hα : -1 < α) {a : ℝ}
    (ha : 0 < a) {c : ℂ} (hc : ‖c‖ < 1) :
    HasSum (fun n : ℕ ↦ Ring.multichoose a n ^ 2 * ‖c‖ ^ (2 * n) * bergmanMonomialNormSq α n)
      (∫ w : ℂ, ‖(1 - c * w) ^ (-(a : ℂ))‖ ^ 2 ∂bergmanMeasure α) := by
  let _ : IsProbabilityMeasure (bergmanMeasure α) := isProbabilityMeasure_bergmanMeasure hα
  let F := fun w : ℂ ↦ (1 - c * w) ^ (-(a : ℂ))
  let G (n : ℕ) := fun w : ℂ ↦ (Complex.ofReal (Ring.multichoose a n) * conj (c ^ n)) *
    (conj (w ^ n) * F w)
  let M : ℝ := (1 - ‖c‖) ^ (-a)
  let D (n : ℕ) : ℝ := Ring.multichoose a n * ‖c‖ ^ n * M
  have hF := memLp_binomialKernel hα ha hc
  have hcabs : |‖c‖| < 1 := by rwa [abs_of_nonneg (norm_nonneg c)]
  have hD : Summable D := (hasSum_multichoose_mul_pow_real a hcabs).summable.mul_right M
  have hG (n : ℕ) : AEStronglyMeasurable (G n) (bergmanMeasure α) :=
    ((memLp_conj_monomial hα n).aestronglyMeasurable.mul hF.aestronglyMeasurable).const_mul _
  have hbound (n : ℕ) : ∀ᵐ w ∂bergmanMeasure α, ‖G n w‖ ≤ D n := by
    filter_upwards [ae_norm_lt_one_bergmanMeasure α] with w hw
    dsimp only [G, D]
    rw [norm_mul, norm_mul, norm_mul, norm_conj, norm_conj, norm_pow, norm_pow,
      Complex.norm_of_nonneg (multichoose_pos ha n).le]
    have hw' : ‖w‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hw.le
    have hFw : ‖F w‖ ≤ M := norm_one_sub_const_mul_cpow_le ha hc hw
    exact mul_le_mul_of_nonneg_left ((mul_le_mul hw' hFw (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)) (mul_nonneg (multichoose_pos ha n).le (pow_nonneg (norm_nonneg c) _))
  have hsum : ∀ᵐ w ∂bergmanMeasure α, HasSum (fun n ↦ G n w) ((‖F w‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [ae_norm_lt_one_bergmanMeasure α] with w hw
    have hcw : ‖c * w‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hw.le).trans_lt hc
    have hh := (Complex.hasSum_conj'.mpr (hasSum_multichoose_mul_pow_complex a hcw)).mul_right (F w)
    rw [Complex.conj_mul'] at hh
    simpa only [G, F, map_mul, mul_pow, map_pow, conj_ofReal, mul_assoc, ofReal_pow] using hh
  have h := hasSum_integral_of_dominated_convergence (fun n _ ↦ D n) hG hbound
    (ae_of_all _ fun _ ↦ hD) (integrable_const _) hsum
  rw [integral_complex_ofReal] at h
  apply Complex.hasSum_ofReal.1
  refine h.congr_fun fun n ↦ ?_
  dsimp only [G]
  rw [MeasureTheory.integral_const_mul,
    integral_conj_pow_mul_holomorphic hα (differentiableOn_one_sub_const_mul_cpow hc.le _) hF n,
    taylorCoefficient_one_sub_const_mul_cpow]
  rw [mul_comm 2 n, pow_mul, ← norm_pow]
  push_cast
  rw [← Complex.conj_mul']
  ring


/-- The kernel is jointly measurable in the two disk variables. -/
theorem measurable_bergmanKernel (α : ℝ) :
    Measurable (fun p : ℂ × ℂ ↦ bergmanKernel α p.1 p.2) := by
  simp only [bergmanKernel_def]
  have m : Measurable (fun p : ℂ × ℂ ↦ 1 - p.1 * conj p.2) :=
    measurable_const.sub (measurable_fst.mul (continuous_conj.measurable.comp measurable_snd))
  exact (measurable_cpow_const _).comp m

/-- The norm of the Bergman kernel can be expressed using a real power. -/
theorem norm_bergmanKernel_eq (α : ℝ) (z w : ℂ) :
    ‖bergmanKernel α z w‖ = ‖1 - z * conj w‖ ^ (-α - 2) := by
  rw [bergmanKernel_def, ← Complex.ofReal_ofNat (n := 2), ← ofReal_neg, ← ofReal_sub,
    norm_cpow_real]

/-- The absolute-value kernel is symmetric. -/
theorem eNorm_bergmanKernel_symm (α : ℝ) (z w : ℂ) :
    ‖bergmanKernel α z w‖ₑ = ‖bergmanKernel α w z‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_bergmanKernel_eq, norm_bergmanKernel_eq]
  have heq : ‖1 - z * conj w‖ = ‖1 - w * conj z‖ := by
    rw [← norm_conj (1 - z * conj w), map_sub, map_one, map_mul, conj_conj, mul_comm]
  rw [heq]

/-- The norm of the Bergman kernel is the square norm of a holomorphic binomial kernel. -/
theorem norm_bergmanKernel_eq_sq (α : ℝ) (z w : ℂ) :
    ‖bergmanKernel α z w‖ =
      ‖(1 - conj z * w) ^ (-(↑((α + 2) / 2) : ℂ))‖ ^ 2 := by
  rw [norm_bergmanKernel_eq, ← norm_conj (1 - z * conj w), map_sub, map_one, map_mul, conj_conj,
    ← ofReal_neg, norm_cpow_real, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  norm_num
  ring

/-- Reducing the integrability exponent of the disk measure by `δ` increases the kernel
integral by at most a constant times the reciprocal `δ`-power of the radial distance. -/
theorem exists_lintegral_bergmanKernel_le {α δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hδα : δ < α + 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ < 1 →
      (∫⁻ w, ‖bergmanKernel α z w‖ₑ ∂bergmanMeasure (α - δ)) ≤
        ENNReal.ofReal (C * (1 - ‖z‖ ^ 2) ^ (-δ)) := by
  let a := (α + 2) / 2
  let β := α - δ
  have hβ : -1 < β := by dsimp only [β]; linarith
  have ha : 0 < a := by dsimp only [a]; linarith
  have hb : 1 ≤ β + 2 := by linarith
  have havg : a + a = (β + 2) + δ := by dsimp only [a, β]; ring
  obtain ⟨C, hC, hratio⟩ := exists_multichoose_sq_le hb hδ hδ1 havg
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have hcz : ‖conj z‖ < 1 := by rwa [norm_conj]
  let F := fun w : ℂ ↦ (1 - conj z * w) ^ (-(a : ℂ))
  have hF := memLp_binomialKernel hβ ha hcz
  have hI : Integrable (fun w : ℂ ↦ ‖F w‖ ^ 2) (bergmanMeasure β) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hsum := hasSum_integral_normSq_binomialKernel hβ ha hcz
  rw [norm_conj] at hsum
  have hr : |‖z‖ ^ 2| < 1 :=
    (abs_of_nonneg (sq_nonneg _)).trans_lt (pow_lt_one₀ (norm_nonneg _) hz two_ne_zero)
  have htarget := (hasSum_multichoose_mul_pow_real δ hr).mul_left C
  have hle (n : ℕ) : Ring.multichoose a n ^ 2 * ‖z‖ ^ (2 * n) * bergmanMonomialNormSq β n ≤
      C * (Ring.multichoose δ n * (‖z‖ ^ 2) ^ n) := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hratio n) (pow_nonneg (norm_nonneg z) (2 * n)))
      (bergmanMonomialNormSq_pos hβ n).le
    refine h.trans_eq ?_
    rw [pow_mul]
    calc
      _ = C * (Ring.multichoose δ n * (‖z‖ ^ 2) ^ n) *
          (bergmanMonomialNormSq β n * Ring.multichoose (β + 2) n) := by ring
      _ = _ := by rw [bergmanMonomialNormSq_mul_multichoose hβ, mul_one]
  have hIle : ∫ w, ‖F w‖ ^ 2 ∂bergmanMeasure β ≤ C * (1 - ‖z‖ ^ 2) ^ (-δ) := by
    rw [← hsum.tsum_eq, ← htarget.tsum_eq]
    exact hsum.summable.tsum_le_tsum hle htarget.summable
  simp_rw [← ofReal_norm, norm_bergmanKernel_eq_sq]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun w ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hIle

/-- The radial factor used in the weighted Schur estimate, extended by one off the disk. -/
def bergmanSchurWeight (δ : ℝ) (z : ℂ) : ℝ≥0∞ :=
  if ‖z‖ < 1 then ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-δ)) else 1

/-- The Schur weight is the stated reciprocal radial power on the disk. -/
theorem bergmanSchurWeight_of_norm_lt_one (δ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    bergmanSchurWeight δ z = ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-δ)) :=
  ite_eq_left hz

/-- The Schur weight is one off the disk. -/
theorem bergmanSchurWeight_of_one_le_norm (δ : ℝ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    bergmanSchurWeight δ z = 1 := ite_eq_right hz.not_gt

/-- The radial Schur weight is measurable. -/
theorem measurable_bergmanSchurWeight (δ : ℝ) : Measurable (bergmanSchurWeight δ) :=
  Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    (ENNReal.measurable_ofReal.comp
      ((measurable_const.sub (measurable_norm.pow_const (2 : ℕ))).pow_const (-δ))) measurable_const

/-- A point inside the disk has positive radial factor `1 - ‖z‖ ^ 2`. -/
theorem one_sub_sq_norm_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < 1 - ‖z‖ ^ 2 :=
  sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz two_ne_zero)

/-- The radial Schur weight is everywhere strictly positive. -/
theorem bergmanSchurWeight_pos (δ : ℝ) (z : ℂ) : 0 < bergmanSchurWeight δ z := by
  by_cases hz : ‖z‖ < 1
  · rw [bergmanSchurWeight_of_norm_lt_one δ hz]
    exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (one_sub_sq_norm_pos hz) _)
  · rw [bergmanSchurWeight_of_one_le_norm δ (le_of_not_gt hz)]
    exact zero_lt_one

/-- The radial Schur weight is everywhere finite. -/
theorem bergmanSchurWeight_ne_top (δ : ℝ) (z : ℂ) : bergmanSchurWeight δ z ≠ ∞ := by
  by_cases hz : ‖z‖ < 1
  · rw [bergmanSchurWeight_of_norm_lt_one δ hz]
    exact ENNReal.ofReal_ne_top
  · rw [bergmanSchurWeight_of_one_le_norm δ (le_of_not_gt hz)]
    exact ENNReal.one_ne_top

/-- Taking a nonnegative power of the weight multiplies its exponent. -/
theorem bergmanSchurWeight_rpow (δ : ℝ) {p : ℝ} (hp : 0 ≤ p) (z : ℂ) :
    bergmanSchurWeight δ z ^ p = bergmanSchurWeight (δ * p) z := by
  by_cases hz : ‖z‖ < 1
  · rw [bergmanSchurWeight_of_norm_lt_one δ hz,
      bergmanSchurWeight_of_norm_lt_one (δ * p) hz,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (one_sub_sq_norm_pos hz).le (-δ)) hp,
      ← Real.rpow_mul (one_sub_sq_norm_pos hz).le, neg_mul]
  · simp only [bergmanSchurWeight_of_one_le_norm _ (le_of_not_gt hz), ENNReal.one_rpow]

/-- The density in the definition of the weighted Bergman measure is measurable. -/
theorem measurable_bergmanDensity (α : ℝ) :
    Measurable (fun z : ℂ ↦ if ‖z‖ < 1 then
      ENNReal.ofReal (((α + 1) / Real.pi) * (1 - ‖z‖ ^ 2) ^ α) else 0) :=
  Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    (ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((measurable_const.sub
        (measurable_norm.pow_const (2 : ℕ))).pow_const α))) measurable_const

/-- Multiplying the density by the radial factor reduces the parameter of the Bergman measure. -/
theorem lintegral_mul_bergmanSchurWeight {α δ : ℝ} (hα : -1 < α) (hδα : δ < α + 1)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w * bergmanSchurWeight δ w ∂bergmanMeasure α =
      ENNReal.ofReal ((α + 1) / (α - δ + 1)) * ∫⁻ w, f w ∂bergmanMeasure (α - δ) := by
  rw [bergmanMeasure_def α, bergmanMeasure_def (α - δ),
    lintegral_withDensity_eq_lintegral_mul volume (measurable_bergmanDensity α)
      (g := fun w ↦ f w * bergmanSchurWeight δ w) (hf.mul (measurable_bergmanSchurWeight δ)),
    lintegral_withDensity_eq_lintegral_mul volume (measurable_bergmanDensity _) hf,
    ← lintegral_const_mul _ ((measurable_bergmanDensity (α - δ)).mul hf)]
  refine lintegral_congr fun w ↦ ?_
  simp only [Pi.mul_apply]
  by_cases hw : ‖w‖ < 1
  · rw [ite_eq_left hw, ite_eq_left hw, bergmanSchurWeight_of_norm_lt_one δ hw]
    let t : ℝ := 1 - ‖w‖ ^ 2
    have ht : 0 < t := one_sub_sq_norm_pos hw
    have hα0 : 0 ≤ α + 1 := by linarith
    have hβ0 : 0 < α - δ + 1 := by linarith
    have hfrac : 0 ≤ (α + 1) / (α - δ + 1) := div_nonneg hα0 hβ0.le
    have heq : ((α + 1) / Real.pi * t ^ α) * t ^ (-δ) =
        ((α + 1) / (α - δ + 1)) * ((α - δ + 1) / Real.pi * t ^ (α - δ)) := by
      rw [mul_assoc _ (t ^ α), ← Real.rpow_add ht, ← sub_eq_add_neg, ← mul_assoc]
      congr 1
      field_simp [Real.pi_ne_zero, hβ0.ne']
    calc
      _ = (ENNReal.ofReal (((α + 1) / Real.pi) * t ^ α) *
          ENNReal.ofReal (t ^ (-δ))) * f w := by ac_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hα0 Real.pi_pos.le)
          (Real.rpow_nonneg ht.le _)), heq, ENNReal.ofReal_mul hfrac, mul_assoc]
  · simp only [ite_eq_right hw, zero_mul, mul_zero]

/-- The absolute Bergman kernel maps each sufficiently small positive Schur weight to at
most a constant multiple of that weight. -/
theorem exists_lintegral_bergmanKernel_mul_weight_le {α δ : ℝ} (hα : -1 < α)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδα : δ < α + 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ z : ℂ, ‖z‖ < 1 →
      (∫⁻ w, ‖bergmanKernel α z w‖ₑ * bergmanSchurWeight δ w ∂bergmanMeasure α) ≤
        C * bergmanSchurWeight δ z := by
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_bergmanKernel_le (α := α) (δ := δ) hδ hδ1 hδα
  let N := ENNReal.ofReal ((α + 1) / (α - δ + 1))
  have hN : N ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨N * ENNReal.ofReal C, ENNReal.mul_ne_top hN ENNReal.ofReal_ne_top, fun z hz ↦ ?_⟩
  let k : ℂ → ℝ≥0∞ := fun w ↦ ‖bergmanKernel α z w‖ₑ
  have hm : Measurable k := by
    have hbase : Measurable (fun w : ℂ ↦ 1 - z * conj w) :=
      measurable_const.sub (measurable_const.mul continuous_conj.measurable)
    have hcomplex : Measurable (fun w : ℂ ↦ bergmanKernel α z w) := by
      simp only [bergmanKernel_def]
      exact (measurable_cpow_const (-(α : ℂ) - 2)).comp hbase
    exact hcomplex.eNorm
  calc
    _ = N * ∫⁻ w, k w ∂bergmanMeasure (α - δ) :=
      lintegral_mul_bergmanSchurWeight (f := k) hα hδα hm
    _ ≤ N * ENNReal.ofReal (C * (1 - ‖z‖ ^ 2) ^ (-δ)) :=
      mul_le_mul_right (hC z hz) N
    _ = _ := by
      rw [ENNReal.ofReal_mul hC0.le, mul_assoc, bergmanSchurWeight_of_norm_lt_one δ hz]

end CKMA
