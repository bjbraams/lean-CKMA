/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import CKMA.Analysis.Complex.EntireGrowth.LogDerivative
import CKMA.Analysis.Complex.Hardy.Submean
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Polynomial.Basic
import TauCeti.Analysis.Complex.Poisson.Basic

/-!
# Pointwise growth from the characteristic of an entire function

The Poisson comparison for the positive logarithm of the modulus upgrades a
bound on the characteristic to one on the entire function. Logarithmic growth
of the characteristic gives a polynomial. Bounded characteristic gives a constant.

* `CKMA.posLog_norm_le_three_mul_characteristic_top` controls the logarithmic modulus on the
  disk of half the characteristic radius.
* `CKMA.exists_eq_polynomial_of_characteristic_top_le_log` gives the polynomial criterion.
* `CKMA.eventually_proximity_logDeriv_polynomial_eq_zero` gives the large-radius logarithmic
  derivative estimate for polynomials.
-/

public noncomputable section

open Asymptotics Bornology Complex Filter Function InnerProductSpace MeasureTheory
  Metric Real Set Topology ValueDistribution
open scoped BigOperators ENNReal Polynomial

namespace CKMA

/-- The positive logarithm of the modulus of a holomorphic function is subharmonic. -/
theorem subharmonicOn_posLog_norm {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : TauCeti.SubharmonicOn (fun z ↦ log⁺ ‖f z‖) U := by
  refine ⟨continuous_posLog.comp_continuousOn hf.continuousOn.norm, fun x hx ↦ ?_⟩
  rcases le_or_gt ‖f x‖ 1 with h | h
  · have hz : log⁺ ‖f x‖ = 0 := (posLog_eq_zero_iff _).2
      (by rw [abs_of_nonneg (norm_nonneg _)]; exact h)
    apply Eventually.frequently
    filter_upwards with r
    rw [hz, setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg (fun _ ↦ posLog_nonneg))
  have hone : ∀ᶠ z in 𝓝 x, 1 < ‖f z‖ :=
    (hf.continuousOn.continuousAt (hU.mem_nhds hx)).norm (Ioi_mem_nhds h)
  obtain ⟨r, hr, hball⟩ := nhds_basis_ball.mem_iff.1 (hone.and (hU.mem_nhds hx))
  have hh : HarmonicOnNhd (fun z ↦ Real.log ‖f z‖) (ball x r) := fun z hz ↦
    (hf.analyticOnNhd hU z (hball hz).2).harmonicAt_log_norm
      (norm_pos_iff.1 (zero_lt_one.trans (hball hz).1))
  have hh' : TauCeti.SubharmonicOn (fun z ↦ log⁺ ‖f z‖) (ball x r) :=
    hh.subharmonicOn.congr isOpen_ball fun z hz ↦ posLog_eq_log
      (by rw [abs_of_nonneg (norm_nonneg _)]; exact (hball hz).1.le)
  exact hh'.frequently_le_setAverage x (mem_ball_self hr)

/-- For an entire function, its pointwise positive logarithmic modulus is controlled by its
characteristic at any radius at least twice the point's modulus. -/
theorem posLog_norm_le_three_mul_characteristic_top {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {w : ℂ} {R : ℝ} (hR : 0 < R) (hw : 2 * ‖w‖ ≤ R) :
    log⁺ ‖f w‖ ≤ 3 * characteristic f ⊤ R := by
  let g (z : ℂ) := log⁺ ‖f z‖
  have hc : Continuous g := continuous_posLog.comp hf.continuous.norm
  have hwb : w ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (by linarith)
  have hws : w ∉ sphere (0 : ℂ) |R| := by
    rw [abs_of_pos hR]
    exact Set.disjoint_right.mp sphere_disjoint_ball hwb
  have hi : CircleIntegrable g 0 R := hc.continuousOn.circleIntegrable'
  have hK := TauCeti.continuousOn_poissonKernel (c := 0) hws
  rw [characteristic_top_eq_proximity_top_of_differentiable hf, proximity_top]
  calc
    _ ≤ TauCeti.planarPoissonIntegral g 0 R w := le_planarPoissonIntegral_of_subharmonic
      (subharmonicOn_posLog_norm isOpen_ball hf.differentiableOn) hc.continuousOn hwb
    _ = circleAverage (poissonKernel 0 w • g) 0 R := TauCeti.planarPoissonIntegral_def _ _ _ _
    _ ≤ circleAverage ((3 : ℝ) • g) 0 R := by
      apply circleAverage_mono (hi.continuousOn_smul hK) (hi.const_smul (a := (3 : ℝ)))
      intro z hz
      have hk := re_herglotzRieszKernel_le (by rwa [abs_of_pos hR] at hz) hwb
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      simp only [Function.comp_apply, Pi.smul_apply', Pi.smul_apply, smul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (posLog_nonneg (x := ‖f z‖))
      rw [herglotzRieszKernel_def]
      refine hk.trans ?_
      rw [sub_zero, div_le_iff₀ (by linarith : 0 < R - ‖w‖)]
      linarith
    _ = _ := circleAverage_smul (𝕜 := ℝ) (a := 3) (f := g)

/-- The chosen comparison radius is positive, covers twice the modulus, and tends to
infinity as the point escapes. -/
private theorem tendsto_twice_norm_add_one_cobounded :
    Tendsto (fun w : ℂ ↦ 2 * ‖w‖ + 1) (cobounded ℂ) atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_norm_cobounded_atTop.const_mul_atTop (by norm_num))

/-- Logarithmic growth of the characteristic of an entire function implies that it is
a polynomial. -/
theorem exists_eq_polynomial_of_characteristic_top_le_log {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ᶠ r in atTop, characteristic f ⊤ r ≤ C * Real.log r) :
    ∃ p : ℂ[X], f = p.eval := by
  refine (hf.exists_eq_polynomial_eval_of_isBigO_pow
    (n := ⌈3 * C⌉₊) (IsBigO.of_bound (Real.exp (3 * C * Real.log 3)) ?_)).imp
      fun _ hp ↦ hp.2
  filter_upwards [tendsto_twice_norm_add_one_cobounded.eventually h,
    eventually_cobounded_le_norm (E := ℂ) 1] with w hw hw₁
  by_cases hn : f w = 0
  · rw [hn, norm_zero]
    positivity
  have hw₀ : 0 < ‖w‖ := zero_lt_one.trans_le hw₁
  have hlog₃ : Real.log (2 * ‖w‖ + 1) ≤ Real.log 3 + Real.log ‖w‖ := by
    rw [← Real.log_mul (by norm_num) hw₀.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hB := posLog_norm_le_three_mul_characteristic_top hf
    (R := 2 * ‖w‖ + 1) (by positivity) (by linarith)
  have hlog : Real.log ‖f w‖ ≤ 3 * C * Real.log 3 + (⌈3 * C⌉₊ : ℝ) * Real.log ‖w‖ := by
    have H := le_max_right (0 : ℝ) (Real.log ‖f w‖)
    change Real.log ‖f w‖ ≤ log⁺ ‖f w‖ at H
    nlinarith [mul_le_mul_of_nonneg_left hlog₃ (by positivity : 0 ≤ 3 * C),
      mul_le_mul_of_nonneg_right (Nat.le_ceil (3 * C)) (Real.log_nonneg hw₁)]
  rw [norm_pow, ← Real.exp_log (norm_pos_iff.2 hn), ← Real.exp_log (pow_pos hw₀ _),
    ← Real.exp_add, Real.log_pow]
  exact Real.exp_le_exp.2 hlog

/-- Bounded characteristic of an entire function implies constancy. -/
theorem isConst_of_eventually_characteristic_top_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {C : ℝ} (h : ∀ᶠ r in atTop, characteristic f ⊤ r ≤ C) : IsConst f := by
  apply hf.isConst_of_isBigO_one
  rw [← Metric.cobounded_eq_cocompact]
  refine IsBigO.of_bound (Real.exp (3 * C)) ?_
  filter_upwards [tendsto_twice_norm_add_one_cobounded.eventually h] with w hw
  simp only [Pi.one_apply, norm_one, mul_one]
  by_cases hn : f w = 0
  · rw [hn, norm_zero]
    positivity
  have hB := posLog_norm_le_three_mul_characteristic_top hf
    (R := 2 * ‖w‖ + 1) (by positivity) (by linarith)
  have H := le_max_right (0 : ℝ) (Real.log ‖f w‖)
  change Real.log ‖f w‖ ≤ log⁺ ‖f w‖ at H
  rw [← Real.exp_log (norm_pos_iff.2 hn)]
  exact Real.exp_le_exp.2 (by linarith)

/-- The logarithmic derivative of a polynomial has zero proximity on all sufficiently large
circles. -/
theorem eventually_proximity_logDeriv_polynomial_eq_zero (p : ℂ[X]) :
    ∀ᶠ r in atTop, proximity (logDeriv p.eval) ⊤ r = 0 := by
  by_cases hp : p = 0
  · exact Eventually.of_forall fun r ↦ by
      rw [hp]
      simp [proximity_top, circleAverage_const]
  have hD : p.derivative.eval =o[cobounded ℂ] p.eval :=
    Polynomial.isLittleO_cobounded_of_degree_lt (Polynomial.degree_derivative_lt hp)
  obtain ⟨R, _, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1
    (isLittleO_iff.1 hD one_pos)
  filter_upwards [eventually_gt_atTop (max 1 R)] with r hr
  have hr₀ : 0 < r := zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) hr)
  rw [proximity_top]
  apply circleAverage_const_on_circle
  intro z hz
  have hzn : ‖z‖ = r := by
    rwa [mem_sphere_iff_norm, sub_zero, abs_of_pos hr₀] at hz
  have hzr : z ∉ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, hzn]
    exact not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) hr)
  have h := hR hzr
  rw [one_mul] at h
  rw [logDeriv_apply, Polynomial.deriv, norm_div]
  apply (posLog_eq_zero_iff _).2
  rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  by_cases hne : p.eval z = 0
  · simp [hne]
  exact (div_le_iff₀ (norm_pos_iff.2 hne)).2 (by simpa only [one_mul] using h)

end CKMA
