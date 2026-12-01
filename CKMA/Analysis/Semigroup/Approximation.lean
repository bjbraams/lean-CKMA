/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import TauCeti.Analysis.Semigroups.Generator.Basic
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.UniformSpace.UniformConvergence

import CKMA.Analysis.Semigroup.TrotterKato
import Mathlib.Probability.Distributions.Poisson.Basic
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
import TauCeti.Analysis.Semigroups.Generator.Closed

/-!
# Chernoff product formula

A family `F : ℝ≥0 → X →L[ℝ] X` with `F 0 = 1`, the stability bound
`‖F t ^ n‖ ≤ M e^{ω n t}` and the tangent condition `t⁻¹ (F t x - x) → A x` on a core of the
generator `A` of a strongly continuous semigroup `S` gives `F (t / n) ^ n x → S t x` uniformly on
bounded time intervals. The proof normalizes the steps to have bounded powers and compares
their powers with Poisson averages. The averages are TauCeti's bounded-generator exponential
semigroups (`StronglyContinuousSemigroup.ofBounded`). The tangent condition gives convergence
of their resolvents on a dense subset, which suffices for Trotter–Kato convergence.
Source: GAPS 24.18.

## Main results

* `CKMA.chernoff_product`: the Chernoff product formula (**24.18**).

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*.
-/

public section

noncomputable section

namespace CKMA

open Filter Topology TauCeti.Semigroups
open scoped NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

open MeasureTheory ProbabilityTheory NormedSpace Set
open scoped ProbabilityTheory Nat

/-- The expected absolute deviation of a Poisson count is bounded by the square root of
its rate. The first two moments are computed by shifting the factorial in the series. -/
private theorem integral_abs_sub_le_sqrt_poisson {r : ℝ≥0} (hr : 0 < r) :
    Integrable (fun k : ℕ ↦ |(k : ℝ) - (r : ℝ)|) Po(r) ∧
      (∫ k : ℕ, |(k : ℝ) - (r : ℝ)| ∂Po(r)) ≤ Real.sqrt r := by
  let p (k : ℕ) : ℝ := Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial
  have h0 : HasSum p 1 := hasSum_one_poissonMeasure r
  have hstep (k : ℕ) : (k + 1 : ℝ) * p (k + 1) = (r : ℝ) * p k := by
    simp only [p, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have h1 : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) (r : ℝ) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, add_zero, Nat.cast_add,
      Nat.cast_one, hstep, mul_one, sub_zero] using h0.mul_left (r : ℝ)
  have h2 : HasSum (fun k : ℕ ↦ (k : ℝ) ^ 2 * p k) ((r : ℝ) * (r + 1)) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow two_ne_zero, zero_mul, sub_zero,
      Nat.cast_add, Nat.cast_one]
    convert (h1.add h0).mul_left (r : ℝ) using 1
    funext k
    rw [pow_two, mul_assoc, hstep]
    ring
  have hvar : HasSum (fun k : ℕ ↦ p k * ((k : ℝ) - (r : ℝ)) ^ 2) r := by
    convert (h2.sub (h1.mul_left (2 * (r : ℝ)))).add (h0.mul_left ((r : ℝ) ^ 2)) using 1
    · funext k
      ring
    · ring
  have hInt : Integrable (fun k : ℕ ↦ ((k : ℝ) - (r : ℝ)) ^ 2) Po(r) :=
    integrable_poissonMeasure_iff.mpr (by
      simpa only [p, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] using hvar.summable)
  have hvariance : ∫ k : ℕ, ((k : ℝ) - (r : ℝ)) ^ 2 ∂Po(r) = (r : ℝ) := by
    rw [integral_poissonMeasure]
    exact hvar.tsum_eq
  let a := Real.sqrt (r : ℝ)
  have ha : 0 < a := Real.sqrt_pos.mpr hr
  have ha2 : a ^ 2 = (r : ℝ) := Real.sq_sqrt r.2
  have hmaj : Integrable (fun k : ℕ ↦ (((k : ℝ) - (r : ℝ)) ^ 2 + a ^ 2) / (2 * a)) Po(r) :=
    (hInt.add (integrable_const _)).div_const _
  have hp (k : ℕ) : |(k : ℝ) - (r : ℝ)| ≤ (((k : ℝ) - (r : ℝ)) ^ 2 + a ^ 2) / (2 * a) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (|(k : ℝ) - (r : ℝ)| - a), sq_abs ((k : ℝ) - (r : ℝ))]
  have hAbs := hmaj.mono' (f := fun k : ℕ ↦ |(k : ℝ) - (r : ℝ)|)
    AEStronglyMeasurable.of_discrete (ae_of_all _ fun k ↦ by
      simpa only [Real.norm_eq_abs, abs_abs] using hp k)
  refine ⟨hAbs, (integral_mono hAbs hmaj hp).trans_eq ?_⟩
  rw [integral_div, integral_add hInt (integrable_const _), hvariance, integral_const,
    probReal_univ, one_smul]
  calc
    ((r : ℝ) + a ^ 2) / (2 * a) = (a ^ 2 + a ^ 2) / (2 * a) :=
      congrArg (fun y : ℝ ↦ (y + a ^ 2) / (2 * a)) ha2.symm
    _ = a := by
      field_simp
      ring

omit [CompleteSpace X] in
/-- If all powers of an operator have norm at most `M`, its orbit is Lipschitz in the
integer time parameter with constant `M ‖G x - x‖`. -/
private theorem norm_pow_apply_sub_pow_apply_le (G : X →L[ℝ] X) {M : ℝ}
    (hG : ∀ k : ℕ, ‖G ^ k‖ ≤ M) (x : X) (k n : ℕ) :
    ‖(G ^ k) x - (G ^ n) x‖ ≤ M * |(k : ℝ) - (n : ℝ)| * ‖G x - x‖ := by
  have hstep (j : ℕ) : ‖(G ^ j) x - (G ^ (j + 1)) x‖ ≤ M * ‖G x - x‖ := by
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ← map_sub]
    rw [norm_sub_rev (G x) x]
    exact ((G ^ j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hG j) (norm_nonneg _))
  have hle {a b : ℕ} (hab : a ≤ b) :
      ‖(G ^ a) x - (G ^ b) x‖ ≤ M * ((b : ℝ) - (a : ℝ)) * ‖G x - x‖ := by
    calc
      ‖(G ^ a) x - (G ^ b) x‖ ≤ ∑ j ∈ Finset.Ico a b, ‖(G ^ j) x - (G ^ (j + 1)) x‖ := by
        simpa only [dist_eq_norm] using dist_le_Ico_sum_dist (fun j : ℕ ↦ (G ^ j) x) hab
      _ ≤ ∑ j ∈ Finset.Ico a b, M * ‖G x - x‖ := Finset.sum_le_sum fun j _ ↦ hstep j
      _ = M * ((b : ℝ) - (a : ℝ)) * ‖G x - x‖ := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab]
        ring
  rcases le_total k n with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    exact hle h
  · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    exact hle h

omit [CompleteSpace X] in
/-- Bounded powers are Bochner integrable under a Poisson law. -/
private theorem integrable_pow_poisson (G : X →L[ℝ] X) {M : ℝ}
    (hG : ∀ k : ℕ, ‖G ^ k‖ ≤ M) (r : ℝ≥0) :
    Integrable (fun k : ℕ ↦ G ^ k) Po(r) :=
  (integrable_const M).mono' AEStronglyMeasurable.of_discrete (ae_of_all _ hG)

/-- Replacing a fixed number of powers by a Poisson average changes the orbit by
at most the one-step error times the square root of the number of steps. -/
private theorem norm_pow_sub_poissonAverage_apply_le (G : X →L[ℝ] X) {M : ℝ}
    (hM : 0 ≤ M) (hG : ∀ k : ℕ, ‖G ^ k‖ ≤ M) {n : ℕ} (hn : 0 < n) (x : X) :
    ‖(G ^ n) x - (∫ k : ℕ, G ^ k ∂Po((n : ℝ≥0))) x‖ ≤ M * Real.sqrt n * ‖G x - x‖ := by
  have hintG := integrable_pow_poisson G hG (n : ℝ≥0)
  let μ := Po((n : ℝ≥0))
  have hInt : Integrable (fun k : ℕ ↦ (G ^ k) x) μ :=
    (ContinuousLinearMap.apply ℝ X x).integrable_comp hintG
  rw [ContinuousLinearMap.integral_apply hintG]
  have ⟨hAbs, hAbsBound⟩ := integral_abs_sub_le_sqrt_poisson (r := (n : ℝ≥0))
    (by exact_mod_cast hn)
  calc
    ‖(G ^ n) x - (∫ k : ℕ, (G ^ k) x ∂μ)‖ = ‖∫ k : ℕ, (G ^ n) x - (G ^ k) x ∂μ‖ := by
      rw [integral_sub (integrable_const _) hInt, integral_const, probReal_univ,
        one_smul]
    _ ≤ ∫ k : ℕ, M * |(k : ℝ) - n| * ‖G x - x‖ ∂μ := by
      apply norm_integral_le_of_norm_le ((hAbs.const_mul M).mul_const _)
      exact ae_of_all _ fun k ↦ by
        rw [norm_sub_rev]
        exact norm_pow_apply_sub_pow_apply_le G hG x k n
    _ = M * (∫ k : ℕ, |(k : ℝ) - n| ∂μ) * ‖G x - x‖ := by
      rw [integral_mul_const, integral_const_mul]
    _ ≤ M * Real.sqrt n * ‖G x - x‖ := by
      gcongr
      simpa only [μ, NNReal.coe_natCast] using hAbsBound

omit [CompleteSpace X] in
/-- Multiplying a Chernoff step by the scalar exponential removes the time growth of its powers. -/
private def normalizedChernoffStep
    (F : ℝ≥0 → X →L[ℝ] X) (ω h : ℝ) : X →L[ℝ] X :=
  Real.exp (-ω * h) • F h.toNNReal

omit [CompleteSpace X] in
/-- The scalar normalizing factor of an entire product is the product of the step factors. -/
private theorem normalizedChernoffStep_pow
    (F : ℝ≥0 → X →L[ℝ] X) (ω h : ℝ) (n : ℕ) :
    normalizedChernoffStep F ω h ^ n = Real.exp (-(ω * n * h)) • F h.toNNReal ^ n := by
  rw [normalizedChernoffStep, smul_pow, ← Real.exp_nat_mul]
  congr 2
  ring

omit [CompleteSpace X] in
/-- Normalized Chernoff steps are power-bounded uniformly in the step size. -/
private theorem norm_normalizedChernoffStep_pow_le (F : ℝ≥0 → X →L[ℝ] X) {M ω h : ℝ}
    (hF : ∀ t : ℝ≥0, ∀ n : ℕ, ‖F t ^ n‖ ≤ M * Real.exp (ω * n * t)) (hh : 0 ≤ h) (n : ℕ) :
    ‖normalizedChernoffStep F ω h ^ n‖ ≤ M := by
  rw [normalizedChernoffStep_pow F ω h n, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp (-(ω * n * h)) * (M * Real.exp (ω * n * h)) :=
      mul_le_mul_of_nonneg_left (by simpa only [Real.coe_toNNReal h hh] using hF h.toNNReal n)
        (Real.exp_nonneg _)
    _ = M := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- The exponential of a bounded step minus the identity is a Poisson average of powers. -/
private theorem exp_smul_sub_one_eq_poissonAverage (G : X →L[ℝ] X) {M : ℝ}
    (hG : ∀ k : ℕ, ‖G ^ k‖ ≤ M) (r : ℝ≥0) :
    exp ((r : ℝ) • (G - 1)) = ∫ k : ℕ, G ^ k ∂Po(r) := by
  let : NormedAlgebra ℚ (X →L[ℝ] X) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hcomm : Commute ((r : ℝ) • G) (-(r : ℝ) • (1 : X →L[ℝ] X)) :=
    ((Commute.one_right G).smul_left _).smul_right _
  have hsplit : (r : ℝ) • (G - 1) = (r : ℝ) • G + (-(r : ℝ)) • (1 : X →L[ℝ] X) := by
    rw [smul_sub, neg_smul, sub_eq_add_neg]
  rw [hsplit, exp_add_of_commute hcomm, ← Algebra.algebraMap_eq_smul_one,
    ← algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
    mul_one, integral_poissonMeasure' (integrable_pow_poisson G hG r), exp_eq_tsum ℝ,
    ← tsum_const_smul'']
  congr with n
  simp only [smul_pow, smul_smul, div_eq_mul_inv]
  congr 1
  ring_nf

omit [CompleteSpace X] in
/-- Difference quotients of the normalized steps, with the scalar shift restored. -/
private def chernoffApproxGenerator (F : ℝ≥0 → X →L[ℝ] X) (ω h : ℝ) : X →L[ℝ] X :=
  h⁻¹ • (normalizedChernoffStep F ω h - 1) + ω • 1

/-- The bounded-generator approximation is the Poisson average for the normalized step,
multiplied by the scalar exponential. -/
private theorem ofBounded_chernoffApproxGenerator_eq_poissonAverage
    (F : ℝ≥0 → X →L[ℝ] X) {M ω h : ℝ}
    (hF : ∀ t : ℝ≥0, ∀ n : ℕ, ‖F t ^ n‖ ≤ M * Real.exp (ω * n * t))
    (hh : 0 < h) (t : ℝ≥0) :
    StronglyContinuousSemigroup.ofBounded (chernoffApproxGenerator F ω h) t =
      Real.exp (ω * t) • ∫ k : ℕ, normalizedChernoffStep F ω h ^ k ∂Po(((t : ℝ) / h).toNNReal) := by
  let : NormedAlgebra ℚ (X →L[ℝ] X) := NormedAlgebra.restrictScalars ℚ ℝ _
  let r := ((t : ℝ) / h).toNNReal
  have hr : (r : ℝ) = (t : ℝ) / h := Real.coe_toNNReal _ (div_nonneg t.2 hh.le)
  let G := normalizedChernoffStep F ω h
  have hsplit : (t : ℝ) • chernoffApproxGenerator F ω h =
      (ω * (t : ℝ)) • (1 : X →L[ℝ] X) + (r : ℝ) • (G - 1) := by
    dsimp only [chernoffApproxGenerator]
    rw [smul_add, smul_smul, smul_smul, hr, div_eq_mul_inv, mul_comm (t : ℝ) ω, add_comm]
  have hcomm : Commute ((ω * (t : ℝ)) • (1 : X →L[ℝ] X)) ((r : ℝ) • (G - 1)) :=
    ((Commute.one_left (G - 1)).smul_left _).smul_right _
  rw [StronglyContinuousSemigroup.ofBounded_apply, hsplit, exp_add_of_commute hcomm,
    ← Algebra.algebraMap_eq_smul_one, ← algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    exp_smul_sub_one_eq_poissonAverage _ (norm_normalizedChernoffStep_pow_le F hF hh.le)]

/-- The bounded-generator semigroups satisfy a common growth bound inherited from the steps. -/
private theorem ofBounded_chernoffApproxGenerator_hasGrowthBound
    (F : ℝ≥0 → X →L[ℝ] X) {M ω h : ℝ} (hM : 1 ≤ M)
    (hF : ∀ t : ℝ≥0, ∀ n : ℕ, ‖F t ^ n‖ ≤ M * Real.exp (ω * n * t))
    (hh : 0 < h) :
    (StronglyContinuousSemigroup.ofBounded (chernoffApproxGenerator F ω h)).HasGrowthBound ω M := by
  refine StronglyContinuousSemigroup.hasGrowthBound_of_bound hM fun t ht ↦ ?_
  rw [StronglyContinuousSemigroup.realOperator_def,
    ofBounded_chernoffApproxGenerator_eq_poissonAverage F hF hh, Real.coe_toNNReal t ht,
    norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
  gcongr
  have hp := norm_integral_le_of_norm_le_const (μ := Po((t / h).toNNReal))
    (ae_of_all _ (norm_normalizedChernoffStep_pow_le F hF hh.le))
  simpa only [probReal_univ, mul_one] using hp

/-- At a time equal to an integer number of steps, the error in replacing the product by
its bounded-generator approximation is controlled by the Poisson deviation estimate. -/
private theorem norm_pow_sub_chernoffApprox_le (F : ℝ≥0 → X →L[ℝ] X) {M ω h : ℝ}
    (hM : 0 ≤ M) (hF : ∀ t : ℝ≥0, ∀ n : ℕ, ‖F t ^ n‖ ≤ M * Real.exp (ω * n * t))
    (hh : 0 < h) {n : ℕ} (hn : 0 < n) {t : ℝ≥0} (ht : (t : ℝ) = n * h) (x : X) :
    ‖(F h.toNNReal ^ n) x -
        StronglyContinuousSemigroup.ofBounded (chernoffApproxGenerator F ω h) t x‖ ≤
      Real.exp (ω * t) * M * (t : ℝ) *
        ((Real.sqrt n)⁻¹ * ‖chernoffApproxGenerator F ω h x - ω • x‖) := by
  have hmul : (t : ℝ) / h = n := (div_eq_iff hh.ne').mpr ht
  have hr : ((t : ℝ) / h).toNNReal = (n : ℝ≥0) := by simp [hmul]
  have hpow : F h.toNNReal ^ n =
      Real.exp (ω * t) • normalizedChernoffStep F ω h ^ n := by
    rw [normalizedChernoffStep_pow, smul_smul, ← Real.exp_add, ht, mul_assoc, add_neg_cancel,
      Real.exp_zero, one_smul]
  have hG : normalizedChernoffStep F ω h x - x =
      h • (chernoffApproxGenerator F ω h x - ω • x) := by
    simp only [chernoffApproxGenerator, add_apply, smul_apply, sub_apply, one_apply_eq_self,
      add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  have hnh : Real.sqrt (n : ℝ) * h = (t : ℝ) * (Real.sqrt (n : ℝ))⁻¹ := by
    have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    apply (eq_mul_inv_iff_mul_eq₀ hsqrt.ne').mpr
    calc
      Real.sqrt (n : ℝ) * h * Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 * h := by ring
      _ = (t : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg _), ht]
  calc
    _ ≤ Real.exp (ω * t) * (M * Real.sqrt n * ‖normalizedChernoffStep F ω h x - x‖) := by
      rw [ofBounded_chernoffApproxGenerator_eq_poissonAverage F hF hh, hpow, hr,
        smul_apply, smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left (norm_pow_sub_poissonAverage_apply_le _
        hM (norm_normalizedChernoffStep_pow_le F hF hh.le) hn x) (Real.exp_nonneg _)
    _ = _ := by
      rw [hG, norm_smul_of_nonneg hh.le]
      linear_combination Real.exp (ω * (t : ℝ)) * M *
        ‖chernoffApproxGenerator F ω h x - ω • x‖ * hnh

omit [CompleteSpace X] in
/-- Restoring the shift after normalizing the steps preserves the tangent limit on the core. -/
private theorem tendsto_chernoffApproxGenerator_apply (F : ℝ≥0 → X →L[ℝ] X) (ω : ℝ)
    {x y : X} (hF : Tendsto (fun h : ℝ ↦ h⁻¹ • (F h.toNNReal x - x)) (𝓝[>] 0) (𝓝 y)) :
    Tendsto (fun h : ℝ ↦ chernoffApproxGenerator F ω h x) (𝓝[>] 0) (𝓝 y) := by
  have hexp : Tendsto (fun h : ℝ ↦ Real.exp (-ω * h)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun h : ℝ ↦ Real.exp (-ω * h) :=
      (continuous_const.mul continuous_id).rexp
    have hct : Tendsto (fun h : ℝ ↦ Real.exp (-ω * h)) (𝓝[>] 0)
        (𝓝 (Real.exp (-ω * 0))) := hc.continuousWithinAt
    simpa only [mul_zero, Real.exp_zero] using hct
  have hderiv : HasDerivAt (fun h : ℝ ↦ Real.exp (-ω * h)) (-ω) 0 := by
    simpa only [id_eq, mul_zero, Real.exp_zero, mul_one, one_mul] using
      (((hasDerivAt_id (0 : ℝ)).const_mul (-ω)).exp)
  rw [hasDerivAt_iff_tendsto_slope] at hderiv
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[({0} : Set ℝ)ᶜ] (0 : ℝ) :=
    nhdsWithin_mono _ fun _ h ↦ ne_of_gt h
  have hq : Tendsto (fun h : ℝ ↦ h⁻¹ * (Real.exp (-ω * h) - 1) + ω) (𝓝[>] 0) (𝓝 0) := by
    simpa only [slope_def_module, sub_zero, smul_eq_mul, mul_zero, Real.exp_zero,
      neg_add_cancel] using (hderiv.mono_left hmono).add_const ω
  have h := (hexp.smul hF).add (hq.smul (tendsto_const_nhds (x := x)))
  simp only [one_smul, zero_smul, add_zero] at h
  refine h.congr fun h ↦ ?_
  simp only [chernoffApproxGenerator, add_apply, smul_apply, sub_apply, normalizedChernoffStep,
    one_apply_eq_self]
  module

omit [CompleteSpace X] in
/-- The image of the graph restricted to a core is dense whenever the image of the full
closed graph is dense. -/
private theorem denseRange_apply_graph_of_hasCore {Y : Type*} [TopologicalSpace Y]
    {A : X →ₗ.[ℝ] X} (hA : A.IsClosed) {D : Submodule ℝ X} (hD : A.HasCore D)
    (f : X × X → Y) (hf : Continuous f)
    (hd : DenseRange (fun x : A.domain ↦ f (x, A x))) :
    DenseRange (fun x : D ↦ f (x, A ⟨(x : X), hD.le_domain x.2⟩)) := by
  let A₀ := A.domRestrict D
  have hc : A₀.IsClosable := hA.isClosable.leIsClosable LinearPMap.domRestrict_le
  have hgraph : closure (A₀.graph : Set (X × X)) = (A.graph : Set (X × X)) := by
    rw [← Submodule.topologicalClosure_coe, hc.graph_closure_eq_closure_graph, hD.closure_eq]
  have himage : f '' (A₀.graph : Set (X × X)) ⊆
      range (fun x : D ↦ f (x, A ⟨(x : X), hD.le_domain x.2⟩)) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨x, rfl⟩ := (LinearPMap.mem_graph_iff' A₀).mp hp
    refine ⟨⟨x, x.2.1⟩, ?_⟩
    rw [LinearPMap.domRestrict_apply (x := x) (y := ⟨(x : X), x.2.2⟩) rfl]
  apply dense_closure.mp
  refine hd.mono ?_
  rintro _ ⟨x, rfl⟩
  have hx : ((x : X), A x) ∈ closure (A₀.graph : Set (X × X)) := by
    rw [hgraph]
    exact A.mem_graph x
  exact closure_mono himage (image_closure_subset_closure_image hf ⟨_, hx, rfl⟩)

/-- For bounded generators with a common semigroup growth bound, convergence to the target
generator on its core gives strong resolvent convergence, hence Trotter–Kato convergence. -/
private theorem semigroupsConvergeUniformlyOnCompacts_of_tendsto_generator_on_core
    (B : ℕ → X →L[ℝ] X) (S : StronglyContinuousSemigroup X)
    {ω M : ℝ} (hB : ∀ n, (StronglyContinuousSemigroup.ofBounded (B n)).HasGrowthBound ω M)
    (hS : S.HasGrowthBound ω M) {D : Submodule ℝ X} (hD : S.generator.HasCore D)
    (hlim : ∀ x : D, Tendsto (fun n ↦ B n x) atTop
      (𝓝 (S.generator ⟨x, hD.le_domain x.property⟩))) :
    SemigroupsConvergeUniformlyOnCompacts
      (fun n ↦ StronglyContinuousSemigroup.ofBounded (B n)) S := by
  let T (n : ℕ) := StronglyContinuousSemigroup.ofBounded (B n)
  let μ := ω + 1
  have hμ : ω < μ := lt_add_one _
  have hRn (n : ℕ) : μ ∈ (T n).generator.resolventSet :=
    (T n).mem_resolventSet_generator (hB n) hμ
  have hR : μ ∈ S.generator.resolventSet := S.mem_resolventSet_generator hS hμ
  let Q (n : ℕ) := (T n).generator.resolvent μ
  let R := S.generator.resolvent μ
  have hQ (n : ℕ) : ‖Q n‖ ≤ M := by
    simpa only [Q, μ, add_sub_cancel_left, div_one] using
      (T n).norm_generator_resolvent_le (hB n) hμ
  let W (x : D) := μ • (x : X) - S.generator ⟨x, hD.le_domain x.2⟩
  have hW : DenseRange W := denseRange_apply_graph_of_hasCore S.isClosed_generator hD
    (fun p ↦ μ • p.1 - p.2) (by fun_prop) (LinearPMap.smul_sub_bijective hR).surjective.denseRange
  apply (trotter_kato T S hB hS hμ).mp
  intro y
  refine ContinuousLinearMap.tendsto_apply_of_dense (g := R) hW
    (Eventually.of_forall hQ) (fun z hz ↦ ?_) y
  obtain ⟨x, rfl⟩ := hz
  have hx : R (W x) = (x : X) := LinearPMap.resolvent_smul_sub_apply hR
    ⟨x, hD.le_domain x.2⟩
  let Ax := S.generator ⟨(x : X), hD.le_domain x.2⟩
  have hBres (n : ℕ) : Q n (μ • (x : X) - B n x) = (x : X) := by
    have hgen := StronglyContinuousSemigroup.ofBounded_generator (B n)
    have hn : μ ∈ ((B n : X →ₗ[ℝ] X).toPMap ⊤).resolventSet :=
      hgen ▸ hRn n
    have hI := LinearPMap.resolvent_smul_sub_apply hn ⟨(x : X), Submodule.mem_top⟩
    have hQ' : Q n = ((B n : X →ₗ[ℝ] X).toPMap ⊤).resolvent μ := by
      dsimp only [Q, T]
      rw [hgen]
    rw [hQ']
    exact hI
  have hEq (n : ℕ) : Q n (W x) - R (W x) = Q n (B n x - Ax) := calc
    Q n (W x) - R (W x) = Q n (W x) - Q n (μ • (x : X) - B n x) :=
      congrArg (Q n (W x) - ·) (hx.trans (hBres n).symm)
    _ = Q n (B n x - Ax) := by
      rw [← map_sub]
      congr 1
      dsimp only [W, Ax]
      abel
  have hlim' : Tendsto (fun n ↦ B n x) atTop (𝓝 Ax) := hlim x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [hEq]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
    ((Q n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hQ n) (norm_nonneg _)))
    (by simpa only [sub_self, norm_zero, mul_zero] using (hlim'.sub_const Ax).norm.const_mul M)

/-- Along sequences of step counts tending to infinity, the Poisson replacement error tends to
zero uniformly for bounded target times when the approximation generators converge on a dense
subset. -/
private theorem tendsto_pow_sub_chernoffApprox
    (F : ℝ≥0 → X →L[ℝ] X) {M ω : ℝ} (hM : 1 ≤ M)
    (hF : ∀ t : ℝ≥0, ∀ n : ℕ, ‖F t ^ n‖ ≤ M * Real.exp (ω * n * t))
    {n : ℕ → ℕ} (hn : ∀ i, 0 < n i) (hlimn : Tendsto n atTop atTop)
    {h : ℕ → ℝ} (hh : ∀ i, 0 < h i) {t : ℕ → ℝ≥0}
    (ht : ∀ i, (t i : ℝ) = (n i : ℝ) * h i) {R : ℝ≥0} (hR : ∀ i, t i ≤ R)
    {D : Set X} (hD : Dense D) (hlim : ∀ x ∈ D, ∃ y : X,
      Tendsto (fun i ↦ chernoffApproxGenerator F ω (h i) x) atTop (𝓝 y)) (x : X) :
    Tendsto (fun i ↦ (F (h i).toNNReal ^ n i) x -
      StronglyContinuousSemigroup.ofBounded (chernoffApproxGenerator F ω (h i)) (t i) x)
      atTop (𝓝 0) := by
  let T i := StronglyContinuousSemigroup.ofBounded (chernoffApproxGenerator F ω (h i))
  let P i := F (h i).toNNReal ^ n i - T i (t i)
  let C := Real.exp (max ω 0 * (R : ℝ))
  have hC (i : ℕ) : Real.exp (ω * (t i : ℝ)) ≤ C :=
    Real.exp_le_exp.mpr (mul_le_mul (le_max_left _ _) (by exact_mod_cast hR i)
      (t i).2 (le_max_right _ _))
  have hP (i : ℕ) : ‖P i‖ ≤ M * C + M * C := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · have h := (hF (h i).toNNReal (n i))
      rw [Real.coe_toNNReal _ (hh i).le, mul_assoc, ← ht i] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hC i) (zero_le_one.trans hM))
    · have h := (ofBounded_chernoffApproxGenerator_hasGrowthBound F hM hF (hh i)).bound
        (t i) (t i).2
      rw [StronglyContinuousSemigroup.realOperator_coe] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hC i) (zero_le_one.trans hM))
  have hInv : Tendsto (fun i ↦ (Real.sqrt (n i : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hlimn))
  have hP_lim : Tendsto (fun i ↦ P i x) atTop (𝓝 0) := by
    apply ContinuousLinearMap.tendsto_apply_of_dense (g := (0 : X →L[ℝ] X))
      hD (Eventually.of_forall hP)
    intro y hy
    obtain ⟨z, hz⟩ := hlim y hy
    simp only [zero_apply]
    have hz' := (hz.sub_const (ω • y)).norm
    refine squeeze_zero_norm (fun i ↦ ?_) (by
      simpa only [zero_mul, mul_zero] using (hInv.mul hz').const_mul (C * M * (R : ℝ)))
    calc
      ‖P i y‖ ≤ Real.exp (ω * (t i : ℝ)) * M * (t i : ℝ) *
          ((Real.sqrt (n i : ℝ))⁻¹ * ‖chernoffApproxGenerator F ω (h i) y - ω • y‖) :=
        norm_pow_sub_chernoffApprox_le F (zero_le_one.trans hM) hF (hh i) (hn i) (ht i) y
      _ ≤ C * M * (R : ℝ) *
          ((Real.sqrt (n i : ℝ))⁻¹ * ‖chernoffApproxGenerator F ω (h i) y - ω • y‖) := by
        gcongr
        · exact hC i
        · exact hR i
  exact hP_lim

/-- Positive steps obtained by dividing bounded target times by step counts tending to infinity
approach zero from the right. -/
private theorem tendsto_stepSize_nhdsWithin_zero {n : ℕ → ℕ} {t : ℕ → ℝ≥0}
    (hn : ∀ i, 0 < n i) (hlim : Tendsto n atTop atTop) (ht : ∀ i, 0 < t i)
    {R : ℝ≥0} (hR : ∀ i, t i ≤ R) :
    Tendsto (fun i ↦ (t i : ℝ) / (n i : ℝ)) atTop (𝓝[>] 0) := by
  have hn₀ (i : ℕ) : 0 < (n i : ℝ) := by exact_mod_cast hn i
  have hpos (i : ℕ) : 0 < (t i : ℝ) / (n i : ℝ) := div_pos (ht i) (hn₀ i)
  refine tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (g := fun i ↦ (R : ℝ) / (n i : ℝ))
    (fun i ↦ (hpos i).le) (fun i ↦ ?_) ?_, Eventually.of_forall hpos⟩
  · apply div_le_div_of_nonneg_right _ (hn₀ i).le
    exact_mod_cast hR i
  · have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hlim)).const_mul
      (R : ℝ)
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using h

/-- Chernoff convergence along arbitrary sequences of positive times in a bounded interval
and numbers of steps tending to infinity. -/
private theorem tendsto_chernoff_product_along
    (S : StronglyContinuousSemigroup X) (F : ℝ≥0 → X →L[ℝ] X) {M ω : ℝ} (hM : 1 ≤ M)
    (hF : ∀ t : ℝ≥0, ∀ n : ℕ, ‖F t ^ n‖ ≤ M * Real.exp (ω * n * t))
    (D : Submodule ℝ X) (hD : S.generator.HasCore D)
    (htangent : ∀ x : D, Tendsto (fun t : ℝ ↦ t⁻¹ • (F t.toNNReal x - x))
      (𝓝[>] 0) (𝓝 (S.generator ⟨x, hD.le_domain x.property⟩)))
    {n : ℕ → ℕ} (hn : ∀ i, 0 < n i) (hlimn : Tendsto n atTop atTop)
    {t : ℕ → ℝ≥0} (ht : ∀ i, 0 < t i) {R : ℝ≥0} (hR : ∀ i, t i ≤ R) (x : X) :
    Tendsto (fun i ↦ ((F (t i / (n i : ℝ≥0))) ^ n i) x - S (t i) x) atTop (𝓝 0) := by
  let h i := (t i : ℝ) / (n i : ℝ)
  have hn₀ (i : ℕ) : 0 < (n i : ℝ) := by exact_mod_cast hn i
  have hh (i : ℕ) : 0 < h i := div_pos (ht i) (hn₀ i)
  have htime (i : ℕ) : (t i : ℝ) = n i * h i := by
    rw [mul_comm, div_mul_cancel₀ _ (hn₀ i).ne']
  have hstep (i : ℕ) : (h i).toNNReal = t i / (n i : ℝ≥0) := by
    apply NNReal.eq
    simp only [Real.coe_toNNReal _ (hh i).le, NNReal.coe_div, NNReal.coe_natCast, h]
  let B i := chernoffApproxGenerator F ω (h i)
  let T i := StronglyContinuousSemigroup.ofBounded (B i)
  have hlim (v : D) : Tendsto (fun i ↦ B i v) atTop
      (𝓝 (S.generator ⟨v, hD.le_domain v.2⟩)) :=
    (tendsto_chernoffApproxGenerator_apply F ω (htangent v)).comp
      (tendsto_stepSize_nhdsWithin_zero hn hlimn ht hR)
  have hDraw : DenseRange (fun v : S.generator.domain ↦ (v : X)) := S.dense_domain.mono (by
    intro v hv
    have hv' : v ∈ S.generator.domain := by rwa [S.generator_domain]
    exact ⟨⟨v, hv'⟩, rfl⟩)
  have hD' : DenseRange (fun v : D ↦ (v : X)) :=
    denseRange_apply_graph_of_hasCore S.isClosed_generator hD Prod.fst continuous_fst hDraw
  have hDense : Dense (D : Set X) := by
    apply Dense.mono (s₁ := range (fun v : D ↦ (v : X))) _ hD'
    rintro _ ⟨v, rfl⟩
    exact v.2
  have h₁ := tendsto_pow_sub_chernoffApprox F hM hF hn hlimn hh htime hR hDense
    (fun v hv ↦ ⟨_, hlim ⟨v, hv⟩⟩) x
  obtain ⟨ωS, MS, hS⟩ := S.existsGrowthBound
  have hB (i : ℕ) : (T i).HasGrowthBound (max ω ωS) (max M MS) :=
    (ofBounded_chernoffApproxGenerator_hasGrowthBound F hM hF (hh i)).mono
      (le_max_left _ _) (le_max_left _ _)
  have hTK := semigroupsConvergeUniformlyOnCompacts_of_tendsto_generator_on_core B S hB
    (hS.mono (le_max_right _ _) (le_max_right _ _)) hD hlim
  have h₂ : Tendsto (fun i ↦ T i (t i) x - S (t i) x) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hTK x R ε hε] with i hi
    simpa only [dist_zero_right] using hi (t i) (hR i)
  have hsum := h₁.add h₂
  rw [add_zero] at hsum
  refine hsum.congr fun i ↦ ?_
  simp only [hstep, B, T]
  abel

/-- **24.18**, **Chernoff product formula**: a family `F` with `F 0 = 1`, the stability bound
`‖F t ^ n‖ ≤ M e^{ω n t}` and the tangent condition `t⁻¹ (F t x - x) → A x` on a core `D` of the
generator `A` of `S` satisfies `F (t / (n + 1)) ^ (n + 1) x → S t x` uniformly for `t ∈ [0, R]`,
for every `x` and `R`. No continuity of `t ↦ F t` is assumed. -/
theorem chernoff_product (S : StronglyContinuousSemigroup X)
    (F : ℝ≥0 → X →L[ℝ] X) (hF0 : F 0 = 1) {M ω : ℝ}
    (hbound : ∀ t : ℝ≥0, ∀ n : ℕ, ‖F t ^ n‖ ≤ M * Real.exp (ω * n * t))
    (D : Submodule ℝ X) (hD : S.generator.HasCore D)
    (htangent : ∀ x : D, Tendsto (fun t : ℝ ↦ t⁻¹ • (F (Real.toNNReal t) x - x))
      (𝓝[>] 0) (𝓝 (S.generator ⟨x, hD.le_domain x.property⟩))) (x : X) (R : ℝ≥0) :
    TendstoUniformlyOn (fun (n : ℕ) (t : ℝ≥0) ↦ (F (t / (n + 1 : ℝ≥0)) ^ (n + 1)) x)
      (fun t ↦ S t x) atTop (Set.Iic R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rw [eventually_atTop]
  by_contra! hbad
  choose k hk t ht hErr using hbad
  let n i := k i + 1
  have hn (i : ℕ) : 0 < n i := Nat.succ_pos _
  have hN : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun i ↦ (hk i).trans (Nat.le_succ _)) tendsto_id
  have htpos (i : ℕ) : 0 < t i := by
    by_contra! h
    have ht₀ : t i = 0 := le_antisymm h bot_le
    have hE := hErr i
    rw [ht₀, zero_div, hF0, one_pow, S.map_zero, ContinuousLinearMap.id_apply,
      one_apply_eq_self, dist_self] at hE
    exact hε.not_ge hE
  let M' := max M 1
  have hbound' (s : ℝ≥0) (j : ℕ) : ‖F s ^ j‖ ≤ M' * Real.exp (ω * j * s) :=
    (hbound s j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  have hlim := tendsto_chernoff_product_along S F (le_max_right M 1) hbound' D hD htangent
    hn hN htpos ht x
  obtain ⟨i, hi⟩ := ((Metric.tendsto_nhds.mp hlim) ε hε).exists
  simp only [dist_zero_right, n, Nat.cast_add, Nat.cast_one] at hi
  have hE := hErr i
  rw [dist_comm, dist_eq_norm] at hE
  exact hi.not_ge hE

end CKMA
