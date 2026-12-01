/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Analysis.Semigroups.GrowthBound

import CKMA.Analysis.Semigroup.Stability.OrbitCompletion
import CKMA.Analysis.Semigroup.Stability.ReflexiveRange
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Semigroups.Resolvent.Complex
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Long-time semigroup stability

Uniform boundedness, exponential operator-norm decay and strong orbit decay.
Gearhart–Prüss characterizes exponential stability of bounded complex Hilbert-space
semigroups by their imaginary-axis resolvents. The reflexive Arendt–Batty–Lyubich–Vũ
criterion uses countable imaginary spectrum and absence of generator eigenvalues.
Semigroups and complex generators reuse TauCeti; duality and limits use Mathlib.
Sources: GAPS 24.39 and 24.40.

## Main definitions

* `CKMA.IsBoundedSemigroup`: uniform operator-norm boundedness of a `C₀`-semigroup.
* `CKMA.IsExponentiallyStableSemigroup`: exponential operator-norm decay of a `C₀`-semigroup.
* `CKMA.IsStronglyStableSemigroup`: strong orbit decay to zero as `t → ∞`.
* `CKMA.HasPartialOperatorEigenvalue`: point-spectrum predicate for a partial linear operator.

## Main results

* `CKMA.isBoundedSemigroup_iff_exists_hasGrowthBound`,
  `CKMA.isExponentiallyStableSemigroup_iff_exists_hasGrowthBound`: the two norm conditions as
  TauCeti growth bounds `S.HasGrowthBound ω M`, with `ω = 0` and with some `ω < 0`.
* `CKMA.IsBoundedSemigroup.isExponentiallyStableSemigroup_of_norm_lt_one`: a bounded semigroup
  decays exponentially if one of its positive-time operators has norm less than one.
* `CKMA.gearhart_pruss`: the Gearhart–Prüss theorem characterizing exponential stability on Hilbert
  spaces via uniform resolvent bounds on the imaginary axis (**24.39**). Its proof uses TauCeti's
  complex generator resolvent as a Laplace transform and Hilbert-valued Plancherel.
* `CKMA.arendt_batty_lyubich_vu_reflexive`: the Arendt–Batty–Lyubich–Vũ strong stability
  theorem on reflexive Banach spaces (**24.40**).

## Implementation notes

For Arendt–Batty–Lyubich–Vũ, the orbit seminorm yields an isometric semigroup on its
completion. The resolvent on the completion has an imaginary spectral pole if the completion
is nonzero. Weak compactness of Abel averages on the original reflexive space shows that
absence of imaginary eigenvalues forces each shifted generator range to be dense.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*.
* W. Arendt and C. J. K. Batty, *Tauberian theorems and stability of one-parameter semigroups*.
* Yu. I. Lyubich and Vũ Quôc Phóng, *Asymptotic stability of linear differential equations in
  Banach spaces*.
-/

public section

noncomputable section

namespace CKMA

open Filter Topology TauCeti.Semigroups NormedSpace
open scoped NNReal

section Real

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniform boundedness of a semigroup on the entire nonnegative half-line. -/
@[expose]
def IsBoundedSemigroup (S : StronglyContinuousSemigroup X) : Prop :=
  ∃ M : ℝ, ∀ t : ℝ≥0, ‖S t‖ ≤ M

/-- Exponential decay in operator norm. -/
@[expose]
def IsExponentiallyStableSemigroup (S : StronglyContinuousSemigroup X) : Prop :=
  ∃ ε M : ℝ, 0 < ε ∧ ∀ t : ℝ≥0, ‖S t‖ ≤ M * Real.exp (-ε * t)

/-- Strong stability: every orbit tends to `0` as `t → ∞`. -/
@[expose]
def IsStronglyStableSemigroup (S : StronglyContinuousSemigroup X) : Prop :=
  ∀ x : X, Tendsto (fun t : ℝ≥0 ↦ S t x) atTop (𝓝 0)

/-- Unfolding uniform boundedness. -/
theorem isBoundedSemigroup_iff {S : StronglyContinuousSemigroup X} :
    IsBoundedSemigroup S ↔ ∃ M : ℝ, ∀ t : ℝ≥0, ‖S t‖ ≤ M :=
  Iff.rfl

/-- Unfolding exponential stability. -/
theorem isExponentiallyStableSemigroup_iff {S : StronglyContinuousSemigroup X} :
    IsExponentiallyStableSemigroup S ↔
      ∃ ε M : ℝ, 0 < ε ∧ ∀ t : ℝ≥0, ‖S t‖ ≤ M * Real.exp (-ε * t) :=
  Iff.rfl

/-- Unfolding strong stability. -/
theorem isStronglyStableSemigroup_iff {S : StronglyContinuousSemigroup X} :
    IsStronglyStableSemigroup S ↔ ∀ x : X, Tendsto (fun t : ℝ≥0 ↦ S t x) atTop (𝓝 0) :=
  Iff.rfl

/-- A semigroup is uniformly bounded iff it has a TauCeti growth bound with exponent `0`. -/
theorem isBoundedSemigroup_iff_exists_hasGrowthBound {S : StronglyContinuousSemigroup X} :
    IsBoundedSemigroup S ↔ ∃ M : ℝ, S.HasGrowthBound 0 M := by
  refine ⟨fun ⟨M, hM⟩ => ⟨max M 1, S.hasGrowthBound_of_bound (le_max_right _ _) fun t _ => ?_⟩,
    fun ⟨M, hM⟩ => ⟨M, fun t => ?_⟩⟩
  · rw [zero_mul, Real.exp_zero, mul_one, S.realOperator_def]
    exact (hM _).trans (le_max_left _ _)
  · simpa [S.realOperator_coe] using hM.bound t t.2

/-- A semigroup is exponentially stable iff it has a TauCeti growth bound with a negative
exponent. -/
theorem isExponentiallyStableSemigroup_iff_exists_hasGrowthBound
    {S : StronglyContinuousSemigroup X} :
    IsExponentiallyStableSemigroup S ↔ ∃ ω < 0, ∃ M : ℝ, S.HasGrowthBound ω M := by
  refine ⟨fun ⟨ε, M, hε, hM⟩ => ⟨-ε, neg_lt_zero.2 hε, max M 1,
    S.hasGrowthBound_of_bound (le_max_right _ _) fun t ht => ?_⟩,
    fun ⟨ω, hω, M, hM⟩ => ⟨-ω, M, neg_pos.2 hω, fun t => ?_⟩⟩
  · rw [S.realOperator_def, neg_mul]
    calc ‖S t.toNNReal‖ ≤ M * Real.exp (-ε * t.toNNReal) := hM _
      _ ≤ max M 1 * Real.exp (-(ε * t)) := by
        rw [Real.coe_toNNReal t ht, neg_mul]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  · simpa [S.realOperator_coe] using hM.bound t t.2

/-- A bounded semigroup which contracts strictly at one positive time decays exponentially. -/
theorem IsBoundedSemigroup.isExponentiallyStableSemigroup_of_norm_lt_one
    {S : StronglyContinuousSemigroup X} (hb : IsBoundedSemigroup S)
    {t₀ : ℝ≥0} (ht₀ : 0 < t₀) (hS : ‖S t₀‖ < 1) :
    IsExponentiallyStableSemigroup S := by
  obtain ⟨M, hM⟩ := hb
  let r : ℝ := max ‖S t₀‖ (1 / 2)
  have hr : 0 < r := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)
  have hr₁ : r < 1 := max_lt hS (by norm_num)
  have hlog : Real.log r < 0 := Real.log_neg hr hr₁
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have ht₀' : 0 < (t₀ : ℝ) := ht₀
  let ε : ℝ := -Real.log r / t₀
  have hε : 0 < ε := div_pos (neg_pos.mpr hlog) ht₀'
  refine ⟨ε, M / r, hε, fun t ↦ ?_⟩
  let n := ⌊(t : ℝ) / (t₀ : ℝ)⌋₊
  have htn : n • t₀ ≤ t := by
    rw [nsmul_eq_mul]
    exact_mod_cast (le_div_iff₀ ht₀').mp (Nat.floor_le (div_nonneg t.2 ht₀'.le))
  let s := t - n • t₀
  have hdecomp : s + n • t₀ = t := tsub_add_cancel_of_le htn
  have hpow : r ^ n ≤ Real.exp (-ε * (t : ℝ)) / r := by
    rw [le_div_iff₀ hr, ← pow_succ]
    calc
      r ^ (n + 1) = Real.exp (((n : ℝ) + 1) * Real.log r) := by
        rw [← Nat.cast_succ, Real.exp_nat_mul, Real.exp_log hr]
      _ ≤ Real.exp (-ε * (t : ℝ)) := Real.exp_le_exp.mpr (calc
        ((n : ℝ) + 1) * Real.log r ≤ (t / (t₀ : ℝ)) * Real.log r :=
          mul_le_mul_of_nonpos_right (Nat.lt_floor_add_one _).le hlog.le
        _ = -ε * (t : ℝ) := by dsimp only [ε]; ring)
  calc
    ‖S t‖ = ‖(S s).comp (S (n • t₀))‖ := by rw [← hdecomp, S.map_add]
    _ ≤ ‖S s‖ * ‖S (n • t₀)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ M * r ^ n := mul_le_mul (hM s) (S.norm_map_nsmul_le_pow t₀ (le_max_left _ _) n)
      (norm_nonneg _) hM₀
    _ ≤ M * (Real.exp (-ε * (t : ℝ)) / r) := mul_le_mul_of_nonneg_left hpow hM₀
    _ = (M / r) * Real.exp (-ε * (t : ℝ)) := by ring

end Real

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- `z` is an eigenvalue of the partial operator `A`: `A x = z • x` for some nonzero `x ∈ D(A)`. -/
@[expose]
def HasPartialOperatorEigenvalue (A : X →ₗ.[ℂ] X) (z : ℂ) : Prop :=
  ∃ x : A.domain, (x : X) ≠ 0 ∧ A x = z • (x : X)

omit [CompleteSpace X] in
/-- Unfolding the eigenvalue predicate. -/
theorem hasPartialOperatorEigenvalue_iff {A : X →ₗ.[ℂ] X} {z : ℂ} :
    HasPartialOperatorEigenvalue A z ↔ ∃ x : A.domain, (x : X) ≠ 0 ∧ A x = z • (x : X) :=
  Iff.rfl

section DampedOrbits

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A damped semigroup orbit, extended by zero to nonpositive times. -/
private def dampedOrbit (S : StronglyContinuousSemigroup E) (a : ℝ) (x : E) : ℝ → E :=
  (Ioi 0).indicator fun t ↦ Real.exp (-a * t) • S.realOperator t x

/-- The pointwise exponential bound for a damped orbit of a bounded semigroup. -/
private theorem norm_dampedOrbit_le {S : StronglyContinuousSemigroup E} {M : ℝ}
    (hb : S.HasGrowthBound 0 M) (a : ℝ) (x : E) {t : ℝ} (ht : 0 < t) :
    ‖dampedOrbit S a x t‖ ≤ (M * ‖x‖) * Real.exp (-a * t) := by
  have hS : ‖S.realOperator t‖ ≤ M := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hb.bound t ht.le
  rw [dampedOrbit, indicator_of_mem ht, norm_smul_of_nonneg (Real.exp_nonneg _), mul_comm]
  gcongr
  exact ((S.realOperator t).le_opNorm x).trans (by gcongr)

/-- A strictly positive damping rate gives an integrable orbit of a bounded semigroup. -/
private theorem integrable_dampedOrbit {S : StronglyContinuousSemigroup E} {M : ℝ}
    (hb : S.HasGrowthBound 0 M) {a : ℝ} (ha : 0 < a) (x : E) :
    Integrable (dampedOrbit S a x) := by
  rw [dampedOrbit, integrable_indicator_iff measurableSet_Ioi]
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul (M * ‖x‖)).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (hb.continuous_realOperator_apply x)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [dampedOrbit, indicator_of_mem ht] using norm_dampedOrbit_le hb a x ht

/-- A strictly positive damping rate gives a square-integrable orbit whose quadratic integral
is bounded by the square integral of its exponential envelope. -/
private theorem memLp_integral_norm_sq_dampedOrbit_le {S : StronglyContinuousSemigroup E} {M : ℝ}
    (hb : S.HasGrowthBound 0 M) {a : ℝ} (ha : 0 < a) (x : E) :
    MemLp (dampedOrbit S a x) 2 ∧ ∫ t, ‖dampedOrbit S a x t‖ ^ 2 ≤ (M * ‖x‖) ^ 2 / (2 * a) := by
  let g : ℝ → ℝ := (Ioi 0).indicator fun t ↦ (M * ‖x‖) ^ 2 * Real.exp (-2 * a * t)
  have hrate : -2 * a < 0 := by linarith
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).2
    ((integrableOn_exp_mul_Ioi hrate 0).const_mul _)
  have hbd (t : ℝ) : ‖dampedOrbit S a x t‖ ^ 2 ≤ g t := by
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_dampedOrbit_le hb a x ht) 2
      have hexp : Real.exp (-a * t) ^ 2 = Real.exp (-2 * a * t) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      simpa only [g, indicator_of_mem ht, mul_pow, hexp] using hle
    · dsimp only [g]
      rw [dampedOrbit, indicator_of_notMem ht, indicator_of_notMem ht, norm_zero,
        zero_pow two_ne_zero]
  have hf := (integrable_dampedOrbit hb ha x).1
  have hfi : Integrable (fun t ↦ ‖dampedOrbit S a x t‖ ^ 2) :=
    hg.mono' (hf.norm.pow 2) (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hbd t)
  refine ⟨(memLp_two_iff_integrable_sq_norm hf).mpr hfi, (integral_mono hfi hg hbd).trans_eq ?_⟩
  dsimp only [g]
  rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_mul_Ioi hrate]
  simp only [mul_zero, Real.exp_zero, neg_mul, neg_div_neg_eq]
  ring

/-- The norm at time `T` is bounded by the quadratic integral of the damped orbit up to
a constant independent of the damping rate, provided `a T ≤ 1`. -/
private theorem time_mul_norm_realOperator_sq_le_integral_dampedOrbit
    {S : StronglyContinuousSemigroup E} {M a T : ℝ} (hb : S.HasGrowthBound 0 M)
    (ha : 0 < a) (hT : 0 < T) (haT : a * T ≤ 1) (x : E) :
    T * ‖S.realOperator T x‖ ^ 2 ≤
      (M * Real.exp 1) ^ 2 * ∫ t, ‖dampedOrbit S a x t‖ ^ 2 := by
  have hp (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
      ‖S.realOperator T x‖ ^ 2 ≤ (M * Real.exp 1) ^ 2 * ‖dampedOrbit S a x t‖ ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hM : ‖S.realOperator (T - t)‖ ≤ M := by
      simpa only [zero_mul, Real.exp_zero, mul_one] using hb.bound _ (sub_nonneg.mpr ht.2)
    calc
      ‖S.realOperator T x‖ = ‖S.realOperator (T - t) (S.realOperator t x)‖ := by
        rw [← S.realOperator_add_apply _ _ (sub_nonneg.mpr ht.2) ht.1.le, sub_add_cancel]
      _ ≤ M * ‖S.realOperator t x‖ :=
        ((S.realOperator (T - t)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
      _ ≤ M * Real.exp 1 * ‖dampedOrbit S a x t‖ := by
        rw [dampedOrbit, indicator_of_mem ht.1, norm_smul_of_nonneg (Real.exp_nonneg _)]
        have hrate : 0 ≤ 1 + -a * t := by
          linarith only [mul_le_mul_of_nonneg_left ht.2 ha.le, haT]
        have he : 1 ≤ Real.exp 1 * Real.exp (-a * t) := by
          rw [← Real.exp_add]
          exact Real.exp_zero.symm.trans_le (Real.exp_le_exp.mpr hrate)
        simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right he (norm_nonneg (S.realOperator t x)))
          (zero_le_one.trans hb.one_le)
  have hf := (memLp_integral_norm_sq_dampedOrbit_le hb ha x).1
  have hInt := ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).const_mul
    ((M * Real.exp 1) ^ 2)
  have hconst : IntegrableOn (fun _ ↦ ‖S.realOperator T x‖ ^ 2) (Ioc (0 : ℝ) T) :=
    integrableOn_const (by simp)
  calc
    T * ‖S.realOperator T x‖ ^ 2 = ∫ t in Ioc (0 : ℝ) T, ‖S.realOperator T x‖ ^ 2 := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hT.le, sub_zero, smul_eq_mul]
    _ ≤ ∫ t in Ioc (0 : ℝ) T, (M * Real.exp 1) ^ 2 * ‖dampedOrbit S a x t‖ ^ 2 :=
      setIntegral_mono_on hconst hInt.integrableOn measurableSet_Ioc hp
    _ ≤ ∫ t, (M * Real.exp 1) ^ 2 * ‖dampedOrbit S a x t‖ ^ 2 :=
      integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ ↦ by positivity) hInt
    _ = _ := integral_const_mul _ _

end DampedOrbits

omit [CompleteSpace X] in
/-- A resolvent at distance at most `1/(2 C)` from one of norm at most `C` has norm at most
`2 C`, by the resolvent identity. -/
private theorem norm_resolvent_le_two_mul {A : X →ₗ.[ℂ] X} {ζ η : ℂ}
    (hζ : ζ ∈ A.resolventSet) (hη : η ∈ A.resolventSet) {C : ℝ}
    (hR : ‖A.resolvent ζ‖ ≤ C) (hd : ‖η - ζ‖ * C ≤ 1 / 2) :
    ‖A.resolvent η‖ ≤ 2 * C := by
  have hId := LinearPMap.resolvent_sub_resolvent hζ hη
  have hEq : A.resolvent η = A.resolvent ζ -
      (η - ζ) • ((A.resolvent ζ).comp (A.resolvent η)) := by
    rw [← hId, sub_sub_cancel]
  have hbound : ‖A.resolvent η‖ ≤ C + (1 / 2) * ‖A.resolvent η‖ := calc
    ‖A.resolvent η‖ = ‖A.resolvent ζ -
        (η - ζ) • ((A.resolvent ζ).comp (A.resolvent η))‖ := congrArg norm hEq
    _ ≤ ‖A.resolvent ζ‖ + ‖(η - ζ) • ((A.resolvent ζ).comp (A.resolvent η))‖ :=
      norm_sub_le _ _
    _ ≤ C + ‖η - ζ‖ * (C * ‖A.resolvent η‖) := by
      rw [norm_smul]
      gcongr
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
    _ ≤ C + (1 / 2) * ‖A.resolvent η‖ := by rw [← mul_assoc]; gcongr
  linarith

omit [CompleteSpace X] in
/-- Pointwise comparison of resolvents, using a bound for the norm at the first parameter. -/
private theorem norm_resolvent_apply_le_mul {A : X →ₗ.[ℂ] X} {ζ η : ℂ}
    (hζ : ζ ∈ A.resolventSet) (hη : η ∈ A.resolventSet) {C : ℝ}
    (hR : ‖A.resolvent ζ‖ ≤ C) (hd : ‖η - ζ‖ ≤ 1) (x : X) :
    ‖A.resolvent ζ x‖ ≤ (1 + C) * ‖A.resolvent η x‖ := by
  have hEq := eq_add_of_sub_eq (LinearPMap.resolvent_sub_resolvent_apply hζ hη x)
  calc
    ‖A.resolvent ζ x‖ = ‖A.resolvent η x + (η - ζ) • A.resolvent ζ (A.resolvent η x)‖ :=
      congrArg norm (hEq.trans (add_comm _ _))
    _ ≤ ‖A.resolvent η x‖ + ‖(η - ζ) • A.resolvent ζ (A.resolvent η x)‖ := norm_add_le _ _
    _ ≤ ‖A.resolvent η x‖ + 1 * (C * ‖A.resolvent η x‖) := by
      rw [norm_smul]
      gcongr
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
    _ = (1 + C) * ‖A.resolvent η x‖ := by ring

section GearhartPruss

open MeasureTheory Set
open scoped FourierTransform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Fourier transform of the damped orbit is the Laplace-transform resolvent on a vertical
line, with the Fourier convention `exp (-2πi ξ t)`. -/
private theorem fourier_dampedOrbit {S : StronglyContinuousSemigroup H} (hS : S.IsComplexLinear)
    {M a : ℝ} (hb : S.HasGrowthBound 0 M) (ha : 0 < a) (x : H) (ξ : ℝ) :
    𝓕 (dampedOrbit S a x) ξ =
      (S.complexGenerator hS).resolvent ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) x := by
  have hre : 0 < ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I).re := by
    simpa [Complex.mul_re] using ha
  -- Express the transform by TauCeti's complex Laplace resolvent formula.
  rw [S.resolvent_complexGenerator_apply hS hb hre, Real.fourier_real_eq_integral_exp_smul]
  have hind : (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) •
      dampedOrbit S a x t) = (Ioi 0).indicator (fun t : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) •
          (Real.exp (-a * t) • S.realOperator t x)) := by
    funext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [dampedOrbit, indicator_of_mem ht, indicator_of_mem ht]
    · rw [dampedOrbit, indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]
  rw [hind, integral_indicator measurableSet_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [← algebraMap_smul ℂ (Real.exp (-a * t)), Complex.coe_algebraMap, Complex.ofReal_exp,
    smul_smul, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- Plancherel for the damped orbit, expressed as a quadratic integral. -/
private theorem integral_norm_sq_fourier_dampedOrbit {S : StronglyContinuousSemigroup H}
    {M a : ℝ} (hb : S.HasGrowthBound 0 M) (ha : 0 < a) (x : H) :
    ∫ ξ, ‖𝓕 (dampedOrbit S a x) ξ‖ ^ 2 = ∫ t, ‖dampedOrbit S a x t‖ ^ 2 := by
  have hf := integrable_dampedOrbit hb ha x
  have hf₂ := (memLp_integral_norm_sq_dampedOrbit_le hb ha x).1
  have hInt : ∫ ξ, ‖𝓕 (dampedOrbit S a x) ξ‖ ^ 2 =
      ∫ ξ, ‖(𝓕 (hf₂.toLp (dampedOrbit S a x)) : Lp H 2 volume) ξ‖ ^ 2 :=
    integral_congr_ae ((hf.coeFn_fourier_toLp hf₂).mono fun _ h ↦
      congrArg (fun y : H ↦ ‖y‖ ^ 2) h.symm)
  rw [hInt, Lp.integral_norm_sq_eq_norm_sq, Lp.norm_fourier_eq, hf₂.norm_toLp_sq]

/-- Square integrals of weakly damped orbits are bounded uniformly by comparing the two
vertical lines of the resolvent at real parts `a` and `1`. -/
private theorem integral_norm_sq_dampedOrbit_le_of_norm_resolvent
    {S : StronglyContinuousSemigroup H} (hS : S.IsComplexLinear)
    {M C : ℝ} (hb : S.HasGrowthBound 0 M)
    (haxis : ∀ β : ℝ, (β : ℂ) * Complex.I ∈ (S.complexGenerator hS).resolventSet)
    (hC : ∀ β : ℝ, ‖(S.complexGenerator hS).resolvent ((β : ℂ) * Complex.I)‖ ≤ C)
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (haC : a * C ≤ 1 / 2) (x : H) :
    ∫ t, ‖dampedOrbit S a x t‖ ^ 2 ≤ ((1 + 2 * C) * M) ^ 2 * ‖x‖ ^ 2 := by
  have hright (b : ℝ) (hb' : 0 < b) (β : ℝ) :
      (b : ℂ) + (β : ℂ) * Complex.I ∈ (S.complexGenerator hS).resolventSet :=
    S.mem_resolventSet_complexGenerator hS hb (by simpa [Complex.mul_re] using hb')
  have hcomp (ξ : ℝ) :
      ‖𝓕 (dampedOrbit S a x) ξ‖ ≤ (1 + 2 * C) * ‖𝓕 (dampedOrbit S 1 x) ξ‖ := by
    let β := 2 * Real.pi * ξ
    have hpos := hright a ha β
    have hnorm := norm_resolvent_le_two_mul (haxis β) hpos (hC β) (by
      simpa only [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ha.le] using haC)
    rw [fourier_dampedOrbit hS hb ha, fourier_dampedOrbit hS hb zero_lt_one]
    refine norm_resolvent_apply_le_mul hpos (hright 1 zero_lt_one β) hnorm ?_ x
    rw [add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha₁)]
    exact sub_le_self _ ha.le
  have hInt (b : ℝ) (hb' : 0 < b) :
      Integrable (fun ξ ↦ ‖𝓕 (dampedOrbit S b x) ξ‖ ^ 2) := by
    have hL₂ := (integrable_dampedOrbit hb hb' x).memLp_fourier_two
      (memLp_integral_norm_sq_dampedOrbit_le hb hb' x).1
    exact (memLp_two_iff_integrable_sq_norm hL₂.aestronglyMeasurable).mp hL₂
  calc
    ∫ t, ‖dampedOrbit S a x t‖ ^ 2 = ∫ ξ, ‖𝓕 (dampedOrbit S a x) ξ‖ ^ 2 :=
      (integral_norm_sq_fourier_dampedOrbit hb ha x).symm
    _ ≤ ∫ ξ, (1 + 2 * C) ^ 2 * ‖𝓕 (dampedOrbit S 1 x) ξ‖ ^ 2 :=
      integral_mono (hInt a ha) ((hInt 1 zero_lt_one).const_mul _) fun ξ ↦ by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hcomp ξ) _
    _ = (1 + 2 * C) ^ 2 * ∫ t, ‖dampedOrbit S 1 x t‖ ^ 2 := by
      rw [integral_const_mul, integral_norm_sq_fourier_dampedOrbit hb zero_lt_one]
    _ ≤ (1 + 2 * C) ^ 2 * ((M * ‖x‖) ^ 2 / (2 * 1)) := mul_le_mul_of_nonneg_left
      (memLp_integral_norm_sq_dampedOrbit_le hb zero_lt_one x).2 (sq_nonneg _)
    _ ≤ (1 + 2 * C) ^ 2 * (M * ‖x‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (div_le_self (sq_nonneg _) (by norm_num : (1 : ℝ) ≤ 2 * 1))
        (sq_nonneg _)
    _ = ((1 + 2 * C) * M) ^ 2 * ‖x‖ ^ 2 := by ring

/-- Uniform resolvent control on the imaginary axis yields a strict contraction in operator
norm at a sufficiently large time, using the uniform quadratic integral estimate. -/
private theorem exists_pos_norm_lt_one_of_norm_resolvent {S : StronglyContinuousSemigroup H}
    (hS : S.IsComplexLinear) {M C : ℝ} (hb : S.HasGrowthBound 0 M) (hC₁ : 1 ≤ C)
    (haxis : ∀ β : ℝ, (β : ℂ) * Complex.I ∈ (S.complexGenerator hS).resolventSet)
    (hC : ∀ β : ℝ, ‖(S.complexGenerator hS).resolvent ((β : ℂ) * Complex.I)‖ ≤ C) :
    ∃ t : ℝ≥0, 0 < t ∧ ‖S t‖ < 1 := by
  have hCp := zero_lt_one.trans_le hC₁
  have hMp := zero_lt_one.trans_le hb.one_le
  let L := (M * Real.exp 1) ^ 2 * ((1 + 2 * C) * M) ^ 2
  have hLp : 0 < L := by dsimp only [L]; positivity
  let T := 4 * L + 1
  have hT : 0 < T := by dsimp only [T]; positivity
  let a := min (1 / (2 * C)) (1 / (T + 1))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have haT' : a ≤ 1 / (T + 1) := min_le_right _ _
  have ha₁ : a ≤ 1 := haT'.trans ((div_le_one (by positivity)).mpr (by linarith only [hT]))
  have haC : a * C ≤ 1 / 2 := calc
    a * C ≤ (1 / (2 * C)) * C := mul_le_mul_of_nonneg_right (min_le_left _ _) hCp.le
    _ = 1 / 2 := by field_simp
  have haT : a * T ≤ 1 := calc
    a * T ≤ (1 / (T + 1)) * T := mul_le_mul_of_nonneg_right haT' hT.le
    _ = T / (T + 1) := by ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)
  have hle (x : H) : ‖S.realOperator T x‖ ≤ (1 / 2) * ‖x‖ := by
    have he := time_mul_norm_realOperator_sq_le_integral_dampedOrbit hb ha hT haT x
    have he' := integral_norm_sq_dampedOrbit_le_of_norm_resolvent hS hb haxis hC ha ha₁ haC x
    have hTx : T * ‖S.realOperator T x‖ ^ 2 ≤ L * ‖x‖ ^ 2 := by
      simpa only [L, mul_assoc] using he.trans (mul_le_mul_of_nonneg_left he' (sq_nonneg _))
    have hs : L * (4 * ‖S.realOperator T x‖ ^ 2) ≤ L * ‖x‖ ^ 2 := calc
      L * (4 * ‖S.realOperator T x‖ ^ 2) = 4 * L * ‖S.realOperator T x‖ ^ 2 := by ring
      _ ≤ T * ‖S.realOperator T x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)
      _ ≤ _ := hTx
    have hs' := le_of_mul_le_mul_left hs hLp
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by nlinarith only [hs'])
  refine ⟨T.toNNReal, Real.toNNReal_pos.mpr hT, ?_⟩
  rw [← S.realOperator_def]
  exact lt_of_le_of_lt ((S.realOperator T).opNorm_le_bound (by norm_num) hle) (by norm_num)

/-- **24.39**, Gearhart–Prüss for a uniformly bounded semigroup on a complex Hilbert space.
This interface includes the uniform bound `IsBoundedSemigroup`. -/
theorem gearhart_pruss {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    (hb : IsBoundedSemigroup S) :
    IsExponentiallyStableSemigroup S ↔
      (∀ β : ℝ, (β : ℂ) * Complex.I ∈ (S.complexGenerator hS).resolventSet) ∧
      ∃ C : ℝ, ∀ β : ℝ, ‖(S.complexGenerator hS).resolvent ((β : ℂ) * Complex.I)‖ ≤ C := by
  constructor
  · intro h
    obtain ⟨ω, hω, M, hM⟩ := isExponentiallyStableSemigroup_iff_exists_hasGrowthBound.mp h
    have hre (β : ℝ) : (((β : ℂ) * Complex.I) : ℂ).re = 0 := by simp [Complex.mul_re]
    exact ⟨fun β ↦ S.mem_resolventSet_complexGenerator hS hM (by simpa only [hre]),
      M / (-ω), fun β ↦ by
        simpa only [hre, zero_sub] using S.norm_resolvent_complexGenerator_le (lambda :=
          (β : ℂ) * Complex.I) hS hM (by simpa only [hre])⟩
  · rintro ⟨haxis, C, hC⟩
    obtain ⟨M, hM⟩ := isBoundedSemigroup_iff_exists_hasGrowthBound.mp hb
    obtain ⟨t, ht, hnorm⟩ := exists_pos_norm_lt_one_of_norm_resolvent hS hM (le_max_right C 1)
      haxis (fun β ↦ (hC β).trans (le_max_left _ _))
    exact hb.isExponentiallyStableSemigroup_of_norm_lt_one ht hnorm

end GearhartPruss

omit [CompleteSpace X] in
/-- **24.40**, the reflexive Arendt–Batty–Lyubich–Vũ criterion: a bounded semigroup on a
reflexive complex Banach space whose generator has countable spectrum on the imaginary axis and
no purely imaginary eigenvalue is strongly stable. -/
theorem arendt_batty_lyubich_vu_reflexive (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (hb : IsBoundedSemigroup S)
    (hr : Function.Surjective (inclusionInDoubleDual ℂ X))
    (hcount : ((S.complexGenerator hS).spectrum ∩ {z | z.re = 0}).Countable)
    (hpoint : ∀ β : ℝ, ¬ HasPartialOperatorEigenvalue (S.complexGenerator hS) ((β : ℂ) * Complex.I))
      :
    IsStronglyStableSemigroup S := by
  let _ : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hr
  obtain ⟨M, hM⟩ := isBoundedSemigroup_iff_exists_hasGrowthBound.mp hb
  intro x
  apply tendsto_orbit_atTop_zero_of_countable_axis_spectrum_of_denseRange hS hM hcount _ x
  intro z hz
  by_contra hd
  obtain ⟨y, hy, hAy⟩ := exists_generator_eigenvector_of_not_dense_range_reflexive hS hM hr hz hd
  have he : z = (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz]
  rw [he] at hAy
  exact hpoint z.im (hasPartialOperatorEigenvalue_iff.mpr ⟨y, hy, hAy⟩)

end CKMA
