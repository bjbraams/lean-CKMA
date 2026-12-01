/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.Polynomial.OneSidedApproximation
import TauCeti.Analysis.SpecialFunctions.Ramp
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Support

/-!
# Karamata's Tauberian theorem

The Laplace–Stieltjes asymptotic of a positive measure on the nonnegative half-line
is equivalent to the regular-variation asymptotic of its cumulative mass. For the
Tauberian implication, exponentially weighted and rescaled measures converge on
polynomials in the negative exponential. One-sided polynomial approximation then
gives convergence of the cumulative mass, using a Gamma model law for positive index
and a point mass at zero for index zero. For the Abelian implication, Tonelli writes
the transform as an exponential average of the cumulative mass, whose regular
variation gives a dyadic bound for dominated convergence.

The slowly varying factor requires only eventual positivity and limits under positive
dilations. Measurability of the cumulative mass follows from its monotonicity.

## Main definitions

* `CKMA.IsSlowlyVarying`: slow variation at infinity.
* `CKMA.nonnegativeCumulativeMass`, `CKMA.laplaceStieltjesTransform`: cumulative mass
  and Laplace–Stieltjes transform of a measure.

## Main result

* `CKMA.karamata_tauberian`: the equivalence for nonnegative indices (GAPS 50.29).
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Filter Topology Polynomial ProbabilityTheory
open scoped ENNReal BigOperators

/-- A slowly varying function is eventually positive and asymptotically invariant under every
positive dilation. Measurability is not part of the predicate. -/
@[expose]
def IsSlowlyVarying (L : ℝ → ℝ) : Prop :=
  (∀ᶠ x in atTop, 0 < L x) ∧ ∀ t : ℝ, 0 < t →
    Tendsto (fun x ↦ L (t * x) / L x) atTop (𝓝 1)

/-- The defining property of `CKMA.IsSlowlyVarying`. -/
theorem isSlowlyVarying_iff {L : ℝ → ℝ} :
    IsSlowlyVarying L ↔ (∀ᶠ x in atTop, 0 < L x) ∧ ∀ t : ℝ, 0 < t →
      Tendsto (fun x ↦ L (t * x) / L x) atTop (𝓝 1) :=
  Iff.rfl

/-- A slowly varying function is eventually positive. -/
theorem IsSlowlyVarying.eventually_pos {L : ℝ → ℝ} (hL : IsSlowlyVarying L) :
    ∀ᶠ x in atTop, 0 < L x :=
  hL.1

/-- A slowly varying function is asymptotically invariant under each positive dilation. -/
theorem IsSlowlyVarying.tendsto_div {L : ℝ → ℝ} (hL : IsSlowlyVarying L) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x ↦ L (t * x) / L x) atTop (𝓝 1) :=
  hL.2 t ht

/-- The cumulative mass on the nonnegative half-line. -/
@[expose]
def nonnegativeCumulativeMass (μ : Measure ℝ) (x : ℝ) : ℝ := (μ (Set.Icc 0 x)).toReal

/-- The defining formula of `CKMA.nonnegativeCumulativeMass`. -/
theorem nonnegativeCumulativeMass_def (μ : Measure ℝ) (x : ℝ) :
    nonnegativeCumulativeMass μ x = (μ (Set.Icc 0 x)).toReal :=
  rfl

/-- The real Laplace–Stieltjes transform of a positive measure. -/
@[expose]
def laplaceStieltjesTransform (μ : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ t, Real.exp (-s * t) ∂μ

/-- The defining formula of `CKMA.laplaceStieltjesTransform`. -/
theorem laplaceStieltjesTransform_def (μ : Measure ℝ) (s : ℝ) :
    laplaceStieltjesTransform μ s = ∫ t, Real.exp (-s * t) ∂μ :=
  rfl

/-- The exponentially reweighted Gamma law has the required cumulative mass at one. -/
private theorem karamata_gamma_weighted_unit_interval {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ t, (Set.Icc (0 : ℝ) 1).indicator Real.exp t ∂(gammaMeasure ρ 1)) =
      (Real.Gamma (1 + ρ))⁻¹ := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hρ one_pos]
  have heq (t : ℝ) :
      (1 ^ ρ / Real.Gamma ρ * t ^ (ρ - 1) * Real.exp (-(1 * t))) •
          (Set.Icc (0 : ℝ) 1).indicator Real.exp t =
      (Set.Icc (0 : ℝ) 1).indicator
        (fun u ↦ (Real.Gamma ρ)⁻¹ * u ^ (ρ - 1)) t := by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      simp only [Real.one_rpow, one_div, one_mul, smul_eq_mul]
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    · simp only [Set.indicator_of_notMem ht, smul_zero]
  simp_rw [heq]
  rw [setIntegral_indicator measurableSet_Icc]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Icc 0 1 = Set.Ioc 0 1 := by
    ext t
    constructor
    · exact fun h ↦ ⟨h.1, h.2.2⟩
    · exact fun h ↦ ⟨h.1, ⟨h.1.le, h.2⟩⟩
  rw [hinter, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < ρ - 1)),
    sub_add_cancel, Real.one_rpow, Real.zero_rpow hρ.ne', sub_zero,
    add_comm 1, Real.Gamma_add_one hρ.ne', mul_inv, one_div, mul_comm]

/-- An integer power of the exponential gives an integer Laplace parameter. -/
private theorem karamata_exp_neg_pow (n : ℕ) (t : ℝ) :
    Real.exp (-t) ^ n = Real.exp (-(n : ℝ) * t) := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- The limiting weighted law is Gamma for positive index and a point mass for index zero. -/
private theorem exists_karamata_model_measure {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ᵐ t ∂ν, 0 ≤ t) ∧ ν {1} = 0 ∧
      (∀ n : ℕ, (∫ t, Real.exp (-t) ^ n ∂ν) = ((n : ℝ) + 1) ^ (-ρ)) ∧
      (∫ t, (Set.Icc (0 : ℝ) 1).indicator Real.exp t ∂ν) = (Real.Gamma (1 + ρ))⁻¹ := by
  rcases eq_or_lt_of_le hρ with rfl | hp
  · refine ⟨Measure.dirac (0 : ℝ), inferInstance, ?_, ?_, ?_, ?_⟩
    · simp
    · rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp
    · intro n
      simp
    · simp
  · refine ⟨gammaMeasure ρ 1, isProbabilityMeasure_gammaMeasure hp one_pos, ?_,
      ?_, ?_, karamata_gamma_weighted_unit_interval hp⟩
    · have hs := (gammaMeasure ρ 1).support_mem_ae
      rw [TauCeti.Probability.support_gammaMeasure hp one_pos] at hs
      exact hs
    · rw [gammaMeasure]
      exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
    · intro n
      have h := TauCeti.Probability.mgf_id_gammaMeasure hp one_pos
        (t := -(n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [add_comm (n : ℝ) 1]
      simpa only [mgf, id_eq, div_one, sub_neg_eq_add, karamata_exp_neg_pow] using h

/-- Slow variation transfers the Laplace asymptotic to each dilated parameter. -/
private theorem karamataLaplaceScaled_tendsto (μ : Measure ℝ) {ρ : ℝ} {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun s ↦ laplaceStieltjesTransform μ s / (s ^ (-ρ) * L s⁻¹))
      (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (fun x ↦ laplaceStieltjesTransform μ (c / x) / (x ^ ρ * L x))
      atTop (𝓝 (c ^ (-ρ))) := by
  have hinv : Tendsto (fun x : ℝ ↦ c⁻¹ * x) atTop atTop :=
    tendsto_id.const_mul_atTop (inv_pos.mpr hc)
  have ht : Tendsto (fun x : ℝ ↦ c / x) atTop (𝓝[>] (0 : ℝ)) := by
    refine (tendsto_inv_atTop_nhdsGT_zero.comp hinv).congr' (.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [mul_inv_rev, inv_inv, div_eq_mul_inv, mul_comm]
  have hprod := ((h.comp ht).mul_const (c ^ (-ρ))).mul
    (hL.tendsto_div (inv_pos.mpr hc))
  simp only [one_mul, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos,
    hinv.eventually hL.eventually_pos] with x hx hLx hLcx
  have heq : (c / x)⁻¹ = c⁻¹ * x := by rw [inv_div, div_eq_mul_inv, mul_comm]
  have hpow : (c / x) ^ (-ρ) = c ^ (-ρ) * x ^ ρ := by
    rw [Real.div_rpow hc.le hx.le, Real.rpow_neg hx.le, div_inv_eq_mul]
  dsimp only [Function.comp_apply]
  rw [heq, hpow]
  have hLdiv : L (x / c) ≠ 0 := by simpa only [div_eq_mul_inv, mul_comm] using hLcx.ne'
  field_simp [hLx.ne', hLcx.ne', hLdiv, (Real.rpow_pos_of_pos hc _).ne',
    (Real.rpow_pos_of_pos hx _).ne']

/-- Polynomials in the negative exponential are bounded on the support of the model law. -/
private theorem karamataPolynomial_model_integrable {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ᵐ t ∂ν, 0 ≤ t) (p : ℝ[X]) :
    Integrable (fun t ↦ p.eval (Real.exp (-t))) ν := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1
    funext t
    exact eval_add
  | monomial n a =>
    simp only [eval_monomial]
    apply Integrable.const_mul _ a
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [hν] with t ht
    rw [karamata_exp_neg_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg n)) ht)

/-- A polynomial test of the rescaled measure after exponential weighting. -/
private def karamataPolynomialWeight (p : ℝ[X]) (x t : ℝ) : ℝ :=
  Real.exp (-(t / x)) * p.eval (Real.exp (-(t / x)))

/-- A monomial test is a single Laplace weight. -/
private theorem karamataPolynomialWeight_monomial (n : ℕ) (a x t : ℝ) :
    karamataPolynomialWeight (monomial n a) x t =
      a * Real.exp (-(((n : ℝ) + 1) / x) * t) := by
  rw [karamataPolynomialWeight, eval_monomial, karamata_exp_neg_pow,
    mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- Polynomial tests are integrable by the assumed Laplace-weight integrability. -/
private theorem karamataPolynomialWeight_integrable {μ : Measure ℝ}
    (hint : ∀ s : ℝ, 0 < s → Integrable (fun t ↦ Real.exp (-s * t)) μ)
    {x : ℝ} (hx : 0 < x) (p : ℝ[X]) :
    Integrable (karamataPolynomialWeight p x) μ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1
    funext t
    simp only [karamataPolynomialWeight, eval_add, Pi.add_apply, mul_add]
  | monomial n a =>
    exact ((hint _ (div_pos (by positivity) hx)).const_mul a).congr
      (.of_forall fun t ↦ (karamataPolynomialWeight_monomial n a x t).symm)

/-- The Laplace asymptotics give convergence for polynomial tests of the weighted law. -/
private theorem karamataPolynomial_test_tendsto (μ : Measure ℝ)
    (hint : ∀ s : ℝ, 0 < s → Integrable (fun t ↦ Real.exp (-s * t)) μ)
    {ρ : ℝ} {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (h : Tendsto (fun s ↦ laplaceStieltjesTransform μ s / (s ^ (-ρ) * L s⁻¹))
      (𝓝[>] (0 : ℝ)) (𝓝 1))
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ∀ᵐ t ∂ν, 0 ≤ t)
    (hmom : ∀ n : ℕ, (∫ t, Real.exp (-t) ^ n ∂ν) = ((n : ℝ) + 1) ^ (-ρ)) (p : ℝ[X]) :
    Tendsto (fun x ↦ (∫ t, karamataPolynomialWeight p x t ∂μ) / (x ^ ρ * L x))
      atTop (𝓝 (∫ t, p.eval (Real.exp (-t)) ∂ν)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, integral_add (karamataPolynomial_model_integrable hν p)
      (karamataPolynomial_model_integrable hν q)]
    refine (hp.add hq).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have heq : karamataPolynomialWeight (p + q) x =
        fun t ↦ karamataPolynomialWeight p x t + karamataPolynomialWeight q x t := by
      funext t
      simp only [karamataPolynomialWeight, eval_add, mul_add]
    rw [heq, integral_add (karamataPolynomialWeight_integrable hint hx p)
      (karamataPolynomialWeight_integrable hint hx q), add_div]
  | monomial n a =>
    simp only [eval_monomial, integral_const_mul, hmom, karamataPolynomialWeight_monomial,
      ← laplaceStieltjesTransform_def, mul_div_assoc]
    exact (karamataLaplaceScaled_tendsto μ hL (show 0 < (n : ℝ) + 1 by positivity) h).const_mul a

/-- The image of the cumulative-mass cutoff under the negative exponential. -/
private def karamataThreshold : ℝ := Real.exp (-1)

/-- The transformed cutoff is strictly positive. -/
private theorem karamataThreshold_pos : 0 < karamataThreshold := Real.exp_pos _

/-- A continuous ramp times the reciprocal of the transformed variable, clipped at the cutoff. -/
private def karamataRamp (b δ y : ℝ) : ℝ :=
  TauCeti.ramp b δ y / max y karamataThreshold

/-- The clipped reciprocal and the ramp are continuous. -/
private theorem karamataRamp_continuous (b δ : ℝ) : Continuous (karamataRamp b δ) :=
  (TauCeti.continuous_ramp b δ).div (continuous_id.max continuous_const)
    (fun y ↦ (karamataThreshold_pos.trans_le (le_max_right y _)).ne')

/-- The weighted ramp is nonnegative. -/
private theorem karamataRamp_nonneg (b δ y : ℝ) : 0 ≤ karamataRamp b δ y :=
  div_nonneg (TauCeti.ramp_nonneg _ _ _) (karamataThreshold_pos.le.trans (le_max_right _ _))

/-- The clipped reciprocal bounds the weighted ramp uniformly. -/
private theorem karamataRamp_le (b δ y : ℝ) : karamataRamp b δ y ≤ karamataThreshold⁻¹ := by
  refine (div_le_div_of_nonneg_right (TauCeti.ramp_le_one _ _ _)
    (karamataThreshold_pos.le.trans (le_max_right _ _))).trans ?_
  rw [← one_div]
  exact one_div_le_one_div_of_le karamataThreshold_pos (le_max_right _ _)

/-- Uniform boundedness gives integrability of the weighted ramp under a finite law. -/
private theorem karamataRamp_integrable {ν : Measure ℝ} [IsFiniteMeasure ν] (b δ : ℝ) :
    Integrable (fun t ↦ karamataRamp b δ (Real.exp (-t))) ν := by
  refine (integrable_const karamataThreshold⁻¹).mono'
    ((karamataRamp_continuous _ _).comp
      (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable ?_
  exact .of_forall fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (karamataRamp_nonneg _ _ _)]
    exact karamataRamp_le _ _ _

/-- Both ramp integrals approach the mass of the reweighted law at the unit cutoff. -/
private theorem karamataRamp_integral_tendsto (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hν1 : ν {1} = 0)
    {b δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hlo : ∀ n, karamataThreshold - δ n ≤ b n) (hhi : ∀ n, b n ≤ karamataThreshold) :
    Tendsto (fun n ↦ ∫ t, karamataRamp (b n) (δ n) (Real.exp (-t)) ∂ν)
      atTop (𝓝 (∫ t, (Set.Icc (0 : ℝ) 1).indicator Real.exp t ∂ν)) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun t ↦ karamataRamp (b n) (δ n) (Real.exp (-t))) ν :=
    ((karamataRamp_continuous _ _).comp
      (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ karamataThreshold⁻¹)
    hmeas (integrable_const _) (fun n ↦ .of_forall fun t ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (karamataRamp_nonneg _ _ _)]
    exact karamataRamp_le _ _ _
  have hne : ∀ᵐ t : ℝ ∂ν, t ≠ 1 := by
    have heq : {t : ℝ | ¬ t ≠ 1} = {1} := by ext; simp
    rwa [ae_iff, heq]
  filter_upwards [hν, hne] with t ht htne
  let y := Real.exp (-t)
  rcases lt_or_gt_of_ne htne with ht1 | ht1
  · have hy : karamataThreshold < y := Real.exp_lt_exp.mpr (by linarith)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.1 hδ0).2 (y - karamataThreshold) (sub_pos.mpr hy)]
      with n hn
    have hr : b n + δ n ≤ y := by linarith [hhi n]
    rw [Set.indicator_of_mem (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht, ht1.le⟩),
      karamataRamp, TauCeti.ramp_eq_one (hδ n) hr, max_eq_left hy.le, one_div]
    exact (Real.exp_neg t ▸ (inv_inv (Real.exp t))).symm
  · have hy : y < karamataThreshold := Real.exp_lt_exp.mpr (by linarith)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.1 hδ0).2 (karamataThreshold - y) (sub_pos.mpr hy)]
      with n hn
    have hr : y ≤ b n := by linarith [hlo n]
    have hnot : t ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ (not_le.mpr ht1) h.2
    have hz : TauCeti.ramp (b n) (δ n) (Real.exp (-t)) = 0 :=
      TauCeti.ramp_eq_zero (hδ n).le hr
    simp only [Set.indicator_of_notMem hnot, karamataRamp, hz, zero_div]

/-- The lower ramp bounds the discontinuous cumulative-mass test from below. -/
private theorem karamataRamp_lower_le {δ : ℝ} (hδ : 0 ≤ δ) {t : ℝ} (ht : 0 ≤ t) :
    karamataRamp karamataThreshold δ (Real.exp (-t)) ≤
      (Set.Icc (0 : ℝ) 1).indicator Real.exp t := by
  by_cases h : t ≤ 1
  · have hy : karamataThreshold ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    rw [Set.indicator_of_mem (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht, h⟩), karamataRamp,
      max_eq_left hy]
    refine (div_le_div_of_nonneg_right (TauCeti.ramp_le_one _ _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [one_div, Real.exp_neg, inv_inv]
  · have hy : Real.exp (-t) ≤ karamataThreshold := Real.exp_le_exp.mpr (by linarith)
    have hnot : t ∉ Set.Icc (0 : ℝ) 1 := fun ht ↦ h ht.2
    rw [Set.indicator_of_notMem hnot, karamataRamp]
    rw [TauCeti.ramp_eq_zero hδ hy, zero_div]

/-- The upper ramp bounds the discontinuous cumulative-mass test from above. -/
private theorem karamataRamp_upper_ge {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    (Set.Icc (0 : ℝ) 1).indicator Real.exp t ≤
      karamataRamp (karamataThreshold - δ) δ (Real.exp (-t)) := by
  by_cases h : t ≤ 1
  · have hy : karamataThreshold ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    rw [Set.indicator_of_mem (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht, h⟩), karamataRamp,
      TauCeti.ramp_eq_one hδ (by linarith), max_eq_left hy, one_div, Real.exp_neg, inv_inv]
  · have hnot : t ∉ Set.Icc (0 : ℝ) 1 := fun ht ↦ h ht.2
    rw [Set.indicator_of_notMem hnot]
    exact karamataRamp_nonneg _ _ _

/-- One-sided polynomial approximants squeeze the discontinuous test in model expectation. -/
private theorem exists_karamata_polynomial_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hν1 : ν {1} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : ℝ[X],
      (∀ t : ℝ, 0 ≤ t →
        p.eval (Real.exp (-t)) ≤ (Set.Icc (0 : ℝ) 1).indicator Real.exp t ∧
          (Set.Icc (0 : ℝ) 1).indicator Real.exp t ≤ q.eval (Real.exp (-t))) ∧
      (∫ t, (Set.Icc (0 : ℝ) 1).indicator Real.exp t ∂ν) - ε
        ≤ (∫ t, p.eval (Real.exp (-t)) ∂ν) ∧
      (∫ t, q.eval (Real.exp (-t)) ∂ν)
        ≤ (∫ t, (Set.Icc (0 : ℝ) 1).indicator Real.exp t ∂ν) + ε := by
  let δ (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let I := ∫ t, (Set.Icc (0 : ℝ) 1).indicator Real.exp t ∂ν
  have hδ (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hlo := karamataRamp_integral_tendsto ν hν hν1 hδ hδ0
    (b := fun _ ↦ karamataThreshold) (fun n ↦ sub_le_self _ (hδ n).le) (fun _ ↦ le_rfl)
  have hhi := karamataRamp_integral_tendsto ν hν hν1 hδ hδ0
    (b := fun n ↦ karamataThreshold - δ n) (fun _ ↦ le_rfl) (fun n ↦ sub_le_self _ (hδ n).le)
  have hlu := (tendsto_order.1 hlo).1 (I - ε / 2) (by dsimp only [I] at *; linarith)
  have huu := (tendsto_order.1 hhi).2 (I + ε / 2) (by dsimp only [I] at *; linarith)
  obtain ⟨n, hln, hun⟩ := (hlu.and huu).exists
  obtain ⟨p, hp⟩ := TauCeti.exists_polynomial_le_of_continuousOn (a := 0) (b := 1)
    (karamataRamp_continuous karamataThreshold (δ n)).continuousOn (half_pos hε)
  obtain ⟨q, hq⟩ := TauCeti.exists_polynomial_ge_of_continuousOn (a := 0) (b := 1)
    (karamataRamp_continuous (karamataThreshold - δ n) (δ n)).continuousOn (half_pos hε)
  have hexp (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  refine ⟨p, q, fun t ht ↦ ⟨(hp _ (hexp t ht)).2.trans (karamataRamp_lower_le (hδ n).le ht),
    (karamataRamp_upper_ge (hδ n) ht).trans (hq _ (hexp t ht)).1⟩, ?_, ?_⟩
  · have hi := karamataRamp_integrable (ν := ν) karamataThreshold (δ n)
    have hle := integral_mono_ae (hi.sub (integrable_const (ε / 2)))
      (karamataPolynomial_model_integrable hν p)
      (hν.mono fun t ht ↦ (hp _ (hexp t ht)).1)
    rw [integral_sub' hi (integrable_const _), integral_const, probReal_univ, one_smul] at hle
    exact (show I - ε ≤ _ by linarith [hln]).trans hle
  · have hi := karamataRamp_integrable (ν := ν) (karamataThreshold - δ n) (δ n)
    have hle := integral_mono_ae (karamataPolynomial_model_integrable hν q)
      (hi.add (integrable_const (ε / 2))) (hν.mono fun t ht ↦ (hq _ (hexp t ht)).2)
    rw [integral_add' hi (integrable_const _), integral_const, probReal_univ, one_smul] at hle
    exact hle.trans (show _ ≤ I + ε by linarith [hun])

/-- The Laplace weight at one bounds the mass of each lower half-line. -/
private theorem karamata_measure_Iic_lt_top {μ : Measure ℝ}
    (hi : Integrable (fun t : ℝ ↦ Real.exp (-t)) μ) (x : ℝ) : μ (Set.Iic x) < ∞ :=
  (measure_mono (fun _ ht ↦ Real.exp_le_exp.mpr (neg_le_neg ht))).trans_lt
    (hi.measure_ge_lt_top (Real.exp_pos (-x)))

/-- Integrating polynomial bounds gives bounds on the rescaled cumulative mass. -/
private theorem karamataPolynomialWeight_measure_bounds (μ : Measure ℝ)
    (hμ : μ (Set.Ici (0 : ℝ))ᶜ = 0)
    (hint : ∀ s : ℝ, 0 < s → Integrable (fun t ↦ Real.exp (-s * t)) μ)
    {p q : ℝ[X]}
    (hpq : ∀ t : ℝ, 0 ≤ t →
      p.eval (Real.exp (-t)) ≤ (Set.Icc (0 : ℝ) 1).indicator Real.exp t ∧
        (Set.Icc (0 : ℝ) 1).indicator Real.exp t ≤ q.eval (Real.exp (-t)))
    {x : ℝ} (hx : 0 < x) :
    (∫ t, karamataPolynomialWeight p x t ∂μ) ≤ nonnegativeCumulativeMass μ x ∧
      nonnegativeCumulativeMass μ x ≤ (∫ t, karamataPolynomialWeight q x t ∂μ) := by
  let f := (Set.Icc (0 : ℝ) x).indicator fun _ ↦ (1 : ℝ)
  have hfin : μ (Set.Icc 0 x) < ∞ :=
    (measure_mono Set.Icc_subset_Iic_self).trans_lt
      (karamata_measure_Iic_lt_top (by simpa only [neg_mul, one_mul] using hint 1 one_pos) x)
  have hf : Integrable f μ :=
    (integrableOn_const hfin.ne).integrable_indicator measurableSet_Icc
  have hν : ∀ᵐ t ∂μ, 0 ≤ t := ae_iff.mpr hμ
  have heq (t : ℝ) (ht : 0 ≤ t) :
      Real.exp (-(t / x)) * (Set.Icc (0 : ℝ) 1).indicator Real.exp (t / x) = f t := by
    by_cases htx : t ≤ x
    · rw [Set.indicator_of_mem (show t / x ∈ Set.Icc (0 : ℝ) 1 from
        ⟨div_nonneg ht hx.le, (div_le_one hx).2 htx⟩), Real.exp_neg,
        inv_mul_cancel₀ (Real.exp_ne_zero _)]
      exact (Set.indicator_of_mem (show t ∈ Set.Icc (0 : ℝ) x from ⟨ht, htx⟩)
        (fun _ : ℝ ↦ (1 : ℝ))).symm
    · rw [Set.indicator_of_notMem (fun h : t / x ∈ Set.Icc (0 : ℝ) 1 ↦ htx ((div_le_one hx).1 h.2)),
        mul_zero]
      exact (Set.indicator_of_notMem (fun h : t ∈ Set.Icc (0 : ℝ) x ↦ htx h.2)
        (fun _ : ℝ ↦ (1 : ℝ))).symm
  have hlower : ∀ᵐ t ∂μ, karamataPolynomialWeight p x t ≤ f t :=
    hν.mono fun t ht ↦ (mul_le_mul_of_nonneg_left (hpq (t / x) (div_nonneg ht hx.le)).1
      (Real.exp_pos _).le).trans_eq (heq t ht)
  have hupper : ∀ᵐ t ∂μ, f t ≤ karamataPolynomialWeight q x t :=
    hν.mono fun t ht ↦ (heq t ht).symm.le.trans (mul_le_mul_of_nonneg_left
      (hpq (t / x) (div_nonneg ht hx.le)).2 (Real.exp_pos _).le)
  have hfint : (∫ t, f t ∂μ) = nonnegativeCumulativeMass μ x := by
    dsimp only [f]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      mul_one, measureReal_def, nonnegativeCumulativeMass_def]
  rw [← hfint]
  exact ⟨integral_mono_ae (karamataPolynomialWeight_integrable hint hx p) hf hlower,
    integral_mono_ae hf (karamataPolynomialWeight_integrable hint hx q) hupper⟩

/-- The Tauberian implication follows by convergence of polynomial tests and squeezing. -/
private theorem karamata_tauberian_forward (μ : Measure ℝ)
    (hμ : μ (Set.Ici (0 : ℝ))ᶜ = 0)
    (hint : ∀ s : ℝ, 0 < s → Integrable (fun t ↦ Real.exp (-s * t)) μ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (h : Tendsto (fun s ↦ laplaceStieltjesTransform μ s / (s ^ (-ρ) * L s⁻¹))
      (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (fun x ↦ nonnegativeCumulativeMass μ x / (x ^ ρ * L x)) atTop
      (𝓝 ((Real.Gamma (1 + ρ))⁻¹)) := by
  obtain ⟨ν, hνp, hν, hν1, hmom, hmass⟩ := exists_karamata_model_measure hρ
  let : IsProbabilityMeasure ν := hνp
  let G := (Real.Gamma (1 + ρ))⁻¹
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨p, q, hpq, hp, hq⟩ := exists_karamata_polynomial_bounds ν hν hν1 (half_pos hε)
  rw [hmass] at hp hq
  have hpl : G - ε < ∫ t, p.eval (Real.exp (-t)) ∂ν := by dsimp only [G]; linarith
  have hqu : (∫ t, q.eval (Real.exp (-t)) ∂ν) < G + ε := by dsimp only [G]; linarith
  have hpLim := (tendsto_order.1
    (karamataPolynomial_test_tendsto μ hint hL h ν hν hmom p)).1 (G - ε) hpl
  have hqLim := (tendsto_order.1
    (karamataPolynomial_test_tendsto μ hint hL h ν hν hmom q)).2 (G + ε) hqu
  filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos, hpLim, hqLim]
    with x hx hLx hpx hqx
  obtain ⟨hle, hge⟩ := karamataPolynomialWeight_measure_bounds μ hμ hint hpq hx
  have hnorm : 0 ≤ x ^ ρ * L x := mul_nonneg (Real.rpow_nonneg hx.le _) hLx.le
  have hl := hpx.trans_le (div_le_div_of_nonneg_right hle hnorm)
  have hu := (div_le_div_of_nonneg_right hge hnorm).trans_lt hqx
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Finite Laplace mass at one gives finite mass on each cumulative interval. -/
private theorem karamata_measure_Icc_lt_top {μ : Measure ℝ}
    (hi : Integrable (fun t : ℝ ↦ Real.exp (-t)) μ) (x : ℝ) : μ (Set.Icc 0 x) < ∞ :=
  (measure_mono Set.Icc_subset_Iic_self).trans_lt (karamata_measure_Iic_lt_top hi x)

/-- The finite cumulative masses are monotone. -/
private theorem karamata_cumulative_monotone {μ : Measure ℝ}
    (hi : Integrable (fun t : ℝ ↦ Real.exp (-t)) μ) :
    Monotone (nonnegativeCumulativeMass μ) :=
  fun _ y h ↦ ENNReal.toReal_mono (karamata_measure_Icc_lt_top hi y).ne
    (measure_mono (Set.Icc_subset_Icc_right h))

/-- The finite-mass lower half-lines exhaust the measure. -/
private theorem karamata_sigmaFinite {μ : Measure ℝ}
    (hi : Integrable (fun t : ℝ ↦ Real.exp (-t)) μ) : SigmaFinite μ := by
  let S (n : ℕ) := Set.Iic (n : ℝ)
  refine Measure.sigmaFinite_of_countable (Set.countable_range S) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    exact karamata_measure_Iic_lt_top hi n
  · rw [Set.sUnion_range]
    exact Set.eq_univ_of_forall fun t ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact Set.mem_iUnion.mpr ⟨n, hn⟩

/-- Tonelli writes the Laplace transform as an exponential average of cumulative masses. -/
private theorem karamataLaplace_layerCake (μ : Measure ℝ) (hμ : μ (Set.Ici (0 : ℝ))ᶜ = 0)
    (hi : Integrable (fun t : ℝ ↦ Real.exp (-t)) μ) {x : ℝ} (hx : 0 < x) :
    laplaceStieltjesTransform μ x⁻¹ =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * nonnegativeCumulativeMass μ (x * t) := by
  let : SigmaFinite μ := karamata_sigmaFinite hi
  let ν := (volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))
  let w (t u : ℝ) : ℝ≥0∞ :=
    if t ∈ Set.Icc 0 (x * u) then ENNReal.ofReal (Real.exp (-u)) else 0
  have hw : Measurable (Function.uncurry w) := by
    have hS : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 (x * p.2)} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst (measurable_const.mul measurable_snd))
    exact Measurable.ite hS (by fun_prop) measurable_const
  have hleft : (∫⁻ t, ENNReal.ofReal (Real.exp (-x⁻¹ * t)) ∂μ) =
      ∫⁻ t, ∫⁻ u, w t u ∂ν ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [show ∀ᵐ t ∂μ, 0 ≤ t from ae_iff.mpr hμ] with t ht
    have heq : w t = (Set.Ici (t / x)).indicator (fun u ↦ ENNReal.ofReal (Real.exp (-u))) := by
      funext u
      have hp : t ∈ Set.Icc 0 (x * u) ↔ u ∈ Set.Ici (t / x) := by
        simp only [Set.mem_Icc, ht, true_and, Set.mem_Ici, div_le_iff₀ hx, mul_comm]
      simp only [w, hp, Set.indicator_apply]
    have hsub : Set.Ici (t / x) ⊆ Set.Ici (0 : ℝ) :=
      Set.Ici_subset_Ici.mpr (div_nonneg ht hx.le)
    have hset : (volume : Measure ℝ).restrict (Set.Ici (t / x)) =
        volume.restrict (Set.Ioi (t / x)) :=
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
    rw [heq, lintegral_indicator measurableSet_Ici]
    dsimp only [ν]
    rw [Measure.restrict_restrict measurableSet_Ici, Set.inter_eq_left.mpr hsub, hset,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi _)
        (.of_forall fun t ↦ Real.exp_nonneg (-t)), integral_exp_neg_Ioi]
    congr 2
    ring
  have hright : (∫⁻ u, ∫⁻ t, w t u ∂μ ∂ν) =
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u) *
        nonnegativeCumulativeMass μ (x * u)) := by
    rw [show ν = (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) from
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    apply lintegral_congr
    intro u
    have heq : (fun t ↦ w t u) = (Set.Icc 0 (x * u)).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (-u))) := by
      funext t
      simp only [w, Set.indicator_apply]
    rw [heq, lintegral_indicator_const measurableSet_Icc,
      ENNReal.ofReal_mul (Real.exp_nonneg _), nonnegativeCumulativeMass_def,
      ENNReal.ofReal_toReal (karamata_measure_Icc_lt_top hi _).ne, mul_comm]
  have heq := hleft.trans ((lintegral_lintegral_swap hw.aemeasurable).trans hright)
  have hμmeas : Measurable (nonnegativeCumulativeMass μ) :=
    (karamata_cumulative_monotone hi).measurable
  have hreal : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) *
      nonnegativeCumulativeMass μ (x * u)) = _ :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ mul_nonneg (Real.exp_nonneg _)
      ENNReal.toReal_nonneg) (by fun_prop)
  rw [laplaceStieltjesTransform_def,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.exp_nonneg _) (by fun_prop),
    hreal]
  exact congrArg ENNReal.toReal heq

/-- Slow variation gives the asymptotic at each positive cumulative-mass dilation. -/
private theorem karamataCumulative_scaled_tendsto (μ : Measure ℝ) {ρ : ℝ} {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) {t : ℝ} (ht : 0 < t)
    (h : Tendsto (fun x ↦ nonnegativeCumulativeMass μ x / (x ^ ρ * L x)) atTop
      (𝓝 ((Real.Gamma (1 + ρ))⁻¹))) :
    Tendsto (fun x ↦ nonnegativeCumulativeMass μ (t * x) / (x ^ ρ * L x)) atTop
      (𝓝 ((Real.Gamma (1 + ρ))⁻¹ * t ^ ρ)) := by
  have htlim : Tendsto (fun x : ℝ ↦ t * x) atTop atTop :=
    tendsto_id.const_mul_atTop ht
  have hp := ((h.comp htlim).mul_const (t ^ ρ)).mul (hL.tendsto_div ht)
  rw [mul_one] at hp
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos,
    htlim.eventually hL.eventually_pos] with x hx hLx hLtx
  dsimp only [Function.comp_apply]
  rw [Real.mul_rpow ht.le hx.le]
  field_simp [hLx.ne', hLtx.ne', (Real.rpow_pos_of_pos ht ρ).ne',
    (Real.rpow_pos_of_pos hx ρ).ne']

/-- An eventual doubling estimate gives a polynomial bound at arbitrary dilations. -/
private theorem le_cumulative_mul_of_doubling {U : ℝ → ℝ} (hU : Monotone U)
    (hU0 : ∀ x, 0 ≤ U x) {X : ℝ} (hX : 0 < X) {m : ℕ}
    (hdouble : ∀ y ≥ X, U (2 * y) ≤ (2 : ℝ) ^ m * U y)
    {x t : ℝ} (hx : X ≤ x) (ht : 0 < t) :
    U (t * x) ≤ (1 + (2 * t) ^ m) * U x := by
  have hx0 := hX.trans_le hx
  have hbase : U x ≤ (1 + (2 * t) ^ m) * U x :=
    le_mul_of_one_le_left (hU0 x) (le_add_of_nonneg_right (by positivity))
  by_cases ht1 : t ≤ 1
  · exact (hU (mul_le_of_le_one_left hx0.le ht1)).trans hbase
  obtain ⟨k, hk, hkt⟩ := exists_nat_pow_near (le_of_not_ge ht1)
    (by norm_num : (1 : ℝ) < 2)
  have hpow : (2 : ℝ) ^ (k + 1) ≤ 2 * t := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hk (by norm_num)
  have hind (k : ℕ) : U ((2 : ℝ) ^ k * x) ≤ ((2 : ℝ) ^ k) ^ m * U x := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hkx : X ≤ (2 : ℝ) ^ k * x :=
        hx.trans (le_mul_of_one_le_left hx0.le (one_le_pow₀ (by norm_num)))
      rw [pow_succ', mul_assoc]
      calc
        _ ≤ (2 : ℝ) ^ m * U ((2 : ℝ) ^ k * x) := hdouble _ hkx
        _ ≤ (2 : ℝ) ^ m * (((2 : ℝ) ^ k) ^ m * U x) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by rw [mul_pow, mul_assoc]
  calc
    U (t * x) ≤ U ((2 : ℝ) ^ (k + 1) * x) := hU (mul_le_mul_of_nonneg_right hkt.le hx0.le)
    _ ≤ ((2 : ℝ) ^ (k + 1)) ^ m * U x := hind (k + 1)
    _ ≤ (1 + (2 * t) ^ m) * U x := by
      apply mul_le_mul_of_nonneg_right _ (hU0 x)
      exact (pow_le_pow_left₀ (by positivity) hpow m).trans (le_add_of_nonneg_left zero_le_one)

/-- Regular variation of the cumulative mass gives an eventual doubling bound. -/
private theorem karamata_cumulative_doubling (μ : Measure ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (h : Tendsto (fun x ↦ nonnegativeCumulativeMass μ x / (x ^ ρ * L x)) atTop
      (𝓝 ((Real.Gamma (1 + ρ))⁻¹))) :
    ∃ m : ℕ, ∃ X : ℝ, 0 < X ∧
      ∀ x ≥ X, nonnegativeCumulativeMass μ (2 * x) ≤ (2 : ℝ) ^ m *
        nonnegativeCumulativeMass μ x := by
  let U := nonnegativeCumulativeMass μ
  let G := (Real.Gamma (1 + ρ))⁻¹
  have hG : 0 < G := inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
  obtain ⟨m, hm⟩ := exists_nat_gt ρ
  have hm' : (2 : ℝ) ^ ρ < (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hm
  have ht := karamataCumulative_scaled_tendsto μ hL (t := 2) (by norm_num) h
  have hratio : Tendsto (fun x ↦ (U (2 * x) / (x ^ ρ * L x)) / (U x / (x ^ ρ * L x))) atTop
      (𝓝 ((2 : ℝ) ^ ρ)) := by
    have hu := ht.div h hG.ne'
    change Tendsto _ _ (𝓝 (G * (2 : ℝ) ^ ρ / G)) at hu
    rw [mul_comm G, mul_div_cancel_right₀ _ hG.ne'] at hu
    exact hu
  have hult := (tendsto_order.1 hratio).2 _ hm'
  have hupos := (tendsto_order.1 h).1 0 hG
  have hevent : ∀ᶠ x in atTop, U (2 * x) ≤ (2 : ℝ) ^ m * U x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos, hupos, hult]
      with x hx hLx hpx hlx
    change 0 < U x / (x ^ ρ * L x) at hpx
    change (U (2 * x) / (x ^ ρ * L x)) / (U x / (x ^ ρ * L x)) < _ at hlx
    have hscale : 0 < x ^ ρ * L x := mul_pos (Real.rpow_pos_of_pos hx _) hLx
    have hUx := (lt_div_iff₀ hscale).mp hpx
    rw [zero_mul] at hUx
    rw [div_div_div_cancel_right₀ hscale.ne'] at hlx
    exact ((div_lt_iff₀ hUx).mp hlx).le
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hevent.and (eventually_gt_atTop (0 : ℝ)))
  exact ⟨m, X, (hX X le_rfl).2, fun x hx ↦ (hX x hx).1⟩

/-- The Abelian implication uses dominated convergence with a dyadic polynomial bound. -/
private theorem karamata_tauberian_backward (μ : Measure ℝ)
    (hμ : μ (Set.Ici (0 : ℝ))ᶜ = 0)
    (hi : Integrable (fun t : ℝ ↦ Real.exp (-t)) μ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (h : Tendsto (fun x ↦ nonnegativeCumulativeMass μ x / (x ^ ρ * L x)) atTop
      (𝓝 ((Real.Gamma (1 + ρ))⁻¹))) :
    Tendsto (fun s ↦ laplaceStieltjesTransform μ s / (s ^ (-ρ) * L s⁻¹))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let G := (Real.Gamma (1 + ρ))⁻¹
  let U := nonnegativeCumulativeMass μ
  let ν := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  have hγ : 0 < Real.Gamma (1 + ρ) := Real.Gamma_pos_of_pos (by linarith)
  have hG : 0 < G := inv_pos.mpr hγ
  have hU : Monotone U := karamata_cumulative_monotone hi
  have hU0 (x : ℝ) : 0 ≤ U x := ENNReal.toReal_nonneg
  have hUmeas : Measurable U := hU.measurable
  obtain ⟨m, X, hX, hdouble⟩ := karamata_cumulative_doubling μ hρ hL h
  let F (x t : ℝ) := Real.exp (-t) * (U (x * t) / (x ^ ρ * L x))
  let f (t : ℝ) := Real.exp (-t) * (G * t ^ ρ)
  let bound (t : ℝ) := (G + 1) * (Real.exp (-t) * (1 + (2 * t) ^ m))
  have hmeas : ∀ᶠ x in atTop, AEStronglyMeasurable (F x) ν := .of_forall fun x ↦ by
    dsimp only [F]
    fun_prop
  have hH : ∀ᶠ x in atTop, U x / (x ^ ρ * L x) < G + 1 :=
    (tendsto_order.1 h).2 _ (lt_add_one G)
  have hbound : ∀ᶠ x in atTop, ∀ᵐ t ∂ν, ‖F x t‖ ≤ bound t := by
    filter_upwards [eventually_ge_atTop X, hL.eventually_pos, hH] with x hx hLx hHx
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have hx0 := hX.trans_le hx
    have hscale : 0 < x ^ ρ * L x := mul_pos (Real.rpow_pos_of_pos hx0 _) hLx
    have hfac : 0 ≤ 1 + (2 * t) ^ m := by have : 0 < t := ht; positivity
    have hdom := le_cumulative_mul_of_doubling hU hU0 hX hdouble hx ht
    have hF : 0 ≤ F x t :=
      mul_nonneg (Real.exp_nonneg _) (div_nonneg (hU0 _) hscale.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hF]
    dsimp only [F, bound]
    rw [mul_left_comm (G + 1)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    rw [mul_comm x t]
    calc
      _ ≤ ((1 + (2 * t) ^ m) * U x) / (x ^ ρ * L x) :=
        div_le_div_of_nonneg_right hdom hscale.le
      _ = (1 + (2 * t) ^ m) * (U x / (x ^ ρ * L x)) := mul_div_assoc _ _ _
      _ ≤ _ := by
        rw [mul_comm (G + 1)]
        exact mul_le_mul_of_nonneg_left hHx.le hfac
  have hmInt : Integrable (fun t : ℝ ↦ Real.exp (-t) * t ^ m) ν := by
    have H := Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)
    simpa only [ν, IntegrableOn, add_sub_cancel_right, Real.rpow_natCast] using H
  have hboundInt : Integrable bound ν := by
    have H := (integrableOn_exp_neg_Ioi 0).add (hmInt.const_mul ((2 : ℝ) ^ m))
    refine (H.const_mul (G + 1)).congr (.of_forall fun t ↦ ?_)
    dsimp only [bound, Pi.add_apply]
    rw [mul_pow]
    ring
  have hpoint : ∀ᵐ t ∂ν, Tendsto (fun x ↦ F x t) atTop (𝓝 (f t)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    simpa only [F, f, mul_comm _ t] using
      (karamataCumulative_scaled_tendsto μ hL ht h).const_mul (Real.exp (-t))
  have hlim := tendsto_integral_filter_of_dominated_convergence bound hmeas hbound hboundInt hpoint
  have hfInt : (∫ t, f t ∂ν) = 1 := by
    have heq (t : ℝ) : f t = G * (Real.exp (-t) * t ^ ρ) := by
      dsimp only [f]
      rw [mul_left_comm]
    simp only [heq, integral_const_mul, ν]
    have hγeq : Real.Gamma (1 + ρ) = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ρ := by
      rw [Real.Gamma_eq_integral (by linarith), add_comm 1 ρ, add_sub_cancel_right]
    rw [← hγeq]
    exact inv_mul_cancel₀ hγ.ne'
  rw [hfInt] at hlim
  have hxlim : Tendsto
      (fun x ↦ laplaceStieltjesTransform μ x⁻¹ / (x ^ ρ * L x)) atTop (𝓝 1) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [karamataLaplace_layerCake μ hμ hi hx, ← integral_div]
    apply integral_congr_ae
    exact .of_forall fun t ↦ (mul_div_assoc _ _ _).symm
  refine (hxlim.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  dsimp only [Function.comp_apply]
  rw [inv_inv, Real.inv_rpow (le_of_lt hs), Real.rpow_neg (le_of_lt hs)]


/-- **50.29**. Karamata's Tauberian equivalence for positive measures supported on
the nonnegative half-line. Finite Laplace integrals at all positive parameters
give locally finite mass. The slowly varying factor is specified by dilation
limits and eventual positivity. -/
theorem karamata_tauberian (μ : Measure ℝ)
    (hμ : μ (Set.Ici (0 : ℝ))ᶜ = 0)
    (hint : ∀ s : ℝ, 0 < s → Integrable (fun t ↦ Real.exp (-s * t)) μ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (L : ℝ → ℝ) (hslow : IsSlowlyVarying L) :
    Tendsto (fun s ↦ laplaceStieltjesTransform μ s / (s ^ (-ρ) * L s⁻¹))
      (𝓝[>] (0 : ℝ)) (𝓝 1) ↔
    Tendsto (fun x ↦ nonnegativeCumulativeMass μ x / (x ^ ρ * L x)) atTop
      (𝓝 ((Real.Gamma (1 + ρ))⁻¹)) := by
  exact ⟨karamata_tauberian_forward μ hμ hint hρ hslow,
    karamata_tauberian_backward μ hμ (by simpa using hint 1 one_pos) hρ hslow⟩

end CKMA
