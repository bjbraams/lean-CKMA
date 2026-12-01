/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Probability.LargeDeviations.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.Exchangeability.ConditionallyIID.Const
import TauCeti.Probability.Exchangeability.ConditionallyIID.WeakConvergence

/-!
# Sanov's theorem (06.61)

Sanov's theorem is formulated in the weak topology of probability measures on a Polish
space. Empirical measures reuse the Tau Ceti contributors' finite-population construction
in `TauCeti.Probability.Process.EmpiricalMeasure`; the rate is Mathlib's relative entropy
`InformationTheory.klDiv`, a good rate function by TauCeti's lower semicontinuity and
tightness of its sublevels. The lower bound combines the empirical strong law
under the tilted product law with the entropy inequality for events. The upper bound
uses Chernoff tests and exponential tightness, transferring a finite compact cover to
every closed set.

## Main definitions

* `CKMA.empiricalProbability`: empirical measure of the first `n + 1` observations.
* `CKMA.sanovRate`: Sanov's rate, the relative entropy with respect to the sampling law.

## Main results

* `CKMA.sanov`: Sanov's large deviation theorem for empirical measures (**06.61**).
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

/-- The empirical probability measure, reusing TauCeti's finite-population construction. -/
@[expose]
def empiricalProbability {Ω E : Type*} [MeasurableSpace E]
    (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) : ProbabilityMeasure E :=
  TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i ω)

/-- Defining formula of `empiricalProbability`. -/
lemma empiricalProbability_def {Ω E : Type*} [MeasurableSpace E] (X : ℕ → Ω → E) (n : ℕ)
    (ω : Ω) :
    empiricalProbability X n ω =
      TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i ω) :=
  rfl

/-- Sanov's entropy rate, using Mathlib's relative entropy of probability measures. -/
@[expose]
def sanovRate {E : Type*} [MeasurableSpace E] (P : ProbabilityMeasure E)
    (ν : ProbabilityMeasure E) : ℝ≥0∞ := InformationTheory.klDiv ν.toMeasure P.toMeasure

/-- Defining formula of `sanovRate`. -/
lemma sanovRate_def {E : Type*} [MeasurableSpace E] (P ν : ProbabilityMeasure E) :
    sanovRate P ν = InformationTheory.klDiv ν.toMeasure P.toMeasure :=
  rfl

/-- Relative entropy is a good rate on a Polish Borel space. -/
private lemma isGoodRateFunction_sanovRate {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (P : ProbabilityMeasure E) :
    TauCeti.Probability.IsGoodRateFunction (sanovRate P) := by
  have hlsc : LowerSemicontinuous (sanovRate P) := by
    unfold sanovRate
    exact (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure (α := E)).comp
      (continuous_id.prodMk continuous_const)
  refine isGoodRateFunction_of_isCompact_nnreal hlsc fun a ↦ ?_
  let S : Set (ProbabilityMeasure E) := {ν | sanovRate P ν ≤ (a : ℝ≥0∞)}
  have hclosed : IsClosed S := by
    simpa [S, Set.preimage, Set.mem_Iic] using hlsc.isClosed_preimage (a : ℝ≥0∞)
  have hsing : IsTightMeasureSet ({(P : Measure E)} : Set (Measure E)) :=
    isTightMeasureSet_singleton
  have hent : IsTightMeasureSet
      {μ : Measure E | IsFiniteMeasure μ ∧
        InformationTheory.klDiv μ (P : Measure E) ≤ (a : ℝ≥0∞)} :=
    TauCeti.isTightMeasureSet_setOf_klDiv_le hsing ENNReal.coe_ne_top
  have hsub : {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ S} ⊆
      {μ : Measure E | IsFiniteMeasure μ ∧
        InformationTheory.klDiv μ (P : Measure E) ≤ (a : ℝ≥0∞)} := by
    intro μ hμ
    simp only [mem_ofPred_eq] at hμ ⊢
    obtain ⟨ν, hν, rfl⟩ := hμ
    exact ⟨inferInstance, by simpa [S, sanovRate] using hν⟩
  have htight : IsTightMeasureSet {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ S} :=
    IsTightMeasureSet.subset hent hsub
  have hcomp : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet htight
  rw [hclosed.closure_eq] at hcomp
  simpa [S] using hcomp

section Laws

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

private def sanovBlockLaw (P : ProbabilityMeasure E) (n : ℕ) : Measure (ProbabilityMeasure E) :=
  (Measure.pi (fun _ : Fin (n + 1) ↦ P.toMeasure)).map
    TauCeti.Probability.empiricalMeasureOfFintype

private instance (P : ProbabilityMeasure E) (n : ℕ) : IsProbabilityMeasure (sanovBlockLaw P n) :=
  (Measure.isProbabilityMeasure_map_iff
    TauCeti.Probability.measurable_empiricalMeasureOfFintype.aemeasurable).mpr inferInstance

omit [TopologicalSpace E] [PolishSpace E] [BorelSpace E] in
private theorem empLaw_eq_sanovBlockLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : ProbabilityMeasure E}
    {X : ℕ → Ω → E} (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P.toMeasure) (n : ℕ) :
    μ.map (empiricalProbability X n) = sanovBlockLaw P n := by
  let Z (ω : Ω) (i : Fin (n + 1)) := X i ω
  have hZ : Measurable Z := Measurable.of_eval fun i : Fin (n + 1) ↦ hm i
  have hpi : μ.map Z = Measure.pi (fun _ : Fin (n + 1) ↦ P.toMeasure) := by
    have hh := (hi.precomp (g := fun i : Fin (n + 1) ↦ (i : ℕ)) Fin.val_injective).map_fun_eq_pi_map
      (fun i : Fin (n + 1) ↦ (hm i).aemeasurable)
    simpa only [hlaw] using hh
  unfold sanovBlockLaw
  rw [← hpi, Measure.map_map TauCeti.Probability.measurable_empiricalMeasureOfFintype hZ]
  rfl

private theorem sanovBlockLaw_tendsto_one (P : ProbabilityMeasure E)
    {U : Set (ProbabilityMeasure E)} (hU : IsOpen U) (hPU : P ∈ U) :
    Tendsto (fun n ↦ sanovBlockLaw P n U) atTop (𝓝 1) := by
  let μ : Measure (ℕ → E) := Measure.infinitePi (fun _ : ℕ ↦ P.toMeasure)
  let X (i : ℕ) (x : ℕ → E) := x i
  have hm (i : ℕ) : Measurable (X i) := measurable_pi_apply i
  have hlaw (i : ℕ) : μ.map (X i) = P.toMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ P.toMeasure) i
  have hi : iIndepFun X μ := (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mpr <| by
    simp_rw [hlaw]
    change μ.map id = μ
    rw [Measure.map_id]
  have hIID : TauCeti.Probability.ConditionallyIIDWith μ X (fun _ ↦ P) :=
    TauCeti.Probability.conditionallyIIDWith_const_iff_iIndepFun_and_map_eq.mpr
      ⟨fun i ↦ (hm i).aemeasurable, hi, hlaw⟩
  let V (n : ℕ) := (empiricalProbability X n) ⁻¹' U
  have hem (n : ℕ) : Measurable (empiricalProbability X n) :=
    TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
      (Measurable.of_eval fun i : Fin (n + 1) ↦ hm i)
  have ht : Tendsto (fun n ↦ μ (V n)) atTop (𝓝 (μ univ)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop
      MeasurableSet.univ (As := V) (fun n ↦ hem n hU.measurableSet) ?_
    filter_upwards [hIID.tendsto_empiricalMeasure_ae] with x hx
    have he (n : ℕ) : empiricalProbability X n x =
        TauCeti.Probability.empiricalMeasure (fun i ↦ X i x) n := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [empiricalProbability_def, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
        TauCeti.Probability.empiricalMeasure_toMeasure, Fintype.card_fin]
      exact Fin.sum_univ_eq_sum_range
        (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (X i x)) (n + 1)
    have hV : ∀ᶠ n in atTop, empiricalProbability X n x ∈ U := by
      filter_upwards [hx.eventually (hU.mem_nhds hPU)] with n hn
      rw [he n]
      exact hn
    exact hV.mono fun _ hn ↦ iff_of_true hn (mem_univ _)
  have he (n : ℕ) : μ (V n) = sanovBlockLaw P n U := by
    rw [← empLaw_eq_sanovBlockLaw hm hi hlaw, Measure.map_apply (hem _) hU.measurableSet]
  simpa only [he, measure_univ] using ht

end Laws

private theorem klDiv_map_measurableEquiv' {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le _ _ e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  simpa only [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self,
    Measure.map_id] using h

private theorem klDiv_pi_const {E : Type*} [MeasurableSpace E] (P Q : ProbabilityMeasure E)
    (n : ℕ) :
    klDiv (Measure.pi (fun _ : Fin n ↦ Q.toMeasure)) (Measure.pi (fun _ : Fin n ↦ P.toMeasure)) =
      (n : ℝ≥0∞) * sanovRate P Q := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty, Measure.pi_of_empty, klDiv_self, Nat.cast_zero, zero_mul]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) 0
    rw [← klDiv_map_measurableEquiv' e,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Q.toMeasure) 0).map_eq,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P.toMeasure) 0).map_eq,
      TauCeti.klDiv_prod_prod, ih, Nat.cast_succ, add_mul, one_mul, add_comm]
    rfl

section Bounds

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

omit [TopologicalSpace E] [PolishSpace E] [BorelSpace E] in
private theorem klDiv_sanovBlockLaw_le (P Q : ProbabilityMeasure E) (n : ℕ) :
    klDiv (sanovBlockLaw Q n) (sanovBlockLaw P n) ≤ (n + 1 : ℝ≥0∞) * sanovRate P Q :=
  (klDiv_map_le _ _ TauCeti.Probability.measurable_empiricalMeasureOfFintype).trans_eq <| by
    rw [klDiv_pi_const P Q, Nat.cast_succ]

/-- Under the tilted product law, the open set has probability tending to one.
The entropy inequality for that event gives the lower rate bound. -/
private theorem le_liminf_sanovBlockLaw_of_mem (P Q : ProbabilityMeasure E)
    {U : Set (ProbabilityMeasure E)} (hU : IsOpen U) (hQU : Q ∈ U) :
    -(sanovRate P Q : EReal) ≤ liminf (logProbabilityRate (sanovBlockLaw P) U) atTop := by
  by_cases hI : sanovRate P Q = ∞
  · simp [hI]
  let I := (sanovRate P Q).toReal
  let q (n : ℕ) := (sanovBlockLaw Q n).real U
  let p (n : ℕ) := (sanovBlockLaw P n).real U
  have hq : Tendsto q atTop (𝓝 1) := by
    have ht := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp
      (sanovBlockLaw_tendsto_one Q hU hQU)
    have ht' : Tendsto (fun n ↦ (sanovBlockLaw Q n U).toReal) atTop (𝓝 ((1 : ℝ≥0∞).toReal)) :=
      ht
    simpa only [q, measureReal_def, ENNReal.toReal_one] using ht'
  have hInv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let f (n : ℕ) : ℝ := -(I + (n + 1 : ℝ)⁻¹) / q n
  have hlim : Tendsto f atTop (𝓝 (-(I : ℝ))) := by
    simpa only [f, Pi.div_def, Pi.neg_def, Pi.add_def, add_zero, div_one] using
      ((tendsto_const_nhds (x := I)).add hInv).neg.div hq one_ne_zero
  have hBound : ∀ᶠ n in atTop, (f n : EReal) ≤ logProbabilityRate (sanovBlockLaw P) U n := by
    filter_upwards [hq.eventually (lt_mem_nhds zero_lt_one)] with n hn
    have hk : klDiv (sanovBlockLaw Q n) (sanovBlockLaw P n) ≤
        (n + 1 : ℝ≥0∞) * sanovRate P Q := klDiv_sanovBlockLaw_le P Q n
    have hKne : (n + 1 : ℝ≥0∞) * sanovRate P Q ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩) hI
    have hne := ne_top_of_le_ne_top hKne hk
    have hn0 : sanovBlockLaw Q n U ≠ 0 := by
      intro h
      simp [q, measureReal_def, h] at hn
    have hp0 : sanovBlockLaw P n U ≠ 0 :=
      fun h ↦ hn0 ((klDiv_ne_top_iff.mp hne).1 h)
    have hpPos : 0 < p n := ENNReal.toReal_pos hp0 (measure_ne_top _ _)
    have he := (ENNReal.ofReal_le_iff_le_toReal hne).mp
      (TauCeti.ofReal_mul_measureReal_sub_le_klDiv
        (μ := sanovBlockLaw Q n) (ν := sanovBlockLaw P n) (s := U) (-Real.log (p n)))
    have hh := he.trans (ENNReal.toReal_mono hKne hk)
    have hEq : ((n + 1 : ℝ≥0∞) * sanovRate P Q).toReal = (n + 1 : ℝ) * I := by
      rw [ENNReal.toReal_mul, ← Nat.cast_succ, ENNReal.toReal_natCast, Nat.cast_succ]
    have hcor : (Real.exp (-Real.log (p n)) - 1) * p n = 1 - p n := by
      rw [Real.exp_neg, Real.exp_log hpPos]
      field_simp [hpPos.ne']
    rw [hEq] at hh
    change -Real.log (p n) * q n - (Real.exp (-Real.log (p n)) - 1) * p n ≤ _ at hh
    rw [hcor] at hh
    rw [logProbabilityRate, ENNReal.log_pos_real hp0 (measure_ne_top _ _), ← EReal.coe_mul,
      EReal.coe_le_coe_iff]
    change f n ≤ (n + 1 : ℝ)⁻¹ * Real.log (p n)
    have hN : 0 < (n + 1 : ℝ) := by positivity
    apply (div_le_iff₀ hn).mpr
    apply (mul_le_mul_iff_of_pos_left hN).mp
    have ha : (n + 1 : ℝ) * -(I + (n + 1 : ℝ)⁻¹) = -((n + 1 : ℝ) * I + 1) := by
      field_simp [hN.ne']
    have hb : (n + 1 : ℝ) * ((n + 1 : ℝ)⁻¹ * Real.log (p n) * q n) =
        Real.log (p n) * q n := by field_simp [hN.ne']
    rw [ha, hb]
    linarith
  have hlimE : Tendsto (fun n ↦ (f n : EReal)) atTop (𝓝 ((-(I : ℝ)) : EReal)) :=
    EReal.tendsto_coe.mpr hlim
  have hh := liminf_le_liminf hBound
  rw [hlimE.liminf_eq] at hh
  rwa [show ((I : ℝ) : EReal) = (sanovRate P Q : EReal) from
    EReal.coe_ennreal_toReal hI] at hh

private theorem le_liminf_sanovBlockLaw (P : ProbabilityMeasure E)
    {U : Set (ProbabilityMeasure E)} (hU : IsOpen U) :
    -(⨅ Q ∈ U, (sanovRate P Q : EReal)) ≤
      liminf (logProbabilityRate (sanovBlockLaw P) U) atTop := by
  have h (Q : ProbabilityMeasure E) (hQ : Q ∈ U) :
      -(sanovRate P Q : EReal) ≤ liminf (logProbabilityRate (sanovBlockLaw P) U) atTop :=
    le_liminf_sanovBlockLaw_of_mem P Q hU hQ
  rw [← EReal.neg_le_neg_iff, neg_neg]
  exact le_iInf₂ fun Q hQ ↦ EReal.neg_le_neg_iff.mp (by simpa only [neg_neg] using h Q hQ)

omit [BorelSpace E] in
private theorem sanovBlockLaw_le_exp (P : ProbabilityMeasure E) (n : ℕ)
    {f : E → ℝ} (hf : Measurable f) {C L b : ℝ} (hC : ∀ x, f x ≤ C)
    (hL : (∫ x, Real.exp (f x) ∂P.toMeasure) ≤ Real.exp L)
    {S : Set (ProbabilityMeasure E)} (hS : MeasurableSet S)
    (hb : ∀ ν ∈ S, b ≤ ∫ x, f x ∂ν.toMeasure) :
    sanovBlockLaw P n S ≤ ENNReal.ofReal (Real.exp ((n + 1 : ℝ) * (L - b))) := by
  let μ : Measure (Fin (n + 1) → E) := Measure.pi (fun _ ↦ P.toMeasure)
  let em : (Fin (n + 1) → E) → ProbabilityMeasure E := TauCeti.Probability.empiricalMeasureOfFintype
  let A := em ⁻¹' S
  let N := (n + 1 : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hA : MeasurableSet A := TauCeti.Probability.measurable_empiricalMeasureOfFintype hS
  let g (x : Fin (n + 1) → E) := Real.exp (∑ i, f (x i))
  have hg (x) : 0 ≤ g x := (Real.exp_pos _).le
  have hgInt : Integrable g μ := by
    have hm : Measurable g :=
      (Finset.measurable_sum _ fun i _ ↦ hf.comp (measurable_pi_apply i)).exp
    apply Integrable.of_bound hm.aestronglyMeasurable (Real.exp (N * C))
    apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (hg x), Real.exp_le_exp]
    calc
      _ ≤ ∑ _i : Fin (n + 1), C := Finset.sum_le_sum fun i _ ↦ hC (x i)
      _ = _ := by simp [N, nsmul_eq_mul]
  have hZ : (∫ x, g x ∂μ) ≤ Real.exp (N * L) := by
    have hZ0 : 0 ≤ ∫ x, Real.exp (f x) ∂P.toMeasure := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    change (∫ x : Fin (n + 1) → E, Real.exp (∑ i, f (x i)) ∂μ) ≤ _
    simp_rw [Real.exp_sum]
    dsimp only [μ]
    rw [integral_fintype_prod_eq_pow (fun x ↦ Real.exp (f x)), Fintype.card_fin]
    exact (pow_le_pow_left₀ hZ0 hL _).trans_eq (by
      rw [← Real.exp_nat_mul, Nat.cast_succ])
  have hcross (x) (hx : x ∈ A) : Real.exp (N * b) ≤ g x := by
    have hh := hb (em x) hx
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hf.stronglyMeasurable,
      Fintype.card_fin, Nat.cast_succ, smul_eq_mul] at hh
    change b ≤ N⁻¹ * (∑ i, f (x i)) at hh
    apply Real.exp_le_exp.mpr
    have hle := mul_le_mul_of_nonneg_left hh hN.le
    rwa [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at hle
  have hbound : μ.real A * Real.exp (N * b) ≤ Real.exp (N * L) := by
    rw [← smul_eq_mul, ← integral_indicator_const _ hA]
    refine (integral_mono ((integrable_const _).indicator hA) hgInt ?_).trans hZ
    intro x
    by_cases hx : x ∈ A
    · simpa only [indicator_of_mem hx] using hcross x hx
    · simpa only [indicator_of_notMem hx] using hg x
  have hreal : μ.real A ≤ Real.exp (N * (L - b)) := by
    have h := (le_div_iff₀ (Real.exp_pos _)).mpr hbound
    rwa [← Real.exp_sub, ← mul_sub] at h
  rw [sanovBlockLaw, Measure.map_apply TauCeti.Probability.measurable_empiricalMeasureOfFintype hS]
  change μ A ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
  exact ENNReal.ofReal_le_ofReal hreal

private theorem isOpen_lt_probabilityMeasure_apply {B : Set E} (hB : IsOpen B)
    (a : ℝ≥0∞) : IsOpen {ν : ProbabilityMeasure E | a < ν.toMeasure B} := by
  refine isOpen_iff_mem_nhds.mpr fun ν hν ↦ ?_
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (μ := ν) (μs := id) tendsto_id hB
  exact eventually_lt_of_lt_liminf ((show a < ν.toMeasure B from hν).trans_le h)

omit [TopologicalSpace E] [PolishSpace E] [BorelSpace E] in
private theorem integral_exp_indicator_le_exp_one (P : ProbabilityMeasure E)
    {B : Set E} (hB : MeasurableSet B) {t : ℝ}
    (ht : P.toMeasure B ≤ ENNReal.ofReal (Real.exp (-t))) :
    (∫ x, Real.exp (B.indicator (fun _ ↦ t) x) ∂P.toMeasure) ≤ Real.exp 1 := by
  let g := B.indicator (fun _ : E ↦ Real.exp t)
  have hg : Integrable g P.toMeasure := (integrable_const _).indicator hB
  have hi : Integrable (fun x ↦ Real.exp (B.indicator (fun _ ↦ t) x)) P.toMeasure := by
    apply Integrable.of_bound ((measurable_const.indicator hB).exp.aestronglyMeasurable)
      (max 1 (Real.exp t))
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact le_max_right _ _
    · rw [indicator_of_notMem hx, Real.exp_zero]
      exact le_max_left _ _
  have hf : (∫ x, Real.exp (B.indicator (fun _ ↦ t) x) ∂P.toMeasure) ≤
      ∫ x, 1 + g x ∂P.toMeasure := by
    refine integral_mono hi ((integrable_const 1).add hg) fun x ↦ ?_
    by_cases hx : x ∈ B <;> simp [g, hx]
  have hP : P.toMeasure.real B ≤ Real.exp (-t) :=
    ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ht
  calc
    _ ≤ 1 + P.toMeasure.real B * Real.exp t := by
      simpa only [integral_add (integrable_const 1) hg, integral_const, probReal_univ, smul_eq_mul,
        one_mul, g, integral_indicator_const _ hB] using hf
    _ ≤ 1 + Real.exp (-t) * Real.exp t :=
      add_le_add_right (mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le) 1
    _ = 1 + 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (1 : ℝ)

private theorem ofReal_exp_neg_nat_le_geometric (m : ℕ) :
    ENNReal.ofReal (Real.exp (-(m : ℝ))) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
  have h := Real.add_one_le_exp (1 : ℝ)
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith
  have hinv : Real.exp (-1) ≤ (2 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) h1
  have he : Real.exp (-(m : ℝ)) = Real.exp (-1) ^ m := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [he, ← show ENNReal.ofReal ((2 : ℝ)⁻¹) = (2 : ℝ≥0∞)⁻¹ by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
    ← ENNReal.ofReal_pow (by positivity)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Real.exp_pos _).le hinv _)

/-- Tightness of the sampling law gives compact tests with exponentially small
complement masses. Chernoff's bound at each test and a geometric sum control
the complement of a compact set of probability measures. -/
private theorem sanov_exponential_tight (P : ProbabilityMeasure E) (a : ℝ) (ha : 0 ≤ a) :
    ∃ K : Set (ProbabilityMeasure E), IsCompact K ∧
      ∀ n : ℕ, sanovBlockLaw P n Kᶜ ≤ 2 * ENNReal.ofReal (Real.exp (-(n + 1 : ℝ) * a)) := by
  let t (m : ℕ) := (a + m + 1) * (m + 1 : ℝ)
  let d (m : ℕ) := ENNReal.ofReal ((m + 1 : ℝ)⁻¹)
  have ht (m : ℕ) : 0 < t m := by
    dsimp [t]
    positivity
  have hP : IsTightMeasureSet {P.toMeasure} := isTightMeasureSet_singleton
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hP
  choose L hL htail using fun m : ℕ ↦
    hP (ENNReal.ofReal (Real.exp (-t m))) (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  let K : Set (ProbabilityMeasure E) := {ν | ∀ m : ℕ, ν.toMeasure (L m)ᶜ ≤ d m}
  have hKcompl : Kᶜ = ⋃ m, {ν : ProbabilityMeasure E | d m < ν.toMeasure (L m)ᶜ} := by
    ext ν
    simp [K, not_forall, not_le]
  have hK : IsClosed K := by
    apply isOpen_compl_iff.mp
    rw [hKcompl]
    exact isOpen_iUnion fun m ↦ isOpen_lt_probabilityMeasure_apply (hL m).isClosed.isOpen_compl _
  have hKtight : IsTightMeasureSet {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ K} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have hlim : Tendsto d atTop (𝓝 0) := by
      have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hh' : Tendsto d atTop (𝓝 (ENNReal.ofReal 0)) := by
        simpa only [d, one_div, Function.comp_def] using hh
      simpa only [ENNReal.ofReal_zero] using hh'
    obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    refine ⟨L m, hL m, fun μ ⟨ν, hν, hEq⟩ ↦ ?_⟩
    rw [← hEq]
    exact (hν m).trans hm.le
  refine ⟨K, hK.closure_eq ▸ isCompact_closure_of_isTightMeasureSet hKtight, ?_⟩
  intro n
  let U (m : ℕ) : Set (ProbabilityMeasure E) := {ν | d m < ν.toMeasure (L m)ᶜ}
  have hU (m : ℕ) : IsOpen (U m) :=
    isOpen_lt_probabilityMeasure_apply (hL m).isClosed.isOpen_compl _
  have hbound (m : ℕ) : sanovBlockLaw P n (U m) ≤
      ENNReal.ofReal (Real.exp (-(n + 1 : ℝ) * (a + m))) := by
    let B := (L m)ᶜ
    have hB : MeasurableSet B := (hL m).isClosed.measurableSet.compl
    let f := B.indicator (fun _ : E ↦ t m)
    have hf : Measurable f := measurable_const.indicator hB
    have htf (x : E) : f x ≤ t m := by
      by_cases hx : x ∈ B <;> simp [f, hx, (ht m).le]
    have hMGF := integral_exp_indicator_le_exp_one P hB (htail m P.toMeasure rfl)
    have hb (ν : ProbabilityMeasure E) (hν : ν ∈ U m) :
        a + m + 1 ≤ ∫ x, f x ∂ν.toMeasure := by
      have h := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν.toMeasure B)).mp hν.le
      have h' := mul_le_mul_of_nonneg_right h (ht m).le
      change (m + 1 : ℝ)⁻¹ * t m ≤ ν.toMeasure.real B * t m at h'
      rw [show (m + 1 : ℝ)⁻¹ * t m = a + m + 1 by dsimp [t]; field] at h'
      simpa only [f, integral_indicator_const _ hB, smul_eq_mul] using h'
    have h := sanovBlockLaw_le_exp P n hf htf hMGF (hU m).measurableSet hb
    convert h using 3
    ring
  change sanovBlockLaw P n Kᶜ ≤ _
  rw [hKcompl]
  refine (measure_iUnion_le U).trans ?_
  have hsplit (m : ℕ) :
      Real.exp (-(n + 1 : ℝ) * (a + m)) =
        Real.exp (-(n + 1 : ℝ) * a) * Real.exp (-(n + 1 : ℝ) * m) := by
    rw [← Real.exp_add, mul_add]
  have hterm (m : ℕ) : ENNReal.ofReal (Real.exp (-(n + 1 : ℝ) * (a + m))) ≤
      ENNReal.ofReal (Real.exp (-(n + 1 : ℝ) * a)) * (2 : ℝ≥0∞)⁻¹ ^ m := by
    rw [hsplit, ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hm : ENNReal.ofReal (Real.exp (-(n + 1 : ℝ) * m)) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
      apply le_trans _ (ofReal_exp_neg_nat_le_geometric m)
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
    exact mul_le_mul' le_rfl hm

  calc
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (Real.exp (-(n + 1 : ℝ) * a)) * (2 : ℝ≥0∞)⁻¹ ^ m :=
      tsum_le_tsum fun m ↦ (hbound m).trans (hterm m)
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm]

/-- Each strict entropy test gives a local Chernoff bound. On a compact set
only finitely many tests are needed, and exponential tightness controls the rest. -/
private theorem limsup_sanovBlockLaw_le_of_lt_rate (P : ProbabilityMeasure E)
    {F : Set (ProbabilityMeasure E)} (hF : IsClosed F) (a : ℝ≥0)
    (ha : (a : ℝ≥0∞) < ⨅ ν ∈ F, sanovRate P ν) :
    limsup (logProbabilityRate (sanovBlockLaw P) F) atTop ≤ -((a : ℝ) : EReal) := by
  obtain ⟨K, hK, hKt⟩ := sanov_exponential_tight P (a : ℝ) a.coe_nonneg
  have hvar (ν : F) : ∃ f : E →ᵇ ℝ,
      (a : ℝ) < (∫ x, f x ∂ν.1.toMeasure) - Real.log (∫ x, Real.exp (f x) ∂P.toMeasure) := by
    have hh := ha.trans_le (iInf₂_le ν.1 ν.2)
    rw [sanovRate,
      TauCeti.klDiv_eq_iSup_boundedContinuousFunction_integral_sub_log_integral_exp] at hh
    obtain ⟨f, hf⟩ := lt_iSup_iff.mp hh
    refine ⟨f, ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal] at hf
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg a.coe_nonneg).mp hf
  choose g hg using hvar
  let L (ν : F) := Real.log (∫ x, Real.exp (g ν x) ∂P.toMeasure)
  let U (ν : F) : Set (ProbabilityMeasure E) :=
    {η | (a : ℝ) + L ν < ∫ x, g ν x ∂η.toMeasure}
  have hU (ν : F) : IsOpen (U ν) :=
    isOpen_lt continuous_const (ProbabilityMeasure.continuous_integral_boundedContinuousFunction _)
  have hsub : F ∩ K ⊆ ⋃ ν : F, U ν := by
    intro ν hν
    have h := hg ⟨ν, hν.1⟩
    exact mem_iUnion.mpr ⟨⟨ν, hν.1⟩, by
      change (a : ℝ) + L ⟨ν, hν.1⟩ < ∫ x, g ⟨ν, hν.1⟩ x ∂ν.toMeasure
      dsimp only [L]
      linarith⟩
  obtain ⟨T, hT⟩ := (hK.inter_left hF).elim_finite_subcover U hU hsub
  have hunif (ν : F) (n : ℕ) :
      sanovBlockLaw P n (U ν) ≤ ENNReal.ofReal (Real.exp (-(n + 1 : ℝ) * a)) := by
    have hZpos : 0 < ∫ x, Real.exp (g ν x) ∂P.toMeasure := by
      let q := Real.exp (-‖g ν‖)
      have hint : Integrable (fun x ↦ Real.exp (g ν x)) P.toMeasure := by
        apply Integrable.of_bound
          ((Real.continuous_exp.comp (g ν).continuous).aestronglyMeasurable) (Real.exp ‖g ν‖)
        refine Eventually.of_forall fun x ↦ ?_
        change ‖Real.exp (g ν x)‖ ≤ Real.exp ‖g ν‖
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        exact (le_abs_self (g ν x)).trans ((g ν).norm_coe_le_norm x)
      have hl := integral_mono (integrable_const q) hint fun x ↦ Real.exp_le_exp.mpr
        ((neg_le_neg ((g ν).norm_coe_le_norm x)).trans (neg_abs_le (g ν x)))
      have hl' : q ≤ ∫ x, Real.exp (g ν x) ∂P.toMeasure := by
        simpa only [integral_const, probReal_univ, one_smul] using hl
      exact (Real.exp_pos _).trans_le hl'
    have hL : (∫ x, Real.exp (g ν x) ∂P.toMeasure) ≤ Real.exp (L ν) :=
      (Real.exp_log hZpos).ge
    have hC (x : E) : g ν x ≤ ‖g ν‖ := (le_abs_self _).trans ((g ν).norm_coe_le_norm x)
    have h := sanovBlockLaw_le_exp P n (g ν).continuous.measurable hC hL
      (hU ν).measurableSet (fun η hη ↦ (show (a : ℝ) + L ν < _ from hη).le)
    have he : L ν - ((a : ℝ) + L ν) = -(a : ℝ) := by ring
    simpa only [he, mul_neg, neg_mul] using h
  have hcover : F ⊆ (⋃ ν ∈ T, U ν) ∪ Kᶜ := by
    intro ν hν
    by_cases h : ν ∈ K
    · exact Or.inl (hT ⟨hν, h⟩)
    · exact Or.inr h
  let C := (T.card : ℝ) + 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hprob (n : ℕ) : sanovBlockLaw P n F ≤
      ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(n + 1 : ℝ) * a)) := by
    let W := ENNReal.ofReal (Real.exp (-(n + 1 : ℝ) * a))
    have hsum : sanovBlockLaw P n (⋃ ν ∈ T, U ν) ≤ (T.card : ℝ≥0∞) * W := by
      refine (measure_biUnion_finset_le T U).trans ?_
      calc
        _ ≤ ∑ _ν ∈ T, W := Finset.sum_le_sum fun ν _ ↦ hunif ν n
        _ = _ := by simp [nsmul_eq_mul]
    refine ((measure_mono hcover).trans (measure_union_le _ _)).trans ?_
    have hs := add_le_add hsum (hKt n)
    change sanovBlockLaw P n (⋃ ν ∈ T, U ν) + sanovBlockLaw P n Kᶜ ≤ _
    refine hs.trans_eq ?_
    change (T.card : ℝ≥0∞) * W + 2 * W = ENNReal.ofReal C * W
    rw [← add_mul]
    congr 1
    dsimp only [C]
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num)]
    simp
  let v (n : ℕ) : ℝ := -(a : ℝ) + (n + 1 : ℝ)⁻¹ * Real.log C
  have hv (n : ℕ) : C * Real.exp (-(n + 1 : ℝ) * a) = Real.exp ((n + 1 : ℝ) * v n) := by
    have hN : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [← Real.exp_log hC, ← Real.exp_add]
    congr 1
    dsimp only [v]
    field_simp [hN]
    ring
  have hlog (n : ℕ) : logProbabilityRate (sanovBlockLaw P) F n ≤ (v n : EReal) := by
    apply logProbabilityRate_le_of_exp_bound
    apply ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
    rw [← hv, ENNReal.ofReal_mul hC.le]
    exact hprob n
  have hInv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Tendsto v atTop (𝓝 (-(a : ℝ))) := by
    simpa only [v, zero_mul, add_zero, Pi.add_def] using
      (tendsto_const_nhds (x := -(a : ℝ))).add (hInv.mul_const (Real.log C))
  have hl := limsup_le_limsup (Eventually.of_forall (f := atTop) hlog)
  rwa [(EReal.tendsto_coe.mpr hlim).limsup_eq] at hl

private theorem limsup_sanovBlockLaw (P : ProbabilityMeasure E)
    {F : Set (ProbabilityMeasure E)} (hF : IsClosed F) :
    limsup (logProbabilityRate (sanovBlockLaw P) F) atTop ≤
      -(⨅ ν ∈ F, (sanovRate P ν : EReal)) := by
  let L := limsup (logProbabilityRate (sanovBlockLaw P) F) atTop
  have hL : L ≤ 0 := by
    refine limsup_le_of_le (h := Eventually.of_forall fun n ↦ ?_)
    have hlog := ENNReal.log_le_zero_iff.mpr ((measure_mono (subset_univ F)).trans_eq
      (measure_univ (μ := sanovBlockLaw P n)))
    have hn : (0 : EReal) ≤ ((n + 1 : ℝ)⁻¹ : ℝ) := EReal.coe_le_coe_iff.mpr (by positivity)
    exact (mul_le_mul_of_nonneg_left hlog hn).trans_eq (mul_zero _)
  rw [← coe_ennreal_biInf, ← EReal.neg_le_neg_iff, neg_neg]
  change ((⨅ ν ∈ F, sanovRate P ν : ℝ≥0∞) : EReal) ≤ -L
  have he : (((-L).toENNReal : ℝ≥0∞) : EReal) = -L :=
    EReal.coe_toENNReal (by simpa only [neg_zero] using EReal.neg_strictAnti.antitone hL)
  rw [← he, EReal.coe_ennreal_le_coe_ennreal_iff]
  apply ENNReal.le_of_forall_nnreal_lt
  intro a ha
  have h := limsup_sanovBlockLaw_le_of_lt_rate P hF a ha
  have hh : ((a : ℝ) : EReal) ≤ -L := by
    simpa only [neg_neg] using EReal.neg_strictAnti.antitone h
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mp (by
    simpa only [he, EReal.coe_nnreal_eq_coe_real] using hh)

private theorem sanov_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : ProbabilityMeasure E)
    (X : ℕ → Ω → E) (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hlaw : ∀ n, μ.map (X n) = P.toMeasure) :
    HasLargeDeviationBounds (fun n ↦ μ.map (empiricalProbability X n)) (sanovRate P) := by
  have hLaw : (fun n ↦ μ.map (empiricalProbability X n)) = sanovBlockLaw P :=
    funext (empLaw_eq_sanovBlockLaw hm hi hlaw)
  rw [hLaw]
  exact ⟨fun _ hU ↦ le_liminf_sanovBlockLaw P hU, fun _ hF ↦ limsup_sanovBlockLaw P hF⟩

end Bounds

/-- **06.61**: Sanov's theorem on a Polish space in the weak topology of probability measures. -/
theorem sanov {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : ProbabilityMeasure E)
    (X : ℕ → Ω → E) (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hlaw : ∀ n, μ.map (X n) = P.toMeasure) :
    TauCeti.Probability.IsGoodRateFunction (sanovRate P) ∧
      TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹)
        (fun n ↦ μ.map (empiricalProbability X n)) (sanovRate P) := by
  have hgood := isGoodRateFunction_sanovRate P
  exact ⟨hgood, (sanov_bounds μ P X hm hi hlaw).hasLDP hgood.lowerSemicontinuous⟩

end CKMA
