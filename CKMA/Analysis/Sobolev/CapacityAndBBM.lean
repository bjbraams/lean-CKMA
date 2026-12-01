/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Potential.Basic
public import CKMA.Analysis.Sobolev.CapacityAndBBM.BBM
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Sobolev capacity, quasicontinuity and the BBM limit

Inhomogeneous first-order Sobolev capacity and quasicontinuous representatives, unique
outside capacity-zero sets. Fractional Gagliardo p-energy converges to gradient energy
in the Bourgain–Brezis–Mironescu limit, including p=1. The exact constant is a unit-ball
moment with factor `(d+p)/p`. Weak derivatives reuse TauCeti; extended energies and
integration use Mathlib. Quasicontinuous representatives are obtained from TauCeti's
whole-space density of test functions, with uniform convergence off open sets whose
capacity tends to zero. Uniqueness also uses TauCeti's normalized convolution bound
and Mathlib's measure support and compact thickening. Sources: GAPS 26.31 and 26.42.

## Main definitions

* `CKMA.sobolevTestEnergy`: inhomogeneous first-order `p`-energy of a smooth test.
* `CKMA.compactSobolevCapacity`: variational `C_{1,p}` capacity on compact sets.
* `CKMA.sobolevCapacity`: outer Sobolev capacity on arbitrary sets.
* `CKMA.IsSobolevQuasicontinuous`: quasicontinuity with respect to Sobolev capacity.
* `CKMA.fractionalPEnergy`: fractional Gagliardo `p`-energy.
* `CKMA.bbmConstant`: Bourgain–Brezis–Mironescu unit-ball moment constant.

## Main results

* `CKMA.exists_sobolevQuasicontinuous_representative`: existence of quasicontinuous
  representatives for weak first-order Sobolev functions.
* `CKMA.sobolevQuasicontinuous_unique`: uniqueness outside a capacity-zero set.
* `CKMA.tendsto_fractionalPEnergy_bbm`: Bourgain–Brezis–Mironescu limit as `s → 1⁻`.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Filter Topology
open scoped ENNReal

/-- Inhomogeneous first-order `p`-energy of a smooth real function. -/
@[expose]
def sobolevTestEnergy {d : ℕ} (p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (|φ x| ^ p + ‖fderiv ℝ φ x‖ ^ p)

/-- Defining equation of `sobolevTestEnergy`. -/
theorem sobolevTestEnergy_def {d : ℕ} (p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    sobolevTestEnergy p φ = ∫⁻ x, ENNReal.ofReal (|φ x| ^ p + ‖fderiv ℝ φ x‖ ^ p) := rfl

/-- Variational `C_{1,p}` capacity on compact sets, using smooth compactly supported tests. -/
@[expose]
def compactSobolevCapacity {d : ℕ} (p : ℝ) (K : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨅ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (_h : IsCapacityAdmissible K φ), sobolevTestEnergy p φ

/-- Defining equation of `compactSobolevCapacity`. -/
theorem compactSobolevCapacity_def {d : ℕ} (p : ℝ) (K : Set (EuclideanSpace ℝ (Fin d))) :
    compactSobolevCapacity p K =
      ⨅ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (_h : IsCapacityAdmissible K φ),
        sobolevTestEnergy p φ := rfl

/-- The compact capacity is at most the energy of each admissible test. -/
theorem compactSobolevCapacity_le {d : ℕ} (p : ℝ) {K : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsCapacityAdmissible K φ) :
    compactSobolevCapacity p K ≤ sobolevTestEnergy p φ :=
  iInf₂_le φ hφ

/-- Compact Sobolev capacity in the unbundled smooth-cutoff formulation. -/
theorem compactSobolevCapacity_eq_iInf {d : ℕ} (p : ℝ) (K : Set (EuclideanSpace ℝ (Fin d))) :
    compactSobolevCapacity p K = ⨅ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
      (_hs : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (_hc : HasCompactSupport φ)
      (_hK : ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ x ∈ U, 1 ≤ φ x), sobolevTestEnergy p φ := by
  simp only [compactSobolevCapacity, IsCapacityAdmissible, iInf_and]

/-- Outer Sobolev capacity, extended from compact sets through open sets. -/
@[expose]
def sobolevCapacity {d : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨅ (U : Set (EuclideanSpace ℝ (Fin d))) (_hU : IsOpen U) (_hAU : A ⊆ U),
    ⨆ (K : Set (EuclideanSpace ℝ (Fin d))) (_hK : IsCompact K) (_hKU : K ⊆ U),
      compactSobolevCapacity p K

/-- Defining equation of `sobolevCapacity`. -/
theorem sobolevCapacity_def {d : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    sobolevCapacity p A =
      ⨅ (U : Set (EuclideanSpace ℝ (Fin d))) (_hU : IsOpen U) (_hAU : A ⊆ U),
        ⨆ (K : Set (EuclideanSpace ℝ (Fin d))) (_hK : IsCompact K) (_hKU : K ⊆ U),
          compactSobolevCapacity p K := rfl

/-- The Sobolev capacity is monotone. -/
theorem sobolevCapacity_mono {d : ℕ} (p : ℝ) {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hAB : A ⊆ B) : sobolevCapacity p A ≤ sobolevCapacity p B :=
  le_iInf₂ fun U hU ↦ le_iInf fun hBU ↦ iInf₂_le_of_le U hU (iInf_le_of_le (hAB.trans hBU) le_rfl)

/-- Quasicontinuity for Sobolev capacity, with an open exceptional set at every scale. -/
@[expose]
def IsSobolevQuasicontinuous {d : ℕ} (p : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U, IsOpen U ∧ sobolevCapacity p U < ENNReal.ofReal ε ∧
    ContinuousOn f Uᶜ

/-- Unfolding quasicontinuity. -/
theorem isSobolevQuasicontinuous_iff {d : ℕ} {p : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSobolevQuasicontinuous p f ↔ ∀ ε : ℝ, 0 < ε → ∃ U, IsOpen U ∧
      sobolevCapacity p U < ENNReal.ofReal ε ∧ ContinuousOn f Uᶜ := Iff.rfl

/-- For `p ≠ 0` the empty set has zero compact capacity, tested by the zero function. -/
theorem compactSobolevCapacity_empty {d : ℕ} {p : ℝ} (hp : p ≠ 0) :
    compactSobolevCapacity p (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  refine le_antisymm ((compactSobolevCapacity_le p (φ := 0) ⟨contDiff_const,
    HasCompactSupport.zero, ∅, isOpen_empty, subset_rfl, by simp⟩).trans ?_) bot_le
  simp [sobolevTestEnergy, Real.zero_rpow hp]

/-- For `p ≠ 0` the empty set has zero Sobolev capacity. -/
theorem sobolevCapacity_empty {d : ℕ} {p : ℝ} (hp : p ≠ 0) :
    sobolevCapacity p (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  refine le_antisymm (iInf₂_le_of_le ∅ isOpen_empty (iInf_le_of_le subset_rfl ?_)) bot_le
  refine iSup₂_le fun K _ ↦ iSup_le fun hK ↦ ?_
  rw [Set.subset_empty_iff.mp hK, compactSobolevCapacity_empty hp]

/-- For `p ≠ 0` a continuous function is quasicontinuous, with empty exceptional set. -/
theorem isSobolevQuasicontinuous_of_continuous {d : ℕ} {p : ℝ} (hp : p ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) : IsSobolevQuasicontinuous p f :=
  fun _ hε ↦ ⟨∅, isOpen_empty, by simpa [sobolevCapacity_empty hp] using hε, hf.continuousOn⟩

open Set Metric TopologicalSpace
open scoped NNReal Distributions

section

variable {d : ℕ}

local notation "Space" => EuclideanSpace ℝ (Fin d)
local notation "vol" => (volume : Measure Space)

/-- The larger of the function and derivative Lᵖ norms of a Sobolev test. -/
private def sobolevTestGauge (p : ℝ) (φ : Space → ℝ) : ℝ≥0∞ :=
  max (eLpNorm φ (ENNReal.ofReal p) vol) (eLpNorm (fderiv ℝ φ) (ENNReal.ofReal p) vol)

/-- The Sobolev test energy is the sum of the powered function and derivative norms. -/
private lemma sobolevTestEnergy_eq_eLpNorm_add_pow {p : ℝ} (hp : 0 < p) {φ : Space → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    sobolevTestEnergy p φ =
      eLpNorm φ (ENNReal.ofReal p) vol ^ p + eLpNorm (fderiv ℝ φ) (ENNReal.ofReal p) vol ^ p := by
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hφ' := hφ.continuous_fderiv (by simp)
  have hpow {F : Type} [NormedAddCommGroup F] {f : Space → F}
      (hf : AEStronglyMeasurable f vol) :
      eLpNorm f (ENNReal.ofReal p) vol ^ p = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne',
      ENNReal.rpow_one]
    simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [sobolevTestEnergy_def]
  simp_rw [ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg _) _)]
  simp_rw [← Real.norm_eq_abs]
  have hmeas : Measurable fun x ↦ ENNReal.ofReal (‖φ x‖ ^ p) := by
    have hc := hφ.continuous
    fun_prop
  rw [lintegral_add_left hmeas]
  rw [← hpow hφ.continuous.aestronglyMeasurable, ← hpow hφ'.aestronglyMeasurable]

/-- A bound on the Sobolev test gauge bounds the test energy. -/
private lemma sobolevTestEnergy_le_of_gauge_le {p : ℝ} (hp : 0 < p) {φ : Space → ℝ}
    (hφ : ContDiff ℝ 1 φ) {b : ℝ≥0∞} (h : sobolevTestGauge p φ ≤ b) :
    sobolevTestEnergy p φ ≤ 2 * b ^ p := by
  rw [sobolevTestEnergy_eq_eLpNorm_add_pow hp hφ, two_mul]
  rcases max_le_iff.mp h with ⟨h₁, h₂⟩
  exact add_le_add (ENNReal.rpow_le_rpow h₁ hp.le) (ENNReal.rpow_le_rpow h₂ hp.le)

/-- The gauge of a finite sum of smooth functions is at most the sum of their gauges. -/
private lemma sobolevTestGauge_sum_le {p : ℝ} (hp : 1 ≤ p)
    {ι : Type*} (s : Finset ι) (φ : ι → Space → ℝ)
    (hφ : ∀ i ∈ s, Differentiable ℝ (φ i)) :
    sobolevTestGauge p (∑ i ∈ s, φ i) ≤ ∑ i ∈ s, sobolevTestGauge p (φ i) := by
  have hp₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.one_le_ofReal.mpr hp
  have heq (x : Space) : fderiv ℝ (∑ i ∈ s, φ i) x = ∑ i ∈ s, fderiv ℝ (φ i) x :=
    fderiv_sum (fun i hi ↦ hφ i hi x)
  have heq_fun : fderiv ℝ (∑ i ∈ s, φ i) = ∑ i ∈ s, fderiv ℝ (φ i) :=
    (funext heq).trans (by funext x; rw [Finset.sum_apply])
  unfold sobolevTestGauge
  rw [heq_fun, max_le_iff]
  constructor
  · calc
      eLpNorm (∑ i ∈ s, φ i) (ENNReal.ofReal p) vol ≤
          ∑ i ∈ s, eLpNorm (φ i) (ENNReal.ofReal p) vol := eLpNorm_sum_le (f := φ) hp₁
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ le_max_left
        (eLpNorm (φ i) (ENNReal.ofReal p) vol) (eLpNorm (fderiv ℝ (φ i)) (ENNReal.ofReal p) vol)
  · calc
      eLpNorm (∑ i ∈ s, fderiv ℝ (φ i)) (ENNReal.ofReal p) vol ≤
          ∑ i ∈ s, eLpNorm (fderiv ℝ (φ i)) (ENNReal.ofReal p) vol :=
          eLpNorm_sum_le (f := fun i ↦ fderiv ℝ (φ i)) hp₁
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ le_max_right
        (eLpNorm (φ i) (ENNReal.ofReal p) vol) (eLpNorm (fderiv ℝ (φ i)) (ENNReal.ofReal p) vol)

/-- A family of nonnegative smooth tests gives a capacity bound for the union of the open sets
on which they are at least one. -/
private lemma sobolevCapacity_iUnion_le_of_tests {p : ℝ} (hp : 1 ≤ p)
    {ι : Type*} (U : ι → Set Space) (hU : ∀ i, IsOpen (U i))
    (φ : ι → Space → ℝ) (hs : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (φ i))
    (hc : ∀ i, HasCompactSupport (φ i)) (hn : ∀ i x, 0 ≤ φ i x)
    (hUφ : ∀ i, ∀ x ∈ U i, 1 ≤ φ i x) (b : ι → ℝ≥0∞)
    (hb : ∀ i, sobolevTestGauge p (φ i) ≤ b i) :
    sobolevCapacity p (⋃ i, U i) ≤ 2 * (∑' i, b i) ^ p := by
  classical
  refine iInf₂_le_of_le (⋃ i, U i) (isOpen_iUnion hU) (iInf_le_of_le subset_rfl ?_)
  refine iSup₂_le fun K hK ↦ iSup_le fun hsub ↦ ?_
  obtain ⟨s, hsK⟩ := hK.elim_finite_subcover U hU hsub
  have hsum : ContDiff ℝ (↑(⊤ : ℕ∞)) (∑ i ∈ s, φ i) :=
    by simpa only [Finset.sum_fn] using (ContDiff.sum (s := s) fun i _ ↦ hs i)
  have htest : IsCapacityAdmissible K (∑ i ∈ s, φ i) := by
    refine ⟨hsum, HasCompactSupport.finset_sum (fun i _ ↦ hc i), ⋃ i ∈ s, U i,
      isOpen_iUnion (fun i ↦ isOpen_iUnion fun _ ↦ hU i), hsK, ?_⟩
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
    rw [Finset.sum_apply]
    exact (hUφ i x hx).trans (Finset.single_le_sum (fun j _ ↦ hn j x) hi)
  refine (compactSobolevCapacity_le p htest).trans
    (sobolevTestEnergy_le_of_gauge_le (zero_lt_one.trans_le hp) (hsum.of_le (by simp)) ?_)
  exact (sobolevTestGauge_sum_le hp s φ (fun i _ ↦ (hs i).differentiable (by simp))).trans
    ((Finset.sum_le_sum fun i _ ↦ hb i).trans (sum_le_tsum s))

/-- A smooth nonnegative cutoff vanishing at zero and at least one when the absolute value
of the input is at least one, with uniform control of its slope. -/
private lemma exists_smoothSobolevCutoff :
    ∃ (χ : ℝ → ℝ) (C : ℝ≥0),
      ContDiff ℝ (↑(⊤ : ℕ∞)) χ ∧ χ 0 = 0 ∧ (∀ t, 0 ≤ χ t) ∧
      (∀ t, 1 ≤ |t| → 1 ≤ χ t) ∧
      (∀ t, ‖χ t‖ ≤ (C : ℝ) * ‖t‖) ∧ (∀ t, ‖deriv χ t‖ ≤ C) := by
  let χ := fun t : ℝ ↦ Real.smoothTransition (2 * t - 1) + Real.smoothTransition (-(2 * t) - 1)
  have hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ := by
    unfold χ
    have h : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t : ℝ ↦ 2 * t) := contDiff_const.mul contDiff_id
    exact (Real.smoothTransition.contDiff.comp (h.sub contDiff_const)).add
      (Real.smoothTransition.contDiff.comp (h.neg.sub contDiff_const))
  have hχ₀ : χ 0 = 0 := by
    simp [χ, Real.smoothTransition.zero_of_nonpos]
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  let C : ℝ≥0 := ⟨4 * L, mul_nonneg (by norm_num) hL₀⟩
  have hderiv (t : ℝ) : ‖deriv χ t‖ ≤ (C : ℝ) := by
    dsimp only [χ]
    have h₁ : HasDerivAt (fun y : ℝ ↦ 2 * y - 1) 2 t := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul 2).sub_const 1)
    have h₂ : HasDerivAt (fun y : ℝ ↦ -(2 * y) - 1) (-2) t := by
      simpa only [id_eq, mul_one, neg_mul] using (((hasDerivAt_id t).const_mul (-2)).sub_const 1)
    rw [(h₁.smoothTransition.fun_add h₂.smoothTransition).deriv]
    calc
      _ ≤ ‖deriv Real.smoothTransition (2 * t - 1) * 2‖ +
          ‖deriv Real.smoothTransition (-(2 * t) - 1) * -2‖ := norm_add_le _ _
      _ ≤ (C : ℝ) := by
        have htwo : ‖(2 : ℝ)‖ = 2 := Real.norm_of_nonneg (by norm_num)
        simp only [norm_mul, norm_neg, htwo]
        have hC : (C : ℝ) = 4 * L := rfl
        rw [hC]
        linarith [hL (2 * t - 1), hL (-(2 * t) - 1)]
  have hLip : LipschitzWith C χ :=
    lipschitzWith_of_nnNorm_deriv_le (hχ.differentiable (by simp)) fun t ↦ hderiv t
  refine ⟨χ, C, hχ, hχ₀, fun _ ↦ add_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _), ?_, ?_, hderiv⟩
  · intro t ht
    rcases le_abs.mp ht with ht | ht
    · exact le_add_of_le_of_nonneg
        ((Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * t - 1)).symm.le)
        (Real.smoothTransition.nonneg _)
    · exact le_add_of_nonneg_of_le (Real.smoothTransition.nonneg _)
        ((Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -(2 * t) - 1)).symm.le)
  · intro t
    simpa only [hχ₀, sub_zero] using hLip.norm_sub_le t 0

/-- A smooth truncation at scale `r` has function and derivative norms bounded by the
original Sobolev gauge times its scalar Lipschitz bound divided by `r`. -/
private lemma sobolevTestGauge_comp_cutoff_le (p : ℝ) {φ : Space → ℝ} {χ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hχ : ContDiff ℝ 1 χ) {C r : ℝ} (hr : 0 < r)
    (hval : ∀ t, ‖χ t‖ ≤ C * ‖t‖) (hderiv : ∀ t, ‖deriv χ t‖ ≤ C) :
    sobolevTestGauge p (fun x ↦ χ (r⁻¹ * φ x)) ≤
      ENNReal.ofReal (C * r⁻¹) * sobolevTestGauge p φ := by
  let ψ := fun x ↦ χ (r⁻¹ * φ x)
  have hscaled : ContDiff ℝ 1 (fun x ↦ r⁻¹ * φ x) := contDiff_const.mul hφ
  have hψ : ContDiff ℝ 1 ψ := hχ.comp hscaled
  have hψ' := hψ.continuous_fderiv (by simp)
  have heq (x : Space) : fderiv ℝ ψ x =
      deriv χ (r⁻¹ * φ x) • (r⁻¹ • fderiv ℝ φ x) :=
    (((hχ.differentiable (by simp) (r⁻¹ * φ x)).hasDerivAt).comp_hasFDerivAt x
      (((hφ.differentiable (by simp) x).hasFDerivAt).const_mul _)).fderiv
  refine max_le ?_ ?_
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hψ.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_) _).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) bot_le)
    calc
      ‖ψ x‖ ≤ C * ‖r⁻¹ * φ x‖ := hval _
      _ = (C * r⁻¹) * ‖φ x‖ := by
        rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_assoc]
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hψ'.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_) _).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) bot_le)
    rw [heq, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_assoc]
    exact mul_le_mul_of_nonneg_right (hderiv _) (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg _))

local notation "Test" => TestFunction (⊤ : Opens Space) ℝ (⊤ : ℕ∞)

/-- A test function's Sobolev gauge is bounded by its whole-space Sobolev norm. -/
private lemma sobolevTestGauge_le_enorm_ofTestFunction {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (φ : Test) :
    sobolevTestGauge p φ ≤ ‖TauCeti.W1p.ofTestFunctionₗ vol ⊤ (ENNReal.ofReal p) φ‖ₑ := by
  let W := TauCeti.W1p.ofTestFunctionₗ vol ⊤ (ENNReal.ofReal p) φ
  have hv : (TauCeti.W1p.value W : Space → ℝ) =ᵐ[vol] φ :=
    TauCeti.W1p.value_ofTestFunctionₗ_top_ae φ
  have hG : (TauCeti.W1p.gradient W : Space → Space) =ᵐ[vol] gradient (φ : Space → ℝ) :=
    TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae φ
  have hvm (F : Type) [NormedAddCommGroup F] (g : Lp F (ENNReal.ofReal p)
      ((vol).restrict ((⊤ : Opens Space) : Set Space))) :
      ‖g‖ₑ = eLpNorm (g : Space → F) (ENNReal.ofReal p) vol := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.eNorm_def g
  have hGa : AEStronglyMeasurable (TauCeti.W1p.gradient W : Space → Space) vol := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (TauCeti.W1p.gradient W)
  refine max_le ?_ ?_
  · calc
      eLpNorm (φ : Space → ℝ) (ENNReal.ofReal p) vol = ‖TauCeti.W1p.value W‖ₑ := by
        rw [hvm, eLpNorm_congr_ae hv]
      _ ≤ ‖W‖ₑ := TauCeti.W1p.enorm_value_le W
  · calc
      eLpNorm (fderiv ℝ φ) (ENNReal.ofReal p) vol = ‖TauCeti.W1p.gradient W‖ₑ := by
        rw [hvm]
        refine eLpNorm_congr_norm_ae ((φ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable)
          hGa (hG.mono fun x hx ↦ ?_)
        rw [hx, TauCeti.norm_gradient_eq_norm_fderiv]
      _ ≤ ‖W‖ₑ := TauCeti.W1p.enorm_gradient_le W

/-- Geometrically Cauchy test sequences converging in the Sobolev norm converge almost everywhere
to the same representative. -/
private lemma ae_tendsto_sobolevTestSequence {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {f : ℕ → Test}
    {w : TauCeti.W1p vol ⊤ (ENNReal.ofReal p)} {u : Space → ℝ}
    (hwv : TauCeti.W1p.value w =ᵐ[Measure.restrict vol (↑(⊤ : Opens Space))] u)
    (hpair : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      sobolevTestGauge p ((f n : Space → ℝ) - (f m : Space → ℝ)) < (1 / 4 : ℝ≥0∞) ^ N)
    (hj : Tendsto (fun n ↦ TauCeti.W1p.ofTestFunctionₗ vol ⊤ (ENNReal.ofReal p) (f n))
      atTop (𝓝 w)) :
    ∀ᵐ x ∂vol, Tendsto (fun n ↦ f n x) atTop (𝓝 (u x)) := by
  let j := TauCeti.W1p.ofTestFunctionₗ vol ⊤ (ENNReal.ofReal p)
  have hwhole : (vol).restrict ((⊤ : Opens Space) : Set Space) = vol := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have h₄ : (1 / 4 : ℝ≥0∞) < 1 := by norm_num
  have hsum : (∑' n : ℕ, (1 / 4 : ℝ≥0∞) ^ n) ≠ ∞ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt h₄).ne'
  have hconv := Lp.ae_tendsto_of_cauchy_eLpNorm
    (fun n ↦ (f n).contDiff.continuous.aestronglyMeasurable) Fact.out hsum
    (fun N n m hn hm ↦ (le_max_left _ _).trans_lt (hpair N n m hn hm))
  have hv : Tendsto (fun n ↦ TauCeti.W1p.value (j (f n))) atTop (𝓝 (TauCeti.W1p.value w)) := by
    simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using
      (TauCeti.W1p.valueL.continuous.tendsto w).comp hj
  have hinMeasure : TendstoInMeasure vol (fun n ↦ (f n : Space → ℝ)) atTop u := by
    rw [← hwhole]
    exact TendstoInMeasure.congr (fun n ↦ TauCeti.W1p.value_ofTestFunctionₗ_ae (f n))
      hwv (tendstoInMeasure_of_tendsto_Lp hv)
  obtain ⟨ns, hns, hae⟩ := hinMeasure.exists_seq_tendsto_ae
  filter_upwards [hconv, hae] with x hx hxu
  obtain ⟨ℓ, hℓ⟩ := hx
  exact (tendsto_nhds_unique (hℓ.comp hns.tendsto_atTop) hxu) ▸ hℓ

/-- Smooth approximants may be chosen with geometric Sobolev errors, and their pointwise
limit agrees almost everywhere with the original Sobolev representative. -/
private lemma exists_sobolevTestSequence {p : ℝ} (hp : 1 ≤ p) {u : Space → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) vol) {U : Space → Space →L[ℝ] ℝ}
    (hU : MemLp U (ENNReal.ofReal p) vol) (hw : TauCeti.HasWeakFDerivOn vol ⊤ u U) :
    ∃ f : ℕ → Test,
      (∀ N n m : ℕ, N ≤ n → N ≤ m →
        sobolevTestGauge p ((f n : Space → ℝ) - (f m : Space → ℝ)) < (1 / 4 : ℝ≥0∞) ^ N) ∧
      ∀ᵐ x ∂vol, Tendsto (fun n ↦ f n x) atTop (𝓝 (u x)) := by
  let P := ENNReal.ofReal p
  have hp₁ : 1 ≤ P := ENNReal.one_le_ofReal.mpr hp
  let : Fact (1 ≤ P) := ⟨hp₁⟩
  have hwhole : (vol).restrict ((⊤ : Opens Space) : Set Space) = vol := by
    rw [Opens.coe_top, Measure.restrict_univ]
  obtain ⟨w, hwv, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (hwhole.symm ▸ hu) (hwhole.symm ▸ hU) hw
  let j := TauCeti.W1p.ofTestFunctionₗ vol ⊤ P
  have hDense : DenseRange j := TauCeti.W1p.denseRange_ofTestFunctionₗ_top ENNReal.ofReal_ne_top
  let r := fun n : ℕ ↦ (1 / 4 : ℝ) ^ n / 2
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  choose f hf using fun n ↦ hDense.exists_dist_lt w (hr n)
  have hdist (n : ℕ) : dist (j (f n)) w < r n := by rw [dist_comm]; exact hf n
  have hpow (N : ℕ) : ENNReal.ofReal ((1 / 4 : ℝ) ^ N) = (1 / 4 : ℝ≥0∞) ^ N := by
    have h₄ : ENNReal.ofReal (1 / 4 : ℝ) = (1 / 4 : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
    rw [ENNReal.ofReal_pow (by norm_num), h₄]
  have hpair (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
      sobolevTestGauge p ((f n : Space → ℝ) - (f m : Space → ℝ)) < (1 / 4 : ℝ≥0∞) ^ N := by
    calc
      sobolevTestGauge p ((f n : Space → ℝ) - (f m : Space → ℝ)) ≤ ‖j (f n - f m)‖ₑ := by
        exact sobolevTestGauge_le_enorm_ofTestFunction (f n - f m)
      _ < (1 / 4 : ℝ≥0∞) ^ N := by
        rw [map_sub, ← ofReal_norm, ← hpow,
          ENNReal.ofReal_lt_ofReal_iff (pow_pos (by norm_num) _), ← dist_eq_norm]
        have h₁ := (hdist n).trans_le (div_le_div_of_nonneg_right
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) zero_le_two)
        have h₂ := (hdist m).trans_le (div_le_div_of_nonneg_right
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) zero_le_two)
        exact (dist_triangle (j (f n)) w (j (f m))).trans_lt (by
          rw [dist_comm w]
          linarith [h₁, h₂])
  refine ⟨f, hpair, ?_⟩
  have hr₀ : Tendsto r atTop (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
        (by norm_num)).div_const 2
  have hj : Tendsto (fun n ↦ j (f n)) atTop (𝓝 w) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hdist n).le) hr₀)
  exact ae_tendsto_sobolevTestSequence hwv hpair hj

/-- Outside a union of exceptional tails, a sequence with geometrically controlled
successive differences converges uniformly to its pointwise limit. -/
private lemma continuousOn_limUnder_of_sobolevTests (f : ℕ → Test) (N : ℕ) :
    ContinuousOn (fun x ↦ atTop.limUnder (fun n ↦ f n x))
      (⋃ n : ℕ, {x : Space | (1 / 2 : ℝ) ^ (N + n) < ‖f (N + n + 1) x - f (N + n) x‖})ᶜ := by
  let S := (⋃ n : ℕ, {x : Space | (1 / 2 : ℝ) ^ (N + n) < ‖f (N + n + 1) x - f (N + n) x‖})ᶜ
  have hu := tendstoUniformlyOn_tsum_nat_eventually
    (f := fun n x ↦ f (n + 1) x - f n x) (s := S)
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num))
    (eventually_atTop.mpr ⟨N, fun n hn x hx ↦ ?_⟩)
  · have hconst : TendstoUniformlyOn (fun _ : ℕ ↦ (f 0 : Space → ℝ)) (f 0) atTop S := by
      refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε ↦ Eventually.of_forall fun _ x _ ↦ ?_)
      rw [dist_self]
      exact hε
    have hu' : TendstoUniformlyOn (fun n ↦ (f n : Space → ℝ))
        (fun x ↦ f 0 x + ∑' n, (f (n + 1) x - f n x)) atTop S := by
      apply (hconst.add hu).congr
      exact Eventually.of_forall fun n x _ ↦ by
        simp only [Pi.add_apply]
        rw [Finset.sum_range_sub (fun n ↦ f n x)]
        ring
    have hv := hu'.congr_right (g := fun x ↦ atTop.limUnder (fun n ↦ f n x))
      (fun _ hx ↦ (hu'.tendsto_at hx).limUnder_eq.symm)
    exact hv.continuousOn (Frequently.of_forall fun n ↦ (f n).contDiff.continuous.continuousOn)
  · have h := fun hn' ↦ hx (mem_iUnion.mpr ⟨n - N, by
      simpa only [Nat.add_sub_of_le hn] using hn'⟩)
    exact le_of_not_gt h

/-- Geometrically controlled successive differences give a geometric capacity bound. -/
private lemma exists_sobolevCapacity_exceptionalTails_le {p : ℝ} (hp : 1 ≤ p)
    (f : ℕ → Test) (hf : ∀ n,
      sobolevTestGauge p ((f (n + 1) : Space → ℝ) - (f n : Space → ℝ)) ≤
        (1 / 4 : ℝ≥0∞) ^ n) :
    ∃ C : ℝ≥0, ∀ N : ℕ, sobolevCapacity p
      (⋃ n : ℕ, {x : Space | (1 / 2 : ℝ) ^ (N + n) < ‖f (N + n + 1) x - f (N + n) x‖}) ≤
      2 * ((C : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ N * (1 - (1 / 2 : ℝ≥0∞))⁻¹) ^ p := by
  obtain ⟨χ, C, hs, hzero, hnn, hone, hval, hderiv⟩ := exists_smoothSobolevCutoff
  let δ := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n
  let u := fun n : ℕ ↦ (f (n + 1) : Space → ℝ) - (f n : Space → ℝ)
  let U := fun n ↦ {x : Space | δ n < ‖u n x‖}
  let φ := fun n x ↦ χ ((δ n)⁻¹ * u n x)
  have hδ (n : ℕ) : 0 < δ n := pow_pos (by norm_num) _
  have hu (n : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (u n) := (f (n + 1)).contDiff.sub (f n).contDiff
  have hU (n : ℕ) : IsOpen (U n) := isOpen_lt continuous_const (hu n).continuous.norm
  have hφ (n : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (φ n) := hs.comp (contDiff_const.mul (hu n))
  have hcs (n : ℕ) : HasCompactSupport (φ n) :=
    ((f (n + 1)).hasCompactSupport.sub (f n).hasCompactSupport).comp_left
      (g := fun t ↦ χ ((δ n)⁻¹ * t)) (by simp only [mul_zero, hzero])
  have h1 (n : ℕ) (x : Space) (hx : x ∈ U n) : 1 ≤ φ n x := by
    apply hone
    rw [← Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (hδ n).le),
      le_inv_mul_iff₀ (hδ n), mul_one]
    exact hx.le
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
  have hquarter : ENNReal.ofReal (1 / 4 : ℝ) = 1 / 4 := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
  have hδcast (n : ℕ) : ENNReal.ofReal (δ n) = (1 / 2 : ℝ≥0∞) ^ n := by
    dsimp only [δ]
    rw [ENNReal.ofReal_pow (by norm_num), hhalf]
  have hsq (n : ℕ) : ENNReal.ofReal (δ n * δ n) = (1 / 4 : ℝ≥0∞) ^ n := by
    dsimp only [δ]
    rw [← mul_pow, ENNReal.ofReal_pow (by positivity), (by norm_num : (1 / 2 : ℝ) *
      (1 / 2) = 1 / 4), hquarter]
  have hg (n : ℕ) : sobolevTestGauge p (φ n) ≤ (C : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n := calc
    _ ≤ ENNReal.ofReal ((C : ℝ) * (δ n)⁻¹) * sobolevTestGauge p (u n) :=
      sobolevTestGauge_comp_cutoff_le p ((hu n).of_le (by simp)) (hs.of_le (by simp)) (hδ n)
        hval hderiv
    _ ≤ ENNReal.ofReal ((C : ℝ) * (δ n)⁻¹) * (1 / 4 : ℝ≥0∞) ^ n :=
      mul_le_mul_of_nonneg_left (hf n) bot_le
    _ = _ := by
      rw [← hsq, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← mul_assoc (δ n)⁻¹,
        inv_mul_cancel₀ (hδ n).ne', one_mul, ENNReal.ofReal_mul C.coe_nonneg,
        ENNReal.ofReal_coe_nnreal, hδcast]
  refine ⟨C, fun N ↦ ?_⟩
  have h := sobolevCapacity_iUnion_le_of_tests hp (fun n ↦ U (N + n))
    (fun n ↦ hU (N + n)) (fun n ↦ φ (N + n)) (fun n ↦ hφ (N + n))
    (fun n ↦ hcs (N + n)) (fun _ x ↦ hnn _) (fun n ↦ h1 (N + n))
    (fun n ↦ (C : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (N + n)) (fun n ↦ hg (N + n))
  change sobolevCapacity p (⋃ n : ℕ, U (N + n)) ≤ _
  simpa only [pow_add, ← mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_geometric] using h

/-- Small successive Sobolev gauges give arbitrarily small exceptional open tails. -/
private lemma sobolevCapacity_exceptionalTails_tendsto_zero {p : ℝ} (hp : 1 ≤ p)
    (f : ℕ → Test)
    (hf : ∀ n, sobolevTestGauge p ((f (n + 1) : Space → ℝ) - (f n : Space → ℝ)) ≤
      (1 / 4 : ℝ≥0∞) ^ n) :
    Tendsto (fun N : ℕ ↦ sobolevCapacity p
      (⋃ n : ℕ, {x : Space | (1 / 2 : ℝ) ^ (N + n) < ‖f (N + n + 1) x - f (N + n) x‖}))
      atTop (𝓝 0) := by
  obtain ⟨C, htail⟩ := exists_sobolevCapacity_exceptionalTails_le hp f hf
  have hbase := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (1 / 2 : ℝ≥0∞) < 1)
  have hc₁ : ((1 - (1 / 2 : ℝ≥0∞))⁻¹) ≠ ∞ := by
    exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (by norm_num : (1 / 2 : ℝ≥0∞) < 1)).ne'
  have hprod : Tendsto (fun N : ℕ ↦
      (C : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ N * (1 - (1 / 2 : ℝ≥0∞))⁻¹) atTop (𝓝 0) := by
    have hC := ENNReal.Tendsto.const_mul hbase (a := (C : ℝ≥0∞)) (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at hC
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hC (.inr hc₁)
  have hpow : Tendsto (fun N : ℕ ↦
      ((C : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ N * (1 - (1 / 2 : ℝ≥0∞))⁻¹) ^ p) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp)] using
      ((ENNReal.continuous_rpow_const (y := p)).tendsto (0 : ℝ≥0∞)).comp hprod
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le) htail
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul hpow (a := 2) (Or.inr ENNReal.ofNat_ne_top)

/-- A compact subset has compact capacity at most the outer capacity of the larger set. -/
private lemma compactSobolevCapacity_le_outer {p : ℝ} {K O : Set Space}
    (hK : IsCompact K) (hKO : K ⊆ O) : compactSobolevCapacity p K ≤ sobolevCapacity p O := by
  exact le_iInf₂ fun V _ ↦ le_iInf fun hOV ↦
    le_iSup₂_of_le K hK (le_iSup_of_le (hKO.trans hOV) le_rfl)

/-- A sufficiently small outer capacity gives a smooth test with a small Sobolev gauge
on each compact subset. -/
private lemma exists_sobolevTestGauge_lt_of_capacity_lt {p : ℝ} (hp : 0 < p)
    {K O : Set Space} (hK : IsCompact K) (hKO : K ⊆ O) {b : ℝ≥0∞}
    (hcap : sobolevCapacity p O < b ^ p) :
    ∃ φ : Space → ℝ, IsCapacityAdmissible K φ ∧ sobolevTestGauge p φ < b := by
  have hlt := (compactSobolevCapacity_le_outer hK hKO).trans_lt hcap
  rw [compactSobolevCapacity_def, iInf_lt_iff] at hlt
  obtain ⟨φ, hφ⟩ := hlt
  rw [iInf_lt_iff] at hφ
  obtain ⟨hAdm, henergy⟩ := hφ
  rw [sobolevTestEnergy_eq_eLpNorm_add_pow hp (hAdm.1.of_le (by simp))] at henergy
  refine ⟨φ, hAdm, max_lt_iff.mpr ⟨?_, ?_⟩⟩
  · exact (ENNReal.rpow_lt_rpow_iff hp).mp
      ((le_add_of_nonneg_right bot_le).trans_lt henergy)
  · exact (ENNReal.rpow_lt_rpow_iff hp).mp
      ((le_add_of_nonneg_left bot_le).trans_lt henergy)

/-- Scaling a smooth Sobolev test scales both its function and derivative norms. -/
private lemma sobolevTestGauge_const_smul (p : ℝ) (c : ℝ) {φ : Space → ℝ}
    (hφ : Differentiable ℝ φ) :
    sobolevTestGauge p (c • φ) = ‖c‖ₑ * sobolevTestGauge p φ := by
  have heq : fderiv ℝ (c • φ) = c • fderiv ℝ φ := by
    funext x
    exact ((hφ x).hasFDerivAt.const_smul c).fderiv
  have h₁ := eLpNorm_const_smul c φ (ENNReal.ofReal p) vol
  have h₂ := eLpNorm_const_smul c (fderiv ℝ φ) (ENNReal.ofReal p) vol
  rw [sobolevTestGauge, sobolevTestGauge, heq, h₁, h₂, mul_max_of_nonneg _ _ bot_le]

open ContinuousLinearMap
open scoped Convolution

/-- Convolution by a normalized smooth bump does not increase the Sobolev gauge of a test. -/
private lemma sobolevTestGauge_normed_convolution_le {p : ℝ} (hp : 1 ≤ p)
    (ρ : ContDiffBump (0 : Space)) {φ : Space → ℝ}
    (hs : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    sobolevTestGauge p (ρ.normed vol ⋆[lsmul ℝ ℝ, vol] φ) ≤ sobolevTestGauge p φ := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hnorm : eLpNorm (ρ.normed vol ⋆[lsmul ℝ ℝ, vol] φ) (ENNReal.ofReal p) vol ≤
      eLpNorm φ (ENNReal.ofReal p) vol :=
    TauCeti.eLpNorm_normed_convolution_le ENNReal.ofReal_ne_top ρ
      (hs.continuous.memLp_of_hasCompactSupport hc)
  have hprecomp : (lsmul ℝ ℝ (E := ℝ)).precompR Space =
      lsmul ℝ ℝ (E := Space →L[ℝ] ℝ) := by
    ext c f
    simp only [precompR_apply, compL_apply, comp_apply, lsmul_apply, smul_apply]
  have heq : fderiv ℝ (ρ.normed vol ⋆[lsmul ℝ ℝ, vol] φ) =
      ρ.normed vol ⋆[lsmul ℝ ℝ, vol] fderiv ℝ φ := by
    funext x
    rw [(hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) ρ.integrable_normed.locallyIntegrable
      hs x).fderiv, hprecomp]
  have hderiv : eLpNorm (fderiv ℝ (ρ.normed vol ⋆[lsmul ℝ ℝ, vol] φ)) (ENNReal.ofReal p) vol ≤
      eLpNorm (fderiv ℝ φ) (ENNReal.ofReal p) vol := by
    rw [heq]
    exact TauCeti.eLpNorm_normed_convolution_le ENNReal.ofReal_ne_top ρ
      ((hs.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ))
  exact max_le_max hnorm hderiv

/-- A compact set covered by two open sets splits into two compact subsets of those opens. -/
private lemma exists_compact_sobolevCover {K U V : Set Space} (hK : IsCompact K)
    (hU : IsOpen U) (hV : IsOpen V) (hKV : K ⊆ U ∪ V) :
    ∃ A B : Set Space, IsCompact A ∧ A ⊆ U ∧ IsCompact B ∧ B ⊆ V ∧ K ⊆ A ∪ B := by
  have hdiff : K \ V ⊆ U := fun x hx ↦ (hKV hx.1).resolve_right hx.2
  obtain ⟨r, hr, hsub⟩ := (hK.diff hV).exists_cthickening_subset_open hU hdiff
  refine ⟨cthickening r (K \ V), K \ thickening r (K \ V),
    (hK.diff hV).cthickening, hsub, hK.diff isOpen_thickening, ?_, ?_⟩
  · intro x hx
    by_contra hxV
    exact hx.2 (self_subset_thickening hr _ ⟨hx.1, hxV⟩)
  · intro x hx
    by_cases h : x ∈ thickening r (K \ V)
    · exact Or.inl (thickening_subset_cthickening r _ h)
    · exact Or.inr ⟨hx, h⟩

/-- If the complement of two open sets has zero volume in a compact set, then a compact part
of their union covers any prescribed fraction of its volume. -/
private lemma exists_compact_sobolevCover_large {L U V : Set Space} (hL : IsCompact L)
    (hU : IsOpen U) (hV : IsOpen V) (hnull : vol (L \ (U ∪ V)) = 0) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K ⊆ L ∩ (U ∪ V), IsCompact K ∧ vol (L \ K) < ε := by
  have hLfin : vol (L ∩ (U ∪ V)) ≠ ∞ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt hL.measure_lt_top)
  obtain ⟨K, hKsub, hK, hKlarge⟩ :=
    (hL.measurableSet.inter (hU.union hV).measurableSet).exists_isCompact_sdiff_lt hLfin hε
  refine ⟨K, hKsub, hK, ?_⟩
  classical
  have hset : (L \ K) \ (L \ (U ∪ V)) = (L ∩ (U ∪ V)) \ K := by
    ext x
    simp only [Set.mem_sdiff, mem_inter_iff]
    by_cases hL : x ∈ L <;> by_cases hU : x ∈ U <;> by_cases hV : x ∈ V <;>
      simp [hL, hU, hV]
  rwa [← hset, measure_sdiff_null hnull] at hKlarge

/-- A normalized bump averages at least three quarters of its mass from a compact set
whose omission from the surrounding thickening is small enough. -/
private lemma three_quarters_le_sobolevConvolution {K J : Set Space} (hK : IsCompact K)
    (hJ : IsCompact J) (ρ : ContDiffBump (0 : Space)) {M : ℝ} (hM : 0 < M)
    (hρ : ∀ x, ρ.normed vol x ≤ M)
    (hsmall : vol (cthickening ρ.rOut K \ J) < ENNReal.ofReal ((4 * M)⁻¹))
    {ψ : Space → ℝ} (hψ : Continuous ψ)
    (hpos : ∀ x, 0 ≤ ψ x) (hone : ∀ x ∈ J, 1 ≤ ψ x) :
    ∀ x ∈ K, 3 / 4 ≤ (ρ.normed vol ⋆[lsmul ℝ ℝ, vol] ψ) x := by
  intro x hx
  let B := cthickening ρ.rOut K \ J
  let k := fun y ↦ ρ.normed vol (x - y)
  let g := fun y ↦ k y * ψ y
  let e := B.indicator (fun _ : Space ↦ (1 : ℝ))
  have hg : Integrable g vol := by
    rw [← integrable_comp_sub_left (μ := vol) g x]
    have h := ρ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) (ρ.integrable_normed (μ := vol)).locallyIntegrable hψ x
    simpa only [g, k, sub_sub_cancel, lsmul_apply, smul_eq_mul] using h.integrable
  have hB : MeasurableSet B := hK.cthickening.measurableSet.diff hJ.measurableSet
  have hfin : vol B ≠ ∞ :=
    ne_of_lt ((measure_mono sdiff_subset).trans_lt ((hK.cthickening).measure_lt_top))
  have he : Integrable e vol := (integrable_indicator_iff hB).mpr (integrableOn_const hfin)
  have hepos (y : Space) : 0 ≤ e y := by
    by_cases hy : y ∈ B <;> simp [e, hy]
  have hle (y : Space) : k y ≤ g y + M * e y := by
    have hk : 0 ≤ k y := ρ.nonneg_normed _
    have hgy : 0 ≤ g y := mul_nonneg hk (hpos y)
    by_cases hy : y ∈ J
    · have hgy' : k y ≤ g y := le_mul_of_one_le_right hk (hone y hy)
      exact hgy'.trans (le_add_of_nonneg_right (mul_nonneg hM.le (hepos y)))
    · by_cases hy' : y ∈ cthickening ρ.rOut K
      · have hyB : y ∈ B := ⟨hy', hy⟩
        dsimp only [e]
        rw [indicator_of_mem hyB, mul_one]
        exact (hρ _).trans (le_add_of_nonneg_left hgy)
      · have hzero : k y = 0 := by
          by_contra hne
          have h : x - y ∈ Function.support (ρ.normed vol) := hne
          rw [ρ.support_normed_eq] at h
          refine hy' (closedBall_subset_cthickening hx _ (mem_closedBall.mpr ?_))
          simpa only [dist_zero_right, dist_eq_norm, sub_zero, norm_sub_rev x y]
            using (mem_ball.mp h).le
        rw [hzero]
        exact add_nonneg hgy (mul_nonneg hM.le (hepos y))
  have hkint : ∫ y, k y = 1 := by
    rw [integral_sub_left_eq_self (ρ.normed vol) vol x, ρ.integral_normed]
  have hconv : (ρ.normed vol ⋆[lsmul ℝ ℝ, vol] ψ) x = ∫ y, g y := by
    rw [convolution_def, ← integral_sub_left_eq_self _ vol x]
    simp only [g, k, lsmul_apply, smul_eq_mul, sub_sub_cancel]
  have herror : (∫ y, e y) < (4 * M)⁻¹ := by
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    exact ENNReal.toReal_lt_of_lt_ofReal hsmall
  have hint := integral_mono (ρ.integrable_normed.comp_sub_left x) (hg.add (he.const_mul M)) hle
  simp only [Pi.add_apply] at hint
  rw [hkint, integral_add hg (he.const_mul M), integral_const_mul] at hint
  rw [hconv]
  linarith [mul_lt_mul_of_pos_left herror hM, show M * (4 * M)⁻¹ = 1 / 4 by field_simp]

/-- The gauge of a sum is bounded by the sum of the gauges. -/
private lemma sobolevTestGauge_add_le {p : ℝ} (hp : 1 ≤ p)
    {φ ψ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) :
    sobolevTestGauge p (φ + ψ) ≤ sobolevTestGauge p φ + sobolevTestGauge p ψ := by
  have hp₁ := ENNReal.one_le_ofReal.mpr hp
  have heq : fderiv ℝ (φ + ψ) = fderiv ℝ φ + fderiv ℝ ψ :=
    funext fun x ↦ fderiv_add (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)
  unfold sobolevTestGauge
  rw [heq]
  exact max_le
    ((eLpNorm_add_le (f := φ) (g := ψ) hp₁).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((eLpNorm_add_le (f := fderiv ℝ φ) (g := fderiv ℝ ψ) hp₁).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Nonnegative smooth tests from both open sets yield one test covering their compact subset. -/
private lemma exists_sobolevTest_of_small_openCover {p : ℝ} (hp : 1 ≤ p)
    {K U V : Set Space} (hK : IsCompact K) (hU : IsOpen U) (hV : IsOpen V) (hKV : K ⊆ U ∪ V)
    {b : ℝ≥0∞} (hcapU : sobolevCapacity p U < b ^ p) (hcapV : sobolevCapacity p V < b ^ p)
    {χ : ℝ → ℝ} {C : ℝ≥0} (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hz : χ 0 = 0)
    (hn : ∀ t, 0 ≤ χ t) (h1 : ∀ t, 1 ≤ |t| → 1 ≤ χ t)
    (hval : ∀ t, ‖χ t‖ ≤ (C : ℝ) * ‖t‖) (hderiv : ∀ t, ‖deriv χ t‖ ≤ C) :
    ∃ ψ : Space → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ ∧ HasCompactSupport ψ ∧
      (∀ x, 0 ≤ ψ x) ∧ (∀ x ∈ K, 1 ≤ ψ x) ∧ sobolevTestGauge p ψ ≤ 2 * C * b := by
  have htest {A O : Set Space} (hA : IsCompact A) (hAO : A ⊆ O)
      (hcap : sobolevCapacity p O < b ^ p) :
      ∃ ψ : Space → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ ∧ HasCompactSupport ψ ∧
        (∀ x, 0 ≤ ψ x) ∧ (∀ x ∈ A, 1 ≤ ψ x) ∧ sobolevTestGauge p ψ ≤ C * b := by
    obtain ⟨φ, hadm, hg⟩ := exists_sobolevTestGauge_lt_of_capacity_lt
      (zero_lt_one.trans_le hp) hA hAO hcap
    obtain ⟨hφs, hφc, T, _, hAT, hone⟩ := hadm
    refine ⟨χ ∘ φ, hs.comp hφs, hφc.comp_left hz, fun _ ↦ hn _, fun x hx ↦ ?_, ?_⟩
    · exact h1 _ ((hone x (hAT hx)).trans (le_abs_self _))
    · have h := sobolevTestGauge_comp_cutoff_le p (hφs.of_le (by simp)) (hs.of_le (by simp))
        zero_lt_one hval hderiv
      simp only [inv_one, one_mul, mul_one, ENNReal.ofReal_coe_nnreal] at h
      exact h.trans (mul_le_mul_of_nonneg_left hg.le bot_le)
  obtain ⟨A, B, hA, hAU, hB, hBV, hAB⟩ := exists_compact_sobolevCover hK hU hV hKV
  obtain ⟨φ, hφs, hφc, hφn, hφ1, hφg⟩ := htest hA hAU hcapU
  obtain ⟨ψ, hψs, hψc, hψn, hψ1, hψg⟩ := htest hB hBV hcapV
  refine ⟨φ + ψ, hφs.add hψs, hφc.add hψc, fun x ↦ add_nonneg (hφn x) (hψn x), ?_, ?_⟩
  · intro x hx
    rcases hAB hx with hA | hB
    · exact (hφ1 x hA).trans (le_add_of_nonneg_right (hψn x))
    · exact (hψ1 x hB).trans (le_add_of_nonneg_left (hφn x))
  · rw [two_mul, add_mul]
    exact (sobolevTestGauge_add_le hp (hφs.of_le (by simp)) (hψs.of_le (by simp))).trans
      (add_le_add hφg hψg)

/-- A neighbourhood covered up to a null set by two small-capacity opens has small capacity.
Mollification makes the compact tests from the two opens admissible on its compact subsets. -/
private lemma exists_sobolevCapacity_le_of_ae_openCover {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ {U V W : Set Space}, IsOpen U → IsOpen V → IsOpen W →
      vol (W \ (U ∪ V)) = 0 → ∀ {b : ℝ≥0∞},
      sobolevCapacity p U < b ^ p → sobolevCapacity p V < b ^ p →
      sobolevCapacity p W ≤ 2 * ((4 : ℝ≥0∞) * C * b) ^ p := by
  obtain ⟨χ, C, hs, hz, hn, h1, hval, hderiv⟩ := exists_smoothSobolevCutoff
  refine ⟨C, fun {U V W} hU hV hW hnull {b} hcapU hcapV ↦ ?_⟩
  refine iInf₂_le_of_le W hW (iInf_le_of_le subset_rfl ?_)
  refine iSup₂_le fun K hK ↦ iSup_le fun hKW ↦ ?_
  obtain ⟨r, hr, hthick⟩ := hK.exists_cthickening_subset_open hW hKW
  let ρ : ContDiffBump (0 : Space) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let L := cthickening ρ.rOut K
  have hL : IsCompact L := hK.cthickening
  have hLnull : vol (L \ (U ∪ V)) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left hthick) hnull
  obtain ⟨M₀, hM₀⟩ := (ρ.continuous_normed (μ := vol)).bddAbove_range_of_hasCompactSupport
    ρ.hasCompactSupport_normed
  let M := max M₀ 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hρ (x : Space) : ρ.normed vol x ≤ M := (hM₀ ⟨x, rfl⟩).trans (le_max_left _ _)
  have hδ : ENNReal.ofReal ((4 * M)⁻¹) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨J, hJsub, hJ, hJlarge⟩ := exists_compact_sobolevCover_large hL hU hV hLnull hδ
  obtain ⟨ψ, hψs, hψc, hψn, hψ1, hψg⟩ := exists_sobolevTest_of_small_openCover hp hJ hU hV
    (hJsub.trans inter_subset_right) hcapU hcapV hs hz hn h1 hval hderiv
  let F := ρ.normed vol ⋆[lsmul ℝ ℝ, vol] ψ
  have hFs : ContDiff ℝ (↑(⊤ : ℕ∞)) F :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed
      hψs.continuous.locallyIntegrable
  have hFc : HasCompactSupport F := ρ.hasCompactSupport_normed.convolution _ hψc
  have hFK := three_quarters_le_sobolevConvolution hK hJ ρ hM hρ hJlarge hψs.continuous hψn hψ1
  have htest : IsCapacityAdmissible K ((2 : ℝ) • F) := by
    refine ⟨hFs.const_smul (2 : ℝ), hFc.comp_left (g := fun t ↦ (2 : ℝ) * t) (by simp),
      {x | (1 / 2 : ℝ) < F x}, isOpen_lt continuous_const hFs.continuous, ?_, ?_⟩
    · exact fun x hx ↦ (by norm_num : (1 / 2 : ℝ) < 3 / 4).trans_le (hFK x hx)
    · intro x hx
      simp only [Pi.smul_apply, smul_eq_mul]
      have h : (1 / 2 : ℝ) < F x := hx
      linarith
  refine (compactSobolevCapacity_le p htest).trans ?_
  refine sobolevTestEnergy_le_of_gauge_le (zero_lt_one.trans_le hp) (htest.1.of_le (by simp)) ?_
  rw [sobolevTestGauge_const_smul p _ (hFs.differentiable (by simp)),
    Real.eNorm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat]
  have hg := (sobolevTestGauge_normed_convolution_le hp ρ (hψs.of_le (by simp)) hψc).trans hψg
  exact (mul_le_mul_of_nonneg_left hg bot_le).trans_eq (by ring)

/-- The disagreement of two representatives continuous off an open set and equal a.e.
is contained in a slightly larger open set with the same volume class. -/
private lemma exists_open_ae_cover_disagreement {u v : Space → ℝ} {G : Set Space} (hG : IsOpen G)
    (hu : ContinuousOn u Gᶜ) (hv : ContinuousOn v Gᶜ) (heq : u =ᵐ[vol] v) :
    ∃ W : Set Space, IsOpen W ∧ {x | u x ≠ v x} ⊆ W ∧ vol (W \ G) = 0 := by
  let ν := (vol).restrict Gᶜ
  let W := ν.supportᶜ
  have hW : IsOpen W := Measure.isOpen_compl_support
  refine ⟨W, hW, ?_, ?_⟩
  · intro x hx
    refine Measure.notMem_support_iff_exists.mpr ?_
    by_cases hxG : x ∈ G
    · refine ⟨G, hG.mem_nhds hxG, ?_⟩
      rw [Measure.restrict_apply hG.measurableSet, inter_compl_self, measure_empty]
    · have hD := (hu.sub hv) x hxG
      have hnear := hD.tendsto.eventually (eventually_ne_nhds (sub_ne_zero.mpr hx))
      rw [eventually_nhdsWithin_iff] at hnear
      obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.mp hnear
      refine ⟨O, hOo.mem_nhds hxO, ?_⟩
      rw [Measure.restrict_apply hOo.measurableSet]
      exact measure_mono_null (fun y hy ↦ sub_ne_zero.mp (hO y hy.1 hy.2)) (ae_iff.mp heq)
  · have h : ν W = 0 := Measure.measure_compl_support
    rw [Measure.restrict_apply hW.measurableSet] at h
    exact h

end

/-- **26.31**: every weak first-order Sobolev function has a quasicontinuous representative. -/
theorem exists_sobolevQuasicontinuous_representative {d : ℕ}
    {p : ℝ} (hp : 1 < p) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) volume)
    {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hU : MemLp U (ENNReal.ofReal p) volume) (hw : TauCeti.HasWeakFDerivOn volume ⊤ u U) :
    ∃ v, v =ᵐ[volume] u ∧ IsSobolevQuasicontinuous p v := by
  obtain ⟨f, hf, hlim⟩ := exists_sobolevTestSequence hp.le hu hU hw
  let v := fun x ↦ atTop.limUnder (fun n ↦ f n x)
  refine ⟨v, hlim.mono (fun _ h ↦ h.limUnder_eq), fun ε hε ↦ ?_⟩
  let O := fun N : ℕ ↦ ⋃ n : ℕ,
    {x : EuclideanSpace ℝ (Fin d) | (1 / 2 : ℝ) ^ (N + n) < ‖f (N + n + 1) x - f (N + n) x‖}
  have hcap : Tendsto (fun N ↦ sobolevCapacity p (O N)) atTop (𝓝 0) :=
    sobolevCapacity_exceptionalTails_tendsto_zero hp.le f
      (fun n ↦ (hf n _ _ (Nat.le_succ n) le_rfl).le)
  obtain ⟨N, hN⟩ := (hcap.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)).exists
  refine ⟨O N, isOpen_iUnion (fun n ↦ ?_), hN, continuousOn_limUnder_of_sobolevTests f N⟩
  exact isOpen_lt continuous_const
    (((f (N + n + 1)).contDiff.continuous.sub (f (N + n)).contDiff.continuous).norm)

/-- Such representatives are unique outside a capacity-zero set. -/
theorem sobolevQuasicontinuous_unique {d : ℕ} {p : ℝ} (hp : 1 < p)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSobolevQuasicontinuous p u)
    (hv : IsSobolevQuasicontinuous p v) (heq : u =ᵐ[volume] v) :
    sobolevCapacity p {x | u x ≠ v x} = 0 := by
  obtain ⟨C, hcap⟩ := exists_sobolevCapacity_le_of_ae_openCover (d := d) hp.le
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hbound {b : ℝ} (hb : 0 < b) :
      sobolevCapacity p {x | u x ≠ v x} ≤ 2 * ((4 : ℝ≥0∞) * C * ENNReal.ofReal b) ^ p := by
    obtain ⟨U, hUo, hU, huc⟩ := hu (b ^ p) (Real.rpow_pos_of_pos hb p)
    obtain ⟨V, hVo, hV, hvc⟩ := hv (b ^ p) (Real.rpow_pos_of_pos hb p)
    rw [← ENNReal.ofReal_rpow_of_nonneg hb.le hp₀.le] at hU hV
    obtain ⟨W, hWo, hW, hnull⟩ := exists_open_ae_cover_disagreement (hUo.union hVo)
      (huc.mono (fun _ hx h ↦ hx (Or.inl h)))
      (hvc.mono (fun _ hx h ↦ hx (Or.inr h))) heq
    exact (sobolevCapacity_mono p hW).trans (hcap hUo hVo hWo hnull hU hV)
  have h₀ : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hC : (4 : ℝ≥0∞) * C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top
  have hscaled := ENNReal.Tendsto.const_mul h₀ (.inr hC)
  rw [mul_zero] at hscaled
  have hpow := ((ENNReal.continuous_rpow_const (y := p)).tendsto (0 : ℝ≥0∞)).comp hscaled
  rw [ENNReal.zero_rpow_of_pos hp₀] at hpow
  have hlim := ENNReal.Tendsto.const_mul hpow (a := 2) (Or.inr ENNReal.ofNat_ne_top)
  rw [mul_zero] at hlim
  exact le_antisymm (ge_of_tendsto hlim
    (Filter.Eventually.mono self_mem_nhdsWithin fun b hb ↦ hbound hb)) bot_le

end CKMA
