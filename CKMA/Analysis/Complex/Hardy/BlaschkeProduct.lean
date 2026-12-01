/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Hardy.BlaschkeBasic
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
import TauCeti.Analysis.Complex.InfiniteProd

/-!
# Holomorphic Blaschke products

Compact-uniform summability of deviations from one implies convergence and permits
counting the analytic orders of the infinite product.

Source: GAPS 42.7.
-/

public noncomputable section

namespace CKMA

open Complex Filter Function Metric Set Topology
open scoped ENNReal BigOperators ComplexConjugate

local notation "D" => complexUnitDisk

/-- The unimodular coefficient converting the unnormalized disk automorphism to the
normalized elementary factor. -/
private def blaschkeCoefficient (a : ℂ) : ℂ :=
  if a = 0 then 1 else -(‖a‖ : ℂ) / a

private theorem norm_blaschkeCoefficient (a : ℂ) : ‖blaschkeCoefficient a‖ = 1 := by
  by_cases ha : a = 0
  · simp [blaschkeCoefficient, ha]
  · simp [blaschkeCoefficient, ha]

private theorem blaschkeFactor_eq_coefficient_mul {a : ℂ} (ha : ‖a‖ < 1) (z : ℂ) :
    blaschkeFactor a z = blaschkeCoefficient a * TauCeti.blaschkeFactor a z := by
  rw [TauCeti.blaschkeFactor_of_norm_lt_one ha]
  by_cases ha0 : a = 0
  · subst a
    simp [blaschkeCoefficient]
  · rw [blaschkeFactor_of_ne_zero ha0, blaschkeCoefficient, ite_eq_right ha0, mul_div_assoc]
    ring

/-- A normalized elementary factor is analytic near the closed disk. -/
theorem analyticOnNhd_normalized_blaschkeFactor {a : ℂ} (ha : ‖a‖ < 1) :
    AnalyticOnNhd ℂ (blaschkeFactor a) (closedBall 0 1) := by
  rw [funext (blaschkeFactor_eq_coefficient_mul ha)]
  exact analyticOnNhd_const.mul (TauCeti.analyticOnNhd_blaschkeFactor a)

/-- A normalized elementary factor is unimodular on the unit circle. -/
theorem norm_normalized_blaschkeFactor_eq_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖blaschkeFactor a z‖ = 1 := by
  rw [blaschkeFactor_eq_coefficient_mul ha, norm_mul, norm_blaschkeCoefficient,
    TauCeti.norm_blaschkeFactor_eq_one ha.le hz, one_mul]

/-- At each disk point the elementary factor has the multiplicity of a simple zero at its
parameter. -/
theorem analyticOrderAt_blaschkeFactor {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ D) :
    analyticOrderAt (blaschkeFactor a) z = if a = z then 1 else 0 := by
  classical
  have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_ball_zero_iff.1 hz).le ha
  have hc : blaschkeCoefficient a ≠ 0 := by
    intro he
    simpa [he] using norm_blaschkeCoefficient a
  have hEq : blaschkeFactor a = fun w ↦ (blaschkeCoefficient a / (1 - conj a * w)) * (w - a) := by
    ext w
    rw [blaschkeFactor_eq_coefficient_mul ha, TauCeti.blaschkeFactor_of_norm_lt_one ha]
    ring
  have h₁ : AnalyticAt ℂ (fun w : ℂ ↦ blaschkeCoefficient a / (1 - conj a * w)) z := by
    fun_prop (disch := exact hden)
  have h₂ : AnalyticAt ℂ (fun w : ℂ ↦ w - a) z := by fun_prop
  rw [hEq, analyticOrderAt_fun_mul h₁ h₂,
    h₁.analyticOrderAt_eq_zero.2 (div_ne_zero hc hden), zero_add]
  by_cases h : a = z
  · subst z
    simp
  · simpa only [ite_eq_right h] using analyticOrderAt_id_sub_const_of_ne (Ne.symm h)

private theorem one_sub_blaschkeFactor {a z : ℂ} (ha : a ≠ 0)
    (hden : 1 - conj a * z ≠ 0) :
    1 - blaschkeFactor a z =
      ((1 : ℂ) - (‖a‖ : ℂ)) * (1 + ((‖a‖ : ℂ) / a) * z) / (1 - conj a * z) := by
  rw [blaschkeFactor_of_ne_zero ha]
  apply (eq_div_iff hden).2
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hden]
  have hconj := Complex.mul_conj' a
  field_simp [ha]
  linear_combination -z * hconj

/-- The distance of a normalized factor from one is controlled by its radial defect
uniformly on each smaller disk. -/
theorem norm_blaschkeFactor_sub_one_le {a z : ℂ} {r : ℝ} (ha : ‖a‖ < 1)
    (hz : ‖z‖ ≤ r) (hr : r < 1) :
    ‖blaschkeFactor a z - 1‖ ≤ ((1 + r) / (1 - r)) * (1 - ‖a‖) := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  have hden : 1 - r ≤ ‖1 - conj a * z‖ := by
    have hmul : ‖conj a * z‖ ≤ r := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg z) ha.le).trans hz
    have htr := norm_sub_norm_le (1 : ℂ) (conj a * z)
    rw [norm_one] at htr
    linarith
  by_cases ha₀ : a = 0
  · subst a
    rw [blaschkeFactor_zero_left, norm_zero, sub_zero, mul_one]
    have htr : ‖z - 1‖ ≤ 1 + r := by
      rw [add_comm]
      simpa only [norm_one] using (norm_sub_le z 1).trans (add_le_add_left hz ‖(1 : ℂ)‖)
    exact htr.trans ((le_div_iff₀ (sub_pos.mpr hr)).2 (by nlinarith))
  have hd : 1 - conj a * z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt ((sub_pos.mpr hr).trans_le hden))
  rw [norm_sub_rev, one_sub_blaschkeFactor ha₀ hd, norm_div, norm_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ha.le)]
  calc
    _ ≤ ((1 - ‖a‖) * (1 + r)) / (1 - r) := by
      apply div_le_div₀ (by positivity) ?_ (sub_pos.mpr hr) hden
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ha.le)
      have h := norm_add_le (1 : ℂ) (((‖a‖ : ℂ) / a) * z)
      rw [norm_one, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg a), div_self (norm_ne_zero_iff.2 ha₀), one_mul] at h
      exact h.trans (add_le_add_right hz 1)
    _ = _ := by ring

end CKMA

namespace CKMA

open Filter Function Metric Set Topology
open scoped ENNReal BigOperators

local notation "D" => complexUnitDisk

/-- The factor indexed by a Blaschke list is one at unused indices. -/
@[expose]
def blaschkeFactorAtIndex (a : ℕ → Option ℂ) (i : ℕ) (z : ℂ) : ℂ :=
  (a i).elim 1 (fun w ↦ blaschkeFactor w z)

/-- An indexed factor evaluates to one at a missing zero. -/
theorem blaschkeFactorAtIndex_def (a : ℕ → Option ℂ) (i : ℕ) (z : ℂ) :
    blaschkeFactorAtIndex a i z = (a i).elim 1 (fun w ↦ blaschkeFactor w z) :=
  rfl

private theorem blaschkeFactorAtIndex_of_none {a : ℕ → Option ℂ} {i : ℕ}
    (hi : a i = none) : blaschkeFactorAtIndex a i = fun _ ↦ 1 := by
  ext z
  simp [blaschkeFactorAtIndex, hi]

private theorem blaschkeFactorAtIndex_of_some {a : ℕ → Option ℂ} {i : ℕ} {w : ℂ}
    (hi : a i = some w) : blaschkeFactorAtIndex a i = blaschkeFactor w := by
  ext z
  simp [blaschkeFactorAtIndex, hi]

/-- The finite Blaschke product corresponding to a set of indices. -/
@[expose]
def finiteBlaschkeProduct (a : ℕ → Option ℂ) (I : Finset ℕ) (z : ℂ) : ℂ :=
  ∏ i ∈ I, blaschkeFactorAtIndex a i z

/-- A finite Blaschke product multiplies the factors indexed by its finite set. -/
theorem finiteBlaschkeProduct_def (a : ℕ → Option ℂ) (I : Finset ℕ) (z : ℂ) :
    finiteBlaschkeProduct a I z = ∏ i ∈ I, blaschkeFactorAtIndex a i z :=
  rfl

private theorem analyticOnNhd_blaschkeFactorAtIndex {a : ℕ → Option ℂ}
    (ha : IsBlaschkeZeroList a) (i : ℕ) :
    AnalyticOnNhd ℂ (blaschkeFactorAtIndex a i) (closedBall 0 1) := by
  cases h : a i with
  | none => rw [blaschkeFactorAtIndex_of_none h]; exact analyticOnNhd_const
  | some w => simpa only [blaschkeFactorAtIndex_of_some h] using
      analyticOnNhd_normalized_blaschkeFactor (ha.1 i w h)

/-- A finite product of indexed Blaschke factors is analytic near the closed disk. -/
theorem analyticOnNhd_finiteBlaschkeProduct {a : ℕ → Option ℂ} (ha : IsBlaschkeZeroList a)
    (I : Finset ℕ) : AnalyticOnNhd ℂ (finiteBlaschkeProduct a I) (closedBall 0 1) :=
  Finset.analyticOnNhd_fun_prod _ fun i _ ↦ analyticOnNhd_blaschkeFactorAtIndex ha i

/-- A finite product of indexed Blaschke factors has modulus one on the unit circle. -/
theorem norm_finiteBlaschkeProduct_eq_one {a : ℕ → Option ℂ} (ha : IsBlaschkeZeroList a)
    (I : Finset ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ‖finiteBlaschkeProduct a I z‖ = 1 := by
  rw [finiteBlaschkeProduct, norm_prod]
  apply Finset.prod_eq_one
  intro i hi
  cases h : a i with
  | none => simp [blaschkeFactorAtIndex, h]
  | some w => simpa [blaschkeFactorAtIndex, h] using
      norm_normalized_blaschkeFactor_eq_one (ha.1 i w h) hz

private theorem analyticOrderAt_blaschkeFactorAtIndex {a : ℕ → Option ℂ}
    (ha : IsBlaschkeZeroList a) (i : ℕ) {z : ℂ} (hz : z ∈ D) :
    analyticOrderAt (blaschkeFactorAtIndex a i) z = if a i = some z then 1 else 0 := by
  classical
  cases h : a i with
  | none => simp [blaschkeFactorAtIndex_of_none h]
  | some w =>
      simpa only [blaschkeFactorAtIndex_of_some h, h, Option.some.injEq] using
        analyticOrderAt_blaschkeFactor (ha.1 i w h) hz

/-- The order of a finite Blaschke product counts the factors at its evaluation point. -/
theorem analyticOrderAt_finiteBlaschkeProduct {a : ℕ → Option ℂ}
    (ha : IsBlaschkeZeroList a) (T : Finset ℕ) {z : ℂ} (hz : z ∈ D) :
    analyticOrderAt (finiteBlaschkeProduct a T) z =
      ((T.filter fun i ↦ a i = some z).card : ℕ) := by
  classical
  rw [show finiteBlaschkeProduct a T = (∏ i ∈ T, blaschkeFactorAtIndex a i) by
    ext w
    simp only [finiteBlaschkeProduct, Finset.prod_apply]]
  rw [TauCeti.analyticOrderAt_prod (fun i _ ↦
    analyticOnNhd_blaschkeFactorAtIndex ha i z (ball_subset_closedBall hz))]
  simp only [analyticOrderAt_blaschkeFactorAtIndex ha _ hz, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private theorem exists_norm_le_lt_one_of_isCompact_disk {K : Set ℂ} (hK : K ⊆ D)
    (hc : IsCompact K) : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z ∈ K, ‖z‖ ≤ r := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, zero_lt_one, fun _ hz ↦ (notMem_empty _ hz).elim⟩
  obtain ⟨w, hw, hmax⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
  exact ⟨‖w‖, norm_nonneg _, mem_ball_zero_iff.1 (hK hw), fun z hz ↦ hmax hz⟩

private theorem summableUniformlyOn_norm_blaschkeFactorAtIndex_sub_one {a : ℕ → Option ℂ}
    (ha : IsBlaschkeZeroList a) (K : Set ℂ) (hK : K ⊆ D) (hc : IsCompact K) :
    SummableUniformlyOn (fun i z ↦ ‖blaschkeFactorAtIndex a i z - 1‖) K := by
  obtain ⟨r, hr₀, hr, hKr⟩ := exists_norm_le_lt_one_of_isCompact_disk hK hc
  let d : ℕ → ℝ≥0∞ := fun i ↦ (a i).elim 0 (fun w ↦ ENNReal.ofReal (1 - ‖w‖))
  have hd : (∑' i, d i) ≠ ∞ := by
    refine ne_of_lt (ha.2.trans_eq' ?_)
    apply tsum_congr
    intro i
    cases h : a i <;> simp [h, d]
  have hs := (ENNReal.summable_toReal hd).mul_left ((1 + r) / (1 - r))
  apply (HasSumUniformlyOn.of_norm_le_summable hs ?_).summableUniformlyOn
  intro i z hz
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  cases h : a i with
  | none => simp [blaschkeFactorAtIndex, d, h]
  | some w =>
      simp only [blaschkeFactorAtIndex, d, h, Option.elim_some,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (ha.1 i w h).le)]
      exact norm_blaschkeFactor_sub_one_le (ha.1 i w h) (hKr z hz) hr

private theorem differentiableOn_blaschkeFactorAtIndex_sub_one {a : ℕ → Option ℂ}
    (ha : IsBlaschkeZeroList a) (i : ℕ) :
    DifferentiableOn ℂ (fun z ↦ blaschkeFactorAtIndex a i z - 1) D :=
  ((analyticOnNhd_blaschkeFactorAtIndex ha i).differentiableOn.mono
    ball_subset_closedBall).sub_const 1

private theorem one_add_blaschkeFactorAtIndex_sub_one (a : ℕ → Option ℂ) (i : ℕ) (z : ℂ) :
    1 + (blaschkeFactorAtIndex a i z - 1) = blaschkeFactorAtIndex a i z := by ring

private theorem blaschkeProduct_eq_tprod (a : ℕ → Option ℂ) :
    blaschkeProduct a = fun z ↦ ∏' i, blaschkeFactorAtIndex a i z := by
  ext z
  rw [blaschkeProduct_def]
  apply tprod_congr
  intro i
  cases h : a i <;> simp [h, blaschkeFactorAtIndex]

/-- Under the Blaschke condition, the infinite product is holomorphic on the disk. -/
theorem differentiableOn_blaschkeProduct {a : ℕ → Option ℂ} (ha : IsBlaschkeZeroList a) :
    DifferentiableOn ℂ (blaschkeProduct a) D := by
  have h := TauCeti.differentiableOn_tprod_one_add isOpen_ball
    (differentiableOn_blaschkeFactorAtIndex_sub_one ha)
    (summableUniformlyOn_norm_blaschkeFactorAtIndex_sub_one ha)
  simp_rw [one_add_blaschkeFactorAtIndex_sub_one, ← blaschkeProduct_eq_tprod] at h
  exact h

/-- Finite initial Blaschke products converge pointwise in the disk to the infinite product. -/
theorem tendsto_finiteBlaschkeProduct {a : ℕ → Option ℂ} (ha : IsBlaschkeZeroList a)
    {z : ℂ} (hz : z ∈ D) :
    Tendsto (fun n ↦ finiteBlaschkeProduct a (Finset.range n) z) atTop
      (𝓝 (blaschkeProduct a z)) := by
  have hs := (summableUniformlyOn_norm_blaschkeFactorAtIndex_sub_one ha {z}
    (singleton_subset_iff.mpr hz) isCompact_singleton).summable (mem_singleton z)
  have hm := multipliable_one_add_of_summable hs
  simp_rw [one_add_blaschkeFactorAtIndex_sub_one] at hm
  rw [blaschkeProduct_eq_tprod]
  exact hm.hasProd.tendsto_prod_nat

/-- The order of the infinite Blaschke product counts exactly the finitely many factors
with the specified zero. -/
theorem analyticOrderAt_blaschkeProduct {a : ℕ → Option ℂ} (ha : IsBlaschkeZeroList a)
    {z : ℂ} (hz : z ∈ D) {I : Finset ℕ} (hI : ∀ i, i ∈ I ↔ a i = some z) :
    analyticOrderAt (blaschkeProduct a) z = (I.card : ℕ) := by
  classical
  have h := TauCeti.analyticOrderAt_tprod_one_add isOpen_ball
    (differentiableOn_blaschkeFactorAtIndex_sub_one ha)
    (summableUniformlyOn_norm_blaschkeFactorAtIndex_sub_one ha) hz
  simp_rw [one_add_blaschkeFactorAtIndex_sub_one, ← blaschkeProduct_eq_tprod] at h
  rw [h, tsum_eq_sum (s := I) (fun i hi ↦ by
    rw [analyticOrderAt_blaschkeFactorAtIndex ha i hz, ite_eq_right (fun hn ↦ hi ((hI i).2 hn))])]
  simp only [analyticOrderAt_blaschkeFactorAtIndex ha _ hz]
  rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left ((hI i).1 hi), Finset.sum_const]
  simp

end CKMA
