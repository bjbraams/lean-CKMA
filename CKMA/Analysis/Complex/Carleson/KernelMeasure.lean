/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Carleson.Basic
public import CKMA.Analysis.Complex.Carleson.Sequence

import CKMA.Analysis.Complex.Carleson.Necessity
import CKMA.Analysis.Complex.Carleson.Shadow
import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Carleson measures from finite Hardy kernel families

A disjoint selection of angular shadows estimates the weighted Dirac measure of
nodes in a Carleson box. Each selected node controls its neighboring weights by
the sum of squared pseudohyperbolic defects.

## Main results

* `CKMA.hardyKernelMeasure_carlesonBox_le`: a uniform Carleson box bound from a defect bound.
* `CKMA.hardyKernelMeasure_prefix_carlesonBox_le`: one box bound for all initial segments of
  a uniformly separated sequence.
-/

public noncomputable section

open Complex Function MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate ENNReal Real

namespace CKMA

/-- Boundary deficit of the modulus of a disk point. -/
private def diskRadialGap (z : ℂ) : ℝ := 1 - ‖z‖

/-- The diagonal weight of the normalized Hardy kernel at a disk point. -/
def hardyKernelWeight (z : ℂ) : ℝ := 1 - ‖z‖ ^ 2

/-- The diagonal kernel weight is the deficit of the squared radius. -/
theorem hardyKernelWeight_def (z : ℂ) : hardyKernelWeight z = 1 - ‖z‖ ^ 2 := by
  rw [hardyKernelWeight]

/-- The Hardy kernel weight is positive in the disk. -/
theorem hardyKernelWeight_pos {z : ℂ} (hz : z ∈ complexUnitDisk) :
    0 < hardyKernelWeight z := by
  have hn := mem_ball_zero_iff.1 hz
  dsimp only [hardyKernelWeight]
  nlinarith [norm_nonneg z]

/-- The radial gap is at most the Hardy kernel weight in the disk. -/
private theorem diskRadialGap_le_hardyKernelWeight {z : ℂ} (hz : z ∈ complexUnitDisk) :
    diskRadialGap z ≤ hardyKernelWeight z := by
  dsimp only [diskRadialGap, hardyKernelWeight]
  nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.2 (mem_ball_zero_iff.1 hz).le)]

/-- A pair of disk points with nearby angular coordinates has a small kernel denominator. -/
private theorem norm_one_sub_conj_mul_le_angular_distance_add_gaps
    {z w : ℂ} (hz : z ∈ complexUnitDisk) (hw : w ∈ complexUnitDisk) {s t : ℝ}
    (hs : z = (↑‖z‖ : ℂ) * unitCirclePoint s) (ht : w = (↑‖w‖ : ℂ) * unitCirclePoint t) :
    ‖1 - conj w * z‖ ≤ |s - t| + diskRadialGap z + diskRadialGap w := by
  have hEq : ‖1 - conj w * z‖ = ‖unitCirclePoint s - (↑‖z‖ : ℂ) * w‖ := by
    conv_lhs => rw [hs, norm_one_sub_conj_mul_radial]
  have hsplit : unitCirclePoint s - (↑‖z‖ : ℂ) * w =
      (unitCirclePoint s - unitCirclePoint t) +
        ((↑(1 - ‖z‖ * ‖w‖) : ℂ) * unitCirclePoint t) := by
    conv_lhs => rw [ht]
    simp only [ofReal_sub, ofReal_one, ofReal_mul]
    ring
  have hd : 0 ≤ 1 - ‖z‖ * ‖w‖ := sub_nonneg.2
    ((mul_le_of_le_one_left (norm_nonneg w) (mem_ball_zero_iff.1 hz).le).trans
      (mem_ball_zero_iff.1 hw).le)
  rw [hEq, hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_unitCirclePoint, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
  have hmul := mul_le_of_le_one_left (sub_nonneg.2 (mem_ball_zero_iff.1 hw).le)
    (mem_ball_zero_iff.1 hz).le
  dsimp only [diskRadialGap]
  linarith [norm_unitCirclePoint_sub_le_abs_sub s t]

/-- Inclusion of angular intervals in a fourfold enlargement gives the weight estimate used
in the finite box bound. -/
private theorem hardyKernelWeight_le_of_angular_shadow_subset
    {z w : ℂ} (hz : z ∈ complexUnitDisk) (hw : w ∈ complexUnitDisk) {s t : ℝ}
    (hs : z = (↑‖z‖ : ℂ) * unitCirclePoint s) (ht : w = (↑‖w‖ : ℂ) * unitCirclePoint t)
    (hsub : ball t (diskRadialGap w) ⊆ ball s (4 * diskRadialGap z)) :
    hardyKernelWeight w ≤ 81 * diskRadialGap z * (1 - pseudohyperbolicDistance z w ^ 2) := by
  let d := diskRadialGap z
  have hd : 0 < d := sub_pos.2 (mem_ball_zero_iff.1 hz)
  have hwg : 0 < diskRadialGap w := sub_pos.2 (mem_ball_zero_iff.1 hw)
  have hr : diskRadialGap w ≤ 4 * d := by
    have H := measure_mono (μ := volume) hsub
    rw [Real.volume_ball, Real.volume_ball, ENNReal.ofReal_le_ofReal_iff (by positivity)] at H
    linarith
  have ha := hsub (mem_ball_self hwg)
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at ha
  have hD : ‖1 - conj w * z‖ ≤ 9 * d :=
    (norm_one_sub_conj_mul_le_angular_distance_add_gaps hz hw hs ht).trans (by linarith)
  have hP : 0 ≤ 1 - pseudohyperbolicDistance z w ^ 2 := by
    nlinarith [pseudohyperbolicDistance_lt_one hz hw,
      show 0 ≤ pseudohyperbolicDistance z w by rw [pseudohyperbolicDistance_def]; positivity]
  have hEq : hardyKernelWeight z * hardyKernelWeight w =
      ‖1 - conj w * z‖ ^ 2 * (1 - pseudohyperbolicDistance z w ^ 2) := by
    have hn := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.1 hz).le (mem_ball_zero_iff.1 hw)
    rw [one_sub_pseudohyperbolicDistance_sq hz hw, mul_div_cancel₀ _ (pow_ne_zero 2
      (norm_ne_zero_iff.2 hn))]
    rfl
  apply le_of_mul_le_mul_left _ hd
  calc
    d * hardyKernelWeight w ≤ hardyKernelWeight z * hardyKernelWeight w :=
      mul_le_mul_of_nonneg_right (diskRadialGap_le_hardyKernelWeight hz)
        (hardyKernelWeight_pos hw).le
    _ = _ := hEq
    _ ≤ (9 * d) ^ 2 * (1 - pseudohyperbolicDistance z w ^ 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hD 2) hP
    _ = _ := by ring

/-- Disjoint angular shadows in a fixed arc with radial gaps bounded by the arc length
have total radial gap bounded by a fixed multiple of the length. -/
private theorem sum_diskRadialGap_le_of_disjoint_shadows {ι : Type*} [Fintype ι]
    {a : ι → ℂ} {s : ι → ℝ} {θ ℓ : ℝ} (hℓ : 0 < ℓ)
    (hs : ∀ i, s i ∈ Icc θ (θ + 2 * π * ℓ))
    (ha : ∀ i, a i ∈ complexUnitDisk) (hd : ∀ i, diskRadialGap (a i) ≤ ℓ)
    (hdisj : Pairwise (Disjoint on (fun i ↦ ball (s i) (diskRadialGap (a i))))) :
    ∑ i, diskRadialGap (a i) ≤ (π + 1) * ℓ := by
  have hU : (⋃ i, ball (s i) (diskRadialGap (a i))) ⊆ Ioo (θ - ℓ) (θ + 2 * π * ℓ + ℓ) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hi
    exact ⟨by linarith [(hs i).1, hd i], by linarith [(hs i).2, hd i]⟩
  have hVol := measure_mono (μ := volume) hU
  rw [measure_iUnion hdisj (fun _ ↦ measurableSet_ball), Real.volume_Ioo] at hVol
  simp_rw [Real.volume_ball] at hVol
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (f := fun i ↦ 2 * diskRadialGap (a i)) (fun i _ ↦
    mul_nonneg two_pos.le (sub_nonneg.2 (mem_ball_zero_iff.1 (ha i)).le)),
    ENNReal.ofReal_le_ofReal_iff
      (by linarith [mul_nonneg (by positivity : 0 ≤ 2 * π) hℓ.le])] at hVol
  rw [← Finset.mul_sum] at hVol
  linarith

/-- Bounded sums of pseudohyperbolic defects give a Carleson bound for the kernel weights of
finitely many nodes with angles in an arc and radial gaps no larger than the arc. -/
private theorem sum_hardyKernelWeight_le_of_angles {ι : Type*} [Fintype ι]
    {a : ι → ℂ} (ha : ∀ i, a i ∈ complexUnitDisk) {L : ℝ} (hL : 0 ≤ L)
    (hdefect : ∀ j, ∑ i, (1 - pseudohyperbolicDistance (a j) (a i) ^ 2) ≤ L)
    (I : Finset ι) {θ ℓ : ℝ} (hℓ : 0 < ℓ) (s : ι → ℝ)
    (hangle : ∀ i ∈ I, s i ∈ Icc θ (θ + 2 * π * ℓ) ∧
      a i = (↑‖a i‖ : ℂ) * unitCirclePoint (s i) ∧ diskRadialGap (a i) ≤ ℓ) :
    ∑ i ∈ I, hardyKernelWeight (a i) ≤ 81 * L * (π + 1) * ℓ := by
  classical
  let d (i : ι) := diskRadialGap (a i)
  obtain ⟨J, hJI, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      (I : Set ι) s d ℓ (fun i hi ↦ (hangle i hi).2.2) 4 (by norm_num)
  let _ := Fintype.ofFinite J
  have hsum : ∑ j : J, d j ≤ (π + 1) * ℓ := sum_diskRadialGap_le_of_disjoint_shadows hℓ
    (fun j : J ↦ (hangle j (hJI j.2)).1) (fun j ↦ ha j)
    (fun j : J ↦ (hangle j (hJI j.2)).2.2)
    (fun i j hne ↦ hdisj i.2 j.2 (Subtype.val_injective.ne hne))
  let D (j i : ι) := 1 - pseudohyperbolicDistance (a j) (a i) ^ 2
  have hD (j i : ι) : 0 ≤ D j i := by
    dsimp only [D]
    nlinarith [pseudohyperbolicDistance_lt_one (ha j) (ha i),
      show 0 ≤ pseudohyperbolicDistance (a j) (a i) by
        rw [pseudohyperbolicDistance_def]
        positivity]
  have hpoint (i : ι) (hi : i ∈ I) : hardyKernelWeight (a i) ≤
      ∑ j : J, (81 * d j) * D j i := by
    obtain ⟨j, hj, hsub⟩ := hcov i hi
    let j' : J := ⟨j, hj⟩
    have h₁ : hardyKernelWeight (a i) ≤ (81 * d j') * D j' i :=
      hardyKernelWeight_le_of_angular_shadow_subset (ha j) (ha i)
        (hangle j (hJI hj)).2.1 (hangle i hi).2.1 hsub
    have h₂ : (81 * d j') * D j' i ≤ ∑ j : J, (81 * d j) * D j i :=
      Finset.single_le_sum (f := fun k : J ↦ (81 * d k) * D k i)
        (fun k _ ↦ mul_nonneg (mul_nonneg (by norm_num)
          (sub_nonneg.2 (mem_ball_zero_iff.1 (ha k)).le)) (hD k i))
        (Finset.mem_univ j')
    exact h₁.trans h₂
  calc
    _ ≤ ∑ i ∈ I, ∑ j : J, (81 * d j) * D j i := Finset.sum_le_sum hpoint
    _ = ∑ j : J, (81 * d j) * ∑ i ∈ I, D j i := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ j : J, (81 * d j) * L := Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun i _ _ ↦ hD j i)).trans
          (hdefect j))
        (mul_nonneg (by norm_num) (sub_nonneg.2 (mem_ball_zero_iff.1 (ha j)).le))
    _ = (81 * L) * ∑ j : J, d j := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ _ := by
      calc
        _ ≤ (81 * L) * ((π + 1) * ℓ) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = _ := by ring

/-- The measure supported on a finite set of disk nodes with their Hardy kernel weights. -/
def hardyKernelMeasure {ι : Type*} [Fintype ι] (a : ι → ℂ) : Measure ℂ :=
  ∑ i, ENNReal.ofReal (hardyKernelWeight (a i)) • Measure.dirac (a i)

/-- The Hardy kernel measure is the sum of the weighted Dirac masses. -/
theorem hardyKernelMeasure_def {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    hardyKernelMeasure a =
      ∑ i, ENNReal.ofReal (hardyKernelWeight (a i)) • Measure.dirac (a i) := by
  rw [hardyKernelMeasure]

/-- The weighted point measure evaluates on a set by summing the weights of its nodes. -/
theorem hardyKernelMeasure_apply {ι : Type*} [Fintype ι] {a : ι → ℂ}
    (ha : ∀ i, a i ∈ complexUnitDisk) (A : Set ℂ)
    [DecidablePred (fun i ↦ a i ∈ A)] :
    hardyKernelMeasure a A =
      ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i ↦ a i ∈ A), hardyKernelWeight (a i)) := by
  rw [ENNReal.ofReal_sum_of_nonneg (f := fun i ↦ hardyKernelWeight (a i))
    (fun i _ ↦ (hardyKernelWeight_pos (ha i)).le), Finset.sum_filter]
  unfold hardyKernelMeasure
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : a i ∈ A <;> simp [hi]

/-- Integration against the weighted finite measure is a finite sum. -/
theorem lintegral_hardyKernelMeasure {ι : Type*} [Fintype ι] (a : ι → ℂ) (F : ℂ → ℝ≥0∞) :
    (∫⁻ z, F z ∂hardyKernelMeasure a) =
      ∑ i, ENNReal.ofReal (hardyKernelWeight (a i)) * F (a i) := by
  simp only [hardyKernelMeasure, lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul,
    lintegral_dirac]

/-- The weighted finite measure is carried by the disk. -/
theorem hardyKernelMeasure_compl_unitDisk {ι : Type*} [Fintype ι] {a : ι → ℂ}
    (ha : ∀ i, a i ∈ complexUnitDisk) : hardyKernelMeasure a complexUnitDiskᶜ = 0 := by
  classical
  simp [hardyKernelMeasure_apply ha, ha]

/-- A common pseudohyperbolic defect sum bound gives one Carleson box bound for all lengths,
including lengths greater than one. -/
theorem hardyKernelMeasure_carlesonBox_le {ι : Type*} [Fintype ι] {a : ι → ℂ}
    (ha : ∀ i, a i ∈ complexUnitDisk) {L : ℝ} (hL : 0 ≤ L)
    (hdefect : ∀ j, ∑ i, (1 - pseudohyperbolicDistance (a j) (a i) ^ 2) ≤ L)
    (θ ℓ : ℝ) (hℓ : 0 < ℓ) :
    hardyKernelMeasure a (carlesonBox θ ℓ) ≤ ENNReal.ofReal ((81 * L * (π + 1)) * ℓ) := by
  classical
  by_cases hℓ₁ : ℓ ≤ 1
  · let I := Finset.univ.filter (fun i ↦ a i ∈ carlesonBox θ ℓ)
    have hAngles (i : ι) : ∃ t, i ∈ I → t ∈ Icc θ (θ + 2 * π * ℓ) ∧
        a i = (↑‖a i‖ : ℂ) * unitCirclePoint t ∧ diskRadialGap (a i) ≤ ℓ := by
      by_cases hi : i ∈ I
      · have hb : a i ∈ carlesonBox θ ℓ := (Finset.mem_filter.1 hi).2
        obtain ⟨r, t, hr, _, hθ, ht, he⟩ := mem_carlesonBox.1 hb
        have hnorm : ‖a i‖ = r := by
          rw [he, norm_mul, norm_unitCirclePoint, mul_one, norm_real, Real.norm_eq_abs,
            abs_of_nonneg ((sub_nonneg.2 hℓ₁).trans hr.le)]
        refine ⟨t, fun _ ↦ ⟨⟨hθ, ht⟩, ?_, ?_⟩⟩
        · rw [hnorm]
          exact he
        dsimp only [diskRadialGap]
        rw [hnorm]
        linarith
      exact ⟨0, fun h ↦ False.elim (hi h)⟩
    choose t ht using hAngles
    rw [hardyKernelMeasure_apply ha]
    exact ENNReal.ofReal_le_ofReal
      (sum_hardyKernelWeight_le_of_angles ha hL hdefect I hℓ t ht)
  have htotal : hardyKernelMeasure a univ ≤ ENNReal.ofReal (81 * L * (π + 1)) := by
    rw [hardyKernelMeasure_apply ha]
    apply ENNReal.ofReal_le_ofReal
    simpa using sum_hardyKernelWeight_le_of_angles ha hL hdefect
      (Finset.univ : Finset ι) (θ := 0) one_pos (fun i ↦ carlesonAngle (a i)) (fun i _ ↦
        ⟨by simpa only [zero_add, mul_one] using carlesonAngle_mem_Icc (a i),
          (norm_mul_unitCirclePoint_carlesonAngle (a i)).symm,
          sub_le_self _ (norm_nonneg _)⟩)
  exact ((measure_mono (subset_univ _)).trans htotal).trans (ENNReal.ofReal_le_ofReal
    (le_mul_of_one_le_right (by positivity) (le_of_not_ge hℓ₁)))

/-- The weighted finite measure of each initial segment of a uniformly separated sequence
has the same Carleson box bound. -/
theorem hardyKernelMeasure_prefix_carlesonBox_le {a : ℕ → ℂ}
    (ha : ∀ j, a j ∈ complexUnitDisk) (hai : Injective a) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ j, δ ≤ diskSeparationProduct a j) (n : ℕ) (θ ℓ : ℝ) (hℓ : 0 < ℓ) :
    hardyKernelMeasure (fun i : Fin n ↦ a i) (carlesonBox θ ℓ) ≤
      ENNReal.ofReal ((81 * (1 - 2 * Real.log δ) * (π + 1)) * ℓ) := by
  have hδ₁ : δ ≤ 1 := by
    have H := (hsep 0).trans (diskSeparationProduct_le_prod a 0 ∅)
    simpa using H
  have hL : 0 ≤ 1 - 2 * Real.log δ := by linarith [Real.log_nonpos hδ.le hδ₁]
  apply hardyKernelMeasure_carlesonBox_le (a := fun i : Fin n ↦ a i) (fun i ↦ ha i) hL _ θ ℓ hℓ
  intro j
  change (∑ i : Fin n, (fun i : ℕ ↦
    1 - pseudohyperbolicDistance (a j) (a i) ^ 2) i) ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    1 - pseudohyperbolicDistance (a j) (a i) ^ 2) n]
  exact sum_one_sub_pseudohyperbolicDistance_sq_le_of_separation ha hai hδ hsep
      (Finset.range n) j.1

end CKMA
