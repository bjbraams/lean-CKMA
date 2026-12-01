/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Hardy.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Separation products for Hardy interpolation

Uniform separation of disk nodes controls both the finite separation products and
the sum of squared pseudohyperbolic defects along the sequence.

## Main results

* `CKMA.le_finitePrefix_separationProduct`: initial segments inherit uniform separation.
* `CKMA.sum_one_sub_pseudohyperbolicDistance_sq_le_of_separation`: uniform separation
  bounds the sum of squared pseudohyperbolic defects from each node.
-/

public noncomputable section

open Complex Function Metric
open scoped BigOperators ComplexConjugate

namespace CKMA

/-- Pseudohyperbolic distance on the unit disk. -/
@[expose]
def pseudohyperbolicDistance (z w : ℂ) : ℝ := ‖(z - w) / (1 - conj w * z)‖

/-- The pseudohyperbolic distance is `|(z - w) / (1 - w̄ z)|`. -/
theorem pseudohyperbolicDistance_def (z w : ℂ) :
    pseudohyperbolicDistance z w = ‖(z - w) / (1 - conj w * z)‖ :=
  rfl

/-- Infinite separation product as an infimum of finite products, so no infinite-product
junk value can accidentally certify interpolation. -/
@[expose]
def diskSeparationProduct (a : ℕ → ℂ) (j : ℕ) : ℝ :=
  ⨅ F : Finset ℕ, ∏ k ∈ F.erase j, pseudohyperbolicDistance (a j) (a k)

/-- The separation product is the infimum of the finite products of distances to the other
points. -/
theorem diskSeparationProduct_def (a : ℕ → ℂ) (j : ℕ) : diskSeparationProduct a j =
    ⨅ F : Finset ℕ, ∏ k ∈ F.erase j, pseudohyperbolicDistance (a j) (a k) :=
  rfl

/-- Interpolation of every uniformly bounded scalar sequence, with a common function bound. -/
@[expose]
def IsHardyInterpolatingSequence (a : ℕ → ℂ) : Prop :=
  (∀ n, a n ∈ complexUnitDisk) ∧ Function.Injective a ∧ ∃ C : ℝ, 0 < C ∧
    ∀ b : ℕ → ℂ, (∀ n, ‖b n‖ ≤ 1) → ∃ f : ℂ → ℂ, DifferentiableOn ℂ f complexUnitDisk ∧
      diskSupGauge f ≤ ENNReal.ofReal C ∧ ∀ n, f (a n) = b n

/-- An interpolating sequence is an injective sequence in the disk on which every sequence
bounded by one is interpolated by a holomorphic function with a common bound. -/
theorem isHardyInterpolatingSequence_iff {a : ℕ → ℂ} : IsHardyInterpolatingSequence a ↔
    (∀ n, a n ∈ complexUnitDisk) ∧ Function.Injective a ∧ ∃ C : ℝ, 0 < C ∧
      ∀ b : ℕ → ℂ, (∀ n, ‖b n‖ ≤ 1) → ∃ f : ℂ → ℂ, DifferentiableOn ℂ f complexUnitDisk ∧
        diskSupGauge f ≤ ENNReal.ofReal C ∧ ∀ n, f (a n) = b n :=
  Iff.rfl

/-- On the disk the pseudohyperbolic distance is strictly less than one. -/
theorem pseudohyperbolicDistance_lt_one {z w : ℂ} (hz : z ∈ complexUnitDisk)
    (hw : w ∈ complexUnitDisk) : pseudohyperbolicDistance z w < 1 := by
  rw [pseudohyperbolicDistance_def, ← TauCeti.pseudoHyperbolicExpr_def]
  exact TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
    (mem_ball_zero_iff.1 hz) (mem_ball_zero_iff.1 hw)

/-- Two distinct points of the disk have positive pseudohyperbolic distance. -/
theorem pseudohyperbolicDistance_pos {z w : ℂ} (hz : z ∈ complexUnitDisk)
    (hw : w ∈ complexUnitDisk) (hne : z ≠ w) : 0 < pseudohyperbolicDistance z w := by
  rw [pseudohyperbolicDistance_def]
  exact norm_pos_iff.2 (div_ne_zero (sub_ne_zero.2 hne)
    (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.1 hz).le (mem_ball_zero_iff.1 hw)))

/-- The squared pseudohyperbolic defect is the product of the two squared-radius deficits
over the squared kernel denominator. -/
theorem one_sub_pseudohyperbolicDistance_sq {z w : ℂ} (hz : z ∈ complexUnitDisk)
    (hw : w ∈ complexUnitDisk) :
    1 - pseudohyperbolicDistance z w ^ 2 =
      (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - conj w * z‖ ^ 2 := by
  have hn := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_ball_zero_iff.1 hz).le (mem_ball_zero_iff.1 hw)
  have hp := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z w
  rw [pseudohyperbolicDistance_def, norm_div, div_pow, ← hp]
  have hnorm : ‖1 - z * conj w‖ ≠ 0 := by
    exact norm_ne_zero_iff.2 (by simpa only [mul_comm z] using hn)
  field_simp [norm_ne_zero_iff.2 hn, hnorm]

/-- Every finite separation product dominates the infimum over all finite subsets. -/
theorem diskSeparationProduct_le_prod (a : ℕ → ℂ) (j : ℕ) (F : Finset ℕ) :
    diskSeparationProduct a j ≤ ∏ k ∈ F.erase j, pseudohyperbolicDistance (a j) (a k) := by
  rw [diskSeparationProduct_def]
  refine ciInf_le ⟨0, ?_⟩ F
  rintro _ ⟨S, rfl⟩
  exact Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _)

/-- Uniform separation bounds every finite sum of squared pseudohyperbolic defects as measured
from a sequence node. -/
theorem sum_one_sub_pseudohyperbolicDistance_sq_le_of_separation {a : ℕ → ℂ}
    (ha : ∀ i, a i ∈ complexUnitDisk) (hai : Injective a) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ j, δ ≤ diskSeparationProduct a j) (F : Finset ℕ) (j : ℕ) :
    ∑ i ∈ F, (1 - pseudohyperbolicDistance (a j) (a i) ^ 2) ≤ 1 - 2 * Real.log δ := by
  let d (i : ℕ) := pseudohyperbolicDistance (a j) (a i)
  have hdpos (i : ℕ) (hi : i ∈ F.erase j) : 0 < d i :=
    pseudohyperbolicDistance_pos (ha j) (ha i) (fun h ↦
      (Finset.ne_of_mem_erase hi) (hai h.symm))
  have hprod : δ ≤ ∏ i ∈ F.erase j, d i :=
    (hsep j).trans (diskSeparationProduct_le_prod a j F)
  have hlog : Real.log δ ≤ ∑ i ∈ F.erase j, Real.log (d i) := by
    rw [← Real.log_prod (fun i hi ↦ (hdpos i hi).ne')]
    exact Real.log_le_log hδ hprod
  have hs : ∑ i ∈ F.erase j, (1 - d i ^ 2) ≤
      ∑ i ∈ F.erase j, -2 * Real.log (d i) := by
    apply Finset.sum_le_sum
    intro i hi
    have h := Real.log_le_sub_one_of_pos (sq_pos_of_pos (hdpos i hi))
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  rw [← Finset.mul_sum] at hs
  have hself : pseudohyperbolicDistance (a j) (a j) = 0 := by simp [pseudohyperbolicDistance_def]
  by_cases hj : j ∈ F
  · rw [← Finset.sum_erase_add _ _ hj, hself, zero_pow two_ne_zero, sub_zero]
    linarith
  · rw [Finset.erase_eq_of_notMem hj] at hs hlog
    linarith

/-- A finite initial segment inherits the full sequence separation constant. -/
theorem le_finitePrefix_separationProduct {a : ℕ → ℂ} {δ : ℝ}
    (hsep : ∀ j, δ ≤ diskSeparationProduct a j) {n : ℕ} (i : Fin n) :
    δ ≤ ∏ j ∈ Finset.univ.erase i, pseudohyperbolicDistance (a i) (a j) := by
  calc
    δ ≤ ∏ j ∈ (Finset.range n).erase (i : ℕ), pseudohyperbolicDistance (a i) (a j) :=
      (hsep i).trans (diskSeparationProduct_le_prod a i (Finset.range n))
    _ = _ := by
      have hmap : (Finset.univ.erase i).map Fin.valEmbedding =
          (Finset.range n).erase (i : ℕ) := by
        rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ]
        exact Finset.map_erase Fin.valEmbedding Finset.univ i
      rw [← hmap]
      exact Finset.prod_map _ _ _

end CKMA
