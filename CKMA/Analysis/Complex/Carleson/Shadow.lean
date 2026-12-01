/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Carleson.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Carleson box bounds via angular shadows

Vitali selection produces disjoint angular intervals whose enlargements
cover the shadows of the original points. The corresponding Carleson boxes
cover those points, with total box length bounded by the measure of the
angular set.

Source: GAPS 42.20.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace CKMA

/-- Adding a full period leaves the angular circle point unchanged. -/
theorem periodic_unitCirclePoint : Function.Periodic unitCirclePoint (2 * π) := by
  have h : circleMap (0 : ℂ) 1 = unitCirclePoint := by
    funext t
    simp [circleMap, unitCirclePoint_def]
  exact h ▸ periodic_circleMap (0 : ℂ) 1

/-- An angle for a point of the disk, represented in one nonnegative period. -/
def carlesonAngle (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * π

/-- The selected angle is the principal argument shifted into the positive period. -/
theorem carlesonAngle_def (z : ℂ) : carlesonAngle z =
    if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * π := by
  rw [carlesonAngle]

/-- The selected angle lies in the prescribed angular period. -/
theorem carlesonAngle_mem_Icc (z : ℂ) : carlesonAngle z ∈ Icc 0 (2 * π) := by
  dsimp only [carlesonAngle]
  split_ifs with h
  · exact ⟨h, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩
  have harg := (abs_le.1 (Complex.abs_arg_le_pi z)).1
  exact ⟨by linarith [Real.pi_pos], by linarith [le_of_not_ge h]⟩

/-- The selected angle parametrizes the point at its absolute radius. -/
theorem norm_mul_unitCirclePoint_carlesonAngle (z : ℂ) :
    (↑‖z‖ : ℂ) * unitCirclePoint (carlesonAngle z) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  dsimp only [carlesonAngle]
  split_ifs
  · exact h
  rw [periodic_unitCirclePoint]
  exact h

/-- If the shadow interval of an interior point lies in the fourfold enlargement of another,
the point is in a box of length eight times the latter radial gap. -/
private theorem mem_carlesonBox_of_shadow_subset {z w : ℂ} (hz : z ∈ complexUnitDisk)
    (hw : w ∈ complexUnitDisk)
    (hsub : ball (carlesonAngle z) (1 - ‖z‖) ⊆ ball (carlesonAngle w) (4 * (1 - ‖w‖))) :
    z ∈ carlesonBox (carlesonAngle w - 4 * (1 - ‖w‖)) (8 * (1 - ‖w‖)) := by
  have hz1 := mem_ball_zero_iff.1 hz
  have hw1 := mem_ball_zero_iff.1 hw
  have hrad : 1 - ‖z‖ ≤ 4 * (1 - ‖w‖) := by
    have h := measure_mono (μ := volume) hsub
    rw [Real.volume_ball, Real.volume_ball, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    linarith
  have hang := hsub (mem_ball_self (sub_pos.2 hz1))
  rw [mem_ball, Real.dist_eq, abs_lt] at hang
  refine mem_carlesonBox.2 ⟨‖z‖, carlesonAngle z, by linarith, hz1, by linarith, ?_,
    (norm_mul_unitCirclePoint_carlesonAngle z).symm⟩
  have hm := mul_le_mul_of_nonneg_right
    (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * π) (by linarith : 0 ≤ 8 * (1 - ‖w‖))
  linarith

/-- The Carleson box bound controls the measure of a set of points whose angular shadows all
lie in a set of angles. -/
theorem measure_le_of_carlesonBox_bound_of_shadow {μ : Measure ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hbox : ∀ θ ℓ : ℝ, 0 < ℓ → μ (carlesonBox θ ℓ) ≤ ENNReal.ofReal (C * ℓ))
    {E : Set ℂ} (hE : E ⊆ complexUnitDisk) {T : Set ℝ}
    (hshadow : ∀ z ∈ E, ball (carlesonAngle z) (1 - ‖z‖) ⊆ T) :
    μ E ≤ ENNReal.ofReal (4 * C) * volume T := by
  let δ (z : ℂ) := 1 - ‖z‖
  have hp (z : ℂ) (hz : z ∈ E) : 0 < δ z := sub_pos.2 (mem_ball_zero_iff.1 (hE hz))
  have hr (z : ℂ) (_ : z ∈ E) : δ z ≤ 1 := sub_le_self _ (norm_nonneg _)
  obtain ⟨u, huE, hdisj, hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball E carlesonAngle δ 1 hr 4
      (by norm_num)
  let _ : Countable u :=
    (hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
      (fun z hz ↦ nonempty_ball.2 (hp z (huE hz)))).to_subtype
  let B (z : u) := ball (carlesonAngle z.1) (δ z.1)
  let Q (z : u) := carlesonBox (carlesonAngle z.1 - 4 * δ z.1) (8 * δ z.1)
  have hEcov : E ⊆ ⋃ z : u, Q z := by
    intro z hz
    obtain ⟨w, hw, hsub⟩ := hcov z hz
    exact mem_iUnion.2 ⟨⟨w, hw⟩,
      mem_carlesonBox_of_shadow_subset (hE hz) (hE (huE hw)) hsub⟩
  have hTcov : (⋃ z : u, B z) ⊆ T :=
    iUnion_subset fun z ↦ hshadow _ (huE z.2)
  have hQB (z : u) : μ (Q z) ≤ ENNReal.ofReal (4 * C) * volume (B z) := by
    have hδ := hp z.1 (huE z.2)
    refine (hbox _ _ (mul_pos (by norm_num) hδ)).trans_eq ?_
    dsimp only [B]
    rw [Real.volume_ball, ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hC)]
    congr 1
    ring
  calc
    μ E ≤ μ (⋃ z : u, Q z) := measure_mono hEcov
    _ ≤ ∑' z : u, μ (Q z) := measure_iUnion_le _
    _ ≤ ∑' z : u, ENNReal.ofReal (4 * C) * volume (B z) := tsum_le_tsum hQB
    _ = ENNReal.ofReal (4 * C) * volume (⋃ z : u, B z) := by
      have hBdisj : Pairwise (Disjoint on B) :=
        fun x y hxy ↦ hdisj x.2 y.2 (Subtype.val_injective.ne hxy)
      rw [ENNReal.tsum_mul_left, measure_iUnion hBdisj (fun _ ↦ measurableSet_ball)]
    _ ≤ _ := mul_le_mul_right (measure_mono hTcov) _

end CKMA
