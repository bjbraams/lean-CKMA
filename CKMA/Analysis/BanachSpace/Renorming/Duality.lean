/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.BanachSpace.Renorming.Basic

/-!
# Uniform convexity and smoothness of the dual norm

An equivalent uniformly convex seminorm yields an equivalent uniformly smooth
seminorm on the continuous dual by taking the supremum of functional values on
its unit ball. The symmetric increment estimate uses the midpoint deficit for
separated norming vectors and an evaluation bound for close vectors.
-/

noncomputable section

namespace CKMA

open NormedSpace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The supremum of the absolute values on the unit ball of a seminorm. -/
private def dualUnitValue (N : Seminorm ℝ E) (f : StrongDual ℝ E) : ℝ :=
  sSup ((fun x ↦ |f x|) '' {x : E | N x ≤ 1})

/-- The unit ball supremum is bounded by the usual dual norm times the reciprocal
of the lower norm-comparison constant. -/
private theorem abs_apply_le_dualNorm_div_of_mem {N : Seminorm ℝ E} {c : ℝ} (hc : 0 < c)
    (hN : ∀ x : E, c * ‖x‖ ≤ N x) (f : StrongDual ℝ E) {x : E} (hx : N x ≤ 1) :
    |f x| ≤ ‖f‖ / c := by
  have H := (hN x).trans hx
  have hnx := (le_inv_mul_iff₀ hc).mpr H
  rw [mul_one] at hnx
  rw [← Real.norm_eq_abs]
  have hh := (f.le_opNorm x).trans (mul_le_mul_of_nonneg_left hnx (norm_nonneg _))
  rwa [div_eq_mul_inv]

/-- Every value on the unit ball is bounded by the dual unit value. -/
private theorem abs_apply_le_dualUnitValue {N : Seminorm ℝ E} {c : ℝ} (hc : 0 < c)
    (hN : ∀ x : E, c * ‖x‖ ≤ N x) (f : StrongDual ℝ E) {x : E} (hx : N x ≤ 1) :
    |f x| ≤ dualUnitValue N f :=
  le_csSup ⟨‖f‖ / c, by
    rintro _ ⟨y, hy, rfl⟩
    exact abs_apply_le_dualNorm_div_of_mem hc hN f hy⟩ (mem_image_of_mem _ hx)

/-- A bound for all evaluations on the unit ball bounds the supremum. -/
private theorem dualUnitValue_le {N : Seminorm ℝ E} {f : StrongDual ℝ E} {a : ℝ}
    (h : ∀ x, N x ≤ 1 → |f x| ≤ a) : dualUnitValue N f ≤ a :=
  csSup_le ⟨|f 0|, mem_image_of_mem _ (show N (0 : E) ≤ 1 by simp)⟩ (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

/-- The dual unit value forms a seminorm as soon as the original seminorm dominates
a positive multiple of the ambient norm. -/
private def dualSeminorm (N : Seminorm ℝ E) {c : ℝ} (hc : 0 < c)
    (hN : ∀ x : E, c * ‖x‖ ≤ N x) : Seminorm ℝ (StrongDual ℝ E) := by
  apply Seminorm.of (dualUnitValue N)
  · intro f g
    apply dualUnitValue_le
    intro x hx
    rw [add_apply]
    exact (abs_add_le ..).trans (add_le_add (abs_apply_le_dualUnitValue hc hN f hx)
      (abs_apply_le_dualUnitValue hc hN g hx))
  · intro a f
    rcases eq_or_ne a 0 with rfl | ha
    · have he : ((fun x : E ↦ |(0 : StrongDual ℝ E) x|) '' {x : E | N x ≤ 1}) = {0} := by
        ext t
        constructor
        · rintro ⟨x, _, rfl⟩
          simp
        · rintro rfl
          exact ⟨0, by simp, by simp⟩
      simp only [zero_smul, dualUnitValue, he, csSup_singleton, norm_zero, zero_mul]
    have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    apply le_antisymm
    · apply dualUnitValue_le
      intro x hx
      rw [smul_apply, smul_eq_mul, abs_mul, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_apply_le_dualUnitValue hc hN f hx) hpos.le
    · apply (le_div_iff₀' hpos).mp
      apply dualUnitValue_le
      intro x hx
      apply (le_div_iff₀' hpos).mpr
      rw [Real.norm_eq_abs, ← abs_mul, ← smul_eq_mul, ← smul_apply]
      exact abs_apply_le_dualUnitValue hc hN (a • f) hx

/-- Evaluations of a dual functional are controlled by the product of the
primal seminorm and its dual unit value. -/
private theorem abs_apply_le_dualUnitValue_mul {N : Seminorm ℝ E} {c : ℝ} (hc : 0 < c)
    (hN : ∀ x : E, c * ‖x‖ ≤ N x) (f : StrongDual ℝ E) (x : E) :
    |f x| ≤ dualUnitValue N f * N x := by
  rcases eq_or_ne (N x) 0 with hp | hp
  · have H : c * ‖x‖ ≤ 0 := (hN x).trans_eq hp
    have hx : x = 0 := norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right H hc)
    simp [hx]
  have hpos : 0 < N x := (apply_nonneg N _).lt_of_ne (fun he ↦ hp he.symm)
  let y := (N x)⁻¹ • x
  have hy : N y ≤ 1 := by
    dsimp only [y]
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hp]
  have H := abs_apply_le_dualUnitValue hc hN f hy
  dsimp only [y] at H
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos), ← div_eq_inv_mul] at H
  exact (div_le_iff₀ hpos).mp H

/-- The dual of an equivalent seminorm is equivalent to the usual dual norm. -/
private theorem isEquivalentNorm_dualSeminorm {N : Seminorm ℝ E} {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hN : ∀ x : E, c * ‖x‖ ≤ N x)
    (hNC : ∀ x : E, N x ≤ C * ‖x‖) : IsEquivalentNorm (dualSeminorm N hc hN) := by
  refine ⟨C⁻¹, c⁻¹, inv_pos.mpr hC, inv_pos.mpr hc, fun f ↦ ⟨?_, ?_⟩⟩
  · change C⁻¹ * ‖f‖ ≤ dualUnitValue N f
    have Hf : ‖f‖ ≤ dualUnitValue N f * C := by
      apply ContinuousLinearMap.opNorm_le_bound
      · have hz := abs_apply_le_dualUnitValue hc hN f (x := 0) (by simp)
        exact mul_nonneg ((abs_nonneg _).trans hz) hC.le
      · intro x
        rw [Real.norm_eq_abs]
        exact (abs_apply_le_dualUnitValue_mul hc hN f x).trans (by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left (hNC x)
          have hz := abs_apply_le_dualUnitValue hc hN f (x := 0) (by simp)
          exact (abs_nonneg _).trans hz)
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hC).mpr Hf
  · change dualUnitValue N f ≤ c⁻¹ * ‖f‖
    rw [← div_eq_inv_mul]
    exact dualUnitValue_le fun x hx ↦ abs_apply_le_dualNorm_div_of_mem hc hN f hx

/-- Reflecting a vector in the unit ball realizes the absolute value of a functional
on that vector as an ordinary value on the same ball. -/
private theorem exists_apply_eq_abs_apply {N : Seminorm ℝ E} (f : StrongDual ℝ E)
    {x : E} (hx : N x ≤ 1) :
    ∃ y : E, N y ≤ 1 ∧ f y = |f x| := by
  rcases le_or_gt 0 (f x) with h | h
  · exact ⟨x, hx, (abs_of_nonneg h).symm⟩
  · exact ⟨-x, by simpa only [map_neg_eq_map] using hx, by rw [map_neg, abs_of_neg h]⟩

/-- Uniform convexity of the primal unit ball yields uniform smoothness of its
dual norm. A separated pair of norming vectors gains the convexity deficit,
while a close pair contributes at most its separation to the increment. -/
private theorem isUniformlySmoothSeminorm_dualSeminorm {N : Seminorm ℝ E} {c : ℝ}
    (hc : 0 < c) (hN : ∀ x : E, c * ‖x‖ ≤ N x) (hUC : IsUniformlyConvexSeminorm N) :
    IsUniformlySmoothSeminorm (dualSeminorm N hc hN) := by
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := hUC ε hε
  refine ⟨δ, hδ, fun t ht htd f g hf hg ↦ ?_⟩
  change dualUnitValue N f = 1 at hf
  change dualUnitValue N g = 1 at hg
  have hF (x : E) : f x ≤ N x := by
    have H := abs_apply_le_dualUnitValue_mul hc hN f x
    rw [hf, one_mul] at H
    exact (le_abs_self _).trans H
  have hG (x : E) : g x ≤ N x := by
    have H := abs_apply_le_dualUnitValue_mul hc hN g x
    rw [hg, one_mul] at H
    exact (le_abs_self _).trans H
  let F : StrongDual ℝ E := f + t • g
  let G : StrongDual ℝ E := f - t • g
  have hsum (x y : E) (hx : N x ≤ 1) (hy : N y ≤ 1) : F x + G y ≤ 2 + t * ε := by
    have he : F x + G y = f (x + y) + t * g (x - y) := by
      simp only [F, G, add_apply, sub_apply, map_add, map_sub, smul_apply, smul_eq_mul]
      ring
    rw [he]
    by_cases h : ε ≤ N (x - y)
    · have hMid := hmod x y hx hy h
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hMid
      have hDiff : N (x - y) ≤ 2 := (map_sub_le_add N _ _).trans (by linarith)
      have hTerm := mul_le_mul_of_nonneg_left (hG (x - y)) ht.le
      linarith only [hF (x + y), hTerm, hMid, mul_le_mul_of_nonneg_left hDiff ht.le, htd,
        mul_nonneg ht.le hε.le]
    · have hAdd : N (x + y) ≤ 2 := (map_add_le_add N _ _).trans (by linarith)
      exact add_le_add ((hF _).trans hAdd)
        (mul_le_mul_of_nonneg_left ((hG _).trans (le_of_not_ge h)) ht.le)
  have hpair (x y : E) (hx : N x ≤ 1) (hy : N y ≤ 1) : |F x| + |G y| ≤ 2 + t * ε := by
    obtain ⟨u, hu, he⟩ := exists_apply_eq_abs_apply F hx
    obtain ⟨v, hv, he'⟩ := exists_apply_eq_abs_apply G hy
    rw [← he, ← he']
    exact hsum u v hu hv
  have hfirst (x : E) (hx : N x ≤ 1) : |F x| + dualUnitValue N G ≤ 2 + t * ε := by
    apply le_sub_iff_add_le'.mp
    apply dualUnitValue_le
    intro y hy
    linarith only [hpair x y hx hy]
  have hboth : dualUnitValue N F + dualUnitValue N G ≤ 2 + t * ε := by
    apply le_sub_iff_add_le.mp
    apply dualUnitValue_le
    intro x hx
    linarith only [hfirst x hx]
  change (dualUnitValue N F + dualUnitValue N G) / 2 - 1 ≤ ε * t
  linarith only [hboth, mul_nonneg ht.le hε.le, mul_comm t ε]

public section

/-- A uniformly convex equivalent seminorm induces a uniformly smooth equivalent
seminorm on the continuous dual. -/
theorem exists_equivalent_uniformlySmoothSeminorm_dual_of_isUniformlyConvexSeminorm
    {N : Seminorm ℝ E} (hN : IsEquivalentNorm N) (hUC : IsUniformlyConvexSeminorm N) :
    ∃ D : Seminorm ℝ (StrongDual ℝ E), IsEquivalentNorm D ∧ IsUniformlySmoothSeminorm D := by
  obtain ⟨c, C, hc, hC, hN⟩ := hN
  let hlo x := (hN x).1
  exact ⟨dualSeminorm N hc hlo, isEquivalentNorm_dualSeminorm hc hC hlo (fun x ↦ (hN x).2),
    isUniformlySmoothSeminorm_dualSeminorm hc hlo hUC⟩

/-- A uniformly convex equivalent seminorm on the continuous dual induces a
uniformly smooth equivalent seminorm on the original space via the bidual embedding. -/
theorem exists_equivalent_uniformlySmoothSeminorm_of_dual
    {N : Seminorm ℝ (StrongDual ℝ E)} (hN : IsEquivalentNorm N) (hUC : IsUniformlyConvexSeminorm N) :
    ∃ D : Seminorm ℝ E, IsEquivalentNorm D ∧ IsUniformlySmoothSeminorm D := by
  obtain ⟨D, ⟨c, C, hc, hC, hD⟩, hUS⟩ :=
    exists_equivalent_uniformlySmoothSeminorm_dual_of_isUniformlyConvexSeminorm hN hUC
  let J := inclusionInDoubleDualLi ℝ (E := E)
  refine ⟨D.comp J.toLinearMap, ⟨c, C, hc, hC, fun x ↦ ?_⟩, ?_⟩
  · have H := hD (J x)
    rw [J.norm_map] at H
    exact H
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := hUS ε hε
    refine ⟨δ, hδ, fun t ht htd x y hx hy ↦ ?_⟩
    simpa only [Seminorm.comp_apply, LinearIsometry.coe_toLinearMap, map_add, map_sub, map_smul] using
      h t ht htd (J x) (J y) hx hy

end

end CKMA
