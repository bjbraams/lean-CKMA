/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.BanachSpace.Renorming.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.James

/-!
# Superreflexivity from uniform norm geometry

Each equivalent uniformly convex or uniformly smooth norm implies superreflexivity.
Nonreflexivity of a finitely represented space gives a triangular evaluation array.
Finite dyadic averaging of the rows or columns of this array and the given uniform
modulus force geometric decay, while the triangular array preserves a fixed lower bound.
-/

noncomputable section

namespace CKMA

open Filter Finset NormedSpace Set Topology

section Averages

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The arithmetic mean of a block of length two to the power `k`, beginning at `i`. -/
private def dyadicAvg (x : ℕ → V) (i k : ℕ) : V :=
  ((2 : ℝ) ^ k)⁻¹ • ∑ j ∈ Finset.range ((2 : ℕ) ^ k), x (i + j)

/-- An average over a one-element interval is the element itself. -/
@[simp] private theorem dyadicAvg_zero (x : ℕ → V) (i : ℕ) : dyadicAvg x i 0 = x i := by
  simp [dyadicAvg]

/-- Bisection writes a dyadic average as the midpoint of the two half averages. -/
private theorem dyadicAvg_succ (x : ℕ → V) (i k : ℕ) :
    dyadicAvg x i (k + 1) = (1 / 2 : ℝ) • (dyadicAvg x i k + dyadicAvg x (i + 2 ^ k) k) := by
  rw [dyadicAvg, pow_succ (2 : ℕ), mul_two, Finset.sum_range_add, pow_succ (2 : ℝ), mul_inv_rev]
  simp only [dyadicAvg, one_div, smul_add, smul_smul]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  omega

/-- Linear maps commute with the dyadic averages. -/
private theorem map_dyadicAvg (L : V →ₗ[ℝ] W) (x : ℕ → V) (i k : ℕ) :
    L (dyadicAvg x i k) = dyadicAvg (L ∘ x) i k := by
  simp only [dyadicAvg, map_smul, map_sum, Function.comp_apply]

/-- A functional constant on the terms of a dyadic block has that value at its average. -/
private theorem map_dyadicAvg_eq_of_forall (L : V →ₗ[ℝ] ℝ) (x : ℕ → V) (i k : ℕ) {a : ℝ}
    (h : ∀ j < (2 : ℕ) ^ k, L (x (i + j)) = a) : L (dyadicAvg x i k) = a := by
  rw [map_dyadicAvg, dyadicAvg]
  have hsum : (∑ j ∈ Finset.range ((2 : ℕ) ^ k), (L ∘ x) (i + j)) =
      ∑ _j ∈ Finset.range ((2 : ℕ) ^ k), a := by
    exact Finset.sum_congr rfl fun j hj ↦ h j (Finset.mem_range.mp hj)
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), one_mul]

end Averages

section FiniteRepresentability

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite initial segment of the triangular array is contained in a finite-dimensional
subspace admitting a map into a finitely representing space. -/
private theorem exists_submodule_containing_finset_with_comparable_seminorm
    (N : Seminorm ℝ E) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hN : ∀ x : E, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖)
    (hFE : TauCeti.FinitelyRepresentable ℝ F E) (x : ℕ → F) (B : ℕ) :
    ∃ (S : Submodule ℝ F) (T : S →L[ℝ] E),
      (∀ j < B, x j ∈ S) ∧ ∀ z : S, (c / 2) * ‖z‖ ≤ N (T z) ∧ N (T z) ≤ (2 * C) * ‖z‖ := by
  classical
  let s := (Finset.range B).image x
  let S := Submodule.span ℝ (s : Set F)
  let _ : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ s.finite_toSet
  obtain ⟨T, hT⟩ := hFE.exists_continuousLinearMap S (show 0 < (1 / 2 : ℝ) by norm_num)
  refine ⟨S, T, fun j hj ↦ Submodule.subset_span (Finset.mem_image_of_mem x (Finset.mem_range.mpr hj)), fun z ↦ ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (hT z).1 hc.le
  have h₂ := mul_le_mul_of_nonneg_left (hT z).2 hC.le
  have hlow : (c / 2) * ‖z‖ ≤ c * ‖T z‖ := by nlinarith only [h₁]
  exact ⟨hlow.trans (hN (T z)).1,
    (hN (T z)).2.trans (by nlinarith only [h₂, mul_nonneg hC.le (norm_nonneg z)])⟩

/-- Restricting an equivalent uniformly convex seminorm to these finite dimensional
images rules out triangular arrays of every length. -/
private theorem surjective_inclusionInDoubleDual_of_finitelyRepresentable_of_uniformlyConvex
    [CompleteSpace F] (hFE : TauCeti.FinitelyRepresentable ℝ F E)
    {N : Seminorm ℝ E} (heq : IsEquivalentNorm N) (hUC : IsUniformlyConvexSeminorm N) :
    Function.Surjective (inclusionInDoubleDual ℝ F) := by
  classical
  by_contra hn
  obtain ⟨θ, u, f, hθ, hu, hf, htri, hzero⟩ :=
    TauCeti.exists_seq_dual_triangular_of_not_surjective_inclusionInDoubleDual hn
  obtain ⟨c, C, hc, hC, hN⟩ := heq
  let R := 2 * C
  let a := (c / 2) * θ
  have hR : 0 < R := by dsimp [R]; positivity
  have ha : 0 < a := mul_pos (half_pos hc) hθ
  obtain ⟨δ, hδ, hmod⟩ := hUC (a / R) (div_pos ha hR)
  let q := 1 - min δ (1 / 2)
  have hq : 0 < q := by dsimp only [q]; linarith only [min_le_right δ (1 / 2)]
  have hq₁ : q < 1 := by dsimp only [q]; linarith only [lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2)]
  have hqδ : 1 - δ ≤ q := by dsimp only [q]; linarith only [min_le_left δ (1 / 2)]
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (div_pos ha hR) hq₁
  obtain ⟨S, T, hS, hT⟩ := exists_submodule_containing_finset_with_comparable_seminorm
    N hc hC hN hFE u ((2 : ℕ) ^ d)
  let v (i : ℕ) : S := if hi : i < (2 : ℕ) ^ d then ⟨u i, hS i hi⟩ else 0
  let w (i : ℕ) := T (v i)
  have hv (i : ℕ) (hi : i < (2 : ℕ) ^ d) : (v i : F) = u i := by
    simp only [v, dite_eq_left hi, Submodule.coe_mk]
  have hW (i k : ℕ) : T (dyadicAvg v i k) = dyadicAvg w i k :=
    map_dyadicAvg T.toLinearMap v i k
  have hval (r i k : ℕ) {z : ℝ} (h : ∀ j < (2 : ℕ) ^ k,
      f r (u (i + j)) = z) (hi : i + (2 : ℕ) ^ k ≤ (2 : ℕ) ^ d) :
      f r ((dyadicAvg v i k : S) : F) = z := by
    let L := (f r).toLinearMap.comp S.subtype
    exact map_dyadicAvg_eq_of_forall L v i k (fun j hj ↦ by
      change f r (v (i + j) : F) = z
      rw [hv (i + j) (by omega)]
      exact h j hj)
  have hsplit (i k : ℕ) (h : i + (2 : ℕ) ^ (k + 1) ≤ (2 : ℕ) ^ d) :
      a ≤ N (dyadicAvg w (i + 2 ^ k) k - dyadicAvg w i k) := by
    rw [pow_succ, mul_two] at h
    have hp : 0 ≤ (2 : ℕ) ^ k := Nat.zero_le _
    let r := i + (2 : ℕ) ^ k
    let z := dyadicAvg v r k - dyadicAvg v i k
    have hz : f r (z : F) = θ := by
      dsimp only [z]
      rw [Submodule.coe_sub, map_sub]
      rw [hval r r k (fun j _ ↦ htri r (r + j) (by omega)) (by dsimp only [r]; omega),
        hval r i k (fun j hj ↦ hzero r (i + j) (by dsimp only [r]; omega)) (by omega), sub_zero]
      rfl
    have hn : θ ≤ ‖z‖ := by
      simpa only [hz, Real.norm_eq_abs, abs_of_pos hθ, one_mul, Submodule.norm_coe] using
        (f r).le_of_opNorm_le (hf r) (z : F)
    have hmap : T z = dyadicAvg w r k - dyadicAvg w i k := by
      dsimp only [z]
      rw [map_sub, hW, hW]
    exact (mul_le_mul_of_nonneg_left hn (half_pos hc).le).trans (hmap ▸ (hT z).1)
  have hroot : a ≤ N (dyadicAvg w 0 d) := by
    let z := dyadicAvg v 0 d
    have hz : f 0 (z : F) = θ := hval 0 0 d (fun j _ ↦ htri 0 (0 + j) (by omega)) (by simp)
    have hn : θ ≤ ‖z‖ := by
      simpa only [hz, Real.norm_eq_abs, abs_of_pos hθ, one_mul, Submodule.norm_coe] using
        (f 0).le_of_opNorm_le (hf 0) (z : F)
    exact (mul_le_mul_of_nonneg_left hn (half_pos hc).le).trans (hW 0 d ▸ (hT z).1)
  have hshrink {x y : E} {s : ℝ} (hs : 0 < s) (hsR : s ≤ R)
      (hx : N x ≤ s) (hy : N y ≤ s) (hdxy : a ≤ N (y - x)) :
      N ((1 / 2 : ℝ) • (x + y)) ≤ q * s := by
    have h₁ : N (s⁻¹ • x) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), ← div_eq_inv_mul]
      exact (div_le_one hs).mpr hx
    have h₂ : N (s⁻¹ • y) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), ← div_eq_inv_mul]
      exact (div_le_one hs).mpr hy
    have hdist : a / R ≤ N (s⁻¹ • x - s⁻¹ • y) := by
      rw [← smul_sub, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
        ← div_eq_inv_mul, map_sub_rev]
      exact (div_le_div_of_nonneg_left ha.le hs hsR).trans (div_le_div_of_nonneg_right hdxy hs.le)
    have hm := hmod _ _ h₁ h₂ hdist
    rw [← smul_add, smul_comm (1 / 2 : ℝ) s⁻¹, map_smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs), ← div_eq_inv_mul] at hm
    exact ((div_le_iff₀ hs).mp hm).trans (mul_le_mul_of_nonneg_right hqδ hs.le)
  have hbound (k i : ℕ) (hi : i + (2 : ℕ) ^ k ≤ (2 : ℕ) ^ d) : N (dyadicAvg w i k) ≤ q ^ k * R := by
    induction k generalizing i with
    | zero =>
      rw [dyadicAvg_zero, pow_zero, one_mul]
      have hvi : ‖v i‖ ≤ 1 := by
        rw [← Submodule.norm_coe, hv i (by simp at hi; omega)]
        exact hu i
      have H := mul_le_mul_of_nonneg_left hvi hR.le
      rw [mul_one] at H
      exact (hT (v i)).2.trans H
    | succ k ih =>
      have hh := hi
      rw [pow_succ, mul_two] at hh
      have hk : 0 ≤ (2 : ℕ) ^ k := Nat.zero_le _
      rw [dyadicAvg_succ, pow_succ]
      rw [show q ^ k * q * R = q * (q ^ k * R) by ring]
      exact hshrink (mul_pos (pow_pos hq k) hR)
        (by
          have hp : q ^ k ≤ 1 := pow_le_one₀ hq.le hq₁.le
          simpa only [one_mul] using (mul_le_mul_of_nonneg_right hp hR.le))
        (ih i (by omega)) (ih (i + 2 ^ k) (by omega)) (hsplit i k hi)
  have H := hroot.trans (hbound d 0 (by simp))
  exact (not_lt_of_ge H) ((lt_div_iff₀ hR).mp hd)

/-- Uniform smoothness controls midpoints of separated dual functionals. With a fixed
upper bound on the radii, the contraction factor is uniform in the radius. -/
private theorem exists_dual_midpoint_bound_of_uniformlySmooth (N : Seminorm ℝ E)
    (hN : IsUniformlySmoothSeminorm N) {η R : ℝ} (hη : 0 < η) (hR : 0 < R) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
        (T : V →ₗ[ℝ] E) (_hsep : ∀ x, N (T x) = 0 → x = 0)
        {r : ℝ}, 0 < r → r ≤ R →
        ∀ f g : StrongDual ℝ V, (∀ x, |f x| ≤ r * N (T x)) →
          (∀ x, |g x| ≤ r * N (T x)) →
          (∃ y, N (T y) = 1 ∧ η ≤ f y - g y) →
          ∀ x, |((1 / 2 : ℝ) • (f + g)) x| ≤ (q * r) * N (T x) := by
  let ε := η / (4 * R)
  have hε : 0 < ε := div_pos hη (by positivity)
  obtain ⟨δ, hδ, hmod⟩ := hN ε hε
  let t := min (δ / 2) (R / η)
  have ht : 0 < t := lt_min (half_pos hδ) (div_pos hR hη)
  have htd : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have htη : η * t ≤ R := by
    rw [mul_comm]
    exact (le_div_iff₀ hη).mp (min_le_right _ _)
  let q := 1 - η * t / (4 * R)
  have hq : 0 < q := by
    dsimp only [q]
    apply sub_pos.mpr
    apply (div_lt_one (show 0 < 4 * R by positivity)).mpr
    linarith only [htη, hR]
  have hq₁ : q < 1 := sub_lt_self _ (div_pos (mul_pos hη ht) (by positivity))
  refine ⟨q, hq, hq₁, ?_⟩
  intro V _ _ T hsep r hr hrR f g hf hg hyExists x
  obtain ⟨y, hy, hfg⟩ := hyExists
  let L : StrongDual ℝ V := (1 / 2 : ℝ) • (f + g)
  have hqr : 0 ≤ q * r := (mul_pos hq hr).le
  have hεR : R * ε = η / 4 := by dsimp only [ε]; field_simp
  have hre : r * ε ≤ η / 4 := hεR ▸ mul_le_mul_of_nonneg_right hrR hε.le
  have hone (z : V) (hz : N (T z) = 1) : L z ≤ q * r := by
    have H := hmod t ht htd (T z) (T y) hz hy
    rw [← T.map_smul, ← T.map_add, ← T.map_sub] at H
    have hf' := (le_abs_self (f (z + t • y))).trans (hf (z + t • y))
    have hg' := (le_abs_self (g (z - t • y))).trans (hg (z - t • y))
    have hsum : 2 * L z + t * (f y - g y) = f (z + t • y) + g (z - t • y) := by
      simp only [L, smul_apply, add_apply, smul_eq_mul, map_add, map_sub, map_smul]
      ring
    have hsum' := add_le_add hf' hg'
    rw [← hsum, ← mul_add] at hsum'
    have hMod' := mul_le_mul_of_nonneg_left H hr.le
    have hfg' := mul_le_mul_of_nonneg_left hfg ht.le
    have hre' := mul_le_mul_of_nonneg_right hre ht.le
    have hLoss : (η * t / (4 * R)) * r ≤ η * t / 4 := by
      calc
        _ ≤ (η * t / (4 * R)) * R :=
          mul_le_mul_of_nonneg_left hrR (div_nonneg (mul_nonneg hη.le ht.le) (by positivity))
        _ = _ := by field_simp
    dsimp only [q]
    rw [sub_mul, one_mul]
    nlinarith only [hMod', hsum', hfg', hre', hLoss]
  have habs (z : V) (hz : N (T z) = 1) : |L z| ≤ q * r := by
    apply abs_le.mpr
    have hn := hone (-z) (by rwa [map_neg, map_neg_eq_map])
    rw [map_neg] at hn
    exact ⟨by linarith only [hn], hone z hz⟩
  by_cases hx : N (T x) = 0
  · have hx₀ := hsep x hx
    simp [hx₀]
  · have hp : 0 < N (T x) := (apply_nonneg N _).lt_of_ne (fun h ↦ hx h.symm)
    let a := (N (T x))⁻¹
    have hx' : N (T (a • x)) = 1 := by
      rw [map_smul, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)]
      exact inv_mul_cancel₀ hx
    have H := habs (a • x) hx'
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul] at H
    exact (div_le_iff₀ hp).mp H

/-- The dual midpoint argument applies to finite portions of the triangular array.
The left and right dual averages are separated by evaluation at the last vector
of the left block. -/
private theorem surjective_inclusionInDoubleDual_of_finitelyRepresentable_of_uniformlySmooth
    [CompleteSpace F] (hFE : TauCeti.FinitelyRepresentable ℝ F E)
    {N : Seminorm ℝ E} (heq : IsEquivalentNorm N) (hSM : IsUniformlySmoothSeminorm N) :
    Function.Surjective (inclusionInDoubleDual ℝ F) := by
  classical
  by_contra hn
  obtain ⟨θ, u, f, hθ, hu, hf, htri, hzero⟩ :=
    TauCeti.exists_seq_dual_triangular_of_not_surjective_inclusionInDoubleDual hn
  obtain ⟨c, C, hc, hC, hN⟩ := heq
  let R := (c / 2)⁻¹
  let η := θ / (2 * C)
  have hR : 0 < R := inv_pos.mpr (half_pos hc)
  have hη : 0 < η := div_pos hθ (by positivity)
  obtain ⟨q, hq, hq₁, hshrink⟩ := exists_dual_midpoint_bound_of_uniformlySmooth N hSM hη hR
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (div_pos hη hR) hq₁
  obtain ⟨S, T, hS, hT⟩ := exists_submodule_containing_finset_with_comparable_seminorm
    N hc hC hN hFE u ((2 : ℕ) ^ d)
  let w (i : ℕ) : StrongDual ℝ S := (f i).comp S.subtypeL
  let v (i : ℕ) (hi : i < (2 : ℕ) ^ d) : S := ⟨u i, hS i hi⟩
  have hv (i : ℕ) (hi : i < (2 : ℕ) ^ d) : ‖v i hi‖ ≤ 1 := hu i
  have hv₀ (i : ℕ) (hi : i < (2 : ℕ) ^ d) : 0 < N (T (v i hi)) := by
    have hval : f 0 (u i) = θ := htri 0 i (Nat.zero_le _)
    have hnorm : θ ≤ ‖v i hi‖ := by
      change θ ≤ ‖u i‖
      simpa only [hval, Real.norm_eq_abs, abs_of_pos hθ, one_mul] using
        (f 0).le_of_opNorm_le (hf 0) (u i)
    exact (mul_pos (half_pos hc) (hθ.trans_le hnorm)).trans_le (hT (v i hi)).1
  have hvle (i : ℕ) (hi : i < (2 : ℕ) ^ d) : N (T (v i hi)) ≤ 2 * C :=
    (hT (v i hi)).2.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hv i hi) (mul_nonneg (by norm_num) hC.le))
  have hsep (x : S) (hx : N (T x) = 0) : x = 0 := by
    have h := (hT x).1
    rw [hx] at h
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h (half_pos hc))
  have hval (r i k : ℕ) (hr : r < (2 : ℕ) ^ d) {z : ℝ}
      (h : ∀ j < (2 : ℕ) ^ k, f (i + j) (u r) = z) :
      dyadicAvg w i k (v r hr) = z := by
    let L := ContinuousLinearMap.apply ℝ ℝ (v r hr)
    exact map_dyadicAvg_eq_of_forall L.toLinearMap w i k (fun j hj ↦ h j hj)
  have hsplit (i k : ℕ) (h : i + (2 : ℕ) ^ (k + 1) ≤ (2 : ℕ) ^ d) :
      ∃ y : S, N (T y) = 1 ∧ η ≤ dyadicAvg w i k y - dyadicAvg w (i + 2 ^ k) k y := by
    rw [pow_succ, mul_two] at h
    let r := i + (2 : ℕ) ^ k - 1
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    have hr : r < (2 : ℕ) ^ d := by omega
    let x := v r hr
    let b := N (T x)
    have hb : 0 < b := hv₀ r hr
    let y := b⁻¹ • x
    refine ⟨y, ?_, ?_⟩
    · change N (T (b⁻¹ • x)) = 1
      rw [map_smul, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)]
      exact inv_mul_cancel₀ hb.ne'
    · change η ≤ dyadicAvg w i k (b⁻¹ • x) - dyadicAvg w (i + 2 ^ k) k (b⁻¹ • x)
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hval r i k hr (fun j hj ↦ htri _ _ (by omega)),
        hval r (i + 2 ^ k) k hr (fun j _ ↦ hzero _ _ (by omega)), mul_zero, sub_zero, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left hθ.le hb (hvle r hr)
  have hbound (k i : ℕ) (hi : i + (2 : ℕ) ^ k ≤ (2 : ℕ) ^ d) (x : S) :
      |dyadicAvg w i k x| ≤ (q ^ k * R) * N (T x) := by
    induction k generalizing i x with
    | zero =>
      rw [dyadicAvg_zero, pow_zero, one_mul]
      have h := (f i).le_of_opNorm_le (hf i) (x : F)
      have H : |w i x| ≤ ‖x‖ := by
        change |f i (x : F)| ≤ ‖x‖
        simpa only [Real.norm_eq_abs, one_mul, Submodule.norm_coe] using h
      exact H.trans ((le_inv_mul_iff₀ (half_pos hc)).mpr (hT x).1)
    | succ k ih =>
      have hh := hi
      rw [pow_succ, mul_two] at hh
      have hk : 0 ≤ (2 : ℕ) ^ k := Nat.zero_le _
      rw [dyadicAvg_succ, pow_succ]
      rw [show q ^ k * q * R = q * (q ^ k * R) by ring]
      exact hshrink T.toLinearMap hsep (mul_pos (pow_pos hq k) hR) (by
        have hp : q ^ k ≤ 1 := pow_le_one₀ hq.le hq₁.le
        simpa only [one_mul] using (mul_le_mul_of_nonneg_right hp hR.le))
        _ _ (ih i (by omega)) (ih (i + (2 : ℕ) ^ k) (by omega)) (hsplit i k hi) x
  let r := (2 : ℕ) ^ d - 1
  have hr : r < (2 : ℕ) ^ d := by
    dsimp only [r]
    have hp : 0 < (2 : ℕ) ^ d := by positivity
    omega
  have hv' : dyadicAvg w 0 d (v r hr) = θ :=
    hval r 0 d hr (fun j hj ↦ htri _ _ (by dsimp only [r]; omega))
  have H := hbound d 0 (by simp) (v r hr)
  rw [hv', abs_of_pos hθ] at H
  have hLo : η ≤ q ^ d * R := by
    apply (div_le_iff₀ (show 0 < 2 * C by positivity)).mpr
    exact H.trans (mul_le_mul_of_nonneg_left (hvle r hr) (mul_nonneg (pow_nonneg hq.le _) hR.le))
  exact (not_lt_of_ge hLo) ((lt_div_iff₀ hR).mp hd)

end FiniteRepresentability

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Seminorm ℝ E}

/-- An equivalent uniformly convex seminorm implies superreflexivity. -/
theorem IsEquivalentNorm.isSuperreflexive_of_isUniformlyConvexSeminorm
    (heq : IsEquivalentNorm N) (hN : IsUniformlyConvexSeminorm N) : IsSuperreflexive E := by
  intro F _ _ _ hFE
  exact surjective_inclusionInDoubleDual_of_finitelyRepresentable_of_uniformlyConvex hFE heq hN

/-- An equivalent uniformly smooth seminorm implies superreflexivity. -/
theorem IsEquivalentNorm.isSuperreflexive_of_isUniformlySmoothSeminorm
    (heq : IsEquivalentNorm N) (hN : IsUniformlySmoothSeminorm N) : IsSuperreflexive E := by
  intro F _ _ _ hFE
  exact surjective_inclusionInDoubleDual_of_finitelyRepresentable_of_uniformlySmooth hFE heq hN

end

end CKMA
