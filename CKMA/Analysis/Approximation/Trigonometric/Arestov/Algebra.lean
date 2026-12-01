/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure

import Mathlib.Algebra.Order.BigOperators.Ring.Multiset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# The centered polynomial derivative and Mahler measure

The centered derivative preserves all roots in the closed unit disk at degree `2n`.
Reflecting exterior roots gives the comparison of centered derivatives on the circle
used to bound their Mahler measures.

## Main results

* `CKMA.centeredDerivative`: the polynomial operator `zP' - nP`.
* `CKMA.mahlerMeasure_centeredDerivative_le`: the sharp Mahler-measure inequality
  at degree `2n`.

## Reference

* T. Erdélyi, *Arestov's theorems on Bernstein's inequality*, J. Approx. Theory 250
  (2020), 105323, DOI 10.1016/j.jat.2019.105323.
-/

public section

noncomputable section

namespace CKMA
open Polynomial MeasureTheory
open scoped Polynomial BigOperators ComplexConjugate ENNReal Interval

/-- The angular derivative of a degree-`n` trigonometric polynomial, after
multiplication by `z^n` and removal of the scalar `I`. -/
def centeredDerivative (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  X * p.derivative - C (n : ℂ) * p

/-- The centered derivative multiplies the coefficient of `X^k` by `k-n`. -/
lemma centeredDerivative_coeff (n k : ℕ) (p : ℂ[X]) :
    (centeredDerivative n p).coeff k = ((k : ℂ) - n) * p.coeff k := by
  cases k with
  | zero => simp [centeredDerivative]
  | succ k =>
    rw [centeredDerivative, coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
    push_cast
    ring

private lemma natDegree_centeredDerivative_le (n : ℕ) (p : ℂ[X]) :
    (centeredDerivative n p).natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [centeredDerivative_coeff, coeff_eq_zero_of_natDegree_lt hk, mul_zero]

/-- At degree `2n`, the centered derivative preserves degree and multiplies the leading
coefficient by `n`. -/
lemma centeredDerivative_leadingCoeff {n : ℕ} (hn : 0 < n) {p : ℂ[X]}
    (hp : p.natDegree = 2 * n) :
    (centeredDerivative n p).natDegree = 2 * n ∧
      (centeredDerivative n p).leadingCoeff = (n : ℂ) * p.leadingCoeff := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp; omega
  have hCoeff : (centeredDerivative n p).coeff (2 * n) = (n : ℂ) * p.leadingCoeff := by
    rw [centeredDerivative_coeff, ← hp, coeff_natDegree, hp]
    push_cast
    ring
  have hdeg : (centeredDerivative n p).natDegree = 2 * n :=
    natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_centeredDerivative_le n p).trans hp.le)
      (by rw [hCoeff]; exact mul_ne_zero (by exact_mod_cast hn.ne') (leadingCoeff_ne_zero.mpr hp0))
  exact ⟨hdeg, by rw [← coeff_natDegree, hdeg, hCoeff]⟩

private lemma centeredDerivative_sub_smul (n : ℕ) (p q : ℂ[X]) (c : ℂ) :
    centeredDerivative n (p - C c * q) =
      centeredDerivative n p - C c * centeredDerivative n q := by
  ext k
  simp only [centeredDerivative_coeff, coeff_sub, coeff_C_mul]
  ring

private lemma re_inv_one_sub_gt_half {u : ℂ} (hu : ‖u‖ < 1) :
    (1 / 2 : ℝ) < ((1 - u)⁻¹).re := by
  have hune : u ≠ 1 := by intro h; simp [h] at hu
  have hden : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.mpr
    (sub_ne_zero.mpr hune.symm)
  rw [Complex.inv_re, lt_div_iff₀ hden]
  have hsq : Complex.normSq u < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg u]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im] at hsq ⊢
  nlinarith

private lemma re_div_sub_gt_half {z w : ℂ} (h : ‖w‖ < ‖z‖) :
    (1 / 2 : ℝ) < (z / (z - w)).re := by
  have hz : z ≠ 0 := by
    intro hz
    subst z
    rw [norm_zero] at h
    exact (not_lt_of_ge (norm_nonneg w)) h
  have hzw : z ≠ w := fun bad ↦ (lt_irrefl _ (bad ▸ h)).elim
  have hu : ‖w / z‖ < 1 := by rwa [norm_div, div_lt_one (norm_pos_iff.mpr hz)]
  have H : 1 - w / z = (z - w) / z := by rw [sub_div, div_self hz]
  have h' := re_inv_one_sub_gt_half hu
  rwa [H, inv_div] at h'

private lemma multiset_sum_gt_mul_card {s : Multiset ℂ} (hne : s ≠ 0) {b : ℝ}
    {f : ℂ → ℝ} (h : ∀ w ∈ s, b < f w) : b * s.card < (s.map f).sum := by
  have H (t : Multiset ℂ) (ht : ∀ w ∈ t, b ≤ f w) :
      b * t.card ≤ (t.map f).sum := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons w t ih =>
      have hw : b ≤ f w := ht w (Multiset.mem_cons_self _ _)
      have ht' : ∀ z ∈ t, b ≤ f z := fun z hz ↦ ht z (Multiset.mem_cons_of_mem hz)
      simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons, Multiset.sum_cons]
      linarith [ih ht']
  induction s using Multiset.induction_on with
  | empty => exact (hne rfl).elim
  | cons a t _ =>
    have ht := H t (fun w hw ↦ (h _ (Multiset.mem_cons_of_mem hw)).le)
    have ha := h a (Multiset.mem_cons_self _ _)
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons, Multiset.sum_cons]
    linarith

/-- At degree 2n, the centered derivative preserves the condition that all roots are in the
closed unit disk. -/
private lemma eval_centeredDerivative_ne_zero_of_roots {n : ℕ} (hn : 0 < n) {p : ℂ[X]}
    (hp : p.natDegree = 2 * n) (hroots : ∀ w ∈ p.roots, ‖w‖ ≤ 1) {z : ℂ} (hz : 1 < ‖z‖) :
    (centeredDerivative n p).eval z ≠ 0 := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp; omega
  have hs : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = 2 * n := hs.natDegree_eq_card_roots.symm.trans hp
  have hpz : p.eval z ≠ 0 := fun h ↦ not_le_of_gt hz (hroots z ((mem_roots hp0).mpr h))
  have hR : ((centeredDerivative n p).eval z / p.eval z).re =
      (p.roots.map (fun w ↦ (z / (z - w)).re)).sum - n := by
    simp only [centeredDerivative, eval_sub, eval_mul, eval_X, eval_C,
      sub_div, mul_div_cancel_right₀ _ hpz, Complex.sub_re, Complex.natCast_re]
    rw [mul_div_assoc, hs.eval_derivative_div_eval_of_ne_zero hpz, ← Multiset.sum_map_mul_left]
    have H (s : Multiset ℂ) :
        (s.map (fun w ↦ z * (1 / (z - w)))).sum.re =
          (s.map (fun w ↦ (z / (z - w)).re)).sum := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons w s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, ih]
        rw [mul_one_div]
    rw [H]
  have hps : p.roots ≠ 0 := by intro h; simp [h] at hcard; omega
  have H := multiset_sum_gt_mul_card hps (fun w hw ↦ re_div_sub_gt_half ((hroots w hw).trans_lt hz))
  rw [hcard] at H
  push_cast at H
  have hpos : 0 < ((centeredDerivative n p).eval z / p.eval z).re := by
    rw [hR]
    linarith
  intro hzero
  simp [hzero] at hpos

/-! ### Reflection of the exterior roots -/

private def reflectedLinearFactor (w : ℂ) : ℂ[X] :=
  if ‖w‖ ≤ 1 then X - C w else C (conj w) * (X - C ((conj w)⁻¹))

private lemma reflectedLinearFactor_eval {w z : ℂ} (hw : 1 < ‖w‖) :
    (reflectedLinearFactor w).eval z = conj w * z - 1 := by
  have hw0 : w ≠ 0 := by
    intro h
    norm_num [h] at hw
  have hc : conj w ≠ 0 := fun h ↦ hw0 (by simpa using congrArg conj h)
  rw [reflectedLinearFactor, ite_eq_right (not_le_of_gt hw), eval_mul, eval_C,
    eval_sub, eval_X, eval_C, mul_sub, mul_inv_cancel₀ hc]

private lemma reflectedLinearFactor_natDegree (w : ℂ) :
    (reflectedLinearFactor w).natDegree = 1 := by
  by_cases hw : ‖w‖ ≤ 1
  · rw [reflectedLinearFactor, ite_eq_left hw, natDegree_X_sub_C]
  · have hw0 : w ≠ 0 := by
      intro h
      simp [h] at hw
    have hc : conj w ≠ 0 := fun h ↦ hw0 (by simpa using congrArg conj h)
    rw [reflectedLinearFactor, ite_eq_right hw, natDegree_C_mul hc, natDegree_X_sub_C]

private lemma reflectedLinearFactor_ne_zero (w : ℂ) : reflectedLinearFactor w ≠ 0 := by
  intro h
  have H := reflectedLinearFactor_natDegree w
  simp [h] at H

private lemma reflectedLinearFactor_leadingCoeff_norm (w : ℂ) :
    1 ≤ ‖(reflectedLinearFactor w).leadingCoeff‖ := by
  by_cases hw : ‖w‖ ≤ 1
  · simp [reflectedLinearFactor, hw]
  · simpa [reflectedLinearFactor, hw, leadingCoeff_mul] using le_of_lt (lt_of_not_ge hw)

private lemma reflectedLinearFactor_eval_ne_zero (w : ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    (reflectedLinearFactor w).eval z ≠ 0 := by
  by_cases hw : ‖w‖ ≤ 1
  · rw [reflectedLinearFactor, ite_eq_left hw, eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (fun bad ↦ (not_le_of_gt hz) (bad.symm ▸ hw))
  · have hw' : 1 < ‖w‖ := lt_of_not_ge hw
    rw [reflectedLinearFactor_eval hw']
    intro h
    have H := congrArg norm (sub_eq_zero.mp h)
    rw [norm_mul, Complex.norm_conj, norm_one] at H
    exact (ne_of_gt (one_lt_mul_of_le_of_lt hw'.le hz)) H

private lemma reflectedLinearFactor_normSq {w z : ℂ} (hw : 1 < ‖w‖) :
    ‖(reflectedLinearFactor w).eval z‖ ^ 2 - ‖z - w‖ ^ 2 =
      (‖w‖ ^ 2 - 1) * (‖z‖ ^ 2 - 1) := by
  rw [reflectedLinearFactor_eval hw]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma reflectedLinearFactor_eval_norm_le (w : ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖z - w‖ ≤ ‖(reflectedLinearFactor w).eval z‖ := by
  by_cases hw : ‖w‖ ≤ 1
  · simp [reflectedLinearFactor, hw]
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have H := reflectedLinearFactor_normSq (lt_of_not_ge hw) (z := z)
    exact sub_nonneg.mp (H ▸
      mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (le_of_not_ge hw)))
        (sub_nonneg.mpr (one_le_pow₀ hz)))

private lemma reflectedLinearFactor_eval_norm_eq (w : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z - w‖ = ‖(reflectedLinearFactor w).eval z‖ := by
  by_cases hw : ‖w‖ ≤ 1
  · simp [reflectedLinearFactor, hw]
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := reflectedLinearFactor_normSq (lt_of_not_ge hw) (z := z)
    simp only [hz, one_pow, sub_self, mul_zero] at h
    exact (sub_eq_zero.mp h).symm

private def reflectExteriorRoots (p : ℂ[X]) : ℂ[X] :=
  C p.leadingCoeff * (p.roots.map reflectedLinearFactor).prod

private lemma reflectExteriorRoots_natDegree {p : ℂ[X]} (hp : p ≠ 0) :
    (reflectExteriorRoots p).natDegree = p.natDegree := by
  rw [reflectExteriorRoots, natDegree_C_mul (leadingCoeff_ne_zero.mpr hp), natDegree_multiset_prod]
  · simp only [Multiset.map_map, Function.comp_apply, reflectedLinearFactor_natDegree]
    have H (s : Multiset ℂ) : (s.map (fun _ ↦ (1 : ℕ))).sum = s.card := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons w t ih => simp [add_comm]
    rw [H, ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  · simp only [Multiset.mem_map, not_exists, not_and]
    exact fun w _ ↦ reflectedLinearFactor_ne_zero w

private lemma reflectExteriorRoots_leadingCoeff_norm (p : ℂ[X]) :
    ‖p.leadingCoeff‖ ≤ ‖(reflectExteriorRoots p).leadingCoeff‖ := by
  rw [reflectExteriorRoots, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_multiset_prod, norm_mul]
  apply le_mul_of_one_le_right (norm_nonneg _)
  have H (s : Multiset ℂ) : 1 ≤ ‖(s.map (fun w ↦ (reflectedLinearFactor w).leadingCoeff)).prod‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons w s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact one_le_mul_of_one_le_of_one_le (reflectedLinearFactor_leadingCoeff_norm w) ih
  simpa only [Multiset.map_map, Function.comp_apply] using H p.roots

private lemma reflectExteriorRoots_eval_ne_zero {p : ℂ[X]} (hp : p ≠ 0) {z : ℂ} (hz : 1 < ‖z‖) :
    (reflectExteriorRoots p).eval z ≠ 0 := by
  rw [reflectExteriorRoots, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
  apply mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
  intro h
  obtain ⟨w, _, hw⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h)
  exact reflectedLinearFactor_eval_ne_zero w hz hw

private lemma eval_norm_le_reflectExteriorRoots_eval_norm (p : ℂ[X]) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖p.eval z‖ ≤ ‖(reflectExteriorRoots p).eval z‖ := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, reflectExteriorRoots, eval_mul, eval_C,
    eval_multiset_prod, Multiset.map_map, norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have H (s : Multiset ℂ) : ‖(s.map (fun w ↦ z - w)).prod‖ ≤
      ‖(s.map (fun w ↦ (reflectedLinearFactor w).eval z)).prod‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons w s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_mul (reflectedLinearFactor_eval_norm_le w hz) ih (norm_nonneg _) (norm_nonneg _)
  exact H p.roots

private lemma eval_norm_eq_reflectExteriorRoots_eval_norm (p : ℂ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖p.eval z‖ = ‖(reflectExteriorRoots p).eval z‖ := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, reflectExteriorRoots, eval_mul, eval_C,
    eval_multiset_prod, Multiset.map_map, norm_mul, norm_mul]
  congr 1
  have H (s : Multiset ℂ) : ‖(s.map (fun w ↦ z - w)).prod‖ =
      ‖(s.map (fun w ↦ (reflectedLinearFactor w).eval z)).prod‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons w s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul,
        reflectedLinearFactor_eval_norm_eq w hz, ih]
  exact H p.roots


private lemma norm_eval_centeredDerivative_le_reflected_of_one_lt {n : ℕ} (hn : 0 < n)
    {p : ℂ[X]} (hp : p.natDegree = 2 * n) {z : ℂ} (hz : 1 < ‖z‖) :
    ‖(centeredDerivative n p).eval z‖ ≤ ‖(centeredDerivative n (reflectExteriorRoots p)).eval z‖ := by
  by_contra! h
  have hp0 : p ≠ 0 := by intro hzero; simp [hzero] at hp; omega
  let q := reflectExteriorRoots p
  let α : ℂ := (centeredDerivative n q).eval z / (centeredDerivative n p).eval z
  have hup : 0 < ‖(centeredDerivative n p).eval z‖ := (norm_nonneg _).trans_lt h
  have hu : (centeredDerivative n p).eval z ≠ 0 := norm_pos_iff.mp hup
  have hα : ‖α‖ < 1 := by dsimp [α]; rw [norm_div, div_lt_one hup]; exact h
  let v : ℂ[X] := q - C α * p
  have hq : q.natDegree = 2 * n := (reflectExteriorRoots_natDegree hp0).trans hp
  have hvc : v.coeff (2 * n) ≠ 0 := by
    intro hz
    change (q - C α * p).coeff (2 * n) = 0 at hz
    rw [coeff_sub, coeff_C_mul, ← hq, coeff_natDegree, hq, ← hp, coeff_natDegree] at hz
    have H := congrArg norm (sub_eq_zero.mp hz)
    rw [norm_mul] at H
    exact (not_lt_of_ge (reflectExteriorRoots_leadingCoeff_norm p))
      (H.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp0)) hα))
  have hvdeg : v.natDegree ≤ 2 * n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    simp only [v, coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hq.trans_lt hk),
      coeff_eq_zero_of_natDegree_lt (hp.trans_lt hk), mul_zero, sub_zero]
  have hv : v.natDegree = 2 * n := natDegree_eq_of_le_of_coeff_ne_zero hvdeg hvc
  have hvroots (w : ℂ) (hw : w ∈ v.roots) : ‖w‖ ≤ 1 := by
    by_contra! hW
    have hq0 : 0 < ‖q.eval w‖ := norm_pos_iff.mpr (reflectExteriorRoots_eval_ne_zero hp0 hW)
    have hEval : q.eval w - α * p.eval w = 0 := by
      simpa only [v, IsRoot, eval_sub, eval_mul, eval_C] using isRoot_of_mem_roots hw
    have H := congrArg norm (sub_eq_zero.mp hEval)
    rw [norm_mul] at H
    have hle : ‖α‖ * ‖p.eval w‖ ≤ ‖α‖ * ‖q.eval w‖ :=
      mul_le_mul_of_nonneg_left (eval_norm_le_reflectExteriorRoots_eval_norm p hW.le) (norm_nonneg _)
    exact (lt_irrefl _) ((H.trans_le hle).trans_lt (mul_lt_of_lt_one_left hq0 hα))
  apply eval_centeredDerivative_ne_zero_of_roots hn hv hvroots hz
  change (centeredDerivative n (q - C α * p)).eval z = 0
  rw [centeredDerivative_sub_smul, eval_sub, eval_mul, eval_C]
  dsimp [α]
  rw [div_mul_cancel₀ _ hu, sub_self]

private lemma norm_eval_centeredDerivative_le_reflected_on_circle {n : ℕ} (hn : 0 < n)
    {p : ℂ[X]} (hp : p.natDegree = 2 * n) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(centeredDerivative n p).eval z‖ ≤ ‖(centeredDerivative n (reflectExteriorRoots p)).eval z‖ := by
  let S : Set ℂ := {x | 1 < ‖x‖}
  let T : Set ℂ := {x | ‖(centeredDerivative n p).eval x‖ ≤
    ‖(centeredDerivative n (reflectExteriorRoots p)).eval x‖}
  have hT : IsClosed T := isClosed_le (by fun_prop) (by fun_prop)
  have hzS : z ∈ closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let a : ℝ := 1 + ε / 2
    let w : ℂ := (a : ℂ) * z
    have ha : 1 < a := by dsimp [a]; linarith
    have hwS : w ∈ S := by
      change 1 < ‖(a : ℂ) * z‖
      rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact ha
    refine ⟨w, hwS, ?_⟩
    rw [dist_comm, dist_eq_norm, show w - z = ((ε / 2 : ℝ) : ℂ) * z by
      dsimp [w, a]
      push_cast
      ring, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  exact closure_minimal (fun x hx ↦ norm_eval_centeredDerivative_le_reflected_of_one_lt hn hp hx)
    hT hzS

private lemma eval_circleMap_ne_zero_ae {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᵐ θ : ℝ ∂MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi)),
      p.eval (circleMap 0 1 θ) ≠ 0 := by
  rw [ae_restrict_iff' measurableSet_uIoc]
  refine Set.Finite.measure_zero ?_ _
  simp only [ne_eq, Set.compl_ofPred, Classical.not_imp, Decidable.not_not]
  refine Set.Finite.of_finite_image (f := circleMap 0 1) (p.roots.finite_toSet.subset ?_) ?_
  · rintro z ⟨θ, ⟨_, heval⟩, rfl⟩
    exact (mem_roots hp).mpr heval
  · exact (injOn_circleMap_of_abs_sub_le one_ne_zero (by simp)).mono
      (fun _ hx ↦ hx.1)

private lemma mahlerMeasure_le_of_eval_norm_le_on_circle {p q : ℂ[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ ‖q.eval z‖) :
    p.mahlerMeasure ≤ q.mahlerMeasure := by
  rw [mahlerMeasure_def_of_ne_zero hp, mahlerMeasure_def_of_ne_zero hq]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_ae_restrict (by positivity)
    p.intervalIntegrable_mahlerMeasure q.intervalIntegrable_mahlerMeasure
  have hAE := eval_circleMap_ne_zero_ae hp
  rw [Set.uIoc_of_le (by positivity), Measure.restrict_congr_set Ioc_ae_eq_Icc] at hAE
  filter_upwards [hAE] with θ hθ
  exact Real.log_le_log (norm_pos_iff.mpr hθ) (h _ (by simp [norm_circleMap_zero]))

private lemma mahlerMeasure_eq_norm_leadingCoeff_of_roots {p : ℂ[X]}
    (h : ∀ w ∈ p.roots, ‖w‖ ≤ 1) :
    p.mahlerMeasure = ‖p.leadingCoeff‖ := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  have H (s : Multiset ℂ) (hs : ∀ w ∈ s, ‖w‖ ≤ 1) :
      (s.map (fun w : ℂ ↦ max 1 ‖w‖)).prod = 1 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons w s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, max_eq_left (hs _ (Multiset.mem_cons_self _ _)),
        one_mul, ih (fun w hw ↦ hs _ (Multiset.mem_cons_of_mem hw))]
  rw [H _ h, mul_one]

/-- At full degree 2n, the centered derivative has Mahler measure at most n times that
of the original polynomial. -/
theorem mahlerMeasure_centeredDerivative_le {n : ℕ} (hn : 0 < n) {p : ℂ[X]}
    (hp : p.natDegree = 2 * n) :
    (centeredDerivative n p).mahlerMeasure ≤ (n : ℝ) * p.mahlerMeasure := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp; omega
  let q := reflectExteriorRoots p
  have hq : q.natDegree = 2 * n := (reflectExteriorRoots_natDegree hp0).trans hp
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq; omega
  have hqp : q.mahlerMeasure = p.mahlerMeasure := by
    apply le_antisymm
    · exact mahlerMeasure_le_of_eval_norm_le_on_circle hq0 hp0
        (fun z hz ↦ (eval_norm_eq_reflectExteriorRoots_eval_norm p hz).ge)
    · exact mahlerMeasure_le_of_eval_norm_le_on_circle hp0 hq0
        (fun z hz ↦ (eval_norm_eq_reflectExteriorRoots_eval_norm p hz).le)
  have hqroots (w : ℂ) (hw : w ∈ q.roots) : ‖w‖ ≤ 1 := by
    by_contra! H
    exact reflectExteriorRoots_eval_ne_zero hp0 H (isRoot_of_mem_roots hw)
  have hu := centeredDerivative_leadingCoeff hn hp
  have hv := centeredDerivative_leadingCoeff hn hq
  have hu0 : centeredDerivative n p ≠ 0 := by intro h; simp [h] at hu; omega
  have hv0 : centeredDerivative n q ≠ 0 := by intro h; simp [h] at hv; omega
  have hvroots (w : ℂ) (hw : w ∈ (centeredDerivative n q).roots) : ‖w‖ ≤ 1 := by
    by_contra! H
    exact eval_centeredDerivative_ne_zero_of_roots hn hq hqroots H (isRoot_of_mem_roots hw)
  calc
    _ ≤ (centeredDerivative n q).mahlerMeasure :=
      mahlerMeasure_le_of_eval_norm_le_on_circle hu0 hv0
        (fun z hz ↦ norm_eval_centeredDerivative_le_reflected_on_circle hn hp hz)
    _ = _ := by
      rw [mahlerMeasure_eq_norm_leadingCoeff_of_roots hvroots, hv.2, norm_mul, Complex.norm_natCast,
        ← mahlerMeasure_eq_norm_leadingCoeff_of_roots hqroots, hqp]

end CKMA
