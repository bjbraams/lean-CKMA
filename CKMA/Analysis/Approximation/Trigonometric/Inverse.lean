/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Approximation.Trigonometric.Bernstein

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Inverse trigonometric approximation

The inverse estimate bounds the modulus of smoothness by a weighted sum of best approximation
errors. Near-best polynomials at successive halved degrees telescope under a difference operator.
The Bernstein difference bound controls each summand by the errors at the coarser scale.

## Main results

* `CKMA.bestTrigonometricError_antitone`: monotonicity in the allowed degree.
* `CKMA.inverse_trigonometric`: the inverse estimate for continuous periodic functions.
-/

public section

noncomputable section

namespace CKMA
open Finset MeasureTheory Filter
open scoped BigOperators ENNReal Topology

private def weightedErrorSum (r : ℕ) (E : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ range m, ((k : ℝ) + 1) ^ (r - 1) * E k

private lemma weightedErrorSum_nonneg {r m : ℕ} {E : ℕ → ℝ} (hE : ∀ k, 0 ≤ E k) :
    0 ≤ weightedErrorSum r E m := by
  apply sum_nonneg
  intro k hk
  exact mul_nonneg (by positivity) (hE k)

private lemma weightedErrorSum_mono {r : ℕ} {E : ℕ → ℝ} (hE : ∀ k, 0 ≤ E k) :
    Monotone (weightedErrorSum r E) := by
  intro a b hab
  unfold weightedErrorSum
  exact sum_le_sum_of_subset_of_nonneg (range_mono hab) (fun k _ _ ↦ mul_nonneg (by positivity) (hE k))

private lemma halving_block_bound {r n : ℕ} (hr : 0 < r) (hn : 2 ≤ n)
    {E : ℕ → ℝ} (hE : Antitone E) (hE0 : ∀ k, 0 ≤ E k) :
    (n : ℝ) ^ r * E (n / 2) ≤ 6 ^ r *
      ∑ k ∈ Ico (n / 2 / 2 + 1) (n / 2 + 1), ((k : ℝ) + 1) ^ (r - 1) * E k := by
  let m := n / 2
  let l := m / 2
  let B : Finset ℕ := Ico (l + 1) (m + 1)
  have hcard : B.card = m - l := by simp [B, Nat.card_Ico]
  have hsize : n ≤ 6 * B.card := by
    rw [hcard]
    dsimp [l, m]
    omega
  have hkn (k : ℕ) (hk : k ∈ B) : n ≤ 6 * (k + 1) := by
    have := (mem_Ico.mp hk).1
    dsimp [l, m] at this
    omega
  have hkE (k : ℕ) (hk : k ∈ B) : E m ≤ E k := hE (by have := (mem_Ico.mp hk).2; omega)
  have hcount : (n : ℝ) / 6 ≤ B.card := by
    have h : (n : ℝ) ≤ 6 * (B.card : ℝ) := by exact_mod_cast hsize
    linarith
  have hterm (k : ℕ) (hk : k ∈ B) :
      ((n : ℝ) / 6) ^ (r - 1) * E m ≤ ((k : ℝ) + 1) ^ (r - 1) * E k := by
    have h : (n : ℝ) ≤ 6 * ((k : ℝ) + 1) := by exact_mod_cast hkn k hk
    have : (n : ℝ) / 6 ≤ (k : ℝ) + 1 := by linarith
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) this _) (hkE k hk) (hE0 _) (by positivity)
  change (n : ℝ) ^ r * E m ≤ (6 : ℝ) ^ r * ∑ k ∈ B, ((k : ℝ) + 1) ^ (r - 1) * E k
  calc
    _ = (6 : ℝ) ^ r * ((n : ℝ) / 6) ^ r * E m := by
      rw [← mul_pow]
      ring_nf
    _ = (6 : ℝ) ^ r * ((n : ℝ) / 6 *
          (((n : ℝ) / 6) ^ (r - 1) * E m)) := by
      rw [show r = r - 1 + 1 by omega, pow_succ]
      simp only [Nat.add_sub_cancel]
      ring
    _ ≤ (6 : ℝ) ^ r * ((B.card : ℝ) * (((n : ℝ) / 6) ^ (r - 1) * E m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcount
        (mul_nonneg (by positivity) (hE0 m))) (by positivity)
    _ = (6 : ℝ) ^ r * ∑ k ∈ B, (((n : ℝ) / 6) ^ (r - 1) * E m) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)

private lemma power_mul_error_le_weightedErrorSum {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    {E : ℕ → ℝ} (hE : Antitone E) (hE0 : ∀ k, 0 ≤ E k) :
    (n : ℝ) ^ r * E n ≤ 6 ^ r * weightedErrorSum r E (n + 1) := by
  by_cases hn' : 2 ≤ n
  · have hblock := halving_block_bound hr hn' hE hE0
    refine (mul_le_mul_of_nonneg_left (hE (Nat.div_le_self n 2)) (by positivity)).trans
      (hblock.trans ?_)
    unfold weightedErrorSum
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact mem_range.mpr (by
        have := (mem_Ico.mp hk).2
        have := Nat.div_le_self n 2
        omega)
    · exact fun k _ _ ↦ mul_nonneg (by positivity) (hE0 k)
  · have hn1 : n = 1 := by omega
    subst n
    have hterm : E 1 ≤ weightedErrorSum r E 2 := by
      unfold weightedErrorSum
      rw [sum_range_succ]
      simpa only [Nat.cast_one, ← one_add_one_eq_two] using
        calc
          E 1 ≤ ((1 : ℝ) + 1) ^ (r - 1) * E 1 := by
            exact le_mul_of_one_le_left (hE0 _) (one_le_pow₀ (by norm_num))
          _ ≤ (∑ k ∈ range 1, ((k : ℝ) + 1) ^ (r - 1) * E k) +
              ((1 : ℝ) + 1) ^ (r - 1) * E 1 := le_add_of_nonneg_left (sum_nonneg fun k _ ↦
                mul_nonneg (by positivity) (hE0 k))
    simp only [Nat.cast_one, one_pow, one_mul]
    exact hterm.trans (le_mul_of_one_le_left (weightedErrorSum_nonneg hE0)
      (one_le_pow₀ (by norm_num)))

private lemma halving_summation {r : ℕ} (hr : 0 < r) {U E : ℕ → ℝ}
    (hE : Antitone E) (hE0 : ∀ k, 0 ≤ E k) (hU0 : U 0 ≤ 0) {A : ℝ} (hA : 0 ≤ A)
    (hU : ∀ n : ℕ, 0 < n → U n ≤ U (n / 2) + A * (n : ℝ) ^ r * E (n / 2))
    (n : ℕ) : U n ≤ A * 6 ^ r * weightedErrorSum r E (n / 2 + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · let m := n / 2
      let l := m / 2
      have hm : m < n := Nat.div_lt_self (by omega) (by norm_num)
      have hl : l ≤ m := Nat.div_le_self _ _
      have hB := halving_block_bound hr hn hE hE0
      calc
        U n ≤ U m + A * (n : ℝ) ^ r * E m := hU n (by omega)
        _ ≤ A * 6 ^ r * weightedErrorSum r E (l + 1) + A *
            (6 ^ r * ∑ k ∈ Ico (l + 1) (m + 1), ((k : ℝ) + 1) ^ (r - 1) * E k) := by
          rw [mul_assoc A]
          exact add_le_add (ih m hm) (mul_le_mul_of_nonneg_left hB hA)
        _ = _ := by
          rw [← mul_assoc A, ← mul_add]
          unfold weightedErrorSum
          rw [sum_range_add_sum_Ico _ (by omega : l + 1 ≤ m + 1)]
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · exact hU0.trans (mul_nonneg (by positivity) (weightedErrorSum_nonneg hE0))
      · have h := hU 1 Nat.one_pos
        norm_num at h
        have h1 : weightedErrorSum r E 1 = E 0 := by simp [weightedErrorSum]
        simp only [show 1 / 2 = 0 by decide, zero_add, h1]
        calc
          U 1 ≤ A * E 0 := h.trans (by linarith)
          _ ≤ A * 6 ^ r * E 0 := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hE0 _)
              (one_le_pow₀ (by norm_num))) hA

private def restrictFrequencies (m : ℕ) (a : ℤ → ℂ) (k : ℤ) : ℂ :=
  if k ∈ Icc (-(m : ℤ)) m then a k else 0

private lemma trigonometricPolynomial_restrictFrequencies {m n : ℕ} (hmn : m ≤ n) (a : ℤ → ℂ) :
    trigonometricPolynomial n (restrictFrequencies m a) = trigonometricPolynomial m a := by
  funext x
  have hsubset : Icc (-(m : ℤ)) m ⊆ Icc (-(n : ℤ)) n := by
    intro k hk
    have := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  simp only [trigonometricPolynomial]
  calc
    _ = ∑ k ∈ Icc (-(m : ℤ)) m, restrictFrequencies m a k * Complex.exp (Complex.I * k * x) :=
      (sum_subset hsubset (fun k _ hk ↦ by simp [restrictFrequencies, hk])).symm
    _ = _ := sum_congr rfl fun k hk ↦ by simp [restrictFrequencies, hk]

/-- Best approximation errors decrease with the allowed trigonometric degree. -/
theorem bestTrigonometricError_antitone (f : ℝ → ℂ) (p : ℝ≥0∞) :
    Antitone (fun n ↦ bestTrigonometricError f n p) := by
  intro m n hmn
  change bestTrigonometricError f n p ≤ bestTrigonometricError f m p
  rw [bestTrigonometricError_def f m p]
  apply le_iInf
  intro a
  exact (bestTrigonometricError_le f n p (restrictFrequencies m a)).trans_eq (by
    rw [trigonometricPolynomial_restrictFrequencies hmn])

private lemma trigonometricPolynomial_sub {m n : ℕ} (hmn : m ≤ n) (a b : ℤ → ℂ) :
    trigonometricPolynomial n a - trigonometricPolynomial m b =
      trigonometricPolynomial n (a - restrictFrequencies m b) := by
  rw [← trigonometricPolynomial_restrictFrequencies hmn b]
  funext x
  simp only [Pi.sub_apply, trigonometricPolynomial, ← sum_sub_distrib, sub_mul]

private lemma trigonometricPolynomial_zero_coeff (n : ℕ) : trigonometricPolynomial n 0 = 0 := by
  funext x
  simp [trigonometricPolynomial]

private lemma bestTrigonometricError_ne_top {f : ℝ → ℂ} (hf : Continuous f) (n : ℕ) (p : ℝ≥0∞) :
    bestTrigonometricError f n p ≠ ∞ :=
  ne_top_of_le_ne_top (memLp_trigonometricPeriod hf p).eLpNorm_ne_top (by
    simpa [trigonometricPolynomial_zero_coeff] using bestTrigonometricError_le f n p 0)

private def periodNorm (p : ℝ≥0∞) (f : ℝ → ℂ) : ℝ :=
  (eLpNorm f p trigonometricPeriodMeasure).toReal

private lemma periodNorm_nonneg (p : ℝ≥0∞) (f : ℝ → ℂ) : 0 ≤ periodNorm p f :=
  ENNReal.toReal_nonneg

private lemma periodNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    periodNorm p (f + g) ≤ periodNorm p f + periodNorm p g := by
  unfold periodNorm
  have h₁ := (memLp_trigonometricPeriod hf p).eLpNorm_ne_top
  have h₂ := (memLp_trigonometricPeriod hg p).eLpNorm_ne_top
  rw [← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) (eLpNorm_add_le hp)

private lemma periodNorm_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    periodNorm p (f - g) ≤ periodNorm p f + periodNorm p g := by
  unfold periodNorm
  have h₁ := (memLp_trigonometricPeriod hf p).eLpNorm_ne_top
  have h₂ := (memLp_trigonometricPeriod hg p).eLpNorm_ne_top
  rw [← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) (eLpNorm_sub_le hp)

private lemma iterate_translationDifference_add (h : ℝ) (r : ℕ) (f g : ℝ → ℂ) :
    ((translationDifference h)^[r]) (f + g) =
      ((translationDifference h)^[r]) f + ((translationDifference h)^[r]) g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply', ih]
    funext x
    simp only [translationDifference_apply, Pi.add_apply]
    abel

private lemma periodNorm_iterate_translationDifference_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℝ → ℂ} (hf : Continuous f) (hfper : Function.Periodic f (2 * Real.pi))
    (h : ℝ) (r : ℕ) :
    periodNorm p (((translationDifference h)^[r]) f) ≤ 2 ^ r * periodNorm p f := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    let g := ((translationDifference h)^[r]) f
    have hg : Continuous g := continuous_iterate_translationDifference hf h r
    have hgper : Function.Periodic g (2 * Real.pi) :=
      periodic_iterate_translationDifference hfper h r
    calc
      periodNorm p (translationDifference h g) ≤
          periodNorm p (fun x ↦ g (x + h)) + periodNorm p g :=
        periodNorm_sub_le hp (hg.comp (continuous_id.add continuous_const)) hg
      _ = 2 * periodNorm p g := by
        unfold periodNorm
        rw [eLpNorm_periodic_add g hg hgper h p, two_mul]
      _ ≤ _ := by
        rw [pow_succ, mul_comm ((2 : ℝ) ^ r), mul_assoc]
        exact mul_le_mul_of_nonneg_left ih (by positivity)

private lemma periodNorm_iterate_translationDifference_poly_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    (n r : ℕ) (a : ℤ → ℂ) {h t : ℝ} (ht : |h| ≤ t) :
    periodNorm p (((translationDifference h)^[r]) (trigonometricPolynomial n a)) ≤
      t ^ r * (n : ℝ) ^ r * periodNorm p (trigonometricPolynomial n a) := by
  have hP := (memLp_trigonometricPeriod (continuous_trigonometricPolynomial n a) p).eLpNorm_ne_top
  have hR : (ENNReal.ofReal |h| * (n : ℝ≥0∞)) ^ r *
      eLpNorm (trigonometricPolynomial n a) p trigonometricPeriodMeasure ≠ ∞ := by
    finiteness [hP]
  have hle := ENNReal.toReal_mono hR
    (eLpNorm_iterate_translationDifference_trigonometricPolynomial n r a h hp)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (abs_nonneg h),
    ENNReal.toReal_natCast, mul_pow] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg h) ht _) (by positivity))
    (periodNorm_nonneg _ _))

private lemma exists_near_best_trigonometricPolynomial (f : ℝ → ℂ) (hf : Continuous f)
    (p : ℝ≥0∞) (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∃ a : ℤ → ℂ, periodNorm p (f - trigonometricPolynomial n a) ≤
      (bestTrigonometricError f n p).toReal + ε := by
  have hfin := bestTrigonometricError_ne_top hf n p
  have hLt : bestTrigonometricError f n p <
      ENNReal.ofReal ((bestTrigonometricError f n p).toReal + ε) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  rw [bestTrigonometricError_def] at hLt
  obtain ⟨a, ha⟩ := iInf_lt_iff.mp hLt
  exact ⟨a, (ENNReal.toReal_mono ENNReal.ofReal_ne_top ha.le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))⟩


set_option maxHeartbeats 600000 in
private lemma approximate_inverse_trigonometric {r : ℕ} (hr : 0 < r)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → ℂ} (hf : Continuous f)
    (hfper : Function.Periodic f (2 * Real.pi)) {n : ℕ} (hn : 0 < n) {h : ℝ}
    (hh : |h| ≤ (n : ℝ)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    periodNorm p (((translationDifference h)^[r]) f) ≤
      ((2 : ℝ) ^ r + 2) * 6 ^ r * ((n : ℝ)⁻¹) ^ r *
        weightedErrorSum r (fun k ↦ (bestTrigonometricError f k p).toReal + ε) (n + 1) := by
  let E (k : ℕ) := (bestTrigonometricError f k p).toReal + ε
  have hE : Antitone E := by
    intro i j hij
    exact add_le_add (ENNReal.toReal_mono (bestTrigonometricError_ne_top hf i p)
      (bestTrigonometricError_antitone f p hij)) le_rfl
  have hE0 (k : ℕ) : 0 ≤ E k := add_nonneg ENNReal.toReal_nonneg hε.le
  choose a ha using exists_near_best_trigonometricPolynomial f hf p ε hε
  let P (k : ℕ) := trigonometricPolynomial k (a k)
  have hP (k : ℕ) : Continuous (P k) := continuous_trigonometricPolynomial k (a k)
  let t : ℝ := (n : ℝ)⁻¹
  have ht : 0 ≤ t := (abs_nonneg h).trans hh
  let Δ := (translationDifference h)^[r]
  let U (k : ℕ) := periodNorm p (Δ (P k))
  have hU0 : U 0 ≤ 0 := by
    have H := periodNorm_iterate_translationDifference_poly_le hp 0 r (a 0) hh
    simpa [U, Δ, P, zero_pow hr.ne'] using H
  have hU (j : ℕ) (hj : 0 < j) : U j ≤ U (j / 2) + (2 * t ^ r) * (j : ℝ) ^ r * E (j / 2) := by
    let m := j / 2
    have hm : m ≤ j := Nat.div_le_self _ _
    have hdiff : P j - P m = trigonometricPolynomial j (a j - restrictFrequencies m (a m)) :=
      trigonometricPolynomial_sub hm _ _
    have hdiffNorm : periodNorm p (P j - P m) ≤ 2 * E m := by
      rw [show P j - P m = (f - P m) - (f - P j) by abel, two_mul]
      exact (periodNorm_sub_le hp (hf.sub (hP m)) (hf.sub (hP j))).trans
        (add_le_add (ha m) ((ha j).trans (hE hm)))
    have hstep : periodNorm p (Δ (P j - P m)) ≤
        t ^ r * (j : ℝ) ^ r * periodNorm p (P j - P m) := by
      rw [hdiff]
      exact periodNorm_iterate_translationDifference_poly_le hp _ _ _ hh
    calc
      U j = periodNorm p (Δ (P j - P m) + Δ (P m)) := by
        change periodNorm p (Δ (P j)) = _
        rw [← iterate_translationDifference_add h r, sub_add_cancel]
      _ ≤ periodNorm p (Δ (P j - P m)) + U m :=
        periodNorm_add_le hp (continuous_iterate_translationDifference ((hP j).sub (hP m)) h r)
          (continuous_iterate_translationDifference (hP m) h r)
      _ ≤ t ^ r * (j : ℝ) ^ r * (2 * E m) + U m :=
        add_le_add (hstep.trans (mul_le_mul_of_nonneg_left hdiffNorm (by positivity))) le_rfl
      _ = U m + (2 * t ^ r) * (j : ℝ) ^ r * E m := by ring
  let S := weightedErrorSum r E (n + 1)
  have hS (i : ℕ) (hi : i ≤ n + 1) : weightedErrorSum r E i ≤ S :=
    weightedErrorSum_mono hE0 hi
  have hUF : U n ≤ (2 * t ^ r) * 6 ^ r * S :=
    (halving_summation hr hE hE0 hU0 (by positivity) hU n).trans
      (mul_le_mul_of_nonneg_left (hS _ (Nat.succ_le_succ (Nat.div_le_self _ _))) (by positivity))
  have hEbound : E n ≤ t ^ r * (6 ^ r * S) := by
    have H := mul_le_mul_of_nonneg_left (power_mul_error_le_weightedErrorSum hr hn hE hE0)
      (show 0 ≤ t ^ r by positivity)
    have htid : t ^ r * (n : ℝ) ^ r = 1 := by
      rw [← mul_pow, show t * (n : ℝ) = 1 from inv_mul_cancel₀ (by exact_mod_cast hn.ne'),
        one_pow]
    simpa only [← mul_assoc, htid, one_mul] using H
  have hPper : Function.Periodic (f - P n) (2 * Real.pi) := by
    intro x
    simp only [Pi.sub_apply, hfper x, periodic_trigonometricPolynomial n (a n) x, P]
  have htail : periodNorm p (Δ (f - P n)) ≤ (2 : ℝ) ^ r * E n :=
    (periodNorm_iterate_translationDifference_le hp (hf.sub (hP n)) hPper h r).trans
      (mul_le_mul_of_nonneg_left (ha n) (by positivity))
  calc
    _ = periodNorm p (Δ (f - P n) + Δ (P n)) := by
      rw [← iterate_translationDifference_add h r, sub_add_cancel]
    _ ≤ periodNorm p (Δ (f - P n)) + U n :=
      periodNorm_add_le hp (continuous_iterate_translationDifference (hf.sub (hP n)) h r)
        (continuous_iterate_translationDifference (hP n) h r)
    _ ≤ (2 : ℝ) ^ r * (t ^ r * (6 ^ r * S)) + (2 * t ^ r) * 6 ^ r * S :=
      add_le_add (htail.trans (mul_le_mul_of_nonneg_left hEbound (by positivity))) hUF
    _ = _ := by ring

/-- **47.21**: the inverse trigonometric estimate on continuous periodic functions. -/
theorem inverse_trigonometric (r : ℕ) (hr : 0 < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (p : ℝ≥0∞), 1 ≤ p →
      ∀ (f : ℝ → ℂ), Continuous f → Function.Periodic f (2 * Real.pi) →
      ∀ n : ℕ, 0 < n → periodicSmoothnessModulus r f (n : ℝ)⁻¹ p ≤
        C * ENNReal.ofReal ((n : ℝ)⁻¹ ^ r) *
          ∑ k ∈ Finset.range (n + 1), (k + 1 : ℝ≥0∞) ^ (r - 1) *
            bestTrigonometricError f k p := by
  let C : ℝ := ((2 : ℝ) ^ r + 2) * 6 ^ r
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, ?_⟩
  intro p hp f hf hfper n hn
  rw [periodicSmoothnessModulus_def]
  apply iSup_le
  intro h
  apply iSup_le
  intro hh
  let E (k : ℕ) := (bestTrigonometricError f k p).toReal
  let G (ε : ℝ) : ℝ := C * ((n : ℝ)⁻¹) ^ r *
    weightedErrorSum r (fun k ↦ E k + ε) (n + 1)
  have hG : Continuous G := by unfold G weightedErrorSum; fun_prop
  have hlim : Tendsto G (𝓝[Set.Ioi 0] 0) (𝓝 (G 0)) := hG.continuousAt.continuousWithinAt
  have hpos : ∀ᶠ ε : ℝ in 𝓝[Set.Ioi 0] 0, ε ∈ Set.Ioi 0 := self_mem_nhdsWithin
  have H := ge_of_tendsto hlim (hpos.mono fun ε hε ↦
    approximate_inverse_trigonometric hr hp hf hfper hn hh (Set.mem_Ioi.mp hε))
  have H' : periodNorm p (((translationDifference h)^[r]) f) ≤
      C * ((n : ℝ)⁻¹) ^ r * weightedErrorSum r E (n + 1) := by
    simpa only [G, add_zero] using H
  have hEfin (k : ℕ) := bestTrigonometricError_ne_top hf k p
  have hs : (∑ k ∈ range (n + 1), (k + 1 : ℝ≥0∞) ^ (r - 1) *
      bestTrigonometricError f k p) ≠ ∞ := by
    apply ENNReal.sum_ne_top.mpr
    intro k hk
    finiteness [hEfin k]
  have htfin : (ENNReal.ofReal C * ENNReal.ofReal ((n : ℝ)⁻¹ ^ r) *
      ∑ k ∈ range (n + 1), (k + 1 : ℝ≥0∞) ^ (r - 1) *
        bestTrigonometricError f k p) ≠ ∞ := by finiteness [hs]
  apply (ENNReal.toReal_le_toReal
    (memLp_trigonometricPeriod (continuous_iterate_translationDifference hf h r) p).eLpNorm_ne_top
    htfin).mp
  change periodNorm p (((translationDifference h)^[r]) f) ≤ _
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ENNReal.toReal_ofReal (by positivity)]
  convert H' using 2
  rw [ENNReal.toReal_sum (fun k _ ↦ by finiteness [hEfin k])]
  unfold weightedErrorSum E
  apply sum_congr rfl
  intro k hk
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_add]


end CKMA
