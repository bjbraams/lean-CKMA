/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Approximation.Polynomial.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Rational approximation of absolute value

The upper bound uses Newman's rational function obtained from a polynomial with
positive factors. Each geometrically spaced node is repeated as many times as
there are nodes, giving a polynomial degree quadratic in the number of nodes.
Near any argument above the smallest node, one repeated factor gives an
exponentially small ratio.

For the lower bound symmetrize an admissible rational approximation `r`.
The quotient `(r(x) - x) / (r(x) + x)` is the ratio of one polynomial at `x` and
`-x`. Factorization over the complex numbers and a scale-invariant integrable
envelope bound its logarithmic integral by the degree. Uniform approximation
forces the same integral to have magnitude at least the square of the
logarithm of the error.

## Main definitions

* `CKMA.rationalOnApproximationInterval`: a real rational function without poles on `[-1,1]`.
* `CKMA.bestRationalError`: best uniform rational approximation error at a degree bound.

## Main result

* `CKMA.newman_rational_approximation`: the two-sided root-exponential rate for absolute value.
-/

public section

noncomputable section

namespace CKMA

open Filter MeasureTheory Polynomial Real Set
open scoped BigOperators

/-- A rational function on the interval whose denominator has no interval zeros. -/
@[expose]
def rationalOnApproximationInterval (p q : ℝ[X])
    (hq : ∀ x : Set.Icc (-1 : ℝ) 1, q.eval x.1 ≠ 0) : ApproximationIntervalMap :=
  ⟨fun x ↦ p.eval x.1 / q.eval x.1,
    (p.continuous.comp continuous_subtype_val).div
      (q.continuous.comp continuous_subtype_val) hq⟩

/-- Best type-`(n,n)` rational approximation error, with poles excluded from the interval. -/
@[expose]
def bestRationalError (f : ApproximationIntervalMap) (n : ℕ) : ℝ :=
  sInf {r | ∃ (p q : ℝ[X]) (hq : ∀ x : Set.Icc (-1 : ℝ) 1, q.eval x.1 ≠ 0),
    p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ r = ‖f - rationalOnApproximationInterval p q hq‖}

/-- Evaluation of a rational function on the interval. -/
@[simp]
lemma rationalOnApproximationInterval_apply (p q : ℝ[X])
    (hq : ∀ x : Set.Icc (-1 : ℝ) 1, q.eval x.1 ≠ 0) (x : Set.Icc (-1 : ℝ) 1) :
    rationalOnApproximationInterval p q hq x = p.eval x.1 / q.eval x.1 :=
  rfl

/-- The best rational error is the infimum of the residual norms over pole-free rational
functions of type `(n, n)`. -/
lemma bestRationalError_def (f : ApproximationIntervalMap) (n : ℕ) :
    bestRationalError f n =
      sInf {r | ∃ (p q : ℝ[X]) (hq : ∀ x : Set.Icc (-1 : ℝ) 1, q.eval x.1 ≠ 0),
        p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ r = ‖f - rationalOnApproximationInterval p q hq‖} :=
  rfl

section UpperBound

/-- A positive node in Newman's geometric grid. -/
private def newmanNode (i : ℕ) : ℝ := exp (-(i : ℝ))

/-- The product of linear factors over the geometric grid. -/
private def newmanBase (k : ℕ) : ℝ[X] :=
  ∏ i ∈ Finset.range k, (X + C (newmanNode i))

/-- The product with each geometric node repeated according to the grid size. -/
private def newmanProd (k : ℕ) : ℝ[X] := (newmanBase k) ^ k

/-- The numerator of Newman's even rational approximant. -/
private def newmanNumerator (k : ℕ) : ℝ[X] :=
  X * (newmanProd k - (newmanProd k).comp (-X))

/-- The denominator of Newman's even rational approximant. -/
private def newmanDenominator (k : ℕ) : ℝ[X] :=
  newmanProd k + (newmanProd k).comp (-X)

/-- Evaluation of the repeated product at a real argument. -/
private theorem newmanProd_eval (k : ℕ) (x : ℝ) :
    (newmanProd k).eval x = (∏ i ∈ Finset.range k, (x + newmanNode i)) ^ k := by
  simp only [newmanProd, newmanBase, eval_pow, eval_prod, eval_add, eval_X, eval_C]

/-- The repeated product is positive on the nonnegative axis. -/
private theorem newmanProd_pos (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < (newmanProd k).eval x := by
  rw [newmanProd_eval]
  exact pow_pos (Finset.prod_pos fun i _ ↦ add_pos_of_nonneg_of_pos hx (exp_pos _)) _

/-- The degree of the repeated product is at most the square of the grid size. -/
private theorem newmanProd_natDegree_le (k : ℕ) : (newmanProd k).natDegree ≤ k ^ 2 := by
  have hb : (newmanBase k).natDegree ≤ k := by
    refine (natDegree_prod_le (Finset.range k) _).trans ?_
    simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact le_rfl
  calc
    _ ≤ k * (newmanBase k).natDegree := natDegree_pow_le
    _ ≤ _ := by
      rw [pow_two]
      exact Nat.mul_le_mul_left _ hb

/-- Reflection does not increase the degree of the repeated product. -/
private theorem newmanProd_comp_neg_natDegree_le (k : ℕ) :
    ((newmanProd k).comp (-X)).natDegree ≤ k ^ 2 := by
  refine natDegree_comp_le.trans ?_
  simpa only [natDegree_neg, natDegree_X, mul_one] using newmanProd_natDegree_le k

/-- The numerator degree is bounded by the degree of the product plus one. -/
private theorem newmanNumerator_natDegree_le (k : ℕ) :
    (newmanNumerator k).natDegree ≤ k ^ 2 + 1 := by
  unfold newmanNumerator
  apply natDegree_mul_le.trans
  rw [natDegree_X, add_comm]
  exact Nat.add_le_add_right ((natDegree_sub_le _ _).trans
    (max_le (newmanProd_natDegree_le k) (newmanProd_comp_neg_natDegree_le k))) _

/-- The denominator degree is bounded by the degree of the product. -/
private theorem newmanDenominator_natDegree_le (k : ℕ) :
    (newmanDenominator k).natDegree ≤ k ^ 2 :=
  (natDegree_add_le (newmanProd k) _).trans
    (max_le (newmanProd_natDegree_le k) (newmanProd_comp_neg_natDegree_le k))

/-- Evaluation of the numerator in terms of the two reflected products. -/
private theorem newmanNumerator_eval (k : ℕ) (x : ℝ) :
    (newmanNumerator k).eval x = x * ((newmanProd k).eval x - (newmanProd k).eval (-x)) := by
  simp only [newmanNumerator, eval_mul, eval_X, eval_sub, eval_comp, eval_neg]

/-- Evaluation of the denominator in terms of the two reflected products. -/
private theorem newmanDenominator_eval (k : ℕ) (x : ℝ) :
    (newmanDenominator k).eval x = (newmanProd k).eval x + (newmanProd k).eval (-x) := by
  simp only [newmanDenominator, eval_add, eval_comp, eval_neg, eval_X]

/-- The numerator is even. -/
private theorem newmanNumerator_eval_neg (k : ℕ) (x : ℝ) :
    (newmanNumerator k).eval (-x) = (newmanNumerator k).eval x := by
  rw [newmanNumerator_eval, newmanNumerator_eval, neg_neg]
  ring

/-- The denominator is even. -/
private theorem newmanDenominator_eval_neg (k : ℕ) (x : ℝ) :
    (newmanDenominator k).eval (-x) = (newmanDenominator k).eval x := by
  rw [newmanDenominator_eval, newmanDenominator_eval, neg_neg, add_comm]

/-- The absolute ratio of one linear factor at opposite real arguments. -/
private def newmanFactor (i : ℕ) (x : ℝ) : ℝ := |(newmanNode i - x) / (x + newmanNode i)|

/-- At a nonnegative argument each factor ratio is at most one. -/
private theorem newmanFactor_le_one (i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    newmanFactor i x ≤ 1 := by
  have ha : 0 < newmanNode i := exp_pos _
  have hd : 0 < x + newmanNode i := add_pos_of_nonneg_of_pos hx ha
  rw [newmanFactor, abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- At a positive argument each factor ratio is strictly below one. -/
private theorem newmanFactor_lt_one (i : ℕ) {x : ℝ} (hx : 0 < x) :
    newmanFactor i x < 1 := by
  have ha : 0 < newmanNode i := exp_pos _
  have hd : 0 < x + newmanNode i := by positivity
  rw [newmanFactor, abs_div, abs_of_pos hd, div_lt_iff₀ hd, one_mul, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- A single repeated node bounds the reflected product ratio from above. -/
private theorem newmanProd_ratio_le_factor {k i : ℕ} (hi : i ∈ Finset.range k)
    {x : ℝ} (hx : 0 ≤ x) :
    |(newmanProd k).eval (-x) / (newmanProd k).eval x| ≤ newmanFactor i x ^ k := by
  rw [newmanProd_eval, newmanProd_eval, ← div_pow, abs_pow, ← Finset.prod_div_distrib,
    Finset.abs_prod]
  simp only [neg_add_eq_sub]
  apply pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) _ k
  simpa only [Finset.prod_singleton, newmanFactor] using
    Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.singleton_subset_iff.mpr hi)
      (fun j _ ↦ abs_nonneg ((newmanNode j - x) / (x + newmanNode j)))
      (fun j _ _ ↦ newmanFactor_le_one j hx)

/-- Newman's denominator is positive on the real axis for a nonempty grid. -/
private theorem newmanDenominator_pos {k : ℕ} (hk : 0 < k) (x : ℝ) :
    0 < (newmanDenominator k).eval x := by
  suffices h : ∀ y : ℝ, 0 ≤ y → 0 < (newmanDenominator k).eval y by
    by_cases hx : 0 ≤ x
    · exact h x hx
    · rw [← newmanDenominator_eval_neg]
      exact h (-x) (neg_nonneg.mpr (le_of_not_ge hx))
  intro y hy
  rcases hy.eq_or_lt with he | hpos
  · subst y
    simpa only [newmanDenominator_eval, neg_zero] using
      add_pos (newmanProd_pos k le_rfl) (newmanProd_pos k le_rfl)
  · have hA := newmanProd_pos k hpos.le
    have hu := newmanProd_ratio_le_factor (i := 0) (Finset.mem_range.mpr hk) hpos.le
    have hv := pow_lt_one₀ (abs_nonneg _) (newmanFactor_lt_one 0 hpos) hk.ne'
    rw [abs_div, abs_of_pos hA] at hu
    have hb := (div_lt_iff₀ hA).mp (hu.trans_lt hv)
    rw [newmanDenominator_eval]
    linarith [neg_le_abs ((newmanProd k).eval (-y))]

/-- For nonnegative arguments the error is expressed by the reflected product. -/
private theorem newman_eval_error {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    abs (|x| - (newmanNumerator k).eval x / (newmanDenominator k).eval x) =
      2 * x * |(newmanProd k).eval (-x)| / (newmanDenominator k).eval x := by
  have hD := newmanDenominator_pos hk x
  have he : x - (newmanNumerator k).eval x / (newmanDenominator k).eval x =
      2 * x * (newmanProd k).eval (-x) / (newmanDenominator k).eval x := by
    apply (eq_div_iff hD.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hD.ne', newmanNumerator_eval, newmanDenominator_eval]
    ring
  rw [abs_of_nonneg hx, he, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * x),
    abs_of_pos hD]

/-- Below the smallest node, the error is at most twice that node. -/
private theorem newman_eval_error_small {k : ℕ} (hk : 0 < k) {x : ℝ}
    (hx : 0 ≤ x) (hsmall : x ≤ newmanNode (k - 1)) :
    abs (|x| - (newmanNumerator k).eval x / (newmanDenominator k).eval x) ≤
      2 * exp 1 * exp (-(k : ℝ)) := by
  have hP : 0 ≤ (newmanProd k).eval (-x) := by
    rw [newmanProd_eval]
    refine pow_nonneg (Finset.prod_nonneg fun i hi ↦ ?_) _
    have hik : i ≤ k - 1 := by
      have := Finset.mem_range.mp hi
      omega
    have he : newmanNode (k - 1) ≤ newmanNode i :=
      exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hik))
    linarith [hsmall.trans he]
  have hD := newmanDenominator_pos hk x
  rw [newman_eval_error hk hx, abs_of_nonneg hP]
  calc
    _ ≤ 2 * x := by
      apply (div_le_iff₀ hD).2
      rw [newmanDenominator_eval]
      nlinarith [mul_nonneg hx (newmanProd_pos k hx).le]
    _ ≤ 2 * newmanNode (k - 1) := by linarith
    _ = _ := by
      rw [newmanNode, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, mul_assoc,
        ← Real.exp_add]
      congr 2
      ring

/-- Above the smallest node, some node is within a factor of three. -/
private theorem exists_newmanNode_close {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 < x)
    (hx1 : x ≤ 1) (hxk : newmanNode (k - 1) ≤ x) :
    ∃ i ∈ Finset.range k, x ≤ newmanNode i ∧ newmanNode i ≤ 3 * x := by
  let s := -log x
  have hs : 0 ≤ s := neg_nonneg.mpr (log_nonpos hx.le hx1)
  have hsk : s ≤ ((k - 1 : ℕ) : ℝ) := calc
    s ≤ -log (newmanNode (k - 1)) := neg_le_neg (log_le_log (exp_pos _) hxk)
    _ = _ := by simp only [newmanNode, log_exp, neg_neg]
  let i := ⌊s⌋₊
  have hiLo : (i : ℝ) ≤ s := Nat.floor_le hs
  have hiHi : s < (i : ℝ) + 1 := Nat.lt_floor_add_one s
  have hi : i < k := by
    have hi' : i ≤ k - 1 := by exact_mod_cast hiLo.trans hsk
    omega
  refine ⟨i, Finset.mem_range.mpr hi, ?_, ?_⟩
  · calc
      x = exp (log x) := (exp_log hx).symm
      _ ≤ _ := exp_le_exp.mpr (by dsimp only [s] at hiLo; linarith)
  · calc
      newmanNode i ≤ exp (1 + log x) := by
        apply exp_le_exp.mpr
        dsimp only [s] at hiHi
        linarith
      _ ≤ 3 * x := by
        rw [exp_add, exp_log hx]
        exact mul_le_mul_of_nonneg_right exp_one_lt_three.le hx.le

/-- Above the smallest node, the repeated factor gives geometric error decay. -/
private theorem newman_eval_error_large {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 < x)
    (hxk : newmanNode (k - 1) ≤ x) (hx1 : x ≤ 1) :
    abs (|x| - (newmanNumerator k).eval x / (newmanDenominator k).eval x) ≤
      4 * (1 / 2 : ℝ) ^ k := by
  obtain ⟨i, hi, hix, hxi⟩ := exists_newmanNode_close hk hx hx1 hxk
  have hFactor : newmanFactor i x ≤ 1 / 2 := by
    have hd : 0 < x + newmanNode i := add_pos_of_pos_of_nonneg hx (exp_pos _).le
    rw [newmanFactor, abs_div, abs_of_pos hd, abs_of_nonneg (sub_nonneg.mpr hix), div_le_iff₀ hd]
    linarith
  let A := (newmanProd k).eval x
  let B := (newmanProd k).eval (-x)
  have hA : 0 < A := newmanProd_pos k hx.le
  have hRatio : |B| / A ≤ (1 / 2 : ℝ) ^ k := by
    have h := (newmanProd_ratio_le_factor hi hx.le).trans
      (pow_le_pow_left₀ (abs_nonneg _) hFactor k)
    have hp : 0 < (newmanProd k).eval x := hA
    simpa only [abs_div, abs_of_pos hp, A, B] using h
  have hBound : |B| ≤ (1 / 2 : ℝ) ^ k * A := (div_le_iff₀ hA).mp hRatio
  have hhalf : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hD : A / 2 ≤ (newmanDenominator k).eval x := by
    rw [newmanDenominator_eval]
    have hB : |B| ≤ A / 2 := hBound.trans (by
      have h := mul_le_mul_of_nonneg_right hhalf hA.le
      linarith)
    linarith [neg_le_abs B]
  rw [newman_eval_error hk hx.le]
  calc
    _ ≤ (2 * |B|) / (newmanDenominator k).eval x := by
      apply div_le_div_of_nonneg_right _ (newmanDenominator_pos hk x).le
      nlinarith [mul_le_mul_of_nonneg_right hx1 (abs_nonneg B)]
    _ ≤ (2 * |B|) / (A / 2) :=
      div_le_div_of_nonneg_left (by positivity) (half_pos hA) hD
    _ ≤ _ := by
      apply (div_le_iff₀ (half_pos hA)).2
      linarith [mul_le_mul_of_nonneg_left hBound (by norm_num : (0 : ℝ) ≤ 2)]

/-- Express the geometric decay factor as a real exponential. -/
private theorem newman_half_pow (k : ℕ) :
    (1 / 2 : ℝ) ^ k = exp (-(log 2) * (k : ℝ)) := by
  rw [mul_comm, exp_nat_mul, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2), one_div]

/-- The rational approximant has uniform geometric error decay in the grid size. -/
private theorem newman_eval_error_le {k : ℕ} (hk : 0 < k) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    abs (|x| - (newmanNumerator k).eval x / (newmanDenominator k).eval x) ≤
      6 * (1 / 2 : ℝ) ^ k := by
  suffices h : ∀ y ∈ Icc (0 : ℝ) 1,
      abs (|y| - (newmanNumerator k).eval y / (newmanDenominator k).eval y) ≤
        6 * (1 / 2 : ℝ) ^ k by
    by_cases hpos : 0 ≤ x
    · exact h x ⟨hpos, hx.2⟩
    · simpa only [newmanNumerator_eval_neg, newmanDenominator_eval_neg, abs_neg] using
        h (-x) ⟨neg_nonneg.mpr (le_of_not_ge hpos), neg_le.mpr hx.1⟩
  intro y hy
  by_cases hsmall : y ≤ newmanNode (k - 1)
  · have hlog : log 2 ≤ 1 := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
        log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    have hExp : exp (-(k : ℝ)) ≤ exp (-(log 2) * (k : ℝ)) := by
      apply exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) k)]
    calc
      _ ≤ 2 * exp 1 * exp (-(k : ℝ)) := newman_eval_error_small hk hy.1 hsmall
      _ ≤ 6 * exp (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith [exp_one_lt_three]) (exp_pos _).le
      _ ≤ 6 * (1 / 2 : ℝ) ^ k := by
        rw [newman_half_pow]
        exact mul_le_mul_of_nonneg_left hExp (by norm_num)
  · have hypos : 0 < y := (exp_pos (-(↑(k - 1) : ℝ))).trans (lt_of_not_ge hsmall)
    exact (newman_eval_error_large hk hypos (le_of_lt (lt_of_not_ge hsmall)) hy.2).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

/-- Any admissible rational function bounds the best error from above. -/
private theorem newmanBestError_le (n : ℕ) (p q : ℝ[X])
    (hq : ∀ x : Icc (-1 : ℝ) 1, q.eval x.1 ≠ 0)
    (hpdeg : p.natDegree ≤ n) (hqdeg : q.natDegree ≤ n) :
    bestRationalError absoluteValueOnApproximationInterval n ≤
      ‖absoluteValueOnApproximationInterval - rationalOnApproximationInterval p q hq‖ := by
  apply csInf_le
  · exact ⟨0, by rintro r ⟨p', q', hq', hp', hd', rfl⟩; exact norm_nonneg _⟩
  · exact ⟨p, q, hq, hpdeg, hqdeg, rfl⟩

/-- A square-root grid size gives the root-exponential upper bound. -/
private theorem newmanBestError_upper {n : ℕ} (hn : 0 < n) :
    bestRationalError absoluteValueOnApproximationInterval n ≤ 12 * exp (-(log 2) * sqrt n) := by
  by_cases hn' : 1 < n
  · let k := Nat.sqrt (n - 1)
    have hk : 0 < k := Nat.sqrt_pos.mpr (by omega)
    have hkdeg : k ^ 2 ≤ n - 1 := Nat.sqrt_le' _
    have hp := (newmanNumerator_natDegree_le k).trans (by omega : k ^ 2 + 1 ≤ n)
    have hq := (newmanDenominator_natDegree_le k).trans (by omega : k ^ 2 ≤ n)
    have hqpos (x : Icc (-1 : ℝ) 1) : (newmanDenominator k).eval x.1 ≠ 0 :=
      (newmanDenominator_pos hk x.1).ne'
    have hkUp : n ≤ (k + 1) ^ 2 := by
      have h := Nat.succ_le_succ_sqrt' (n - 1)
      have he : n - 1 + 1 = n := by omega
      rwa [he] at h
    have hkReal : sqrt (n : ℝ) ≤ (k : ℝ) + 1 := by
      have h : (n : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by exact_mod_cast hkUp
      have hl := Real.sqrt_le_sqrt h
      rwa [sqrt_sq (by positivity : 0 ≤ (k : ℝ) + 1)] at hl
    have hExp : exp (-(log 2) * (k : ℝ)) ≤ 2 * exp (-(log 2) * sqrt n) := calc
      _ ≤ exp (log 2 + -(log 2) * sqrt n) := by
        apply exp_le_exp.mpr
        have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_left hkReal hlog]
      _ = _ := by rw [exp_add, exp_log (by norm_num : 0 < (2 : ℝ))]
    calc
      _ ≤ ‖absoluteValueOnApproximationInterval -
          rationalOnApproximationInterval _ _ hqpos‖ := newmanBestError_le n _ _ hqpos hp hq
      _ ≤ 6 * (1 / 2 : ℝ) ^ k := by
        apply (ContinuousMap.norm_le _ (by positivity)).2
        intro x
        simpa only [ContinuousMap.sub_apply, absoluteValueOnApproximationInterval_apply,
          rationalOnApproximationInterval_apply, Real.norm_eq_abs] using newman_eval_error_le hk x.2
      _ ≤ _ := by
        rw [newman_half_pow]
        linarith [mul_le_mul_of_nonneg_left hExp (by norm_num : (0 : ℝ) ≤ 6)]
  · have h1 : n = 1 := by omega
    subst n
    have hq (x : Icc (-1 : ℝ) 1) : (1 : ℝ[X]).eval x.1 ≠ 0 := by simp
    calc
      _ ≤ ‖absoluteValueOnApproximationInterval -
          rationalOnApproximationInterval 0 1 hq‖ :=
        newmanBestError_le 1 0 1 hq (by simp) (by simp)
      _ ≤ 1 := by
        apply (ContinuousMap.norm_le _ zero_le_one).2
        intro x
        simpa only [ContinuousMap.sub_apply, absoluteValueOnApproximationInterval_apply,
          rationalOnApproximationInterval_apply, eval_zero, eval_one, zero_div, sub_zero,
          Real.norm_eq_abs, abs_abs] using abs_le.mpr x.2
      _ ≤ _ := by
        rw [Nat.cast_one, sqrt_one, mul_one, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num


end UpperBound

section LowerBound

/-- An integrable majorant controlling one logarithmic root contribution. -/
private def newmanRootEnvelope (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 3
  else if t ≤ 2 then 2 * (log 3 - log (t - 1))
  else 3 * (t ^ 2)⁻¹

/-- The logarithm of the distance to one is nonpositive on the middle interval. -/
private theorem newman_log_shift_nonpos {t : ℝ} (ht : 1 / 2 ≤ t) (ht' : t ≤ 2) :
    log (t - 1) ≤ 0 := by
  rw [← log_abs (t - 1)]
  exact log_nonpos (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- The root envelope is everywhere nonnegative. -/
private theorem newmanRootEnvelope_nonneg (t : ℝ) : 0 ≤ newmanRootEnvelope t := by
  unfold newmanRootEnvelope
  split_ifs with h h'
  · norm_num
  · have hn := newman_log_shift_nonpos (le_of_not_ge h) h'
    have h3 : 0 ≤ log 3 := log_nonneg (by norm_num)
    linarith
  · positivity

/-- The logarithmic root envelope is integrable on the positive axis. -/
private theorem newmanRootEnvelope_integrable :
    IntegrableOn newmanRootEnvelope (Ioi (0 : ℝ)) := by
  have h₁ : IntegrableOn newmanRootEnvelope (Ioc (0 : ℝ) (1 / 2)) := by
    have hc : IntegrableOn (fun _ : ℝ ↦ (3 : ℝ)) (Ioc (0 : ℝ) (1 / 2)) :=
      (continuous_const.intervalIntegrable (0 : ℝ) (1 / 2)).1
    exact hc.congr_fun (fun _ hx ↦ (ite_eq_left hx.2).symm) measurableSet_Ioc
  have h₂ : IntegrableOn newmanRootEnvelope (Ioc (1 / 2 : ℝ) 2) := by
    have hl := (intervalIntegral.intervalIntegrable_log'
      (a := -(1 / 2 : ℝ)) (b := 1)).comp_sub_right 1
    have hl' : IntervalIntegrable (fun t : ℝ ↦ log (t - 1)) volume (1 / 2) 2 := by
      convert hl using 1 <;> norm_num
    have hg : IntervalIntegrable (fun t : ℝ ↦ 2 * (log 3 - log (t - 1))) volume (1 / 2) 2 :=
      ((continuous_const.intervalIntegrable _ _).sub hl').const_mul 2
    refine hg.1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    simp only [newmanRootEnvelope, ite_eq_right (not_le_of_gt ht.1), ite_eq_left ht.2]
  have h₃ : IntegrableOn newmanRootEnvelope (Ioi (2 : ℝ)) := by
    have hg : IntegrableOn (fun t : ℝ ↦ 3 * t ^ (-2 : ℝ)) (Ioi 2) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
        (by norm_num : (0 : ℝ) < 2)).const_mul 3
    refine hg.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht' : 2 < t := ht
    simp only [newmanRootEnvelope, ite_eq_right (not_le_of_gt ht'),
      ite_eq_right (by linarith : ¬t ≤ 1 / 2)]
    rw [rpow_neg (by linarith : 0 ≤ t), rpow_two]
  have hU : Ioc (0 : ℝ) (1 / 2) ∪ Ioc (1 / 2) 2 ∪ Ioi 2 = Ioi 0 := by
    rw [Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 2),
      Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← hU]
  exact (h₁.union h₂).union h₃

/-- The total integral of the envelope on the positive axis. -/
private def newmanRootMass : ℝ := ∫ t in Ioi (0 : ℝ), newmanRootEnvelope t

/-- The total envelope integral is nonnegative. -/
private theorem newmanRootMass_nonneg : 0 ≤ newmanRootMass :=
  integral_nonneg newmanRootEnvelope_nonneg

/-- The symmetric logarithm difference is bounded linearly near zero. -/
private theorem newman_log_gap_small {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    log (1 + t) - log (1 - t) ≤ 3 * t := by
  have hpos : 0 < 1 - t := by linarith
  have hplus := log_le_sub_one_of_pos (by linarith : 0 < 1 + t)
  have hminus := log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [log_inv] at hminus
  have hfrac : (1 - t)⁻¹ - 1 ≤ 2 * t := by
    rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]
  linarith

/-- The logarithm difference divided by the argument is bounded by the envelope. -/
private theorem newman_log_gap_div_le {t : ℝ} (ht : 0 < t) :
    (log (t + 1) - log (t - 1)) / t ≤ newmanRootEnvelope t := by
  by_cases hn : t ≤ 1 / 2
  · rw [newmanRootEnvelope, ite_eq_left hn, div_le_iff₀ ht, ← log_neg_eq_log (t - 1), neg_sub]
    simpa only [add_comm t 1] using newman_log_gap_small ht.le hn
  by_cases hm : t ≤ 2
  · rw [newmanRootEnvelope, ite_eq_right hn, ite_eq_left hm, div_le_iff₀ ht]
    have h₁ : log (t + 1) ≤ log 3 := log_le_log (by linarith) (by linarith)
    have h₂ : log (t - 1) ≤ 0 := newman_log_shift_nonpos (le_of_not_ge hn) hm
    have h₃ : 0 ≤ log 3 := log_nonneg (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hn)) (sub_nonneg.mpr (h₂.trans h₃))]
  have ht2 : 2 < t := lt_of_not_ge hm
  have hinv : t⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ht2.le
  have hgap := newman_log_gap_small (inv_nonneg.mpr ht.le) hinv
  have hEq : log (t + 1) - log (t - 1) = log (1 + t⁻¹) - log (1 - t⁻¹) := by
    have h₁ : t + 1 = t * (1 + t⁻¹) := by field_simp
    have h₂ : t - 1 = t * (1 - t⁻¹) := by field_simp
    rw [h₁, h₂, log_mul ht.ne' (by linarith [inv_pos.mpr ht] : 1 + t⁻¹ ≠ 0),
      log_mul ht.ne' (by linarith : 1 - t⁻¹ ≠ 0)]
    ring
  rw [newmanRootEnvelope, ite_eq_right hn, ite_eq_right hm, hEq]
  calc
    _ ≤ (3 * t⁻¹) / t := div_le_div_of_nonneg_right hgap ht.le
    _ = _ := by rw [div_eq_mul_inv, mul_assoc, ← pow_two, inv_pow]

/-- The weighted logarithm of one root-factor ratio at opposite real arguments. -/
private def newmanRootPair (z : ℂ) (x : ℝ) : ℝ :=
  (log ‖(x : ℂ) - z‖ - log ‖(x : ℂ) + z‖) / x

/-- Each weighted logarithmic root contribution is measurable. -/
private theorem measurable_newmanRootPair (z : ℂ) : Measurable (newmanRootPair z) := by
  unfold newmanRootPair
  fun_prop

/-- Scaling by the root modulus gives the same majorant for every nonzero root. -/
private theorem abs_newmanRootPair_le {z : ℂ} (hz : z ≠ 0) {x : ℝ} (hx : 0 < x)
    (hxr : x ≠ ‖z‖) :
    |newmanRootPair z x| ≤ ‖z‖⁻¹ * newmanRootEnvelope (x / ‖z‖) := by
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hnormx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have hlo₁ : |x - r| ≤ ‖(x : ℂ) - z‖ := by
    simpa only [hnormx, r] using abs_norm_sub_norm_le (x : ℂ) z
  have hlo₂ : |x - r| ≤ ‖(x : ℂ) + z‖ := by
    simpa only [hnormx, r, norm_neg, sub_neg_eq_add] using abs_norm_sub_norm_le (x : ℂ) (-z)
  have hhi₁ : ‖(x : ℂ) - z‖ ≤ x + r := by simpa only [hnormx, r] using norm_sub_le (x : ℂ) z
  have hhi₂ : ‖(x : ℂ) + z‖ ≤ x + r := by simpa only [hnormx, r] using norm_add_le (x : ℂ) z
  have hd : 0 < |x - r| := abs_pos.mpr (sub_ne_zero.mpr hxr)
  have hloglo₁ : log (x - r) ≤ log ‖(x : ℂ) - z‖ := by
    rw [← log_abs (x - r)]
    exact log_le_log hd hlo₁
  have hloglo₂ : log (x - r) ≤ log ‖(x : ℂ) + z‖ := by
    rw [← log_abs (x - r)]
    exact log_le_log hd hlo₂
  have hloghi₁ := log_le_log (hd.trans_le hlo₁) hhi₁
  have hloghi₂ := log_le_log (hd.trans_le hlo₂) hhi₂
  have hPair : |newmanRootPair z x| ≤ (log (x + r) - log (x - r)) / x := by
    rw [newmanRootPair, abs_div, abs_of_pos hx, div_le_div_iff_of_pos_right hx, abs_le]
    constructor <;> linarith
  have hscale : (log (x + r) - log (x - r)) / x =
      r⁻¹ * ((log (x / r + 1) - log (x / r - 1)) / (x / r)) := by
    have he₁ : x + r = r * (x / r + 1) := by field_simp
    have he₂ : x - r = r * (x / r - 1) := by field_simp
    have h₂ : x / r - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      rw [div_eq_iff hr.ne', one_mul] at h
      exact hxr h
    rw [he₁, he₂, log_mul hr.ne' (by positivity), log_mul hr.ne' h₂]
    field_simp
    ring
  exact hPair.trans (hscale.le.trans
    (mul_le_mul_of_nonneg_left (newman_log_gap_div_le (div_pos hx hr)) (inv_nonneg.mpr hr.le)))

/-- Each root contribution is integrable and bounded below in integral by a universal constant. -/
private theorem intervalIntegrable_newmanRootPair_and_integral_ge (z : ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (newmanRootPair z) volume a b ∧
      -newmanRootMass ≤ ∫ x in a..b, newmanRootPair z x := by
  by_cases hz : z = 0
  · subst z
    have hzero : (newmanRootPair 0) = fun _ ↦ 0 := by funext x; simp [newmanRootPair]
    rw [hzero, intervalIntegral.integral_zero]
    exact ⟨intervalIntegrable_const, neg_nonpos.mpr newmanRootMass_nonneg⟩
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hab' : a / r ≤ b / r := div_le_div_of_nonneg_right hab hr.le
  have hsub : Ioc (a / r) (b / r) ⊆ Ioi 0 :=
    fun _ hx ↦ (div_pos ha hr).trans hx.1
  have hI : IntervalIntegrable newmanRootEnvelope volume (a / r) (b / r) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab').2
      (newmanRootEnvelope_integrable.mono_set hsub)
  let g (x : ℝ) := r⁻¹ * newmanRootEnvelope (x / r)
  have hg : IntervalIntegrable g volume a b := by
    have h := hI.comp_mul_left (c := r⁻¹)
    convert h.const_mul r⁻¹ using 1 <;> simp [g, div_eq_mul_inv, mul_comm, hr.ne']
  have hae : ∀ᵐ x ∂volume.restrict (Ioc a b), ‖newmanRootPair z x‖ ≤ g x := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc,
      (volume.restrict (Ioc a b)).ae_ne r] with x hx hxr
    simpa only [Real.norm_eq_abs, g, r] using
      abs_newmanRootPair_le hz (ha.trans hx.1) hxr
  have hpair : IntervalIntegrable (newmanRootPair z) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hg.1.mono' (measurable_newmanRootPair z).aestronglyMeasurable hae)
  refine ⟨hpair, ?_⟩
  have hlow : -(∫ x in a..b, g x) ≤ ∫ x in a..b, newmanRootPair z x := by
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab]
    refine integral_mono_ae hg.neg.1 hpair.1 ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs] at hx
    exact (neg_le_neg hx).trans (neg_abs_le _)
  have hcap : (∫ x in a..b, g x) ≤ newmanRootMass := calc
    _ = ∫ t in a / r..b / r, newmanRootEnvelope t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.inv_mul_integral_comp_div]
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hab']
      exact setIntegral_mono_set newmanRootEnvelope_integrable
        (Eventually.of_forall newmanRootEnvelope_nonneg) hsub.eventuallySubset
  exact (neg_le_neg hcap).trans hlow

/-- A nonzero polynomial is nonzero at almost every pair of opposite arguments. -/
private theorem ae_eval_ne_zero_and_neg {p : ℝ[X]} (hp : p ≠ 0) (μ : Measure ℝ)
    [NullSingletonClass μ] : ∀ᵐ x ∂μ, p.eval x ≠ 0 ∧ p.eval (-x) ≠ 0 := by
  have hf : {x : ℝ | p.eval x = 0}.Finite := finite_setOfPred_isRoot hp
  have hf' : {x : ℝ | p.eval (-x) = 0}.Finite := hf.preimage neg_injective.injOn
  have h₁ : ∀ᵐ x ∂μ, p.eval x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hf.measure_zero μ
  have h₂ : ∀ᵐ x ∂μ, p.eval (-x) ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hf'.measure_zero μ
  exact h₁.and h₂

/-- A real polynomial factors into linear factors over the complex numbers. -/
private theorem exists_newman_factorization {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ (m : ℕ) (z : Fin m → ℂ) (c : ℂ), m = p.natDegree ∧ c ≠ 0 ∧
      ∀ x : ℝ, ((p.eval x : ℝ) : ℂ) = c * ∏ i : Fin m, ((x : ℂ) - z i) := by
  let q := p.map Complex.ofRealHom
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofReal_injective).2 hp
  let L := q.roots.toList
  have hL : L.length = p.natDegree := by
    dsimp only [L, q]
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree,
      natDegree_map_eq_of_injective Complex.ofReal_injective]
  refine ⟨L.length, fun i ↦ L[i.1], q.leadingCoeff, hL, leadingCoeff_ne_zero.mpr hq, ?_⟩
  intro x
  have hs : q.Splits := IsAlgClosed.splits q
  have hsplit := hs.eval_eq_prod_roots (x : ℂ)
  have he : q.eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := eval_map_apply Complex.ofRealHom x
  rw [← he, hsplit]
  congr 1
  rw [Fin.prod_univ_fun_getElem]
  have h := congrArg (fun t : Multiset ℂ ↦ (t.map fun y ↦ (x : ℂ) - y).prod)
    (Multiset.coe_toList q.roots)
  simpa only [Multiset.map_coe, Multiset.prod_coe, L] using h.symm

/-- The weighted logarithm of a polynomial ratio at opposite arguments. -/
private def newmanPolyPair (p : ℝ[X]) (x : ℝ) : ℝ := (log (p.eval x) - log (p.eval (-x))) / x

/-- The polynomial logarithmic quotient is the sum of its root contributions. -/
private theorem newmanPolyPair_eq_sum_newmanRootPair {p : ℝ[X]} {m : ℕ} {z : Fin m → ℂ}
    {c : ℂ} (hc : c ≠ 0) (hfactor : ∀ x : ℝ,
      ((p.eval x : ℝ) : ℂ) = c * ∏ i : Fin m, ((x : ℂ) - z i))
    {x : ℝ} (hx : p.eval x ≠ 0) (hx' : p.eval (-x) ≠ 0) :
    newmanPolyPair p x = ∑ i : Fin m, newmanRootPair (z i) x := by
  have hn (t : ℝ) : |p.eval t| = ‖c‖ * ∏ i : Fin m, ‖(t : ℂ) - z i‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hfactor, norm_mul, norm_prod]
  have hneg : |p.eval (-x)| = ‖c‖ * ∏ i : Fin m, ‖(x : ℂ) + z i‖ := by
    rw [hn (-x)]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Complex.ofReal_neg, ← neg_add', norm_neg]
  have hc' : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hprod₁ : (∏ i : Fin m, ‖(x : ℂ) - z i‖) ≠ 0 := by
    intro he
    have ht := hn x
    rw [he, mul_zero] at ht
    exact hx (abs_eq_zero.mp ht)
  have hprod₂ : (∏ i : Fin m, ‖(x : ℂ) + z i‖) ≠ 0 := by
    intro he
    rw [he, mul_zero] at hneg
    exact hx' (abs_eq_zero.mp hneg)
  have h₁ := Finset.prod_ne_zero_iff.mp hprod₁
  have h₂ := Finset.prod_ne_zero_iff.mp hprod₂
  rw [newmanPolyPair, ← log_abs (p.eval x), ← log_abs (p.eval (-x)), hn x, hneg,
    log_mul hc' hprod₁, log_mul hc' hprod₂, log_prod h₁, log_prod h₂]
  simp only [newmanRootPair, ← Finset.sum_div, Finset.sum_sub_distrib]
  ring

/-- The integral of the logarithmic polynomial quotient is bounded below by the degree times the
envelope integral. -/
private theorem intervalIntegrable_newmanPolyPair_and_integral_ge {p : ℝ[X]} (hp : p ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (newmanPolyPair p) volume a b ∧
      -(p.natDegree : ℝ) * newmanRootMass ≤ ∫ x in a..b, newmanPolyPair p x := by
  classical
  obtain ⟨m, z, c, hm, hc, hfac⟩ := exists_newman_factorization hp
  have hi (i : Fin m) :=
    intervalIntegrable_newmanRootPair_and_integral_ge (z i) ha hab
  have he : newmanPolyPair p =ᵐ[volume.restrict (Ioc a b)]
      fun x ↦ ∑ i : Fin m, newmanRootPair (z i) x := by
    filter_upwards [ae_eval_ne_zero_and_neg hp (volume.restrict (Ioc a b))] with x hx
    exact newmanPolyPair_eq_sum_newmanRootPair hc hfac hx.1 hx.2
  have hSum : IntervalIntegrable (fun x ↦ ∑ i : Fin m, newmanRootPair (z i) x) volume a b := by
    have hfun : (fun x ↦ ∑ i : Fin m, newmanRootPair (z i) x) = ∑ i, newmanRootPair (z i) := by
      funext x
      simp only [Finset.sum_apply]
    rw [hfun]
    exact IntervalIntegrable.sum Finset.univ fun i _ ↦ (hi i).1
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hSum.1.congr he.symm), ?_⟩
  calc
    _ = ∑ i : Fin m, -newmanRootMass := by simp [← hm]
    _ ≤ ∑ i : Fin m, ∫ x in a..b, newmanRootPair (z i) x :=
      Finset.sum_le_sum fun i _ ↦ (hi i).2
    _ = _ := by
      rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ (hi i).1),
        intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact integral_congr_ae he.symm

/-- The numerator of the even part of a rational function. -/
private def newmanEvenNumerator (p q : ℝ[X]) : ℝ[X] :=
  p * q.comp (-X) + p.comp (-X) * q

/-- The denominator of the even part of a rational function. -/
private def newmanEvenDenominator (q : ℝ[X]) : ℝ[X] := C 2 * q * q.comp (-X)

/-- The even part of a rational function on a symmetric pole-free interval. -/
private def newmanEvenRatio (p q : ℝ[X]) (x : ℝ) : ℝ :=
  (newmanEvenNumerator p q).eval x / (newmanEvenDenominator q).eval x

/-- The numerator after subtracting the identity from the even rational function. -/
private def newmanDifference (p q : ℝ[X]) : ℝ[X] :=
  newmanEvenNumerator p q - X * newmanEvenDenominator q

/-- Evaluation of the symmetrized numerator. -/
private theorem newmanEvenNumerator_eval (p q : ℝ[X]) (x : ℝ) :
    (newmanEvenNumerator p q).eval x = p.eval x * q.eval (-x) + p.eval (-x) * q.eval x := by
  simp only [newmanEvenNumerator, eval_add, eval_mul, eval_comp, eval_neg, eval_X]

/-- Evaluation of the symmetrized denominator. -/
private theorem newmanEvenDenominator_eval (q : ℝ[X]) (x : ℝ) :
    (newmanEvenDenominator q).eval x = 2 * q.eval x * q.eval (-x) := by
  simp only [newmanEvenDenominator, eval_mul, eval_C, eval_comp, eval_neg, eval_X]

/-- Symmetrization introduces no poles on a symmetric pole-free interval. -/
private theorem newmanEvenDenominator_eval_ne_zero {q : ℝ[X]} {x : ℝ}
    (h₁ : q.eval x ≠ 0) (h₂ : q.eval (-x) ≠ 0) :
    (newmanEvenDenominator q).eval x ≠ 0 := by
  rw [newmanEvenDenominator_eval]
  exact mul_ne_zero (mul_ne_zero (by norm_num) h₁) h₂

/-- The even rational function averages the two opposite evaluations. -/
private theorem newmanEvenRatio_eval {p q : ℝ[X]} {x : ℝ}
    (h₁ : q.eval x ≠ 0) (h₂ : q.eval (-x) ≠ 0) :
    newmanEvenRatio p q x = (p.eval x / q.eval x + p.eval (-x) / q.eval (-x)) / 2 := by
  rw [newmanEvenRatio, newmanEvenNumerator_eval, newmanEvenDenominator_eval,
    div_add_div _ _ h₁ h₂, div_div]
  rw [show 2 * q.eval x * q.eval (-x) = q.eval x * q.eval (-x) * 2 by ring,
    mul_comm (q.eval x) (p.eval (-x))]

/-- At a positive argument, the auxiliary polynomial encodes subtraction. -/
private theorem newmanDifference_eval (p q : ℝ[X]) (x : ℝ) :
    (newmanDifference p q).eval x =
      (newmanEvenNumerator p q).eval x - x * (newmanEvenDenominator q).eval x := by
  simp only [newmanDifference, eval_sub, eval_mul, eval_X]

/-- At the opposite argument, the auxiliary polynomial encodes addition. -/
private theorem newmanDifference_eval_neg (p q : ℝ[X]) (x : ℝ) :
    (newmanDifference p q).eval (-x) =
      (newmanEvenNumerator p q).eval x + x * (newmanEvenDenominator q).eval x := by
  simp only [newmanDifference_eval, newmanEvenNumerator_eval, newmanEvenDenominator_eval, neg_neg]
  ring

/-- Symmetrization and subtraction bound the auxiliary degree by twice the original bound plus
one. -/
private theorem newmanDifference_natDegree_le {n : ℕ} {p q : ℝ[X]}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (newmanDifference p q).natDegree ≤ 2 * n + 1 := by
  have hc (r : ℝ[X]) (hr : r.natDegree ≤ n) : (r.comp (-X)).natDegree ≤ n :=
    natDegree_comp_le.trans (by simpa only [natDegree_neg, natDegree_X, mul_one] using hr)
  have hn : (newmanEvenNumerator p q).natDegree ≤ n + n :=
    natDegree_add_le_of_degree_le (natDegree_mul_le_of_le hp (hc q hq))
      (natDegree_mul_le_of_le (hc p hp) hq)
  have hq' : (newmanEvenDenominator q).natDegree ≤ n + n :=
    natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans hq) (hc q hq)
  have hX : (X * newmanEvenDenominator q).natDegree ≤ 1 + (n + n) :=
    natDegree_mul_le_of_le (by rw [natDegree_X]) hq'
  exact (natDegree_sub_le _ _).trans (max_le (hn.trans (by omega)) (hX.trans (by omega)))

/-- Symmetrizing the rational function preserves its uniform error bound. -/
private theorem newmanEvenRatio_error_le {p q : ℝ[X]}
    (hq : ∀ x : Icc (-1 : ℝ) 1, q.eval x.1 ≠ 0) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |x - newmanEvenRatio p q x| ≤
      ‖absoluteValueOnApproximationInterval - rationalOnApproximationInterval p q hq‖ := by
  let a : Icc (-1 : ℝ) 1 := ⟨x, by linarith [hx.1], hx.2⟩
  let b : Icc (-1 : ℝ) 1 := ⟨-x, by linarith [hx.2], by linarith [hx.1]⟩
  let f := absoluteValueOnApproximationInterval - rationalOnApproximationInterval p q hq
  have h₁ := f.norm_coe_le_norm a
  have h₂ := f.norm_coe_le_norm b
  simp only [f, a, b, ContinuousMap.sub_apply, Real.norm_eq_abs,
    absoluteValueOnApproximationInterval_apply, rationalOnApproximationInterval_apply, abs_neg,
    abs_of_nonneg hx.1] at h₁ h₂
  rw [newmanEvenRatio_eval (hq a) (hq b),
    show x - (eval x p / eval x q + eval (-x) p / eval (-x) q) / 2 =
      ((x - eval x p / eval x q) + (x - eval (-x) p / eval (-x) q)) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_add_le (x - eval x p / eval x q) (x - eval (-x) p / eval (-x) q)]

/-- A small uniform error bounds the auxiliary ratio above the square root of the error. -/
private theorem newmanDifference_ratio_bound {p q : ℝ[X]}
    (hq : ∀ x : Icc (-1 : ℝ) 1, q.eval x.1 ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hSmall : ‖absoluteValueOnApproximationInterval - rationalOnApproximationInterval p q hq‖ <
      δ ^ 2) {x : ℝ} (hx : x ∈ Icc δ 1) :
    (newmanDifference p q).eval (-x) ≠ 0 ∧
      |(newmanDifference p q).eval x / (newmanDifference p q).eval (-x)| ≤ δ := by
  have hxpos : 0 < x := hδ.trans_le hx.1
  let a : Icc (-1 : ℝ) 1 := ⟨x, by linarith, hx.2⟩
  let b : Icc (-1 : ℝ) 1 := ⟨-x, by linarith [hx.2], by linarith⟩
  let R := newmanEvenRatio p q x
  let D := (newmanEvenDenominator q).eval x
  have hD : D ≠ 0 := newmanEvenDenominator_eval_ne_zero (hq a) (hq b)
  have hRD : D * R = (newmanEvenNumerator p q).eval x := by
    unfold R newmanEvenRatio
    exact mul_div_cancel₀ _ hD
  have hs₁ : (newmanDifference p q).eval x = D * (R - x) := by
    rw [newmanDifference_eval, mul_sub, hRD, mul_comm D x]
  have hs₂ : (newmanDifference p q).eval (-x) = D * (R + x) := by
    rw [newmanDifference_eval_neg, mul_add, hRD, mul_comm D x]
  have hR : |R - x| ≤ δ ^ 2 := by
    rw [abs_sub_comm]
    exact (newmanEvenRatio_error_le hq ⟨hxpos.le, hx.2⟩).trans hSmall.le
  have hδx : δ ^ 2 ≤ x := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ₁), hx.1]
  have hr : x ≤ R + x := by linarith [(abs_le.mp hR).1]
  have hp : 0 < R + x := hxpos.trans_le hr
  refine ⟨hs₂.symm ▸ mul_ne_zero hD hp.ne', ?_⟩
  rw [hs₁, hs₂, mul_div_mul_left _ _ hD, abs_div, abs_of_pos hp]
  calc
    _ ≤ δ ^ 2 / (R + x) := div_le_div_of_nonneg_right hR hp.le
    _ ≤ δ ^ 2 / x := div_le_div_of_nonneg_left (sq_nonneg _) hxpos hr
    _ ≤ δ := by
      exact (div_le_iff₀ hxpos).2 (by nlinarith [mul_le_mul_of_nonneg_left hx.1 hδ.le])

/-- A bound on the auxiliary ratio gives a pointwise logarithmic estimate. -/
private theorem newmanPolyPair_le_log_div {p : ℝ[X]} {x δ : ℝ}
    (hx : 0 < x) (h₁ : p.eval x ≠ 0) (h₂ : p.eval (-x) ≠ 0)
    (hRatio : |p.eval x / p.eval (-x)| ≤ δ) :
    newmanPolyPair p x ≤ log δ * x⁻¹ := by
  have hpos : 0 < |p.eval x / p.eval (-x)| := abs_pos.mpr (div_ne_zero h₁ h₂)
  have hlog := log_le_log hpos hRatio
  rw [log_abs, log_div h₁ h₂] at hlog
  rw [newmanPolyPair, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hlog (inv_nonneg.mpr hx.le)

/-- Every admissible rational approximant satisfies a root-exponential lower bound. -/
private theorem newmanRationalNorm_lower {n : ℕ} (hn : 0 < n) {p q : ℝ[X]}
    (hq : ∀ x : Icc (-1 : ℝ) 1, q.eval x.1 ≠ 0)
    (hpdeg : p.natDegree ≤ n) (hqdeg : q.natDegree ≤ n) :
    exp (-(4 * (newmanRootMass + 1)) * sqrt n) ≤
      ‖absoluteValueOnApproximationInterval - rationalOnApproximationInterval p q hq‖ := by
  let L := 4 * (newmanRootMass + 1) * sqrt (n : ℝ)
  let δ := exp (-L / 2)
  have hL : 0 < L := by
    have hm := newmanRootMass_nonneg
    dsimp only [L]
    positivity
  have hδ : 0 < δ := exp_pos _
  have hδ₁ : δ ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hδlog : log δ = -L / 2 := log_exp _
  have hδsq : δ ^ 2 = exp (-(4 * (newmanRootMass + 1)) * sqrt n) := by
    dsimp only [δ]
    rw [pow_two, ← exp_add]
    congr 1
    dsimp only [L]
    ring
  by_contra! h
  have hSmall : ‖absoluteValueOnApproximationInterval - rationalOnApproximationInterval p q hq‖ <
      δ ^ 2 := hδsq.symm ▸ h
  let S := newmanDifference p q
  have hS : S ≠ 0 := by
    have hnz := (newmanDifference_ratio_bound hq hδ hδ₁ hSmall (x := 1) ⟨hδ₁, le_rfl⟩).1
    have hnz' : S.eval (-1) ≠ 0 := hnz
    intro he
    exact hnz' (by rw [he, eval_zero])
  have hSdeg : S.natDegree ≤ 3 * n :=
    (newmanDifference_natDegree_le hpdeg hqdeg).trans (by omega)
  obtain ⟨hInt, hLower⟩ := intervalIntegrable_newmanPolyPair_and_integral_ge hS hδ hδ₁
  have hne (x : ℝ) (hx : x ∈ uIcc δ 1) : x ≠ 0 := by
    rw [uIcc_of_le hδ₁] at hx
    exact (hδ.trans_le hx.1).ne'
  have hg : IntervalIntegrable (fun x : ℝ ↦ log δ * x⁻¹) volume δ 1 :=
    (intervalIntegral.intervalIntegrable_inv hne continuousOn_id).const_mul _
  have hU : (∫ x in δ..(1 : ℝ), newmanPolyPair S x) ≤
      ∫ x in δ..(1 : ℝ), log δ * x⁻¹ := by
    rw [intervalIntegral.integral_of_le hδ₁, intervalIntegral.integral_of_le hδ₁]
    apply integral_mono_ae hInt.1 hg.1
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc,
      ae_eval_ne_zero_and_neg hS (volume.restrict (Ioc δ 1))] with x hx hx'
    have hRatio := (newmanDifference_ratio_bound hq hδ hδ₁ hSmall (Ioc_subset_Icc_self hx)).2
    exact newmanPolyPair_le_log_div (hδ.trans hx.1) hx'.1 hx'.2 hRatio
  have hIntegral : (∫ x in δ..(1 : ℝ), log δ * x⁻¹) = -(L ^ 2 / 4) := by
    rw [intervalIntegral.integral_const_mul, integral_inv (fun hx ↦ hne 0 hx rfl),
      log_div one_ne_zero hδ.ne', log_one, zero_sub, hδlog]
    ring
  rw [hIntegral] at hU
  have hSdeg' : (S.natDegree : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hSdeg
  have hBound : -(3 * (n : ℝ)) * newmanRootMass ≤ -(L ^ 2 / 4) :=
    (mul_le_mul_of_nonneg_right (neg_le_neg hSdeg') newmanRootMass_nonneg).trans
      (hLower.trans hU)
  have hLsq : L ^ 2 / 4 = 4 * (newmanRootMass + 1) ^ 2 * n := by
    dsimp only [L]
    rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _)]
    ring
  rw [hLsq] at hBound
  have hConst : 3 * newmanRootMass < 4 * (newmanRootMass + 1) ^ 2 := by
    nlinarith [newmanRootMass_nonneg, sq_nonneg newmanRootMass]
  nlinarith [mul_lt_mul_of_pos_right hConst (by positivity : 0 < (n : ℝ))]

/-- Taking the infimum preserves the root-exponential lower bound. -/
private theorem newmanBestError_lower {n : ℕ} (hn : 0 < n) :
    exp (-(4 * (newmanRootMass + 1)) * sqrt n) ≤
      bestRationalError absoluteValueOnApproximationInterval n := by
  apply le_csInf
  · have hq (x : Icc (-1 : ℝ) 1) : (1 : ℝ[X]).eval x.1 ≠ 0 := by simp
    exact ⟨‖absoluteValueOnApproximationInterval - rationalOnApproximationInterval 0 1 hq‖, 0,
      1, hq, by simp, by simp, rfl⟩
  · rintro r ⟨p, q, hq, hpdeg, hqdeg, rfl⟩
    exact newmanRationalNorm_lower hn hq hpdeg hqdeg


end LowerBound

/-- At every positive degree bound `n`, the best uniform pole-free rational approximation
error to `|x|` on `[-1,1]` is bounded above and below by root exponentials in `n`. -/
theorem newman_rational_approximation : ∃ c₁ c₂ c₃ c₄ : ℝ,
    0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ ∀ n : ℕ, 0 < n →
      c₁ * Real.exp (-c₂ * Real.sqrt n) ≤
        bestRationalError absoluteValueOnApproximationInterval n ∧
      bestRationalError absoluteValueOnApproximationInterval n ≤
        c₃ * Real.exp (-c₄ * Real.sqrt n) := by
  refine ⟨1, 4 * (newmanRootMass + 1), 12, log 2, by norm_num, ?_, by norm_num,
    log_pos (by norm_num), fun n hn ↦ ?_⟩
  · have h := newmanRootMass_nonneg
    positivity
  · exact ⟨by simpa only [one_mul] using newmanBestError_lower hn, newmanBestError_upper hn⟩

end CKMA
