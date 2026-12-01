/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Approximation.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.Lagrange

/-!
# Markov's polynomial inequality

On the interior, comparison of the angular polynomial with a shifted sine bounds
its angular derivative. The comparison uses the count of zeros of a complex
polynomial over one open period.

Near the endpoints, differentiate the Lagrange interpolation formula at the Chebyshev
extrema. The Chebyshev differential equation gives the signs of the derivative weights,
so the Chebyshev polynomial bounds the derivative of every polynomial with the same
uniform norm bound.

## Main result

* `CKMA.polynomial_markov` (GAPS 47.24).
-/

public section

noncomputable section

namespace CKMA

open Filter Polynomial Real Set Topology
open scoped BigOperators

/-- The angular parametrization of the complex unit circle. -/
private noncomputable def angularUnit (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

/-- An angular point is nonzero. -/
private theorem angularUnit_ne_zero (t : ℝ) : angularUnit t ≠ 0 := Complex.exp_ne_zero _

/-- Angle addition is multiplication on the circle. -/
private theorem angularUnit_add (s t : ℝ) :
    angularUnit (s + t) = angularUnit s * angularUnit t := by
  rw [angularUnit, angularUnit, angularUnit, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- A natural multiple of an angle gives the corresponding power. -/
private theorem angularUnit_nat_mul (m : ℕ) (t : ℝ) :
    angularUnit ((m : ℝ) * t) = angularUnit t ^ m := by
  rw [angularUnit, angularUnit, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_assoc]

/-- Negation of an angle gives the inverse circle point. -/
private theorem angularUnit_neg (t : ℝ) : angularUnit (-t) = (angularUnit t)⁻¹ := by
  rw [angularUnit, angularUnit, Complex.ofReal_neg, neg_mul, Complex.exp_neg]

/-- The angular parametrization is injective on any open period interval. -/
private theorem angularUnit_injOn (a : ℝ) : InjOn angularUnit (Ioo a (a + 2 * π)) := by
  intro s hs t ht he
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have heq : s = t + (k : ℝ) * (2 * π) := by
    have him := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.mul_re] using him
  have hK : (-1 : ℝ) < k ∧ (k : ℝ) < 1 := by
    have hπ := Real.pi_pos
    constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
  have hk0 : k = 0 := by
    have h₁ : (-1 : ℤ) < k := by exact_mod_cast hK.1
    have h₂ : k < (1 : ℤ) := by exact_mod_cast hK.2
    omega
  simpa [hk0] using heq

/-- Multiplying a cosine by the unit point turns it into a quadratic polynomial. -/
private theorem angularUnit_mul_cos (t : ℝ) :
    angularUnit t * (Real.cos t : ℂ) = (angularUnit t ^ 2 + 1) / 2 := by
  have hc : (Real.cos t : ℂ) = (angularUnit t + (angularUnit t)⁻¹) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, angularUnit, ← Complex.exp_neg]
    ring_nf
  rw [hc, ← mul_div_assoc, mul_add, mul_inv_cancel₀ (angularUnit_ne_zero t), pow_two]

/-- A degree `n` polynomial in the cosine has a degree `2n` angular polynomial. -/
private theorem exists_angularPoly_eval_cos {n : ℕ} (p : ℝ[X]) (hp : p.natDegree ≤ n) :
    ∃ Q : ℂ[X], Q.natDegree ≤ 2 * n ∧
      ∀ t : ℝ, Q.eval (angularUnit t) = angularUnit t ^ n * Complex.ofReal (p.eval (cos t)) := by
  let term (j : ℕ) : ℂ[X] := C ((p.coeff j : ℂ) / (2 : ℂ) ^ j) *
    (X ^ (n - j) * (X ^ 2 + 1) ^ j)
  refine ⟨∑ j ∈ Finset.range (n + 1), term j, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hq : (X ^ 2 + 1 : ℂ[X]).natDegree ≤ 2 := by
      exact natDegree_add_le_of_degree_le (by simp) (by simp)
    have hpow : ((X : ℂ[X]) ^ (n - j)).natDegree ≤ n - j := by simp
    exact (natDegree_C_mul_le _ _).trans ((natDegree_mul_le_of_le hpow
      (natDegree_pow_le_of_le j hq)).trans (by omega))
  · intro t
    let u := angularUnit t
    have hu := angularUnit_ne_zero t
    have hj (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
        (term j).eval u = u ^ n * ((p.coeff j : ℂ) * (cos t : ℂ) ^ j) := by
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hc : u ^ 2 + 1 = 2 * (u * (cos t : ℂ)) := by
        have h := angularUnit_mul_cos t
        dsimp only [u]
        linear_combination -2 * h
      have hd : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
      simp only [term, eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one]
      have hpow : u ^ (n - j) * u ^ j = u ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hjn]
      rw [hc, mul_pow, mul_pow, ← hpow]
      field_simp
    have hsum : (∑ j ∈ Finset.range (n + 1), term j).eval u =
        ∑ j ∈ Finset.range (n + 1), (term j).eval u :=
      map_sum (evalRingHom u) _ _
    rw [hsum, p.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hp), Complex.ofReal_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj' ↦ by
      rw [hj j hj', Complex.ofReal_mul, Complex.ofReal_pow]

/-- A shifted sine of frequency `n` has the same degree bound. -/
private theorem exists_angularPoly_shifted_sin (n : ℕ) (A b : ℝ) :
    ∃ Q : ℂ[X], Q.natDegree ≤ 2 * n ∧ ∀ t : ℝ,
      Q.eval (angularUnit t) = angularUnit t ^ n * ((A * sin (n * t + b) : ℝ) : ℂ) := by
  let Q : ℂ[X] := C ((A : ℂ) / (2 * Complex.I)) *
    (C (angularUnit b) * X ^ (2 * n) - C (angularUnit (-b)))
  refine ⟨Q, ?_, ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans ?_)
    refine max_le (natDegree_C_mul_le _ _ |>.trans (by simp)) (by simp)
  intro t
  have hsin (v : ℝ) :
      (sin v : ℂ) = (angularUnit v - (angularUnit v)⁻¹) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin, angularUnit, ← Complex.exp_neg]
    field_simp [Complex.I_ne_zero]
    linear_combination -(Complex.exp ((v : ℂ) * Complex.I) -
      Complex.exp (-((v : ℂ) * Complex.I))) * Complex.I_sq
  dsimp only [Q]
  simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_X, Complex.ofReal_mul, hsin,
    angularUnit_add, angularUnit_nat_mul, angularUnit_neg, mul_inv_rev]
  have hne := pow_ne_zero n (angularUnit_ne_zero t)
  rw [two_mul n, pow_add]
  field_simp

/-- The angular polynomial bounds the number of zeros in an open period. -/
private theorem angular_zero_count {n : ℕ} {a : ℝ} {f : ℝ → ℝ} {Q : ℂ[X]} (hQ0 : Q ≠ 0)
    (hdeg : Q.natDegree ≤ 2 * n)
    (hQ : ∀ t : ℝ, Q.eval (angularUnit t) = angularUnit t ^ n * (f t : ℂ))
    {S : Finset ℝ} (hS : ∀ t ∈ S, t ∈ Ioo a (a + 2 * π) ∧ f t = 0) :
    S.card ≤ 2 * n := by
  classical
  have hcard : (S.image angularUnit).card = S.card :=
    Finset.card_image_of_injOn (fun s hs t ht ↦
      angularUnit_injOn a (hS s hs).1 (hS t ht).1)
  have hroot : ∀ u ∈ S.image angularUnit, u ∈ Q.roots := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    rw [mem_roots hQ0, IsRoot, hQ, (hS t ht).2, Complex.ofReal_zero, mul_zero]
  have hl := Polynomial.card_le_degree_of_subset_roots
    (p := Q) (Z := S.image angularUnit) fun u hu ↦ hroot u (Finset.mem_val.mp hu)
  exact (hcard ▸ hl).trans hdeg

/-- Comparison with a shifted sine gives the angular Bernstein bound. -/
private theorem angular_derivative_le {n : ℕ} (hn : 0 < n) {M : ℝ} (hM : 0 ≤ M)
    {f : ℝ → ℝ} (hf : Continuous f) (hfb : ∀ t, |f t| ≤ M)
    {P : ℂ[X]} (hPdeg : P.natDegree ≤ 2 * n)
    (hP : ∀ t : ℝ, P.eval (angularUnit t) = angularUnit t ^ n * (f t : ℂ))
    {x d : ℝ} (hd : HasDerivAt f d x) : d ≤ (n : ℝ) * M := by
  classical
  by_contra! hlt
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
  obtain ⟨A, hMA, hAd⟩ := exists_between
    ((lt_div_iff₀ hnR).mpr (by simpa only [mul_comm] using hlt))
  have hA := hM.trans_lt hMA
  have hAd' := (lt_div_iff₀ hnR).mp hAd
  let θ := arcsin (f x / A)
  have hc : |f x / A| < 1 := by
    rw [abs_div, abs_of_pos hA, div_lt_one₀ hA]
    exact (hfb x).trans_lt hMA
  have hθ₁ : -(π / 2) < θ := neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hc).1
  have hθ₂ : θ < π / 2 := arcsin_lt_pi_div_two.mpr (abs_lt.mp hc).2
  have hsinθ : A * sin θ = f x := by
    dsimp only [θ]
    rw [sin_arcsin (abs_lt.mp hc).1.le (abs_lt.mp hc).2.le, mul_div_cancel₀ _ hA.ne']
  let g (t : ℝ) := f t - A * sin ((n : ℝ) * (t - x) + θ)
  have hg : Continuous g := by
    dsimp only [g]
    fun_prop
  have hzero : g x = 0 := by
    simp only [g, sub_self, mul_zero, zero_add, hsinθ]
  have hlin : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * (t - x) + θ) n x := by
    simpa only [id_eq, mul_one] using
      ((((hasDerivAt_id x).sub_const x).const_mul (n : ℝ)).add_const θ)
  have hder : HasDerivAt g (d - A * (cos θ * n)) x := by
    have hs := (Real.hasDerivAt_sin _).comp x hlin
    convert hd.sub (hs.const_mul A) using 1
    · rfl
    · simp only [sub_self, mul_zero, zero_add]
  have hder_pos : 0 < d - A * (cos θ * n) := by
    have hcos := mul_le_mul_of_nonneg_left (cos_le_one θ) (mul_nonneg hA.le hnR.le)
    nlinarith
  -- The comparison sine alternates at the points `a k`.
  let a (k : ℕ) := x + ((k * π - π / 2) - θ) / (n : ℝ)
  have ha : StrictMono a := by
    intro i j hij
    dsimp only [a]
    gcongr
  have ha₀ : a 0 < x := by
    dsimp only [a]
    simp only [Nat.cast_zero, zero_mul, zero_sub]
    linarith [div_neg_of_neg_of_pos (sub_neg.mpr hθ₁) hnR]
  have ha₁ : x < a 1 := by
    dsimp only [a]
    simp only [Nat.cast_one, one_mul]
    have hsub : 0 < π - π / 2 - θ := by linarith
    linarith [div_pos hsub hnR]
  have haend : a (2 * n) = a 0 + 2 * π := by
    dsimp only [a]
    push_cast
    field_simp
    ring
  have hsine (k : ℕ) : sin ((n : ℝ) * (a k - x) + θ) = -(-1 : ℝ) ^ k := by
    have heq : (n : ℝ) * (a k - x) + θ = k * π - π / 2 := by
      dsimp only [a]
      field_simp
      ring
    rw [heq, sin_sub, sin_pi_div_two, cos_pi_div_two, cos_nat_mul_pi]
    ring
  have hsq (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hsign (k : ℕ) : 0 < (-1 : ℝ) ^ k * g (a k) := by
    have hf' : |(-1 : ℝ) ^ k * f (a k)| ≤ M := by
      rw [abs_mul, abs_neg_one_pow, one_mul]
      exact hfb _
    dsimp only [g]
    rw [hsine, mul_neg, sub_neg_eq_add, mul_add, mul_left_comm ((-1 : ℝ) ^ k), hsq, mul_one]
    linarith [(abs_le.mp hf').1]
  have hflip (k : ℕ) : g (a k) * g (a (k + 1)) < 0 := by
    have ht := hsign (k + 1)
    rw [pow_succ, mul_neg_one, neg_mul] at ht
    have hh := mul_neg_of_pos_of_neg (hsign k) (neg_pos.mp ht)
    rwa [mul_mul_mul_comm, hsq, one_mul] at hh
  -- The derivative forces an additional crossing on the left of `x`.
  have hnear : ∃ t ∈ Ioo (a 0) x, g t < 0 := by
    have hslp := hder.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x)
    have hp : ∀ᶠ t in 𝓝[<] x, 0 < slope g x t := hslp.eventually (Ioi_mem_nhds hder_pos)
    have hb : ∀ᶠ t in 𝓝[<] x, a 0 < t :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (show ∀ᶠ t in 𝓝 x, a 0 < t from Ioi_mem_nhds ha₀)
    obtain ⟨t, ht, hbt, htx⟩ := (hp.and (hb.and self_mem_nhdsWithin)).exists
    have htx' : t < x := htx
    rw [slope_def_field, hzero, sub_zero] at ht
    have hneg := (div_pos_iff.mp ht).resolve_left (fun h ↦ not_lt_of_gt (sub_neg.mpr htx') h.2)
    exact ⟨t, ⟨hbt, htx'⟩, hneg.1⟩
  have hroot (k : ℕ) : ∃ t ∈ Ioo (a k) (a (k + 1)), g t = 0 ∧ t ≠ x := by
    rcases k with _ | k
    · obtain ⟨t, ht, hgt⟩ := hnear
      have ha0g : 0 < g (a 0) := by simpa only [pow_zero, one_mul] using hsign 0
      obtain ⟨s, hs, hsg⟩ := intermediate_value_Ioo' ht.1.le hg.continuousOn ⟨hgt, ha0g⟩
      exact ⟨s, ⟨hs.1, hs.2.trans (ht.2.trans ha₁)⟩, hsg, (hs.2.trans ht.2).ne⟩
    · have hax : x < a (k+1) := ha₁.trans_le (ha.monotone (by omega))
      have hseq := (ha (Nat.lt_succ_self (k+1))).le
      rcases mul_neg_iff.mp (hflip (k + 1)) with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
      · obtain ⟨t, ht, htg⟩ := intermediate_value_Ioo' hseq hg.continuousOn ⟨hneg, hpos⟩
        exact ⟨t, ht, htg, (hax.trans ht.1).ne'⟩
      · obtain ⟨t, ht, htg⟩ := intermediate_value_Ioo hseq hg.continuousOn ⟨hneg, hpos⟩
        exact ⟨t, ht, htg, (hax.trans ht.1).ne'⟩
  choose z hz hz' using hroot
  have hzmono : StrictMono z := by
    intro i j hij
    exact (hz i).2.trans_le ((ha.monotone (Nat.succ_le_of_lt hij)).trans (hz j).1.le)
  -- The additional zero at `x` is distinct from the chosen zeros in all the intervals.
  let S := (Finset.range (2 * n)).image z
  have hS : S.card = 2 * n := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hzmono.injective, Finset.card_range]
  have hxS : x ∉ S := by
    intro hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    exact (hz' i).2 hi
  have hSc : (insert x S).card = 2 * n + 1 := by rw [Finset.card_insert_of_notMem hxS, hS]
  obtain ⟨Q, hQ, hQfun⟩ := exists_angularPoly_shifted_sin n A (θ - n * x)
  have hPQ (t : ℝ) : (P - Q).eval (angularUnit t) = angularUnit t ^ n * (g t : ℂ) := by
    rw [eval_sub, hP t, hQfun t, ← mul_sub]
    dsimp only [g]
    rw [Complex.ofReal_sub, show (n : ℝ) * t + (θ - n * x) = n * (t - x) + θ by ring]
  have hPQ0 : P - Q ≠ 0 := by
    intro he
    have htest := hPQ (a 0)
    rw [he, eval_zero] at htest
    have hne : (g (a 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (by simpa only [pow_zero, one_mul] using (hsign 0).ne')
    exact mul_ne_zero (pow_ne_zero _ (angularUnit_ne_zero _)) hne htest.symm
  have hbound : ∀ t ∈ insert x S, t ∈ Ioo (a 0) (a 0 + 2 * π) ∧ g t = 0 := by
    intro t ht
    rw [← haend]
    have hn' : 1 ≤ 2 * n := by omega
    rcases Finset.mem_insert.mp ht with rfl | hs
    · exact ⟨⟨ha₀, ha₁.trans_le (ha.monotone hn')⟩, hzero⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      have hi' := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      exact ⟨⟨(ha.monotone (Nat.zero_le _)).trans_lt (hz i).1,
        (hz i).2.trans_le (ha.monotone hi')⟩, (hz' i).1⟩
  have hdeg : (P - Q).natDegree ≤ 2 * n := (natDegree_sub_le _ _).trans (max_le hPdeg hQ)
  have hadd := angular_zero_count hPQ0 hdeg hPQ hbound
  rw [hSc] at hadd
  omega

/-- Apply the angular bound to both signs of a polynomial in the cosine. -/
private theorem abs_derivative_polynomial_cos_mul_sin_le {n : ℕ} (hn : 0 < n)
    (p : ℝ[X]) (hp : p.natDegree ≤ n) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ M) (θ : ℝ) :
    |p.derivative.eval (cos θ) * (-sin θ)| ≤ (n : ℝ) * M := by
  obtain ⟨Q, hQ, hQeval⟩ := exists_angularPoly_eval_cos p hp
  let f (t : ℝ) := p.eval (cos t)
  have hc : Continuous f := p.continuous.comp continuous_cos
  have hb (t : ℝ) : |f t| ≤ M := hbound _ (cos_mem_Icc _)
  have hd : HasDerivAt f (p.derivative.eval (cos θ) * (-sin θ)) θ :=
    (p.hasDerivAt (cos θ)).comp θ (Real.hasDerivAt_cos θ)
  have hupper := angular_derivative_le hn hM hc hb hQ hQeval hd
  have hQneg : ∀ t : ℝ, (-Q).eval (angularUnit t) = angularUnit t ^ n * (-f t : ℝ) := by
    intro t
    rw [eval_neg, hQeval, Complex.ofReal_neg, mul_neg]
  have hlower := angular_derivative_le hn hM hc.neg
    (fun t ↦ by simpa only [Pi.neg_apply, abs_neg] using hb t) (natDegree_neg Q ▸ hQ) hQneg hd.neg
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-- Away from the endpoints, the sine factor gives the Markov constant. -/
private theorem abs_derivative_polynomial_le_of_arccos_ge {n : ℕ} (hn : 0 < n)
    (p : ℝ[X]) (hp : p.natDegree ≤ n) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 1) (hxθ : π / (2 * n) ≤ arccos x) :
    |p.derivative.eval x| ≤ (n : ℝ) ^ 2 * M := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let θ := arccos x
  have hθ : 0 ≤ θ := arccos_nonneg _
  have hθ' : θ ≤ π / 2 := arccos_le_pi_div_two.mpr hx.1
  have hcos : cos θ = x := cos_arccos (by linarith [hx.1]) hx.2
  have hsine : 1 / (n : ℝ) ≤ sin θ := calc
    _ = (2 / π) * (π / (2 * (n : ℝ))) := by
      have hπ := Real.pi_ne_zero
      field_simp
    _ ≤ (2 / π) * θ := mul_le_mul_of_nonneg_left hxθ (by positivity)
    _ ≤ sin θ := Real.mul_le_sin hθ hθ'
  have hb := abs_derivative_polynomial_cos_mul_sin_le hn p hp hM hbound θ
  rw [hcos, abs_mul, abs_neg, abs_of_nonneg ((one_div_pos.mpr hnR).le.trans hsine)] at hb
  have hh := (mul_le_mul_of_nonneg_left hsine (abs_nonneg (p.derivative.eval x))).trans hb
  rw [mul_one_div, div_le_iff₀ hnR] at hh
  nlinarith

open Polynomial.Chebyshev

/-- The monic nodal polynomial of the Chebyshev extrema. -/
private noncomputable def chebNodal (n : ℕ) : ℝ[X] :=
  Lagrange.nodal (Finset.range (n + 1)) (node n)

/-- The nodal polynomial in terms of the derivative of the Chebyshev polynomial. -/
private noncomputable def chebNodalScaled (n : ℕ) : ℝ[X] :=
  (X ^ 2 - 1) * (T ℝ n).derivative

/-- The first-kind derivative in angular coordinates. -/
private theorem derivative_T_real_cos_mul_sin (n : ℕ) (θ : ℝ) :
    (T ℝ n).derivative.eval (cos θ) * sin θ = n * sin (n * θ) := by
  rw [T_derivative_eq_U, eval_mul, eval_intCast, mul_assoc, U_real_cos]
  push_cast
  rw [sub_add_cancel]

/-- The endpoints and the critical points are roots of the scaled nodal polynomial. -/
private theorem chebNodalScaled_eval_node_eq_zero {n i : ℕ} (hi : i ≤ n) :
    (chebNodalScaled n).eval (node n i) = 0 := by
  rw [chebNodalScaled, eval_mul, eval_sub, eval_pow, eval_X, eval_one]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [node_eq_one, one_pow, sub_self, zero_mul]
  rcases eq_or_lt_of_le hi with rfl | hin
  · rw [node_eq_neg_one hi0.ne', neg_one_sq, sub_self, zero_mul]
  · have hnR : (0 : ℝ) < n := by exact_mod_cast (hi0.trans hin)
    let θ : ℝ := i * π / n
    have hθ₁ : 0 < θ := by positivity
    have hθ₂ : θ < π := by
      apply (div_lt_iff₀ hnR).2
      simpa only [mul_comm π (n : ℝ)] using
        mul_lt_mul_of_pos_right (show (i : ℝ) < n by exact_mod_cast hin) Real.pi_pos
    have he := derivative_T_real_cos_mul_sin n θ
    have harg : n * θ = i * π := by dsimp only [θ]; field_simp
    rw [harg, sin_nat_mul_pi, mul_zero] at he
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ₁ hθ₂
    have hz := (mul_eq_zero.mp he).resolve_right hsin.ne'
    simp only [node, θ, hz, mul_zero]

/-- The scaled nodal formula agrees with the Lagrange nodal polynomial up to a positive
constant. -/
private theorem chebNodalScaled_eq {n : ℕ} (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ chebNodalScaled n = C c * chebNodal n := by
  classical
  let P := chebNodalScaled n
  let Q := chebNodal n
  let S := (Finset.range (n + 1)).image (node n)
  have hS : S.card = n + 1 := by
    dsimp only [S]
    rw [Finset.card_image_of_injOn (strictAntiOn_node n).injOn, Finset.card_range]
  have hT : (T ℝ n).natDegree = n := by rw [natDegree_T]; simp
  have hleading : 0 < P.leadingCoeff := by
    dsimp only [P, chebNodalScaled]
    rw [leadingCoeff_mul, leadingCoeff_X_pow_sub_one (by decide : 0 < (2 : ℕ)),
      one_mul, leadingCoeff_derivative, hT, leadingCoeff_T]
    positivity
  have hP0 : P ≠ 0 := by intro h; simp [h] at hleading
  have hL0 : ((X : ℝ[X]) ^ 2 - 1) ≠ 0 := fun h ↦ hP0 (by simp [P, chebNodalScaled, h])
  have hD0 : (T ℝ n).derivative ≠ 0 := fun h ↦ hP0 (by simp [P, chebNodalScaled, h])
  have hP : P.natDegree = n + 1 := by
    dsimp only [P, chebNodalScaled]
    rw [natDegree_mul hL0 hD0, ← C_1, natDegree_X_pow_sub_C, natDegree_derivative, hT]
    omega
  have hQ : Q.natDegree = n + 1 := by
    dsimp only [Q, chebNodal]
    rw [Lagrange.natDegree_nodal, Finset.card_range]
  have hQ0 : Q ≠ 0 := Lagrange.nodal_ne_zero
  have hPr : P.roots = S.val :=
    roots_eq_of_natDegree_le_card_of_ne_zero (fun y hy ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact chebNodalScaled_eval_node_eq_zero (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      (by rw [hP, hS]) hP0
  have hQr : Q.roots = S.val :=
    roots_eq_of_natDegree_le_card_of_ne_zero (fun y hy ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact Lagrange.eval_nodal_at_node hj)
      (by rw [hQ, hS]) hQ0
  have hM : Q.Monic := Lagrange.nodal_monic
  have hp := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
    (by rw [hPr, Finset.card_val, hP, hS])
  have hq := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := Q)
    (by rw [hQr, Finset.card_val, hQ, hS])
  rw [hM.leadingCoeff, C_1, one_mul] at hq
  rw [hPr, ← hQr, hq] at hp
  exact ⟨P.leadingCoeff, hleading, hp.symm⟩

/-- The Chebyshev differential equation gives the derivative of the scaled nodal polynomial. -/
private theorem chebNodalScaled_derivative_eval (n : ℕ) (x : ℝ) :
    (chebNodalScaled n).derivative.eval x =
      x * (T ℝ n).derivative.eval x + (n : ℝ) ^ 2 * (T ℝ n).eval x := by
  have he := congrArg (Polynomial.eval x)
    (one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) (n : ℤ))
  simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_intCast,
    Function.iterate_succ_apply', Function.iterate_zero_apply] at he
  push_cast at he
  simp only [chebNodalScaled, derivative_mul, derivative_sub, derivative_X_pow,
    derivative_one, sub_zero, eval_add, eval_mul, eval_sub, eval_X, eval_pow, eval_C,
    eval_one]
  linear_combination -he

/-- Near the right endpoint, the nodal polynomial is nonpositive and increasing. -/
private theorem chebNodal_signs {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc 0 1)
    (hxθ : arccos x ≤ π / (2 * n)) :
    (chebNodal n).eval x ≤ 0 ∧ 0 ≤ (chebNodal n).derivative.eval x := by
  let θ := arccos x
  have hθ : 0 ≤ θ := arccos_nonneg _
  have hθlt : θ < π := (arccos_le_pi_div_two.mpr hx.1).trans_lt (by linarith [Real.pi_pos])
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) ≤ n * θ := mul_nonneg hnR.le hθ
  have harg : n * θ ≤ π / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mp hxθ
    nlinarith
  have hcos : cos θ = x := cos_arccos (by linarith [hx.1]) hx.2
  have hTc : 0 ≤ (T ℝ n).eval x := by
    rw [← hcos, T_real_cos, Int.cast_natCast]
    exact cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], harg⟩
  have hTd : 0 ≤ (T ℝ n).derivative.eval x := by
    rcases eq_or_lt_of_le hθ with hθ0 | hp
    · rw [← hcos, ← hθ0, cos_zero, derivative_T_eval_one]
      positivity
    · have hsin := Real.sin_pos_of_pos_of_lt_pi hp hθlt
      have h := derivative_T_real_cos_mul_sin n θ
      rw [hcos] at h
      by_contra! hneg
      have hm := mul_neg_of_neg_of_pos hneg hsin
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hpos (by linarith [Real.pi_pos])
      linarith [mul_nonneg hnR.le hs]
  obtain ⟨c, hc, hP⟩ := chebNodalScaled_eq hn
  constructor
  · have h : (chebNodalScaled n).eval x ≤ 0 := by
      rw [chebNodalScaled, eval_mul, eval_sub, eval_pow, eval_X, eval_one]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hx.1, hx.2]) hTd
    rw [hP, eval_mul, eval_C] at h
    by_contra! hR
    exact not_lt_of_ge h (mul_pos hc hR)
  · have h : 0 ≤ (chebNodalScaled n).derivative.eval x := by
      rw [chebNodalScaled_derivative_eval]
      exact add_nonneg (mul_nonneg hx.1 hTd) (mul_nonneg (sq_nonneg _) hTc)
    rw [hP, derivative_C_mul, eval_mul, eval_C] at h
    exact (mul_nonneg_iff_of_pos_left hc).mp h

/-- In the right endpoint range, only the node at one can lie above the argument. -/
private theorem chebNode_lt_of_arccos_le {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc 0 1)
    (hxθ : arccos x ≤ π / (2 * n)) {i : ℕ} (hi : i ≤ n) (hi0 : i ≠ 0) :
    node n i < x := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hxcos := cos_arccos (by linarith [hx.1] : -1 ≤ x) hx.2
  have he : π / (2 * (n : ℝ)) < π / (n : ℝ) :=
    div_lt_div_of_pos_left Real.pi_pos hnR (by linarith)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hπn : π / (n : ℝ) ≤ π := (div_le_iff₀ hnR).2 (by nlinarith [Real.pi_pos])
  have hnode : node n 1 < x := by
    rw [node, Nat.cast_one, one_mul, ← hxcos]
    exact strictAntiOn_cos ⟨arccos_nonneg _, arccos_le_pi _⟩
      ⟨by positivity, hπn⟩ (hxθ.trans_lt he)
  have hj : node n i ≤ node n 1 :=
    (strictAntiOn_node n).antitoneOn
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (by omega)
  exact hj.trans_lt hnode

/-- The nodal product after omitting one node has nonnegative derivative near one. -/
private theorem chebNodal_erase_derivative_nonneg {n i : ℕ} {x : ℝ}
    (hi : i ∈ Finset.range (n + 1)) (h : ∀ j ≤ n, j ≠ 0 → node n j < x)
    (hN₀ : (chebNodal n).eval x ≤ 0) (hN₁ : 0 ≤ (chebNodal n).derivative.eval x) :
    0 ≤ (Lagrange.nodal ((Finset.range (n + 1)).erase i) (node n)).derivative.eval x := by
  let s := Finset.range (n + 1)
  let v := node n
  by_cases hi0 : i = 0
  · subst i
    rw [Lagrange.derivative_nodal, eval_finsetSum]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [Lagrange.eval_nodal]
    refine Finset.prod_nonneg fun k hk ↦ sub_nonneg.mpr ?_
    have hk' := Finset.mem_erase.mp ((Finset.mem_erase.mp hk).2)
    exact (h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk'.2)) hk'.1).le
  let B := Lagrange.nodal (s.erase i) v
  have hmul : chebNodal n = (X - C (v i)) * B := Lagrange.nodal_eq_mul_nodal_erase hi
  have hpos := sub_pos.mpr (h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hi0)
  rw [hmul, eval_mul, eval_sub, eval_X, eval_C] at hN₀
  have hB : B.eval x ≤ 0 := by
    by_contra! hB
    exact not_lt_of_ge hN₀ (mul_pos hpos hB)
  rw [hmul, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C] at hN₁
  exact (mul_nonneg_iff_of_pos_left hpos).mp (by linarith)

/-- The Lagrange basis derivatives have alternating signs near one. -/
private theorem chebBasis_derivative_sign {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc 0 1)
    (hxθ : arccos x ≤ π / (2 * n)) {i : ℕ} (hi : i ∈ Finset.range (n + 1)) :
    0 ≤ (-1 : ℝ) ^ i * (Lagrange.basis (Finset.range (n + 1)) (node n) i).derivative.eval x := by
  obtain ⟨h0, h1⟩ := chebNodal_signs hn hx hxθ
  have hB := chebNodal_erase_derivative_nonneg hi
    (fun j hj hj0 ↦ chebNode_lt_of_arccos_le hn hx hxθ hj hj0) h0 h1
  have hW : 0 ≤ (-1 : ℝ) ^ i * Lagrange.nodalWeight (Finset.range (n + 1)) (node n) i := by
    rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal]
    have h := inv_pos.mpr (zero_lt_prod_node_sub_node (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    simpa only [mul_inv, ← inv_pow, inv_neg_one] using h.le
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi, ← Lagrange.nodal_erase_eq_nodal_div hi,
    derivative_C_mul, eval_mul, eval_C, ← mul_assoc]
  exact mul_nonneg hW hB

/-- Differentiate the interpolation formula at Chebyshev extrema. -/
private theorem eval_derivative_cheb_interpolate {n : ℕ} (p : ℝ[X]) (hp : p.natDegree ≤ n)
    (x : ℝ) : p.derivative.eval x = ∑ i ∈ Finset.range (n + 1),
      p.eval (node n i) * (Lagrange.basis (Finset.range (n + 1)) (node n) i).derivative.eval x := by
  have hdeg : p.degree < ↑((Finset.range (n + 1)).card) := by
    refine (degree_le_of_natDegree_le hp).trans_lt ?_
    rw [Finset.card_range, Nat.cast_lt]
    exact Nat.lt_succ_self _
  have he := Lagrange.eq_interpolate (strictAntiOn_node n).injOn hdeg
  have h := congrArg (fun q : ℝ[X] ↦ q.derivative.eval x) he
  simpa only [Lagrange.interpolate_apply, derivative_sum, derivative_C_mul,
    eval_finsetSum, eval_mul, eval_C] using h

/-- Near one, the Chebyshev polynomial attains the derivative bound on the nodal data. -/
private theorem abs_derivative_polynomial_le_of_arccos_le {n : ℕ} (hn : 0 < n)
    (p : ℝ[X]) (hp : p.natDegree ≤ n) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 1) (hxθ : arccos x ≤ π / (2 * n)) :
    |p.derivative.eval x| ≤ (n : ℝ) ^ 2 * M := by
  let c (i : ℕ) := (Lagrange.basis (Finset.range (n + 1)) (node n) i).derivative.eval x
  have hsign (i) (hi : i ∈ Finset.range (n + 1)) :
      |c i| = (T ℝ n).eval (node n i) * c i := by
    have hn' := chebBasis_derivative_sign hn hx hxθ hi
    have hi' : i ∈ Finset.Iic n := Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    rw [eval_T_real_node hi', ← abs_of_nonneg hn', abs_mul, abs_neg_one_pow, one_mul]
  have hTp : (T ℝ n).natDegree ≤ n := by simp [natDegree_T]
  have hTb : |(T ℝ n).derivative.eval x| ≤ (n : ℝ) ^ 2 := by
    have h' := abs_iterate_derivative_T_real_le (n : ℤ) 1
      (by rw [abs_of_nonneg hx.1]; exact hx.2)
    rw [Function.iterate_one, derivative_T_eval_one] at h'
    exact_mod_cast h'
  rw [eval_derivative_cheb_interpolate p hp x]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), |p.eval (node n i) * c i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), M * |c i| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound _ node_mem_Icc) (abs_nonneg _)
    _ = M * (T ℝ n).derivative.eval x := by
      rw [eval_derivative_cheb_interpolate _ hTp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by
        dsimp only [c] at hsign
        rw [hsign i hi]
    _ ≤ _ := by
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hTb) hM

/-- Combine the angular and endpoint bounds on the right half of the interval. -/
private theorem abs_derivative_polynomial_le_on_nonneg {n : ℕ} (hn : 0 < n)
    (p : ℝ[X]) (hp : p.natDegree ≤ n) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 1) : |p.derivative.eval x| ≤ (n : ℝ) ^ 2 * M := by
  rcases le_total (arccos x) (π / (2 * n)) with h | h
  · exact abs_derivative_polynomial_le_of_arccos_le hn p hp hM hbound hx h
  · exact abs_derivative_polynomial_le_of_arccos_ge hn p hp hM hbound hx h

/-- Reflection gives the derivative bound on the left half, including the endpoint. -/
private theorem abs_derivative_polynomial_le {n : ℕ} (p : ℝ[X]) (hp : p.natDegree ≤ n)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (-1) 1) : |p.derivative.eval x| ≤ (n : ℝ) ^ 2 * M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [eq_C_of_natDegree_le_zero hp, derivative_C, eval_zero, abs_zero]
    norm_num
  rcases le_or_gt 0 x with hx0 | hx0
  · exact abs_derivative_polynomial_le_on_nonneg hn p hp hM hbound ⟨hx0, hx.2⟩
  let q := p.comp (-X)
  have hq : q.natDegree ≤ n := natDegree_comp_le.trans (by simpa using hp)
  have hqB (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : |q.eval t| ≤ M := by
    dsimp only [q]
    rw [eval_comp, eval_neg, eval_X]
    exact hbound (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hx' : -x ∈ Icc (0 : ℝ) 1 := ⟨neg_nonneg.mpr hx0.le, by linarith [hx.1]⟩
  have hre := abs_derivative_polynomial_le_on_nonneg hn q hq hM hqB hx'
  simpa only [q, derivative_comp, derivative_neg, derivative_X, eval_mul, eval_comp,
    eval_neg, eval_X, eval_one, neg_neg, mul_neg_one, neg_one_mul, abs_neg] using hre

/-- **47.24**. Markov's sharp first-derivative bound on the closed interval. -/
theorem polynomial_markov {n : ℕ} (p : ℝ[X]) (hp : p.natDegree ≤ n)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |p.derivative.eval x| ≤ (n : ℝ) ^ 2 * ‖polynomialOnApproximationInterval p‖ := by
  refine abs_derivative_polynomial_le p hp (norm_nonneg _) ?_ hx
  intro t ht
  have h := ContinuousMap.norm_coe_le_norm (polynomialOnApproximationInterval p) ⟨t, ht⟩
  simpa only [polynomialOnApproximationInterval, ContinuousMap.coe_mk, Real.norm_eq_abs] using h

end CKMA
