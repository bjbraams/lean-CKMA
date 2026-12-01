/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.OrthogonalPolynomial.Basic
public import CKMA.Analysis.OrthogonalPolynomial.MomentExistence.Carleman
public import Mathlib.LinearAlgebra.Matrix.PosDef

import CKMA.Analysis.OrthogonalPolynomial.MomentExistence.Representation
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Sequence

/-!
# Moment existence, Jacobi recurrences and Carleman uniqueness

Finite Hankel positivity characterizes real moment existence, with once-shifted
positivity selecting half-line measures. Moment functionals express the equivalent
positivity on polynomial squares. Positive Jacobi edge coefficients determine a monic
orthogonal family and a Favard probability measure. Extended Carleman divergence
criteria give Hamburger and Stieltjes uniqueness, including zero moments.
The quadratic-form identity uses Mathlib's `Polynomial.lsum` and matrix positivity API.
The existence proofs use positive polynomial functionals and the Riesz representation theorems.
For Favard's theorem the moment functional is evaluation in a symmetric Jacobi operator at its
first coordinate vector.

Sources: GAPS 48.4, 48.32, 48.33 and 48.36.

## Main definitions

* `CKMA.momentFunctional`: linear functional on `ℝ[X]` sending `X ^ n` to `s n`.
* `CKMA.momentHankelMatrix`: finite shifted Hankel matrix of a moment sequence.
* `CKMA.HasPositiveHankelMatrices`: positive semidefiniteness of all unshifted Hankel matrices.
* `CKMA.RepresentsRealMoments`: finite Borel measure with moments `s`.
* `CKMA.jacobiMonicPolynomial`: monic orthogonal polynomial sequence defined by a three-term
  recurrence.
* `CKMA.HamburgerCarlemanCondition`: Carleman divergence condition for the Hamburger moment problem.
* `CKMA.StieltjesCarlemanCondition`: Carleman divergence condition for the Stieltjes moment problem.

## Main results

* `CKMA.hamburger_moment_iff`: Hamburger moment existence theorem.
* `CKMA.stieltjes_moment_iff`: Stieltjes moment existence theorem.
* `CKMA.hasPositiveHankelMatrices_iff_momentFunctional_mul_self_nonneg`: equivalence of Hankel
  positivity and nonnegativity of `momentFunctional` on polynomial squares.
* `CKMA.exists_favard_measure`: Favard's theorem for monic Jacobi recurrences.
* `CKMA.measure_eq_of_hamburgerCarleman`: Carleman uniqueness for the Hamburger moment problem.
* `CKMA.measure_eq_of_stieltjesCarleman`: Carleman uniqueness for the Stieltjes moment problem.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Polynomial
open scoped BigOperators ENNReal Matrix

/-- The moment functional on real polynomials, defined by linear extension from monomials. -/
@[expose]
def momentFunctional (s : ℕ → ℝ) (p : ℝ[X]) : ℝ := p.sum (fun n c ↦ c * s n)

/-- Unfolding lemma for `momentFunctional`: `L(p) = ∑ₙ pₙ sₙ`. -/
theorem momentFunctional_def (s : ℕ → ℝ) (p : ℝ[X]) :
    momentFunctional s p = p.sum (fun n c ↦ c * s n) :=
  rfl

/-- The moment functional as a real linear map. -/
@[expose]
def momentFunctionalLinear (s : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun n ↦ (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (s n)

/-- The linear map agrees with the moment functional. -/
theorem momentFunctionalLinear_apply (s : ℕ → ℝ) (p : ℝ[X]) :
    momentFunctionalLinear s p = momentFunctional s p := rfl

/-- The moment functional sends the monomial `c Xⁿ` to `c sₙ`. -/
@[simp]
theorem momentFunctional_monomial (s : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    momentFunctional s (monomial n c) = c * s n := by
  simp [momentFunctional]

/-- A finite shifted Hankel matrix. -/
@[expose]
def momentHankelMatrix (s : ℕ → ℝ) (shift n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ s (i.val + j.val + shift)

/-- The entries of the shifted Hankel matrix are `s (i + j + shift)`. -/
@[simp]
theorem momentHankelMatrix_apply (s : ℕ → ℝ) (shift n : ℕ) (i j : Fin n) :
    momentHankelMatrix s shift n i j = s (i.val + j.val + shift) :=
  rfl

/-- Positivity of every unshifted finite Hankel matrix. -/
@[expose]
def HasPositiveHankelMatrices (s : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, (momentHankelMatrix s 0 n).PosSemidef

/-- `HasPositiveHankelMatrices s` means that every unshifted Hankel matrix is positive
semidefinite. -/
theorem hasPositiveHankelMatrices_iff {s : ℕ → ℝ} :
    HasPositiveHankelMatrices s ↔ ∀ n : ℕ, (momentHankelMatrix s 0 n).PosSemidef :=
  Iff.rfl

/-- Hankel positivity makes every even moment nonnegative. -/
theorem HasPositiveHankelMatrices.nonneg_even {s : ℕ → ℝ}
    (hs : HasPositiveHankelMatrices s) (n : ℕ) : 0 ≤ s (2 * n) := by
  have h := (hs (n + 1)).diag_nonneg (i := Fin.last n)
  simpa [momentHankelMatrix, two_mul] using h

/-- The moment of a finite monomial sum squared is the Hankel quadratic form of its
coefficient vector. -/
theorem momentFunctional_sum_monomial_mul_self (s : ℕ → ℝ) {n : ℕ} (x : Fin n → ℝ) :
    momentFunctional s ((∑ i, Polynomial.monomial i.val (x i)) *
      (∑ j, Polynomial.monomial j.val (x j))) =
      x ⬝ᵥ ((momentHankelMatrix s 0 n) *ᵥ x) := by
  rw [← momentFunctionalLinear_apply, Finset.sum_mul_sum, map_sum]
  simp_rw [map_sum, Polynomial.monomial_mul_monomial]
  simp only [momentFunctionalLinear, Polynomial.lsum_apply, Polynomial.sum_monomial_index,
    LinearMap.smulRight_apply, LinearMap.id_apply, smul_eq_mul, zero_mul]
  simp only [dotProduct, Matrix.mulVec, momentHankelMatrix, Nat.add_zero]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Hankel positivity is equivalently positivity of the moment functional on polynomial squares. -/
theorem hasPositiveHankelMatrices_iff_momentFunctional_mul_self_nonneg
    (s : ℕ → ℝ) :
    HasPositiveHankelMatrices s ↔ ∀ p : ℝ[X], 0 ≤ momentFunctional s (p * p) := by
  constructor
  · intro hs p
    let n := p.natDegree + 1
    let x : Fin n → ℝ := fun i ↦ p.coeff i.val
    have hp : (∑ i : Fin n, Polynomial.monomial i.val (x i)) = p := by
      dsimp only [x]
      rw [Fin.sum_univ_eq_sum_range
        (fun i : ℕ ↦ Polynomial.monomial i (p.coeff i))]
      exact p.as_sum_range.symm
    have hh := (hs n).dotProduct_mulVec_nonneg x
    simp only [star_trivial] at hh
    rw [← momentFunctional_sum_monomial_mul_self s x, hp] at hh
    simpa only [star_trivial] using hh
  · intro h n
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.isHermitian_iff_isSymm.mpr
      ext i j
      simp only [Matrix.transpose_apply, momentHankelMatrix, add_comm]
    · intro x
      simpa only [star_trivial, momentFunctional_sum_monomial_mul_self s x] using
        h (∑ i, Polynomial.monomial i.val (x i))

/-- A representing measure integrates polynomial evaluations to the moment functional. -/
theorem RepresentsRealMoments.integral_eval_eq_momentFunctional {μ : Measure ℝ} {s : ℕ → ℝ}
    (hμ : RepresentsRealMoments μ s) (p : ℝ[X]) :
    (∫ x, p.eval x ∂μ) = momentFunctionalLinear s p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, ← hp, ← hq]
    simp only [eval_add]
    exact integral_add (hμ.1.integrable_eval p) (hμ.1.integrable_eval q)
  | monomial n a =>
    simp only [eval_monomial, integral_const_mul, hμ.2, momentFunctionalLinear_apply,
      momentFunctional_monomial]

/-- **48.32**: Hamburger's existence theorem, allowing zero mass. -/
theorem hamburger_moment_iff (s : ℕ → ℝ) :
    HasPositiveHankelMatrices s ↔ ∃ μ : Measure ℝ, RepresentsRealMoments μ s := by
  rw [hasPositiveHankelMatrices_iff_momentFunctional_mul_self_nonneg]
  constructor
  · intro h
    have hpos (p : ℝ[X]) (hp : ∀ x, 0 ≤ p.eval x) : 0 ≤ momentFunctionalLinear s p := by
      obtain ⟨a, b, rfl⟩ := exists_eq_square_add_square_of_eval_nonneg p hp
      rw [map_add, pow_two, pow_two, momentFunctionalLinear_apply, momentFunctionalLinear_apply]
      exact add_nonneg (h a) (h b)
    obtain ⟨μ, hμ⟩ := exists_measure_integral_eval_of_nonneg (momentFunctionalLinear s) hpos
    refine ⟨μ, ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩
    · simpa only [eval_pow, eval_X] using (hμ (X ^ n)).1
    · simpa only [eval_pow, eval_X, momentFunctionalLinear_apply, X_pow_eq_monomial,
        momentFunctional_monomial, eval_monomial, one_mul] using (hμ (X ^ n)).2
  · rintro ⟨μ, hμ⟩ p
    rw [← momentFunctionalLinear_apply, ← hμ.integral_eval_eq_momentFunctional]
    exact integral_nonneg fun x ↦ by rw [eval_mul]; exact mul_self_nonneg _

/-- Shifting the sequence by one corresponds to multiplication by the indeterminate. -/
private theorem momentFunctionalLinear_shift (s : ℕ → ℝ) (p : ℝ[X]) :
    momentFunctionalLinear (fun n ↦ s (n + 1)) p = momentFunctionalLinear s (X * p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [X_mul_monomial, momentFunctionalLinear_apply, momentFunctionalLinear_apply]
    simp only [momentFunctional_monomial]

/-- The even and odd coefficients express a polynomial as a polynomial in `X²` plus
`X` times a polynomial in `X²`. -/
private theorem exists_expand_two_add_X_mul_expand_two (p : ℝ[X]) :
    ∃ a b : ℝ[X], p = expand ℝ 2 a + X * expand ℝ 2 b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, b, rfl⟩ := hp
    obtain ⟨c, d, rfl⟩ := hq
    refine ⟨a + c, b + d, ?_⟩
    simp only [map_add, mul_add]
    abel
  | monomial n a =>
    have h : n / 2 * 2 + n % 2 = n := by omega
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · refine ⟨monomial (n / 2) a, 0, ?_⟩
      simpa only [map_zero, mul_zero, add_zero, expand_monomial, h0, add_zero] using
        congrArg (fun k ↦ monomial k a) h.symm
    · refine ⟨0, monomial (n / 2) a, ?_⟩
      simpa only [map_zero, zero_add, expand_monomial, X_mul_monomial, Nat.succ_eq_add_one,
        h1, add_comm] using congrArg (fun k ↦ monomial k a) h.symm

/-- A sequence placed at the even indices, with zero odd-index values. -/
private def evenMomentSequence (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then s (n / 2) else 0

/-- The even-index values of the interleaved moment sequence. -/
private theorem evenMomentSequence_even (s : ℕ → ℝ) (n : ℕ) : evenMomentSequence s (n * 2) = s n := by
  have h₁ : n * 2 % 2 = 0 := by omega
  have h₂ : n * 2 / 2 = n := by omega
  simp [evenMomentSequence, h₁, h₂]

/-- The odd-index values of the interleaved moment sequence vanish. -/
private theorem evenMomentSequence_odd (s : ℕ → ℝ) (n : ℕ) :
    evenMomentSequence s (n * 2 + 1) = 0 := by
  simp [evenMomentSequence]

/-- The interleaved functional recovers the original functional on polynomials in `X²`. -/
private theorem momentFunctionalLinear_evenMomentSequence_expand (s : ℕ → ℝ) (p : ℝ[X]) :
    momentFunctionalLinear (evenMomentSequence s) (expand ℝ 2 p) =
      momentFunctionalLinear s p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    simp only [expand_monomial, momentFunctionalLinear_apply, momentFunctional_monomial,
      evenMomentSequence_even]

/-- The interleaved functional vanishes on odd polynomials. -/
private theorem momentFunctionalLinear_evenMomentSequence_X_mul_expand (s : ℕ → ℝ) (p : ℝ[X]) :
    momentFunctionalLinear (evenMomentSequence s) (X * expand ℝ 2 p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, add_zero]
  | monomial n a =>
    simp only [expand_monomial, X_mul_monomial, momentFunctionalLinear_apply,
      momentFunctional_monomial, evenMomentSequence_odd, mul_zero]

/-- Unshifted and shifted Hankel positivity imply Hankel positivity for the even interleaving. -/
private theorem hasPositiveHankelMatrices_evenMomentSequence {s : ℕ → ℝ}
    (h : HasPositiveHankelMatrices s) (hshift : HasPositiveHankelMatrices (fun n ↦ s (n + 1))) :
    HasPositiveHankelMatrices (evenMomentSequence s) := by
  rw [hasPositiveHankelMatrices_iff_momentFunctional_mul_self_nonneg] at h hshift ⊢
  intro p
  obtain ⟨a, b, rfl⟩ := exists_expand_two_add_X_mul_expand_two p
  let A := expand ℝ 2
  have heq : (A a + X * A b) * (A a + X * A b) =
      A (a * a + X * (b * b)) + X * A ((a + a) * b) := by
    simp only [A, map_add, map_mul, expand_X]
    ring
  rw [← momentFunctionalLinear_apply, heq, map_add,
    momentFunctionalLinear_evenMomentSequence_expand,
    momentFunctionalLinear_evenMomentSequence_X_mul_expand, add_zero, map_add,
    ← momentFunctionalLinear_shift, momentFunctionalLinear_apply, momentFunctionalLinear_apply]
  exact add_nonneg (h a) (hshift b)

/-- **48.33**: Stieltjes existence requires unshifted and once-shifted Hankel positivity. -/
theorem stieltjes_moment_iff (s : ℕ → ℝ) :
    (HasPositiveHankelMatrices s ∧ ∀ n : ℕ, (momentHankelMatrix s 1 n).PosSemidef) ↔
      ∃ μ : Measure ℝ, RepresentsRealMoments μ s ∧ μ (Set.Ici (0 : ℝ))ᶜ = 0 := by
  have hshift : (∀ n : ℕ, (momentHankelMatrix s 1 n).PosSemidef) ↔
      HasPositiveHankelMatrices (fun n ↦ s (n + 1)) := Iff.rfl
  rw [hshift]
  constructor
  · rintro ⟨h, hshift⟩
    obtain ⟨μ, hμ⟩ := (hamburger_moment_iff (evenMomentSequence s)).mp
      (hasPositiveHankelMatrices_evenMomentSequence h hshift)
    let square := fun x : ℝ ↦ x ^ 2
    have hm : Measurable square := (continuous_id.pow 2).measurable
    refine ⟨μ.map square, ⟨fun n ↦ ?_, fun n ↦ ?_⟩, ?_⟩
    · refine (integrable_map_measure (g := fun x : ℝ ↦ x ^ n) ((continuous_id.pow n).aestronglyMeasurable) hm.aemeasurable).2 ?_
      have hcomp : (fun x : ℝ ↦ x ^ n) ∘ square = fun x : ℝ ↦ x ^ (n * 2) := by
        funext x
        simp only [Function.comp_apply, square, ← pow_mul, Nat.mul_comm 2 n]
      rw [hcomp]
      exact hμ.1 (n * 2)
    · rw [integral_map hm.aemeasurable (f := fun x : ℝ ↦ x ^ n) ((continuous_id.pow n).aestronglyMeasurable)]
      simp only [square, ← pow_mul, Nat.mul_comm 2 n, hμ.2, evenMomentSequence_even]
    · rw [Measure.map_apply hm measurableSet_Ici.compl]
      have hempty : square ⁻¹' (Set.Ici (0 : ℝ))ᶜ = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx (sq_nonneg x)
      rw [hempty, measure_empty]
  · rintro ⟨μ, hμ, hμs⟩
    refine ⟨(hamburger_moment_iff s).mpr ⟨μ, hμ⟩, ?_⟩
    rw [hasPositiveHankelMatrices_iff_momentFunctional_mul_self_nonneg]
    intro p
    rw [← momentFunctionalLinear_apply, momentFunctionalLinear_shift,
      ← hμ.integral_eval_eq_momentFunctional]
    apply integral_nonneg_of_ae
    filter_upwards [ae_iff.mpr hμs] with x (hx : 0 ≤ x)
    rw [eval_mul, eval_mul, eval_X]
    exact mul_nonneg hx (mul_self_nonneg _)

/-- The monic Jacobi recurrence with edge coefficients `a n` between sites `n` and `n+1`. -/
@[expose]
def jacobiMonicPolynomial (a b : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - C (b 0)
  | n + 2 => (X - C (b (n + 1))) * jacobiMonicPolynomial a b (n + 1) -
      C (a n ^ 2) * jacobiMonicPolynomial a b n

/-- The Jacobi family starts with the constant polynomial one. -/
theorem jacobiMonicPolynomial_zero (a b : ℕ → ℝ) : jacobiMonicPolynomial a b 0 = 1 := by
  simp [jacobiMonicPolynomial]

/-- The second Jacobi polynomial is `X-b₀`. -/
theorem jacobiMonicPolynomial_one (a b : ℕ → ℝ) :
    jacobiMonicPolynomial a b 1 = X - C (b 0) := by
  simp [jacobiMonicPolynomial]

/-- The declared recurrence equation, including its normalization of the off-diagonal square. -/
theorem jacobiMonicPolynomial_recurrence (a b : ℕ → ℝ) (n : ℕ) :
    jacobiMonicPolynomial a b (n + 2) =
      (X - C (b (n + 1))) * jacobiMonicPolynomial a b (n + 1) -
        C (a n ^ 2) * jacobiMonicPolynomial a b n := by
  simp [jacobiMonicPolynomial]

local notation "V" => ℕ →₀ ℝ

/-- The symmetric tridiagonal entries with diagonal `b` and edge coefficients `a`. -/
private def jacobiMatrixEntry (a b : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i + 1 = j then a i else if i = j then b i else if j + 1 = i then a j else 0

/-- The Jacobi entries are symmetric in the two coordinates. -/
private theorem jacobiMatrixEntry_symm (a b : ℕ → ℝ) (i j : ℕ) :
    jacobiMatrixEntry a b i j = jacobiMatrixEntry a b j i := by
  by_cases h : i = j
  · subst j
    rfl
  · by_cases h₁ : i + 1 = j
    · have h₂ : j + 1 ≠ i := by omega
      simp [jacobiMatrixEntry, h₁, h₂, Ne.symm h]
    · by_cases h₂ : j + 1 = i
      · simp [jacobiMatrixEntry, h₁, h₂, h]
      · simp [jacobiMatrixEntry, h₁, h₂, h, Ne.symm h]

/-- Each Jacobi column has support in three consecutive indices. -/
private def jacobiMatrixColumn (a b : ℕ → ℝ) (i : ℕ) : V :=
  Finsupp.onFinset {i + 1, i, i - 1} (jacobiMatrixEntry a b i) (by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    unfold jacobiMatrixEntry at hj
    split_ifs at hj with h₁ h₂ h₃
    · exact Or.inl h₁.symm
    · exact Or.inr (Or.inl h₂.symm)
    · exact Or.inr (Or.inr (by omega))
    · exact (hj rfl).elim)

/-- The Jacobi operator on finitely supported sequences. -/
private def jacobiOperator (a b : ℕ → ℝ) : Module.End ℝ V :=
  Finsupp.linearCombination ℝ (jacobiMatrixColumn a b)

/-- The Jacobi operator sends a single vector to a multiple of its column. -/
private theorem jacobiOperator_single (a b : ℕ → ℝ) (i j : ℕ) (c : ℝ) :
    jacobiOperator a b (Finsupp.single i c) j = c * jacobiMatrixEntry a b i j := by
  simp only [jacobiOperator, Finsupp.linearCombination_single, Finsupp.smul_apply,
    smul_eq_mul, jacobiMatrixColumn, Finsupp.onFinset_apply]

/-- The Euclidean pairing of finitely supported real sequences. -/
private def jacobiPairing : LinearMap.BilinForm ℝ V :=
  Finsupp.linearCombination ℝ (fun n ↦ Finsupp.lapply n)

/-- The pairing is a finite sum over the support of the first argument. -/
private theorem jacobiPairing_apply (u v : V) : jacobiPairing u v = u.sum (fun i c ↦ c * v i) := by
  rw [jacobiPairing, Finsupp.linearCombination_apply]
  exact map_sum (LinearMap.applyₗ v) (fun i ↦ u i • Finsupp.lapply i) u.support

/-- Pairing with a single vector selects a coordinate in the second argument. -/
private theorem jacobiPairing_single_left (i : ℕ) (c : ℝ) (v : V) :
    jacobiPairing (Finsupp.single i c) v = c * v i := by
  simp only [jacobiPairing, Finsupp.linearCombination_single, LinearMap.smul_apply,
    Finsupp.lapply_apply, smul_eq_mul]

/-- Pairing with a single vector selects a coordinate in the first argument. -/
private theorem jacobiPairing_single_right (v : V) (i : ℕ) (c : ℝ) :
    jacobiPairing v (Finsupp.single i c) = c * v i := by
  have h : jacobiPairing.flip (Finsupp.single i c) = c • Finsupp.lapply i := by
    apply Finsupp.lhom_ext
    intro j d
    have hflip : jacobiPairing.flip (Finsupp.single i c) (Finsupp.single j d) =
        jacobiPairing (Finsupp.single j d) (Finsupp.single i c) := rfl
    rw [hflip, jacobiPairing_single_left, LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul]
    by_cases h : i = j
    · subst j
      simp [mul_comm]
    · simp [h, Ne.symm h]
  exact LinearMap.congr_fun h v

/-- The Jacobi operator is symmetric for the Euclidean pairing. -/
private theorem jacobiOperator_isAdjointPair (a b : ℕ → ℝ) :
    LinearMap.IsAdjointPair jacobiPairing jacobiPairing (jacobiOperator a b) (jacobiOperator a b) := by
  rw [LinearMap.isAdjointPair_iff_comp_eq_compl₂]
  apply Finsupp.lhom_ext
  intro i c
  apply Finsupp.lhom_ext
  intro j d
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, jacobiPairing_single_left,
    jacobiPairing_single_right, jacobiOperator_single]
  rw [jacobiMatrixEntry_symm a b i j]
  ring

/-- Every real polynomial of the Jacobi operator is symmetric. -/
private theorem jacobiPairing_aeval_isAdjointPair (a b : ℕ → ℝ) (p : ℝ[X]) :
    LinearMap.IsAdjointPair jacobiPairing jacobiPairing (aeval (jacobiOperator a b) p)
      (aeval (jacobiOperator a b) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, LinearMap.coe_add] using hp.add hq
  | monomial n c =>
    have hpow (k : ℕ) : LinearMap.IsAdjointPair jacobiPairing jacobiPairing
        ((jacobiOperator a b ^ k : Module.End ℝ V) : V → V)
        ((jacobiOperator a b ^ k : Module.End ℝ V) : V → V) := by
      induction k with
      | zero => simpa only [pow_zero] using LinearMap.isAdjointPair_one (B := jacobiPairing)
      | succ k ih =>
        simpa only [← pow_succ (jacobiOperator a b) k, ← pow_succ' (jacobiOperator a b) k] using
          ih.mul (jacobiOperator_isAdjointPair a b)
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.coe_smul]
    exact (hpow n).smul c

/-- Evaluation of a polynomial of the Jacobi operator on the first coordinate vector. -/
private def jacobiPolynomialVector (a b : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] V :=
  (LinearMap.applyₗ (Finsupp.single 0 1)).comp (aeval (jacobiOperator a b)).toLinearMap

/-- The first coordinate of the Jacobi polynomial vector defines a linear functional. -/
private def jacobiFunctional (a b : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  (Finsupp.lapply 0).comp (jacobiPolynomialVector a b)

/-- The functional of a product is the pairing of the two polynomial vectors. -/
private theorem jacobiFunctional_mul (a b : ℕ → ℝ) (p q : ℝ[X]) :
    jacobiFunctional a b (p * q) =
      jacobiPairing (jacobiPolynomialVector a b p) (jacobiPolynomialVector a b q) := by
  have h := jacobiPairing_aeval_isAdjointPair a b p
    (Finsupp.single 0 1) (jacobiPolynomialVector a b q)
  rw [jacobiPairing_single_left, one_mul] at h
  have heq : jacobiFunctional a b (p * q) =
      aeval (jacobiOperator a b) (p * q) (Finsupp.single 0 1) 0 := rfl
  rw [heq, map_mul, mul_apply_eq_comp]
  exact h.symm

/-- The Euclidean pairing of a vector with itself is nonnegative. -/
private theorem jacobiPairing_self_nonneg (u : V) : 0 ≤ jacobiPairing u u := by
  rw [jacobiPairing_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- A nonzero vector has positive squared Euclidean length. -/
private theorem jacobiPairing_self_pos {u : V} (hu : u ≠ 0) : 0 < jacobiPairing u u := by
  rw [jacobiPairing_apply, Finsupp.sum]
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hu
  exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨i, hi,
    mul_self_pos.mpr (Finsupp.mem_support_iff.mp hi)⟩


/-- The first Jacobi column has no lower neighbor. -/
private theorem jacobiOperator_single_zero (a b : ℕ → ℝ) (c : ℝ) :
    jacobiOperator a b (Finsupp.single 0 c) =
      Finsupp.single 1 (c * a 0) + Finsupp.single 0 (c * b 0) := by
  ext j
  rw [jacobiOperator_single]
  rcases j with _ | _ | j
  all_goals simp [jacobiMatrixEntry]

/-- Every later Jacobi column has its diagonal and both neighbors. -/
private theorem jacobiOperator_single_succ (a b : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    jacobiOperator a b (Finsupp.single (n + 1) c) =
      Finsupp.single (n + 2) (c * a (n + 1)) + Finsupp.single (n + 1) (c * b (n + 1)) +
        Finsupp.single n (c * a n) := by
  ext j
  rw [jacobiOperator_single]
  by_cases hup : j = n + 2
  · subst j
    simp [jacobiMatrixEntry]
  by_cases hdiag : j = n + 1
  · subst j
    simp [jacobiMatrixEntry]
  by_cases hlow : j = n
  · subst j
    have h : n + 1 + 1 ≠ n := by omega
    simp [jacobiMatrixEntry, h]
  simp [jacobiMatrixEntry, Ne.symm hup, Ne.symm hdiag, hlow]

/-- The constant polynomial one returns the first coordinate vector. -/
private theorem jacobiPolynomialVector_one (a b : ℕ → ℝ) :
    jacobiPolynomialVector a b 1 = Finsupp.single 0 1 := by
  have heq : jacobiPolynomialVector a b 1 = aeval (jacobiOperator a b) 1 (Finsupp.single 0 1) := rfl
  rw [heq, map_one, one_apply_eq_self]

/-- Multiplication by the indeterminate acts by the Jacobi operator. -/
private theorem jacobiPolynomialVector_X_mul (a b : ℕ → ℝ) (p : ℝ[X]) :
    jacobiPolynomialVector a b (X * p) =
      jacobiOperator a b (jacobiPolynomialVector a b p) := by
  have heq : jacobiPolynomialVector a b (X * p) =
      aeval (jacobiOperator a b) (X * p) (Finsupp.single 0 1) := rfl
  rw [heq, map_mul, aeval_X, mul_apply_eq_comp]
  rfl

/-- Multiplication by a constant polynomial scales the polynomial vector. -/
private theorem jacobiPolynomialVector_C_mul (a b : ℕ → ℝ) (c : ℝ) (p : ℝ[X]) :
    jacobiPolynomialVector a b (C c * p) = c • jacobiPolynomialVector a b p := by
  rw [← smul_eq_C_mul, map_smul]

/-- The recurrence sends the degree-`n` monic polynomial to the `n`-th coordinate vector
scaled by the product of the preceding edge coefficients. -/
private theorem jacobiPolynomialVector_jacobiMonicPolynomial (a b : ℕ → ℝ) (n : ℕ) :
    jacobiPolynomialVector a b (jacobiMonicPolynomial a b n) =
      Finsupp.single n (∏ i ∈ Finset.range n, a i) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [jacobiMonicPolynomial_zero, jacobiPolynomialVector_one, Finset.prod_range_zero]
  | one =>
    rw [jacobiMonicPolynomial_one]
    nth_rw 1 [← mul_one (X - C (b 0))]
    rw [sub_mul, map_sub, jacobiPolynomialVector_X_mul,
      jacobiPolynomialVector_C_mul, jacobiPolynomialVector_one, jacobiOperator_single_zero]
    simp only [one_mul, Finsupp.smul_single', mul_one, Finset.prod_range_one, add_sub_cancel_right]
  | more n hn hn' =>
    rw [jacobiMonicPolynomial_recurrence, sub_mul, map_sub, map_sub,
      jacobiPolynomialVector_X_mul, jacobiPolynomialVector_C_mul, jacobiPolynomialVector_C_mul,
      hn, hn', jacobiOperator_single_succ]
    simp only [Finsupp.smul_single', Finset.prod_range_succ, pow_two]
    have hdiag : (∏ i ∈ Finset.range n, a i) * a n * b (n + 1) =
        b (n + 1) * ((∏ i ∈ Finset.range n, a i) * a n) := by ring
    have hedge : (∏ i ∈ Finset.range n, a i) * a n * a n =
        a n * a n * (∏ i ∈ Finset.range n, a i) := by ring
    rw [hdiag, hedge, add_right_comm, add_sub_cancel_right, add_sub_cancel_right]


/-- The Jacobi polynomial at index `n` is monic of degree `n`. -/
theorem jacobiMonicPolynomial_monic_natDegree (a b : ℕ → ℝ) (n : ℕ) :
    (jacobiMonicPolynomial a b n).Monic ∧ (jacobiMonicPolynomial a b n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [jacobiMonicPolynomial_zero]
  | one => simp [jacobiMonicPolynomial_one, monic_X_sub_C]
  | more n hn hn' =>
    let p := (X - C (b (n + 1))) * jacobiMonicPolynomial a b (n + 1)
    let q := C (a n ^ 2) * jacobiMonicPolynomial a b n
    have hp : p.Monic := (monic_X_sub_C _).mul hn'.1
    have hpdeg : p.natDegree = n + 2 := by
      dsimp only [p]
      rw [natDegree_mul (X_sub_C_ne_zero _) hn'.1.ne_zero,
        natDegree_X_sub_C, hn'.2]
      omega
    have hqdeg : q.natDegree ≤ n :=
      (natDegree_C_mul_le _ _).trans_eq hn.2
    have hlt : q.natDegree < p.natDegree := hqdeg.trans_lt (hpdeg.symm ▸ Nat.lt_succ_of_le
      (Nat.le_succ n))
    rw [jacobiMonicPolynomial_recurrence]
    exact ⟨hp.sub_of_left (degree_lt_degree hlt),
      (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hpdeg⟩

/-- Positive edge coefficients make polynomial-vector evaluation injective. -/
private theorem jacobiPolynomialVector_injective (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) :
    Function.Injective (jacobiPolynomialVector a b) := by
  let S : Polynomial.Sequence ℝ :=
    ⟨jacobiMonicPolynomial a b, fun n ↦ by
      have hm := jacobiMonicPolynomial_monic_natDegree a b n
      rw [degree_eq_natDegree hm.1.ne_zero, hm.2]⟩
  have hUnit (n : ℕ) : IsUnit (S n).leadingCoeff := by
    have hmonic : (S n).Monic := (jacobiMonicPolynomial_monic_natDegree a b n).1
    rw [hmonic]
    exact isUnit_one
  let P (n : ℕ) := ∏ i ∈ Finset.range n, a i
  have hP (n : ℕ) : P n ≠ 0 := (Finset.prod_pos fun i _ ↦ ha i).ne'
  let T := Finsupp.linearCombination ℝ (fun n ↦ (P n)⁻¹ • S n)
  have hleft : T.comp (jacobiPolynomialVector a b) = LinearMap.id := by
    apply (S.basis hUnit).ext
    intro n
    rw [S.basis_eq_self, LinearMap.id_apply, LinearMap.comp_apply]
    have heq : jacobiPolynomialVector a b (S n) = Finsupp.single n (P n) :=
      jacobiPolynomialVector_jacobiMonicPolynomial a b n
    rw [heq, Finsupp.linearCombination_single, smul_smul, mul_inv_cancel₀ (hP n), one_smul]
  have hT : Function.LeftInverse T (jacobiPolynomialVector a b) :=
    fun p ↦ LinearMap.congr_fun hleft p
  exact hT.injective

/-- **48.4**: Favard's theorem in monic normalization, with a probability measure of infinite
  support. -/
theorem exists_favard_measure (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ HasFiniteMoments μ ∧ μ.support.Infinite ∧
      ∀ n m : ℕ, n ≠ m →
        ∫ x, (jacobiMonicPolynomial a b n).eval x *
          (jacobiMonicPolynomial a b m).eval x ∂μ = 0 := by
  let L := jacobiFunctional a b
  have hL (p : ℝ[X]) (hp : ∀ x, 0 ≤ p.eval x) : 0 ≤ L p := by
    obtain ⟨u, v, rfl⟩ := exists_eq_square_add_square_of_eval_nonneg p hp
    rw [map_add, pow_two, pow_two]
    exact add_nonneg ((jacobiFunctional_mul a b u u).symm ▸ jacobiPairing_self_nonneg _)
      ((jacobiFunctional_mul a b v v).symm ▸ jacobiPairing_self_nonneg _)
  obtain ⟨μ, hμ⟩ := exists_measure_integral_eval_of_nonneg L hL
  have hL1 : L 1 = 1 := by
    have heq : L 1 = jacobiPolynomialVector a b 1 0 := rfl
    rw [heq, jacobiPolynomialVector_one, Finsupp.single_eq_same]
  refine ⟨μ, isProbabilityMeasure_iff_real.mpr ?_, fun n ↦ ?_, ?_, fun n m hnm ↦ ?_⟩
  · simpa only [eval_one, integral_const, smul_eq_mul, mul_one, hL1] using (hμ 1).2
  · simpa only [eval_pow, eval_X] using (hμ (X ^ n)).1
  · intro hfin
    let p : ℝ[X] := hfin.toFinset.prod (fun z ↦ X - C z)
    have hp : p.Monic := monic_prod_of_monic _ _ fun z _ ↦ monic_X_sub_C z
    have hzero : (∫ x, (p * p).eval x ∂μ) = 0 := by
      have hz : (fun x ↦ (p * p).eval x) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [μ.support_mem_ae] with x hx
        have hx' : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr hx
        have hp0 : p.eval x = 0 := by
          dsimp only [p]
          rw [eval_prod]
          exact Finset.prod_eq_zero hx' (by simp)
        simp only [eval_mul, hp0, mul_zero]
      rw [integral_congr_ae hz, integral_zero]
    have hVec : jacobiPolynomialVector a b p ≠ 0 := by
      rw [← map_zero (jacobiPolynomialVector a b)]
      exact (jacobiPolynomialVector_injective a b ha).ne hp.ne_zero
    have hpos := jacobiPairing_self_pos hVec
    rw [(hμ (p * p)).2, jacobiFunctional_mul] at hzero
    exact hpos.ne' hzero
  · let p := jacobiMonicPolynomial a b n
    let q := jacobiMonicPolynomial a b m
    have hzero : jacobiFunctional a b (p * q) = 0 := by
      dsimp only [p, q]
      rw [jacobiFunctional_mul, jacobiPolynomialVector_jacobiMonicPolynomial,
        jacobiPolynomialVector_jacobiMonicPolynomial, jacobiPairing_single_left]
      simp [Ne.symm hnm]
    simpa only [eval_mul] using (hμ (p * q)).2.trans hzero

end CKMA
