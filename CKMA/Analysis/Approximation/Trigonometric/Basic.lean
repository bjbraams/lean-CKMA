/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Period norms and trigonometric polynomials

The measure covers one period of the angular frequencies `exp(ikx)`. Best approximation errors
are infima over finite frequency sums and smoothness moduli are suprema over translation differences.

## Main definitions

* `CKMA.trigonometricPeriodMeasure`: Lebesgue measure restricted to `[-π, π]`.
* `CKMA.trigonometricPolynomial`: trigonometric polynomial of degree at most `n`.
* `CKMA.translationDifference`: forward translation difference operator.
* `CKMA.periodicSmoothnessModulus`: order-`r` period `Lᵖ` modulus of smoothness.
* `CKMA.bestTrigonometricError`: best trigonometric approximation error in `Lᵖ`.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory
open scoped BigOperators ENNReal

/-- The unnormalized measure of one period, for angular frequencies `exp(ikx)`. -/
@[expose]
def trigonometricPeriodMeasure : Measure ℝ := volume.restrict (Set.Icc (-Real.pi) Real.pi)

/-- A trigonometric polynomial of degree at most `n`, with arbitrary complex coefficients. -/
@[expose]
def trigonometricPolynomial (n : ℕ) (a : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * Complex.exp (Complex.I * k * x)

/-- The first forward translation difference. -/
@[expose]
def translationDifference (h : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := f (x + h) - f x

/-- The order-`r` translation modulus in `Lᵖ` on one period, allowing infinite values. -/
@[expose]
def periodicSmoothnessModulus (r : ℕ) (f : ℝ → ℂ) (t : ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (h : ℝ) (_hh : |h| ≤ t),
    eLpNorm (((translationDifference h)^[r]) f) p trigonometricPeriodMeasure

/-- Best trigonometric approximation error in the period `Lᵖ` seminorm. -/
@[expose]
def bestTrigonometricError (f : ℝ → ℂ) (n : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ a : ℤ → ℂ, eLpNorm (fun x ↦ f x - trigonometricPolynomial n a x)
    p trigonometricPeriodMeasure

/-- The period measure is Lebesgue measure on `[-π, π]`. -/
lemma trigonometricPeriodMeasure_def :
    trigonometricPeriodMeasure = volume.restrict (Set.Icc (-Real.pi) Real.pi) :=
  rfl

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Reducing modulo one angular period preserves the unnormalized period measure. -/
theorem measurePreserving_trigonometricPeriod_coe :
    MeasurePreserving ((↑) : ℝ → AddCircle (2 * Real.pi)) trigonometricPeriodMeasure volume := by
  rw [trigonometricPeriodMeasure_def, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)

/-- Evaluation of a trigonometric polynomial. -/
lemma trigonometricPolynomial_apply (n : ℕ) (a : ℤ → ℂ) (x : ℝ) :
    trigonometricPolynomial n a x =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * Complex.exp (Complex.I * k * x) :=
  rfl

/-- Evaluation of a translation difference. -/
@[simp]
lemma translationDifference_apply (h : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    translationDifference h f x = f (x + h) - f x :=
  rfl

/-- Iterated translation differences preserve continuity. -/
lemma continuous_iterate_translationDifference {f : ℝ → ℂ} (hf : Continuous f)
    (h : ℝ) (r : ℕ) : Continuous (((translationDifference h)^[r]) f) := by
  induction r with
  | zero => exact hf
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.comp (continuous_id.add continuous_const)).sub ih

/-- Iterated translation differences preserve periodicity. -/
lemma periodic_iterate_translationDifference {f : ℝ → ℂ} {T : ℝ}
    (hf : Function.Periodic f T) (h : ℝ) (r : ℕ) :
    Function.Periodic (((translationDifference h)^[r]) f) T := by
  induction r with
  | zero => exact hf
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    intro x
    simp only [translationDifference_apply]
    rw [show x + T + h = x + h + T by ring, ih, ih]

/-- The smoothness modulus is the supremum of the `Lᵖ` norms of the iterated differences over
steps `|h| ≤ t`. -/
lemma periodicSmoothnessModulus_def (r : ℕ) (f : ℝ → ℂ) (t : ℝ) (p : ℝ≥0∞) :
    periodicSmoothnessModulus r f t p = ⨆ (h : ℝ) (_hh : |h| ≤ t),
      eLpNorm (((translationDifference h)^[r]) f) p trigonometricPeriodMeasure :=
  rfl

/-- The best trigonometric error is the infimum of the residual `Lᵖ` norms. -/
lemma bestTrigonometricError_def (f : ℝ → ℂ) (n : ℕ) (p : ℝ≥0∞) :
    bestTrigonometricError f n p = ⨅ a : ℤ → ℂ,
      eLpNorm (fun x ↦ f x - trigonometricPolynomial n a x) p trigonometricPeriodMeasure :=
  rfl

/-- A specified trigonometric polynomial bounds the best approximation error. -/
theorem bestTrigonometricError_le (f : ℝ → ℂ) (n : ℕ) (p : ℝ≥0∞) (a : ℤ → ℂ) :
    bestTrigonometricError f n p ≤ eLpNorm (fun x ↦ f x - trigonometricPolynomial n a x)
      p trigonometricPeriodMeasure :=
  iInf_le _ a

end CKMA
