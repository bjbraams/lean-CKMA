/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Approximation.Trigonometric.Arestov
public import CKMA.Analysis.Approximation.Trigonometric.Basic
public import CKMA.Analysis.Approximation.Trigonometric.Bernstein
public import CKMA.Analysis.Approximation.Trigonometric.Inverse
public import CKMA.Analysis.Approximation.Trigonometric.Jackson

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Trigonometric approximation and smoothness

Jackson's direct theorem and the inverse trigonometric estimate relate best approximation errors
and smoothness moduli. Bernstein's inequality bounds iterated derivatives by powers of the degree.

Sources: GAPS 47.20, 47.21 and 47.23.

## Main results

* `CKMA.jackson_trigonometric`: Jackson's direct theorem for trigonometric approximation.
* `CKMA.inverse_trigonometric`: inverse estimate for trigonometric approximation.
* `CKMA.bernstein_trigonometric`: Bernstein's derivative inequality.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory
open scoped BigOperators ENNReal

/-- **47.23**: the sharp Bernstein derivative inequality at angular normalization. It holds for
every exponent: for `1 ≤ p` it is Bernstein's inequality, for `0 < p < 1` it is Arestov's
theorem, and for `p = 0` both sides vanish. -/
theorem bernstein_trigonometric (n r : ℕ) (a : ℤ → ℂ) (p : ℝ≥0∞) :
    eLpNorm (iteratedDeriv r (trigonometricPolynomial n a)) p trigonometricPeriodMeasure ≤
      (n : ℝ≥0∞) ^ r * eLpNorm (trigonometricPolynomial n a) p trigonometricPeriodMeasure := by
  rcases eq_or_ne p 0 with rfl | hp
  · have hpoly (r : ℕ) (b : ℤ → ℂ) :
        ∃ c : ℤ → ℂ, iteratedDeriv r (trigonometricPolynomial n b) =
          trigonometricPolynomial n c := by
      induction r generalizing b with
      | zero => exact ⟨b, iteratedDeriv_zero⟩
      | succ r ih =>
        rw [iteratedDeriv_succ', deriv_trigonometricPolynomial]
        exact ih _
    obtain ⟨b, hb⟩ := hpoly r a
    rw [hb, eLpNorm_exponent_zero
      (continuous_trigonometricPolynomial n b).aestronglyMeasurable]
    exact zero_le
  by_cases hp' : 1 ≤ p
  · exact bernstein_trigonometric_of_one_le n r a hp'
  · exact bernstein_trigonometric_of_pos_of_ne_top n r a hp
      (ne_of_lt ((lt_of_not_ge hp').trans ENNReal.one_lt_top))

end CKMA
