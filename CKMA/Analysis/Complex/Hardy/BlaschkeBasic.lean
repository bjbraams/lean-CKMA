/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Hardy.Basic

/-!
# Normalized Blaschke products on the disk

The elementary factor is normalized to take a positive real value at the
origin when its zero is elsewhere. Finite lists are represented by omitting
unused indices.

Source: GAPS 42.7.
-/

public noncomputable section

open scoped ENNReal ComplexConjugate

namespace CKMA

/-- A normalized elementary Blaschke factor. -/
@[expose]
def blaschkeFactor (a z : ℂ) : ℂ :=
  if a = 0 then z else (‖a‖ : ℂ) / a * (a - z) / (1 - conj a * z)

/-- The Blaschke factor at the origin is the identity. -/
@[simp]
theorem blaschkeFactor_zero_left (z : ℂ) : blaschkeFactor 0 z = z := by
  simp [blaschkeFactor]

/-- The Blaschke factor at `a ≠ 0` is `(|a| / a) (a - z) / (1 - ā z)`. -/
theorem blaschkeFactor_of_ne_zero {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    blaschkeFactor a z = (‖a‖ : ℂ) / a * (a - z) / (1 - conj a * z) := by
  simp [blaschkeFactor, ha]

/-- A finite or infinite Blaschke zero list; `none` permits finite lists without dummy zeros. -/
@[expose]
def IsBlaschkeZeroList (a : ℕ → Option ℂ) : Prop :=
  (∀ n z, a n = some z → ‖z‖ < 1) ∧
    (∑' n, match a n with | none => (0 : ℝ≥0∞) | some z => ENNReal.ofReal (1 - ‖z‖)) < ∞

/-- A Blaschke zero list lies in the disk and satisfies the Blaschke condition. -/
theorem isBlaschkeZeroList_iff {a : ℕ → Option ℂ} : IsBlaschkeZeroList a ↔
    (∀ n z, a n = some z → ‖z‖ < 1) ∧
      (∑' n, match a n with | none => (0 : ℝ≥0∞) | some z => ENNReal.ofReal (1 - ‖z‖)) < ∞ :=
  Iff.rfl

/-- The pointwise Blaschke product of a zero list. -/
@[expose]
def blaschkeProduct (a : ℕ → Option ℂ) (z : ℂ) : ℂ :=
  ∏' n, match a n with | none => 1 | some w => blaschkeFactor w z

/-- The Blaschke product is the infinite product of the listed factors. -/
theorem blaschkeProduct_def (a : ℕ → Option ℂ) (z : ℂ) : blaschkeProduct a z =
    ∏' n, match a n with | none => 1 | some w => blaschkeFactor w z :=
  rfl

end CKMA
