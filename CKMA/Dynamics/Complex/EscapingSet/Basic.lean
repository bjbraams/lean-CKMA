/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# Escaping sets of complex maps

The escaping set consists of the points whose orbit norms tend to infinity.

Source: GAPS 46.58.
-/

public section

open Filter Function Polynomial Set

namespace CKMA

/-- The escaping set of a complex map, using divergence of the orbit norm. -/
@[expose]
def complexEscapingSet (f : ℂ → ℂ) : Set ℂ :=
  {z | Tendsto (fun n : ℕ ↦ ‖(f^[n]) z‖) atTop atTop}

/-- Membership in `complexEscapingSet`. -/
theorem mem_complexEscapingSet_iff {f : ℂ → ℂ} {z : ℂ} :
    z ∈ complexEscapingSet f ↔ Tendsto (fun n : ℕ ↦ ‖(f^[n]) z‖) atTop atTop := Iff.rfl

/-- Transcendental entire functions are entire and are not polynomial functions. -/
@[expose]
def IsTranscendentalEntire (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ p : ℂ[X], f ≠ fun z ↦ p.eval z

/-- Unfolding of `IsTranscendentalEntire`. -/
theorem isTranscendentalEntire_iff {f : ℂ → ℂ} :
    IsTranscendentalEntire f ↔ Differentiable ℂ f ∧ ∀ p : ℂ[X], f ≠ fun z ↦ p.eval z := Iff.rfl

end CKMA
