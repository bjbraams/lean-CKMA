/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Frequency-interval exponentials

`CKMA.samplingExponential` is the frequency-interval exponential normalized by
the square root of the interval length.
-/

public section

noncomputable section

namespace CKMA

/-- The normalized frequency-interval exponential at sampling location lambda. -/
@[expose]
def samplingExponential (B : ℝ) (samples : ℝ) (ξ : ℝ) : ℂ :=
  (Real.sqrt (2 * B) : ℂ)⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * samples * ξ)

/-- Unfolding the normalized exponential. -/
theorem samplingExponential_def (B samples ξ : ℝ) :
    samplingExponential B samples ξ =
      (Real.sqrt (2 * B) : ℂ)⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * samples * ξ) := rfl

end CKMA
