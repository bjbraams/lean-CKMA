/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Symmetric Hilbert truncations

The integral of the Hilbert kernel away from a symmetric interval defines the
truncated transform. Its limit as the interval shrinks defines the principal value.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Filter Set Metric Complex Topology FourierTransform
open scoped ENNReal NNReal FourierTransform ComplexConjugate

/-- The symmetric small-distance truncation `π⁻¹ ∫_{|x - y| > ε} f y / (x - y) dy` of the
Hilbert transform. For `ε > 0` and `f ∈ Lᵖ`, `1 ≤ p < ∞`, the integrand is integrable. -/
@[expose]
def truncatedHilbertTransform (ε : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ y in {y : ℝ | ε < |x - y|}, f y / (x - y : ℂ)

/-- Unfolding the truncated Hilbert transform. -/
theorem truncatedHilbertTransform_def (ε : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    truncatedHilbertTransform ε f x =
      (Real.pi : ℂ)⁻¹ * ∫ y in {y : ℝ | ε < |x - y|}, f y / (x - y : ℂ) := rfl

/-- The principal-value limit as `ε → 0⁺`, as `Filter.limUnder`; where the limit does not exist
the value is the junk value of `limUnder`. -/
@[expose]
def hilbertPrincipalValue (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ truncatedHilbertTransform ε f x)

/-- Unfolding the principal value. -/
theorem hilbertPrincipalValue_def (f : ℝ → ℂ) (x : ℝ) :
    hilbertPrincipalValue f x =
      Filter.limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ truncatedHilbertTransform ε f x) := rfl

/-- Where the truncations converge, the principal value is their limit. -/
theorem hilbertPrincipalValue_eq_of_tendsto {f : ℝ → ℂ} {x : ℝ} {c : ℂ}
    (h : Tendsto (fun ε ↦ truncatedHilbertTransform ε f x) (𝓝[>] 0) (𝓝 c)) :
    hilbertPrincipalValue f x = c :=
  h.limUnder_eq

end CKMA
