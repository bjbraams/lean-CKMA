/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Hardy.Basic

/-!
# Carleson boxes and measures on the disk

Carleson boxes have angular length proportional to their radial depth. A disk
Carleson measure is finite, carried by the disk, and bounded by the angular
length on every such box.

Source: GAPS 42.20.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace CKMA

/-- A Carleson box above an angular arc of normalized length `ℓ`. -/
@[expose]
def carlesonBox (θ ℓ : ℝ) : Set ℂ :=
  {z | ∃ r t : ℝ, 1 - ℓ < r ∧ r < 1 ∧ θ ≤ t ∧ t ≤ θ + 2 * Real.pi * ℓ ∧
    z = (r : ℂ) * unitCirclePoint t}

/-- Membership in a Carleson box: radius in `(1 - ℓ, 1)` and angle in `[θ, θ + 2πℓ]`. -/
theorem mem_carlesonBox {θ ℓ : ℝ} {z : ℂ} : z ∈ carlesonBox θ ℓ ↔
    ∃ r t : ℝ, 1 - ℓ < r ∧ r < 1 ∧ θ ≤ t ∧ t ≤ θ + 2 * Real.pi * ℓ ∧
      z = (r : ℂ) * unitCirclePoint t :=
  Iff.rfl

/-- The Carleson box bound, retaining the measure on the disk as part of its intended support. -/
@[expose]
def IsDiskCarlesonMeasure (μ : Measure ℂ) : Prop :=
  IsFiniteMeasure μ ∧ μ complexUnitDiskᶜ = 0 ∧ ∃ C : ℝ, 0 < C ∧ ∀ θ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 →
    μ (carlesonBox θ ℓ) ≤ ENNReal.ofReal (C * ℓ)

/-- A Carleson measure is finite, carried by the disk, and bounded by `C ℓ` on boxes of size `ℓ`.
-/
theorem isDiskCarlesonMeasure_iff {μ : Measure ℂ} : IsDiskCarlesonMeasure μ ↔
    IsFiniteMeasure μ ∧ μ complexUnitDiskᶜ = 0 ∧ ∃ C : ℝ, 0 < C ∧ ∀ θ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 →
      μ (carlesonBox θ ℓ) ≤ ENNReal.ofReal (C * ℓ) :=
  Iff.rfl

end CKMA
