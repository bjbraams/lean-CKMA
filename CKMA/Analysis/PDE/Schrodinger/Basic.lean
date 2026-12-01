/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.Euclidean
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform

/-!
# Free Schrödinger evolution and mixed spacetime norms

The Fourier-integral free evolution on Euclidean space, mixed Lebesgue gauges, and
the definition of a Schrödinger-admissible pair of exponents.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory FourierTransform
open scoped ENNReal FourierTransform

/-- A mixed `L_t^q L_x^r` gauge for positive exponents, including `q = ∞`.
Infinite spatial norms remain infinite; exponent zero retains the totalized power convention. -/
@[expose]
def mixedLebesgueGauge {d : ℕ} (q r : ℝ≥0∞) (I : Set ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) : ℝ≥0∞ :=
  if q = ∞ then essSup (fun t ↦ eLpNorm (u t) r volume) (volume.restrict I)
  else (∫⁻ t in I, (eLpNorm (u t) r volume) ^ q.toReal) ^ (1 / q.toReal)

/-- Schrödinger admissibility, including infinite exponents and excluding the forbidden endpoint. -/
@[expose]
def IsSchrodingerAdmissible (d : ℕ) (q r : ℝ≥0∞) : Prop :=
  2 ≤ q ∧ 2 ≤ r ∧ 2 * (q⁻¹).toReal + d * (r⁻¹).toReal = (d : ℝ) / 2 ∧
    ¬ (q = 2 ∧ r = ∞ ∧ d = 2)

/-- Free Schrödinger evolution on integrable inputs in Mathlib's `2π` Fourier convention. -/
@[expose]
def freeSchrodinger {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ) -
    4 * Real.pi ^ 2 * Complex.I * t * ‖ξ‖ ^ 2) * (𝓕 f) ξ

/-- Unfolding the mixed Lebesgue gauge. -/
theorem mixedLebesgueGauge_def {d : ℕ} (q r : ℝ≥0∞) (I : Set ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) :
    mixedLebesgueGauge q r I u =
      if q = ∞ then essSup (fun t ↦ eLpNorm (u t) r volume) (volume.restrict I)
      else (∫⁻ t in I, (eLpNorm (u t) r volume) ^ q.toReal) ^ (1 / q.toReal) := rfl

/-- The mixed gauge with `q = ∞` is the essential supremum of the spatial norms. -/
@[simp]
theorem mixedLebesgueGauge_top {d : ℕ} (r : ℝ≥0∞) (I : Set ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) :
    mixedLebesgueGauge ∞ r I u = essSup (fun t ↦ eLpNorm (u t) r volume) (volume.restrict I) :=
  by simp [mixedLebesgueGauge]

/-- The mixed gauge with finite `q`. -/
theorem mixedLebesgueGauge_of_ne_top {d : ℕ} {q : ℝ≥0∞} (hq : q ≠ ∞) (r : ℝ≥0∞) (I : Set ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) :
    mixedLebesgueGauge q r I u =
      (∫⁻ t in I, (eLpNorm (u t) r volume) ^ q.toReal) ^ (1 / q.toReal) :=
  by simp [mixedLebesgueGauge, hq]

/-- Unfolding Schrödinger admissibility. -/
theorem isSchrodingerAdmissible_iff {d : ℕ} {q r : ℝ≥0∞} :
    IsSchrodingerAdmissible d q r ↔
      2 ≤ q ∧ 2 ≤ r ∧ 2 * (q⁻¹).toReal + d * (r⁻¹).toReal = (d : ℝ) / 2 ∧
        ¬ (q = 2 ∧ r = ∞ ∧ d = 2) := Iff.rfl

/-- Unfolding the free Schrödinger evolution. -/
theorem freeSchrodinger_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    freeSchrodinger f t x = ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ) -
      4 * Real.pi ^ 2 * Complex.I * t * ‖ξ‖ ^ 2) * (𝓕 f) ξ := rfl

end CKMA
