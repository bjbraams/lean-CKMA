/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.Euclidean
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Kružkov entropy solutions

The entropy flux, bounded weak entropy inequalities, and local initial trace for
scalar conservation laws on Euclidean space.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

/-- Kružkov's entropy flux at a constant state. -/
@[expose]
def kruzhkovFlux {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) (k u : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (if k < u then (1 : ℝ) else if u < k then -1 else 0) • (f u - f k)

/-- Unfolding Kružkov's entropy flux. -/
theorem kruzhkovFlux_def {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) (k u : ℝ) :
    kruzhkovFlux f k u = (if k < u then (1 : ℝ) else if u < k then -1 else 0) • (f u - f k) :=
  rfl

/-- The entropy flux is `f u - f k` above the constant state. -/
theorem kruzhkovFlux_of_lt {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) {k u : ℝ} (h : k < u) :
    kruzhkovFlux f k u = f u - f k := by
  simp [kruzhkovFlux, h]

/-- The entropy flux is `f k - f u` below the constant state. -/
theorem kruzhkovFlux_of_gt {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) {k u : ℝ} (h : u < k) :
    kruzhkovFlux f k u = f k - f u := by
  simp [kruzhkovFlux, h, h.not_gt, neg_sub]

/-- The entropy flux vanishes at the constant state. -/
@[simp]
theorem kruzhkovFlux_self {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℝ) :
    kruzhkovFlux f k k = 0 := by
  simp [kruzhkovFlux]

section EntropyVector

variable {d : ℕ}
local notation "Space" => EuclideanSpace ℝ (Fin d)
local notation "Spacetime" => ℝ × Space

/-- The density and flux of the Kružkov entropy form a spacetime vector. -/
@[expose]
def kruzhkovEntropyVector (f : ℝ → Space) (k u : ℝ) : Spacetime :=
  (|u - k|, kruzhkovFlux f k u)

/-- Differentiate a test function in the spacetime direction supplied by the entropy vector. -/
theorem kruzhkov_test_integrand_eq {φ : Spacetime → ℝ} (hφ : Differentiable ℝ φ)
    (f : ℝ → Space) (k u t : ℝ) (x : Space) :
    fderiv ℝ φ (t, x) (kruzhkovEntropyVector f k u) =
      |u - k| * deriv (fun s ↦ φ (s, x)) t +
        ⟪kruzhkovFlux f k u, gradient (fun y ↦ φ (t, y)) x⟫_ℝ := by
  have hprod : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1, 0) : Spacetime) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have ht : deriv (fun s ↦ φ (s, x)) t = fderiv ℝ φ (t, x) (1, 0) :=
    ((hφ (t, x)).hasFDerivAt.comp_hasDerivAt t hprod).deriv
  have hsp := (hasFDerivAt_const (𝕜 := ℝ) (x := x) t).prodMk (hasFDerivAt_id x)
  have hx : fderiv ℝ (fun y ↦ φ (t, y)) x = (fderiv ℝ φ (t, x)).comp
      ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)) :=
    ((hφ (t, x)).hasFDerivAt.comp x hsp).fderiv
  rw [ht, ← real_inner_comm (kruzhkovFlux f k u) (gradient (fun y ↦ φ (t, y)) x),
    inner_gradient_left, hx]
  have hdir : kruzhkovEntropyVector f k u = |u - k| • ((1, 0) : Spacetime) + (0, kruzhkovFlux f k u) := by
    ext <;> simp [kruzhkovEntropyVector]
  rw [hdir, map_add, map_smul]
  rfl

end EntropyVector

/-- Bounded entropy solution on positive times, tested against nonnegative compact spacetime
functions, including the initial trace term. Each identity is a Bochner integral, so a
non-integrable integrand has integral `0`. -/
@[expose]
def IsKruzhkovSolution {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d))
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable (Function.uncurry u) ∧
  (∃ M : ℝ, ∀ᵐ z ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict
    (Set.Ioi 0 ×ˢ Set.univ), |u z.1 z.2| ≤ M) ∧
  ∀ k : ℝ, ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
    IsCompactSmoothTestOn Set.univ φ → (∀ z, 0 ≤ φ z) →
    0 ≤ (∫ t in Set.Ioi (0 : ℝ), ∫ x,
      |u t x - k| * deriv (fun s ↦ φ (s, x)) t +
        ⟪kruzhkovFlux f k (u t x), gradient (fun y ↦ φ (t, y)) x⟫_ℝ) +
      ∫ x, |u₀ x - k| * φ (0, x)

/-- Unfolding the Kružkov entropy-solution predicate. -/
theorem isKruzhkovSolution_iff {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsKruzhkovSolution f u₀ u ↔
      Measurable (Function.uncurry u) ∧
      (∃ M : ℝ, ∀ᵐ z ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict
        (Set.Ioi 0 ×ˢ Set.univ), |u z.1 z.2| ≤ M) ∧
      ∀ k : ℝ, ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        IsCompactSmoothTestOn Set.univ φ → (∀ z, 0 ≤ φ z) →
        0 ≤ (∫ t in Set.Ioi (0 : ℝ), ∫ x,
          |u t x - k| * deriv (fun s ↦ φ (s, x)) t +
            ⟪kruzhkovFlux f k (u t x), gradient (fun y ↦ φ (t, y)) x⟫_ℝ) +
          ∫ x, |u₀ x - k| * φ (0, x) :=
  Iff.rfl

/-- An entropy solution is jointly measurable. -/
theorem IsKruzhkovSolution.measurable {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsKruzhkovSolution f u₀ u) : Measurable (Function.uncurry u) :=
  h.1

/-- Locally integrable initial trace in the `L¹_loc` sense. -/
@[expose]
def HasLocalInitialTrace {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → Tendsto (fun t : ℝ ↦ ∫⁻ x in Metric.ball 0 R,
    ENNReal.ofReal |u t x - u₀ x|) (𝓝[>] 0) (𝓝 0)

/-- Unfolding the local initial trace. -/
theorem hasLocalInitialTrace_iff {d : ℕ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    HasLocalInitialTrace u₀ u ↔ ∀ R : ℝ, 0 < R → Tendsto (fun t : ℝ ↦
      ∫⁻ x in Metric.ball 0 R, ENNReal.ofReal |u t x - u₀ x|) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

end CKMA
