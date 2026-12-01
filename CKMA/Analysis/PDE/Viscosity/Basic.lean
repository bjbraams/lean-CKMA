/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.Euclidean

import Mathlib.Topology.Semicontinuity.Basic

/-!
# Viscosity solutions and Hessian ellipticity

The test-function definitions of scalar viscosity subsolutions and supersolutions, and the
quadratic-form and trace conventions for degenerate and uniform ellipticity.
-/

public section

noncomputable section

namespace CKMA

/-- Continuous bilinear scalar Hessian jets. Operators below ignore antisymmetric parts
by the quadratic-form order in the ellipticity definition. -/
abbrev HessianJet (d : ℕ) := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ

/-- Positive semidefiniteness of a real bilinear Hessian increment. -/
@[expose]
def IsNonnegativeHessian {d : ℕ} (X : HessianJet d) : Prop := ∀ v, 0 ≤ X v v

/-- A Hessian jet is nonnegative exactly when its quadratic form is. -/
theorem isNonnegativeHessian_iff {d : ℕ} {X : HessianJet d} :
    IsNonnegativeHessian X ↔ ∀ v, 0 ≤ X v v := Iff.rfl

/-- Degenerate ellipticity: increasing the Hessian decreases the equation operator. -/
@[expose]
def IsDegenerateElliptic {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → HessianJet d → ℝ) :
    Prop :=
  ∀ x r p X Y, IsNonnegativeHessian (Y - X) → G x r p Y ≤ G x r p X

/-- The defining monotonicity of a degenerate elliptic operator. -/
theorem isDegenerateElliptic_iff {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → HessianJet d → ℝ} :
    IsDegenerateElliptic G ↔
      ∀ x r p X Y, IsNonnegativeHessian (Y - X) → G x r p Y ≤ G x r p X := Iff.rfl

/-- Upper semicontinuous viscosity subsolutions, tested by local `C²` upper contacts. -/
@[expose]
def IsViscositySubsolution {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → HessianJet d → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  UpperSemicontinuousOn u Ω ∧ ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiffAt ℝ 2 φ x → IsLocalMaxOn (fun y ↦ u y - φ y) Ω x →
      G x (u x) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x) ≤ 0

/-- The defining semicontinuity and upper-contact test of a viscosity subsolution. -/
theorem isViscositySubsolution_iff {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → HessianJet d → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsViscositySubsolution G Ω u ↔
      UpperSemicontinuousOn u Ω ∧ ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiffAt ℝ 2 φ x → IsLocalMaxOn (fun y ↦ u y - φ y) Ω x →
          G x (u x) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x) ≤ 0 := Iff.rfl

/-- Lower semicontinuous viscosity supersolutions use lower contacts and the reverse inequality. -/
@[expose]
def IsViscositySupersolution {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → HessianJet d → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  LowerSemicontinuousOn u Ω ∧ ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiffAt ℝ 2 φ x → IsLocalMinOn (fun y ↦ u y - φ y) Ω x →
      0 ≤ G x (u x) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x)

/-- The defining semicontinuity and lower-contact test of a viscosity supersolution. -/
theorem isViscositySupersolution_iff {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → HessianJet d → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsViscositySupersolution G Ω u ↔
      LowerSemicontinuousOn u Ω ∧ ∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiffAt ℝ 2 φ x → IsLocalMinOn (fun y ↦ u y - φ y) Ω x →
          0 ≤ G x (u x) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x) := Iff.rfl

/-- A viscosity solution is both a subsolution and a supersolution.
Continuity on `Ω` follows from the two semicontinuity hypotheses. -/
@[expose]
def IsViscositySolution {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → HessianJet d → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsViscositySubsolution G Ω u ∧ IsViscositySupersolution G Ω u

/-- A viscosity solution is exactly a subsolution that is also a supersolution. -/
theorem isViscositySolution_iff {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → HessianJet d → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsViscositySolution G Ω u ↔ IsViscositySubsolution G Ω u ∧ IsViscositySupersolution G Ω u :=
  Iff.rfl

/-- Upper and lower semicontinuity of a viscosity solution give continuity on `Ω`. -/
theorem IsViscositySolution.continuousOn {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → HessianJet d → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsViscositySolution G Ω u) : ContinuousOn u Ω :=
  continuousOn_iff_lower_upperSemicontinuousOn.2 ⟨h.2.1, h.1.1⟩

/-- Uniform ellipticity in the increasing `F(D²u)` convention, measured against trace. -/
@[expose]
def IsUniformlyEllipticHessian {d : ℕ} (F : HessianJet d → ℝ) (ell Λ : ℝ) : Prop :=
  0 < ell ∧ ell ≤ Λ ∧ ∀ X P, IsNonnegativeHessian P →
    ell * euclideanHessianTrace P ≤ F (X + P) - F X ∧
      F (X + P) - F X ≤ Λ * euclideanHessianTrace P

/-- The defining two-sided trace bounds of uniform Hessian ellipticity. -/
theorem isUniformlyEllipticHessian_iff {d : ℕ} {F : HessianJet d → ℝ} {ell Λ : ℝ} :
    IsUniformlyEllipticHessian F ell Λ ↔ 0 < ell ∧ ell ≤ Λ ∧ ∀ X P, IsNonnegativeHessian P →
      ell * euclideanHessianTrace P ≤ F (X + P) - F X ∧
        F (X + P) - F X ≤ Λ * euclideanHessianTrace P := Iff.rfl

end CKMA
