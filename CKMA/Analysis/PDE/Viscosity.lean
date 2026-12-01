/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.Viscosity.Comparison
public import CKMA.Analysis.PDE.Viscosity.Line
public import CKMA.Analysis.PDE.HolderGauge

/-!
# Viscosity comparison and Evans–Krylov regularity

Scalar viscosity subsolutions and supersolutions are tested at local smooth contacts.
Degenerate ellipticity uses the decreasing operator convention; the Hessian-only uniform
ellipticity convention is increasing and measured against trace. The comparison theorem
has positive zeroth order, while Evans–Krylov treats convex or concave uniformly elliptic
operators with Hölder forcing, measured with the extended gauges of
`CKMA.Analysis.PDE.HolderGauge`. Semicontinuity, local extrema and derivatives use Mathlib.
Sources: GAPS 33.23 and 33.30.

## Main definitions

* `CKMA.HessianJet`, `CKMA.IsNonnegativeHessian`: Hessian jets and their positivity.
* `CKMA.IsDegenerateElliptic`: degenerate ellipticity of a second-order operator.
* `CKMA.IsViscositySubsolution`, `CKMA.IsViscositySupersolution`, `CKMA.IsViscositySolution`:
  viscosity subsolutions, supersolutions, and solutions.
* `CKMA.IsUniformlyEllipticHessian`: uniform ellipticity of a pure Hessian operator.

## Main results

* `CKMA.IsViscositySolution.continuousOn`: a viscosity solution is continuous on `Ω`.
* `CKMA.viscosity_comparison` (**33.23**): comparison principle for viscosity sub- and
  supersolutions on bounded open domains.
* `CKMA.evans_krylov` (**33.30**): interior `C^{2,α}` regularity and estimate for convex or
  concave fully nonlinear uniformly elliptic equations.
-/

public section

noncomputable section

namespace CKMA

open scoped ENNReal


/-- **33.30**: Evans–Krylov a priori regularity and estimate for convex or concave uniformly
elliptic Hessian operators, with Hölder forcing. The sign convention is `f-F(D²u)=0`. -/
theorem evans_krylov {d : ℕ} {α ell Λ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (F : HessianJet d → ℝ) (he : IsUniformlyEllipticHessian F ell Λ)
    (hcv : ConvexOn ℝ Set.univ F ∨ ConcaveOn ℝ Set.univ F) :
    ∃ β C : ℝ, 0 < β ∧ β < 1 ∧ 0 < C ∧ ∀ u f : EuclideanSpace ℝ (Fin d) → ℝ,
      holderGaugeOn α f (Metric.ball 0 2) ≠ ∞ → uniformGaugeOn u (Metric.ball 0 2) ≠ ∞ →
      IsViscositySolution (fun x _ _ X ↦ f x - F X) (Metric.ball 0 2) u →
      ContDiffOn ℝ 2 u (Metric.ball 0 1) ∧
      cTwoHolderGauge β u (Metric.ball 0 1) ≤ ENNReal.ofReal C *
        (uniformGaugeOn u (Metric.ball 0 2) + holderGaugeOn α f (Metric.ball 0 2) +
          ENNReal.ofReal |F 0|) := by
  by_cases hd₀ : d = 0
  · subst d
    obtain ⟨β, C, hβ, hβ₁, hC, h⟩ := evans_krylov_fin_zero hα hα1 F
    exact ⟨β, C, hβ, hβ₁, hC, fun u f _ _ _ ↦ h u f⟩
  by_cases hd₁ : d = 1
  · subst d
    exact evans_krylov_fin_one hα hα1 F he
  · sorry

end CKMA
