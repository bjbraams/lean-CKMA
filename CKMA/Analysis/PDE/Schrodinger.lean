/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.Schrodinger.StrichartzEndpoint
public import CKMA.Analysis.PDE.Schrodinger.StrichartzNonendpoint
public import CKMA.Analysis.PDE.Schrodinger.Virial

/-!
# Schrödinger spacetime norms

Mixed Lebesgue gauges, admissible Strichartz exponents and free Schrödinger evolution
in Mathlib's `2*pi` Fourier convention. The homogeneous estimate is stated on Schwartz
inputs. Essential suprema and Lebesgue norms use Mathlib's measure-theoretic infrastructure.
The estimate for time exponents other than two is
`CKMA.homogeneous_strichartz_of_ne_endpoint`.
The focusing NLS energy, variance and virial identity are exported from
`CKMA.Analysis.PDE.Schrodinger.Virial`.
Source: GAPS 34.24.

## Main definitions

* `CKMA.mixedLebesgueGauge`: mixed `L_t^q L_x^r` spacetime norm gauge.
* `CKMA.IsSchrodingerAdmissible`: Schrödinger-admissible exponent pairs `(q, r)`.
* `CKMA.freeSchrodinger`: free Schrödinger evolution via the Fourier transform.

## Main results

* `CKMA.homogeneous_strichartz` (**34.24**): global homogeneous Strichartz estimate on Schwartz
  inputs.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory FourierTransform
open scoped ENNReal FourierTransform

/-- **34.24**, the global homogeneous Strichartz estimate on Schwartz inputs: for an admissible
pair `(q, r)` there is `C > 0` with `‖e^{itΔ} f‖_{L_t^q L_x^r} ≤ C ‖f‖₂` for every Schwartz `f`.
In dimension `0` admissibility forces `q = ∞` and the estimate holds with `C = 1`. -/
theorem homogeneous_strichartz {d : ℕ} {q r : ℝ≥0∞}
    (hqr : IsSchrodingerAdmissible d q r) : ∃ C : ℝ, 0 < C ∧
      ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
        mixedLebesgueGauge q r Set.univ (freeSchrodinger f) ≤
          ENNReal.ofReal C * eLpNorm f 2 volume := by
  by_cases hq : q = 2
  · subst q
    exact homogeneous_strichartz_endpoint hqr
  · exact homogeneous_strichartz_of_ne_endpoint hqr hq

end CKMA
