/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Dynamics.Complex.EscapingSet.Basic

import CKMA.Dynamics.Complex.EscapingSet.Growth
import CKMA.Dynamics.Complex.EscapingSet.Unbounded

/-!
# Escaping sets of transcendental entire functions (46.58)

The escaping set of `f : ℂ → ℂ` consists of the points whose orbit norms tend to infinity.
For a transcendental entire `f`, Eremenko's theorem says that the escaping set is nonempty and
that every component of its closure is unbounded.

## Main definitions

* `CKMA.complexEscapingSet`: points with `‖f^[n] z‖ → ∞`.
* `CKMA.IsTranscendentalEntire`: entire functions that are not polynomial functions.

## Main results

* `CKMA.eremenko_escaping`: Eremenko's theorem, the nonemptiness and unbounded-component clauses
  (**46.58**).
-/

public section

namespace CKMA

open Filter Polynomial

/-- **46.58**, escaping-set clauses: nonemptiness and unbounded components of the closure.
The equality of its boundary with the nonnormality Julia set remains a separate interface. -/
theorem eremenko_escaping {f : ℂ → ℂ} (hf : IsTranscendentalEntire f) :
    (complexEscapingSet f).Nonempty ∧
      ∀ z ∈ closure (complexEscapingSet f),
        ¬ Bornology.IsBounded (connectedComponentIn (closure (complexEscapingSet f)) z) := by
  obtain ⟨R, _, hR, hstep, hne⟩ := exists_fast_escaping_radii hf.1 hf.2
  exact eremenko_escaping_of_fast_radii hf.1 hR hstep hne

/-- A transcendental entire function has an escaping point. -/
theorem complexEscapingSet_nonempty {f : ℂ → ℂ} (hf : IsTranscendentalEntire f) :
    (complexEscapingSet f).Nonempty :=
  (eremenko_escaping hf).1

end CKMA
