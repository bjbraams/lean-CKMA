/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.BanachSpace.Renorming.Basic
public import CKMA.Analysis.BanachSpace.Renorming.Obstructions

import CKMA.Analysis.BanachSpace.Renorming.Duality
import CKMA.Analysis.BanachSpace.Renorming.TreeObstruction

/-!
# Finite representability and superreflexive renorming

Finite representability is TauCeti's `TauCeti.FinitelyRepresentable`: embeddings of
finite-dimensional subspaces with distortion bounds `1 ± ε` for every `ε > 0`. Superreflexivity
quantifies over complete test spaces in the same carrier universe and uses surjectivity of the
canonical bidual inclusion.

Equivalent seminorms are separated by two-sided comparison with the original norm. Uniform
convexity is formulated on their unit balls, and uniform smoothness uses a uniform symmetric
increment estimate. Both characterizations include the zero space. The implications from equivalent
norm geometry to superreflexivity use finite dyadic averages of triangular arrays.
Bounded heights of separated midpoint trees yield the convex renorming. Applying
uniform convexity and smoothness duality twice gives the smooth renorming.
Source: GAPS 17.46.

## Main definitions

* `CKMA.IsSuperreflexive`: superreflexivity of a Banach space.
* `CKMA.IsEquivalentNorm`: two-sided equivalence of a seminorm with the ambient norm.
* `CKMA.IsUniformlyConvexSeminorm`, `CKMA.IsUniformlySmoothSeminorm`: uniform convexity and
  uniform smoothness of a seminorm.

## Main results

* `CKMA.superreflexive_iff_exists_isUniformlyConvexSeminorm`: Enflo–James uniformly convex
  renorming characterization of superreflexivity.
* `CKMA.superreflexive_iff_exists_isUniformlySmoothSeminorm`: uniformly smooth renorming
  characterization of superreflexivity.
-/

public section

noncomputable section

namespace CKMA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **17.46**, the uniformly convex renorming characterization of real superreflexive Banach
spaces: `E` is superreflexive if and only if it carries a seminorm equivalent to its norm whose
unit ball is uniformly convex. -/
theorem superreflexive_iff_exists_isUniformlyConvexSeminorm [CompleteSpace E] :
    IsSuperreflexive E ↔ ∃ N : Seminorm ℝ E, IsEquivalentNorm N ∧ IsUniformlyConvexSeminorm N := by
  constructor
  · intro h
    exact exists_equivalent_uniformlyConvexSeminorm_of_no_tall_separatedDyadicTree
      (fun ε hε ↦ exists_no_tall_separatedDyadicTree_of_isSuperreflexive h hε)
  · rintro ⟨N, heq, hN⟩
    exact heq.isSuperreflexive_of_isUniformlyConvexSeminorm hN

/-- The uniformly smooth renorming characterization: `E` is superreflexive if and only if it
carries a seminorm equivalent to its norm that is uniformly smooth. -/
theorem superreflexive_iff_exists_isUniformlySmoothSeminorm [CompleteSpace E] :
    IsSuperreflexive E ↔ ∃ N : Seminorm ℝ E, IsEquivalentNorm N ∧ IsUniformlySmoothSeminorm N := by
  constructor
  · intro h
    obtain ⟨N, hN, hUC⟩ := superreflexive_iff_exists_isUniformlyConvexSeminorm.mp h
    obtain ⟨D, hD, hUS⟩ := exists_equivalent_uniformlySmoothSeminorm_dual_of_isUniformlyConvexSeminorm hN hUC
    obtain ⟨P, hP, hPC⟩ := (superreflexive_iff_exists_isUniformlyConvexSeminorm
      (E := StrongDual ℝ E)).mp (hD.isSuperreflexive_of_isUniformlySmoothSeminorm hUS)
    exact exists_equivalent_uniformlySmoothSeminorm_of_dual hP hPC
  · rintro ⟨N, heq, hN⟩
    exact heq.isSuperreflexive_of_isUniformlySmoothSeminorm hN

end CKMA
