/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.FilledHull

import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier

/-!
# Escaping orbits from expanding filled hulls

The image of a filled hull lies in the filled hull of the image. An orbit follows the
boundaries of successive filled hulls by a nested compact-set argument.

Source: GAPS 46.58.
-/

public noncomputable section

open Bornology Filter Function Metric Set Topology

namespace CKMA
open TauCeti

private theorem frontier_filledHull_subset {K : Set ℂ} (hK : IsClosed K) :
    frontier (filledHull K) ⊆ K := by
  intro z hz
  have hzH : z ∈ filledHull K := (hK.isClosed_filledHull.closure_eq ▸ hz.1)
  by_contra hn
  exact hz.2 ((hK.isOpen_filledHull_sdiff.subset_interior_iff.2 sdiff_subset) ⟨hzH, hn⟩)

private theorem image_filledHull_subset_filledHull_image {f : ℂ → ℂ}
    (hf : Continuous f) (ho : IsOpenMap f) {K : Set ℂ} (hK : IsClosed K) :
    f '' filledHull K ⊆ filledHull (f '' K) := by
  rintro _ ⟨z, hz, rfl⟩
  by_cases hzK : z ∈ K
  · exact subset_filledHull ⟨z, hzK, rfl⟩
  let U := connectedComponentIn Kᶜ z
  have hU : IsBounded U := mem_filledHull_iff.1 hz
  have hUc : IsCompact (closure U) := Metric.isCompact_iff_isClosed_bounded.2
    ⟨isClosed_closure, hU.closure⟩
  have hfi : IsClosed (f '' closure U) := (hUc.image hf).isClosed
  have hcl : closure (f '' U) ⊆ f '' closure U := closure_minimal (image_mono subset_closure) hfi
  have hfr : frontier (f '' U) ⊆ f '' K := by
    refine (show frontier (f '' U) ⊆ f '' frontier U from ?_).trans (image_mono ?_)
    · simpa only [union_empty] using frontier_image_subset_of_closure_subset ho (t := ∅)
        (by simpa only [union_empty] using hcl)
    · simpa only [compl_compl] using frontier_connectedComponentIn_subset_compl hK.isOpen_compl z
  have hb : IsBounded (f '' U) := (hUc.image hf).isBounded.subset (image_mono subset_closure)
  exact subset_filledHull_of_frontier_subset hb hfr ⟨z, mem_connectedComponentIn hzK, rfl⟩

/-- The unbounded components of a complement survive filling all the bounded ones. -/
private theorem filledHull_filledHull_subset {K : Set ℂ} :
    filledHull (filledHull K) ⊆ filledHull K := by
  intro z hz
  by_contra hn
  have hc : connectedComponentIn Kᶜ z ⊆ (filledHull K)ᶜ := fun x hx hxH ↦
    hn ((mem_filledHull_iff_of_mem_connectedComponentIn hx).1 hxH)
  have hzK : z ∉ K := fun h ↦ hn (subset_filledHull h)
  exact hn (mem_filledHull_iff.2 ((mem_filledHull_iff.1 hz).subset
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hzK) hc)))

/-- If the filled hull of the image of each disk contains the next disk, one orbit
follows the successive boundaries of the filled hulls. -/
theorem exists_orbit_of_filledHull_growth {f : ℂ → ℂ}
    (hf : Continuous f) (ho : IsOpenMap f) {R : ℕ → ℝ} (hR : ∀ n, 0 ≤ R n)
    (hg : ∀ n, closedBall (0 : ℂ) (R (n + 1)) ⊆ filledHull (f '' closedBall (0 : ℂ) (R n))) :
    ∃ z ∈ closedBall (0 : ℂ) (R 0), ∀ n : ℕ, R n ≤ ‖(f^[n]) z‖ := by
  let K (n : ℕ) := (f^[n]) '' closedBall (0 : ℂ) (R 0)
  let B (n : ℕ) := frontier (filledHull (K n))
  have hK (n : ℕ) := (isCompact_closedBall (0 : ℂ) (R 0)).image (hf.iterate n)
  have hrec (n : ℕ) : K (n + 1) = f '' K n := by
    change (f^[n + 1]) '' _ = f '' ((f^[n]) '' _)
    rw [iterate_succ', image_comp]
  have hrad (n : ℕ) : closedBall (0 : ℂ) (R n) ⊆ filledHull (K n) := by
    induction n with
    | zero => simpa [K] using (subset_filledHull (K := closedBall (0 : ℂ) (R 0)))
    | succ n ih =>
        rw [hrec]
        exact ((hg n).trans (filledHull_mono (image_mono ih))).trans
          ((filledHull_mono (image_filledHull_subset_filledHull_image hf ho (hK n).isClosed)).trans
            filledHull_filledHull_subset)
  have hB (n : ℕ) : (B n).Nonempty := by
    rw [nonempty_frontier_iff]
    refine ⟨⟨0, hrad n (mem_closedBall_self (hR n))⟩, ?_⟩
    intro he
    obtain ⟨w, hw⟩ := nonempty_compl_filledHull (hK n).isBounded
    rw [he] at hw
    exact hw (mem_univ w)
  let A (n : ℕ) := closedBall (0 : ℂ) (R 0) ∩ (f^[n]) ⁻¹' B n
  have hA (n : ℕ) : (A n).Nonempty := by
    obtain ⟨w, hw⟩ := hB n
    obtain ⟨z, hz, rfl⟩ := frontier_filledHull_subset (hK n).isClosed hw
    exact ⟨z, hz, hw⟩
  have hAc (n : ℕ) : IsClosed (A n) :=
    isClosed_closedBall.inter (isClosed_frontier.preimage (hf.iterate n))
  have hstep (n : ℕ) : A (n + 1) ⊆ A n := by
    rintro z ⟨hz, hzn⟩
    change (f^[n + 1]) z ∈ frontier (filledHull (K (n + 1))) at hzn
    rw [hrec, iterate_succ_apply'] at hzn
    refine ⟨hz, ?_⟩
    have hzH : (f^[n]) z ∈ filledHull (K n) := subset_filledHull ⟨z, hz, rfl⟩
    refine ⟨subset_closure hzH, fun hn ↦ hzn.2 ?_⟩
    exact (interior_mono (image_filledHull_subset_filledHull_image hf ho (hK n).isClosed))
      (ho.image_interior_subset _ (mem_image_of_mem f hn))
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
    hstep hA ((isCompact_closedBall (0 : ℂ) (R 0)).of_isClosed_subset (hAc 0) inter_subset_left) hAc
  have hzA (n : ℕ) : z ∈ A n := mem_iInter.1 hz n
  refine ⟨z, (hzA 0).1, fun n ↦ ?_⟩
  by_contra! h
  exact (hzA n).2.2 ((isOpen_ball.subset_interior_iff.2
    (ball_subset_closedBall.trans (hrad n))) (mem_ball_zero_iff.2 h))

end CKMA
