/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Dynamics.Complex.EscapingSet.Basic

import CKMA.Analysis.Complex.PlaneApproximation.Picard
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Compactification.OnePoint.Basic
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Continuum

/-!
# Unbounded components of the closure of the escaping set

The closed superlevel sets of orbit norms have connected compactifications.
Intersecting them along admissible radii gives a fast escaping level, in the
sense of Rippon and Stallard. On each component of the complement of the
closure of the union of those levels, omitted values propagate boundedness
of subsequences. Each component of the closure of the escaping set thus
contains an unbounded connected set.

Sources: GAPS 46.58 and Rippon–Stallard, Fast escaping points of entire functions,
https://doi.org/10.1112/plms/pds001.
-/

public noncomputable section

namespace CKMA
open Bornology Complex Filter Function Metric Set Topology
open scoped OnePoint

private def withInfinity (S : Set ℂ) : Set (OnePoint ℂ) := insert ∞ (((↑) : ℂ → OnePoint ℂ) '' S)

private theorem mem_withInfinity_coe {S : Set ℂ} {z : ℂ} :
    (z : OnePoint ℂ) ∈ withInfinity S ↔ z ∈ S := by
  simp [withInfinity, OnePoint.coe_injective.mem_set_image]

private theorem infty_mem_withInfinity (S : Set ℂ) : (∞ : OnePoint ℂ) ∈ withInfinity S :=
  mem_insert _ _

private theorem withInfinity_mono {S T : Set ℂ} (h : S ⊆ T) : withInfinity S ⊆ withInfinity T :=
  insert_subset_insert (image_mono h)

private theorem isClosed_withInfinity {S : Set ℂ} (hS : IsClosed S) :
    IsClosed (withInfinity S) := by
  have he : (withInfinity S)ᶜ = ((↑) : ℂ → OnePoint ℂ) '' Sᶜ := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [withInfinity]
    | coe x => simp [mem_withInfinity_coe, OnePoint.coe_injective.mem_set_image]
  exact isOpen_compl_iff.1 (he ▸ OnePoint.isOpen_image_coe.2 hS.isOpen_compl)

private theorem closure_withInfinity {S : Set ℂ} :
    closure (withInfinity S) = withInfinity (closure S) := by
  apply Subset.antisymm
  · exact closure_minimal (withInfinity_mono subset_closure)
      (isClosed_withInfinity isClosed_closure)
  intro x hx
  rcases mem_insert_iff.1 hx with rfl | ⟨z, hz, rfl⟩
  · exact subset_closure (infty_mem_withInfinity S)
  · exact closure_mono (subset_insert _ _)
      (image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩)

/-- An unbounded set accumulates at the point at infinity. -/
private theorem mem_closure_coe_of_not_isBounded {S : Set ℂ} (hS : ¬ IsBounded S) :
    (∞ : OnePoint ℂ) ∈ closure (((↑) : ℂ → OnePoint ℂ) '' S) := by
  by_contra hn
  obtain ⟨K, ⟨hKcl, hK⟩, hsub⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1
    (isClosed_closure.isOpen_compl.mem_nhds hn)
  apply hS (hK.isBounded.subset ?_)
  intro z hz
  by_contra hzK
  exact hsub (Or.inl ⟨z, hzK, rfl⟩) (subset_closure ⟨z, hz, rfl⟩)

/-- Closed sets with unbounded components become connected after adjoining infinity. -/
private theorem isPreconnected_withInfinity_of_unbounded_components {S : Set ℂ} (hS : IsClosed S)
    (hu : ∀ z ∈ S, ¬ IsBounded (connectedComponentIn S z)) :
    IsPreconnected (withInfinity S) := by
  rcases S.eq_empty_or_nonempty with hE | hne
  · simp [withInfinity, hE, isPreconnected_singleton]
  let C (z : S) := closure (((↑) : ℂ → OnePoint ℂ) '' connectedComponentIn S z)
  have hc (z : S) : (∞ : OnePoint ℂ) ∈ C z := mem_closure_coe_of_not_isBounded (hu z z.2)
  have hC : withInfinity S = ⋃ z : S, C z := by
    apply Subset.antisymm
    · intro w hw
      rcases mem_insert_iff.1 hw with rfl | ⟨z, hz, rfl⟩
      · obtain ⟨z, hz⟩ := hne
        exact mem_iUnion.2 ⟨⟨z, hz⟩, hc ⟨z, hz⟩⟩
      · exact mem_iUnion.2 ⟨⟨z, hz⟩, subset_closure ⟨z, mem_connectedComponentIn hz, rfl⟩⟩
    · apply iUnion_subset
      intro z
      exact closure_minimal
        ((image_mono (connectedComponentIn_subset _ _)).trans (subset_insert _ _))
        (isClosed_withInfinity hS)
  rw [hC]
  exact isPreconnected_iUnion ⟨∞, mem_iInter.2 hc⟩ fun z ↦
    (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn).closure

/-- A compactly enclosed component would disconnect the compactification at infinity. -/
private theorem unbounded_components_of_isPreconnected_withInfinity {S : Set ℂ} (hS : IsClosed S)
    (hconn : IsPreconnected (withInfinity S)) :
    ∀ z ∈ S, ¬ IsBounded (connectedComponentIn S z) := by
  intro z hz hB
  have hc : IsCompact (connectedComponentIn S z) :=
    Metric.isCompact_iff_isClosed_bounded.2 ⟨hS.connectedComponentIn, hB⟩
  obtain ⟨V, hVo, hV, hVc, hVd⟩ := hS.exists_isOpen_isCompact_closure_disjoint_frontier hc
  let W := ((↑) : ℂ → OnePoint ℂ) '' V
  have hW : IsOpen W := OnePoint.isOpen_image_coe.2 hVo
  have hmeet : (withInfinity S ∩ W).Nonempty :=
    ⟨(z : OnePoint ℂ), mem_withInfinity_coe.2 hz, ⟨z, hV (mem_connectedComponentIn hz), rfl⟩⟩
  have hcl : closure W ⊆ ((↑) : ℂ → OnePoint ℂ) '' closure V :=
    closure_minimal (image_mono subset_closure) (hVc.image OnePoint.continuous_coe).isClosed
  have hsub : closure W ∩ withInfinity S ⊆ W := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := hcl hw.1
    have hvS := mem_withInfinity_coe.1 hw.2
    rw [closure_eq_self_union_frontier] at hv
    exact ⟨v, hv.resolve_right (fun h ↦ disjoint_left.1 hVd h hvS), rfl⟩
  exact OnePoint.infty_notMem_image_coe
    (hconn.subset_of_closure_inter_subset hW hmeet hsub (infty_mem_withInfinity S))

/-- The superlevel set of the norm of an entire map has no bounded connected component. -/
private theorem norm_superlevel_unbounded_components {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (R : ℝ) : ∀ z ∈ {z | R ≤ ‖f z‖}, ¬ IsBounded (connectedComponentIn {z | R ≤ ‖f z‖} z) := by
  let S := {z | R ≤ ‖f z‖}
  have hS : IsClosed S := isClosed_le continuous_const hf.continuous.norm
  intro z hz hB
  have hc : IsCompact (connectedComponentIn S z) :=
    Metric.isCompact_iff_isClosed_bounded.2 ⟨hS.connectedComponentIn, hB⟩
  obtain ⟨V, hVo, hV, hVc, hVd⟩ := hS.exists_isOpen_isCompact_closure_disjoint_frontier hc
  have hzV := hV (mem_connectedComponentIn hz)
  have hfrne : (frontier V).Nonempty := nonempty_frontier_iff.2 ⟨⟨z, hzV⟩, fun h ↦ by
    have hc' : IsCompact (univ : Set ℂ) := by simpa [h] using hVc
    exact (not_compactSpace_iff.2 inferInstance) (isCompact_univ_iff.1 hc')⟩
  have hfrc : IsCompact (frontier V) :=
    hVc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨w, hw, hmax⟩ := hfrc.exists_isMaxOn hfrne hf.continuous.norm.continuousOn
  have hbound : ‖f z‖ ≤ ‖f w‖ := Complex.norm_le_of_forall_mem_frontier_norm_le
    (hVc.isBounded.subset subset_closure) hf.diffContOnCl
    (fun _ hw' ↦ hmax hw') (subset_closure hzV)
  exact disjoint_left.1 hVd hw (hz.trans hbound)

end CKMA

namespace CKMA
open Bornology Complex Filter Function Metric Set Topology
open scoped OnePoint

private theorem withInfinity_iInter {ι : Type*} (A : ι → Set ℂ) :
    withInfinity (⋂ i, A i) = ⋂ i, withInfinity (A i) := by
  ext x
  induction x using OnePoint.rec with
  | infty => exact ⟨fun _ ↦ mem_iInter.2 fun _ ↦ infty_mem_withInfinity _,
      fun _ ↦ infty_mem_withInfinity _⟩
  | coe x => simp only [mem_withInfinity_coe, mem_iInter]

private theorem withInfinity_iUnion (A : ℕ → Set ℂ) :
    withInfinity (⋃ i, A i) = ⋃ i, withInfinity (A i) := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp only [infty_mem_withInfinity, mem_iUnion, exists_const]
  | coe x => simp only [mem_withInfinity_coe, mem_iUnion]

/-- Points for which the orbit from time k follows all of the lower bounds R. -/
private def fastEscapingTail (f : ℂ → ℂ) (R : ℕ → ℝ) (k : ℕ) : Set ℂ :=
  ⋂ n : ℕ, {z | R n ≤ ‖(f^[n + k]) z‖}

private theorem isPreconnected_withInfinity_fastEscapingTail {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {R : ℕ → ℝ} (hR : ∀ n z, ‖z‖ ≤ R n → ‖f z‖ < R (n + 1)) (k : ℕ) :
    IsPreconnected (withInfinity (fastEscapingTail f R k)) := by
  let A (n : ℕ) := {z | R n ≤ ‖(f^[n + k]) z‖}
  have hA (n : ℕ) : IsClosed (A n) := isClosed_le continuous_const (hf.continuous.iterate _).norm
  have hAnti : Antitone A := antitone_nat_of_succ_le fun n z hz ↦ by
    change R (n + 1) ≤ ‖(f^[n + 1 + k]) z‖ at hz
    rw [show n + 1 + k = n + k + 1 by omega, iterate_succ_apply'] at hz
    exact (le_of_not_ge (fun h ↦ (hR n ((f^[n + k]) z) h).not_ge hz))
  rw [show fastEscapingTail f R k = ⋂ n, A n from rfl, withInfinity_iInter]
  exact TauCeti.isPreconnected_iInter_of_directed
    (fun m n ↦ ⟨max m n, withInfinity_mono (hAnti (le_max_left _ _)),
      withInfinity_mono (hAnti (le_max_right _ _))⟩)
    (fun n ↦ (isClosed_withInfinity (hA n)).isCompact)
    (fun n ↦ isPreconnected_withInfinity_of_unbounded_components (hA n)
      (norm_superlevel_unbounded_components (hf.iterate _) (R n)))

/-- The union of the shifted fast-escape levels is backward invariant, lies in the
escaping set, and has no bounded components after taking its closure. -/
private theorem exists_unbounded_backwardInvariant_escaping_subset {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hstep : ∀ n z, ‖z‖ ≤ R n → ‖f z‖ < R (n + 1))
    (hne : ∃ z, ∀ n : ℕ, R n ≤ ‖(f^[n]) z‖) :
    ∃ S : Set ℂ, S.Nonempty ∧ ¬ IsBounded S ∧ S ⊆ complexEscapingSet f ∧
      (∀ z, f z ∈ S → z ∈ S) ∧
      ∀ z ∈ closure S, ¬ IsBounded (connectedComponentIn (closure S) z) := by
  let S := ⋃ k : ℕ, fastEscapingTail f R k
  obtain ⟨z, hz⟩ := hne
  have hzS : z ∈ S := mem_iUnion.2 ⟨0, mem_iInter.2 fun n ↦ by simpa using hz n⟩
  have hconn : IsPreconnected (withInfinity S) := by
    rw [show S = ⋃ k : ℕ, fastEscapingTail f R k from rfl, withInfinity_iUnion]
    exact isPreconnected_iUnion ⟨∞, mem_iInter.2 fun _ ↦ infty_mem_withInfinity _⟩ fun k ↦
      isPreconnected_withInfinity_fastEscapingTail hf hstep k
  have hcompl := unbounded_components_of_isPreconnected_withInfinity
    (S := closure S) isClosed_closure (closure_withInfinity ▸ hconn.closure)
  have hnu : ¬ IsBounded S := fun h ↦ hcompl z (subset_closure hzS)
    (h.closure.subset (connectedComponentIn_subset _ _))
  refine ⟨S, ⟨z, hzS⟩, hnu, fun w hw ↦ ?_, fun w hw ↦ ?_, hcompl⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hw
    exact mem_complexEscapingSet_iff.2 ((tendsto_add_atTop_iff_nat k).1
      (tendsto_atTop_mono (fun n ↦ (mem_iInter.1 hk n : R n ≤ ‖(f^[n + k]) w‖)) hR))
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hw
    refine mem_iUnion.2 ⟨k + 1, mem_iInter.2 fun n ↦ ?_⟩
    change R n ≤ ‖(f^[n + (k + 1)]) w‖
    rw [← Nat.add_assoc, iterate_succ_apply]
    exact mem_iInter.1 hk n

end CKMA

namespace CKMA
open Bornology Complex Filter Function Metric Set Topology

/-- A common bound at the center transfers to a smaller disk if the family omits
a common unbounded set on the original disk. -/
private theorem exists_norm_bound_of_mem_small_ball_of_omits {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n)) {S U : Set ℂ} (hSne : S.Nonempty)
    (hSu : ¬ IsBounded S) (homit : ∀ n z, z ∈ U → F n z ∉ S)
    {x : ℂ} {r : ℝ} (hr : 0 < r) (hball : closedBall x r ⊆ U)
    (hb : ∃ C : ℝ, ∀ n, ‖F n x‖ ≤ C) :
    ∃ B : ℝ, ∀ y ∈ closedBall x (r / 1000000), ∀ n, ‖F n y‖ ≤ B := by
  obtain ⟨a, ha⟩ := hSne
  obtain ⟨C, hC⟩ := hb
  obtain ⟨b, hb, hbn⟩ : ∃ b ∈ S, C + 2 * ‖a‖ + 1 < ‖b‖ := by
    by_contra! h
    exact hSu (isBounded_iff_forall_norm_le.2 ⟨_, h⟩)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hba : C + ‖a‖ < ‖b - a‖ := by linarith [norm_sub_norm_le b a]
  have hba₀ : 0 < ‖b - a‖ := (add_nonneg hC₀ (norm_nonneg _)).trans_lt hba
  have hba_ne := norm_pos_iff.1 hba₀
  let c : ℝ := r / 1000000
  have hc : 0 < c := by dsimp [c]; positivity
  let g (n : ℕ) (w : ℂ) := (F n (x + (c : ℂ) * w) - a) / (b - a)
  have hgd (n : ℕ) : Differentiable ℂ (g n) := (((hF n).comp (by fun_prop)).sub_const a).div_const _
  have hmask (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1000000) :
      x + (c : ℂ) * w ∈ U := by
    apply hball
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) hc.le).trans_eq
      (by dsimp [c]; ring)
  refine ⟨3 * ‖b - a‖ + ‖a‖, fun y hy n ↦ ?_⟩
  let w := (y - x) / (c : ℂ)
  have hw : ‖w‖ ≤ 1 := by
    dsimp only [w]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, div_le_one hc, ← dist_eq_norm]
    exact hy
  have hg0 (v : ℂ) (hv : v ∈ closedBall (0 : ℂ) 1000000) : g n v ≠ 0 :=
    div_ne_zero (fun he ↦ homit n _ (hmask v hv) (sub_eq_zero.1 he ▸ ha)) hba_ne
  have hg1 (v : ℂ) (hv : v ∈ closedBall (0 : ℂ) 1000000) : g n v ≠ 1 := by
    intro he
    have H := (div_eq_one_iff_eq hba_ne).1 he
    have H' : F n (x + (c : ℂ) * v) = b := by linear_combination H
    exact homit n _ (hmask v hv) (H' ▸ hb)
  have hcenter : ‖g n 0‖ ≤ 2 := by
    simp only [g, mul_zero, add_zero, norm_div]
    rw [div_le_iff₀ hba₀]
    have h := (norm_sub_le (F n x) a).trans (add_le_add_left (hC n) ‖a‖)
    linarith
  have hG := norm_le_three_of_omits_zero_one (fun v _ ↦ (hgd n).analyticAt v) hg0 hg1 hcenter hw
  change ‖(F n (x + (c : ℂ) * w) - a) / (b - a)‖ ≤ 3 at hG
  rw [show x + (c : ℂ) * w = y by
    dsimp only [w]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hc.ne')]
    ring,
    norm_div, div_le_iff₀ hba₀] at hG
  linarith [norm_sub_norm_le (F n y) a]

/-- In a preconnected open domain where an entire family omits the same unbounded set,
pointwise boundedness at one point implies pointwise boundedness everywhere. -/
private theorem norm_bounded_on_preconnected_of_omits {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n)) {S U : Set ℂ} (hSne : S.Nonempty)
    (hSu : ¬ IsBounded S) (homit : ∀ n z, z ∈ U → F n z ∉ S)
    (hU : IsOpen U) (hUc : IsPreconnected U) {x : ℂ} (hx : x ∈ U)
    (hb : ∃ C : ℝ, ∀ n, ‖F n x‖ ≤ C) : ∀ y ∈ U, ∃ C : ℝ, ∀ n, ‖F n y‖ ≤ C := by
  let B : Set ℂ := {x | ∃ C : ℝ, ∀ n, ‖F n x‖ ≤ C}
  have hlocal (p : ℂ) (hp : p ∈ U) :
      ∃ δ > 0, ball p δ ⊆ U ∧ ∀ v ∈ ball p δ, ∀ w ∈ ball p δ, v ∈ B → w ∈ B := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU p hp
    let δ := r / 4000000
    have hδ : 0 < δ := by dsimp [δ]; positivity
    refine ⟨δ, hδ, (ball_subset_ball (by dsimp [δ]; linarith)).trans hball,
      fun v hv w hw hvB ↦ ?_⟩
    have hV : closedBall v (r / 2) ⊆ U := by
      intro q hq
      apply hball
      change dist q p < r
      have hvd : dist v p < r / 4000000 := hv
      have hqd : dist q v ≤ r / 2 := hq
      have h := (dist_triangle q v p).trans (add_le_add hqd hvd.le)
      linarith
    have hWV : w ∈ closedBall v ((r / 2) / 1000000) := by
      rw [mem_closedBall]
      have hvd : dist p v < r / 4000000 := by
        rw [dist_comm]
        exact hv
      have hwd : dist w p < r / 4000000 := hw
      have h := (dist_triangle w p v).trans_lt (add_lt_add hwd hvd)
      linarith
    obtain ⟨C, hC⟩ := exists_norm_bound_of_mem_small_ball_of_omits hF hSne hSu homit
      (half_pos hr) hV hvB
    exact ⟨C, hC w hWV⟩
  have hg : IsOpen (U ∩ B) := Metric.isOpen_iff.2 fun p hp ↦ by
    obtain ⟨δ, hδ, hUδ, hBδ⟩ := hlocal p hp.1
    exact ⟨δ, hδ, fun w hw ↦ ⟨hUδ hw, hBδ p (mem_ball_self hδ) w hw hp.2⟩⟩
  have hd : IsOpen (U ∩ Bᶜ) := Metric.isOpen_iff.2 fun p hp ↦ by
    obtain ⟨δ, hδ, hUδ, hBδ⟩ := hlocal p hp.1
    exact ⟨δ, hδ, fun w hw ↦ ⟨hUδ hw, fun hn ↦ hp.2 (hBδ w hw p (mem_ball_self hδ) hn)⟩⟩
  have hdg : Disjoint (U ∩ B) (U ∩ Bᶜ) :=
    disjoint_compl_right.mono inter_subset_right inter_subset_right
  have hu : U ⊆ (U ∩ B) ∪ (U ∩ Bᶜ) := fun y hy ↦
    (em (y ∈ B)).imp (fun h ↦ ⟨hy, h⟩) (fun h ↦ ⟨hy, h⟩)
  exact fun y hy ↦ (hUc.subset_left_of_subset_union hg hd hdg hu ⟨x, hx, hx, hb⟩ hy).2

/-- An open connected set missing a backward-invariant unbounded subset of escaping
points consists of escaping points as soon as one of its points escapes. -/
private theorem subset_complexEscapingSet_of_preconnected_disjoint {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {S U : Set ℂ} (hSne : S.Nonempty) (hSu : ¬ IsBounded S)
    (hback : ∀ z, f z ∈ S → z ∈ S) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUS : Disjoint U S) (hex : (U ∩ complexEscapingSet f).Nonempty) :
    U ⊆ complexEscapingSet f := by
  intro y hy
  by_contra hn
  have hfq : ∃ C : ℝ, ∃ᶠ n : ℕ in atTop, ‖(f^[n]) y‖ ≤ C := by
    rw [mem_complexEscapingSet_iff, Filter.tendsto_atTop] at hn
    push Not at hn
    obtain ⟨C, hC⟩ := hn
    exact ⟨C, hC.mono fun _ h ↦ h.le⟩
  obtain ⟨C, hC⟩ := hfq
  obtain ⟨φ, hφ, hφC⟩ := extraction_of_frequently_atTop hC
  have hback' (n : ℕ) (z : ℂ) : (f^[n]) z ∈ S → z ∈ S := by
    induction n with
    | zero => exact id
    | succ n ih => exact fun h ↦ ih (hback _ (by simpa only [iterate_succ_apply'] using h))
  have homit (n : ℕ) (z : ℂ) (hz : z ∈ U) : (f^[φ n]) z ∉ S :=
    fun h ↦ disjoint_left.1 hUS hz (hback' _ _ h)
  obtain ⟨x, hx, hxe⟩ := hex
  obtain ⟨B, hB⟩ := norm_bounded_on_preconnected_of_omits
    (fun n ↦ hf.iterate (φ n)) hSne hSu homit hU hUc hy ⟨C, hφC⟩ x hx
  have ht := (mem_complexEscapingSet_iff.1 hxe).comp hφ.tendsto_atTop
  obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop B).exists
  exact hn.not_ge (hB n)

end CKMA

namespace CKMA
open Bornology Complex Filter Function Metric Set Topology

/-- An unbounded backward invariant escaping subset whose closure has unbounded
components gives the same conclusion for the closure of the entire escaping set. -/
private theorem unbounded_components_closure_complexEscapingSet_of_subset {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {S : Set ℂ} (hSne : S.Nonempty) (hSu : ¬ IsBounded S)
    (hSI : S ⊆ complexEscapingSet f) (hback : ∀ z, f z ∈ S → z ∈ S)
    (hcomp : ∀ z ∈ closure S, ¬ IsBounded (connectedComponentIn (closure S) z)) :
    ∀ z ∈ closure (complexEscapingSet f),
      ¬ IsBounded (connectedComponentIn (closure (complexEscapingSet f)) z) := by
  let I := complexEscapingSet f
  have hc : closure S ⊆ closure I := closure_mono hSI
  intro z hz hB
  by_cases hzS : z ∈ closure S
  · exact hcomp z hzS (hB.subset (connectedComponentIn_mono z hc))
  let U := connectedComponentIn (closure S)ᶜ z
  have hzU : z ∈ U := mem_connectedComponentIn hzS
  have hU : IsOpen U := isClosed_closure.isOpen_compl.connectedComponentIn
  have hdis : Disjoint U S := disjoint_left.2 fun u hu huS ↦
    connectedComponentIn_subset _ _ hu (subset_closure huS)
  have hUI : U ⊆ I := subset_complexEscapingSet_of_preconnected_disjoint hf hSne hSu hback hU
    isPreconnected_connectedComponentIn hdis (mem_closure_iff.1 hz U hU hzU)
  have hQ : U ≠ univ := by
    obtain ⟨s, hs⟩ := hSne
    exact fun h ↦ disjoint_left.1 hdis (h ▸ mem_univ s) hs
  obtain ⟨w, hw⟩ := nonempty_frontier_iff.2 ⟨⟨z, hzU⟩, hQ⟩
  have hwS : w ∈ closure S := by
    simpa only [compl_compl] using
      TauCeti.frontier_connectedComponentIn_subset_compl isClosed_closure.isOpen_compl z hw
  have hwC : w ∈ connectedComponentIn (closure I) z :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure hzU) (closure_mono hUI) hw.1
  have hB' : IsBounded (connectedComponentIn (closure I) w) := connectedComponentIn_eq hwC ▸ hB
  exact hcomp w hwS (hB'.subset (connectedComponentIn_mono w hc))

/-- The nonempty escaping set of a transcendental entire function has only unbounded
components after closure. -/
theorem eremenko_escaping_of_fast_radii {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hstep : ∀ n z, ‖z‖ ≤ R n → ‖f z‖ < R (n + 1))
    (hne : ∃ z, ∀ n : ℕ, R n ≤ ‖(f^[n]) z‖) :
    (complexEscapingSet f).Nonempty ∧
      ∀ z ∈ closure (complexEscapingSet f),
        ¬ Bornology.IsBounded (connectedComponentIn (closure (complexEscapingSet f)) z) := by
  obtain ⟨S, hSne, hSu, hSI, hback, hcomp⟩ :=
    exists_unbounded_backwardInvariant_escaping_subset hf hR hstep hne
  exact ⟨hSne.mono hSI,
    unbounded_components_closure_complexEscapingSet_of_subset hf hSne hSu hSI hback hcomp⟩

end CKMA
