/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Hardy.BlaschkeBasic
public import Mathlib.Analysis.Analytic.Order

import CKMA.Analysis.Complex.Hardy.BlaschkeJensen
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Compactness.Lindelof

/-!
# Enumeration of Hardy zeros with multiplicity

The zeros form a countable discrete set. Assigning an index to each counted copy and
summing the radial defects groups the Jensen bound into the Blaschke condition.

Source: GAPS 42.7.
-/

public noncomputable section

namespace CKMA

open Filter Function Metric Set Topology
open scoped ENNReal BigOperators

local notation "D" => complexUnitDisk

/-- The zeros of a nonzero holomorphic disk function form a discrete subset of the disk. -/
theorem isDiscrete_disk_zeros {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D)
    (hne : ∃ w ∈ D, f w ≠ 0) : IsDiscrete ({z | f z = 0} ∩ D) := by
  obtain ⟨w, hw, hfw⟩ := hne
  rcases (hf.analyticOnNhd isOpen_ball).eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_ball (0 : ℂ) 1).isPreconnected with h | h
  · exact (hfw (h hw)).elim
  · exact isDiscrete_of_codiscreteWithin h

/-- An injection into the naturals lists every counted copy exactly once. -/
private theorem exists_option_list_of_counted_points {s : Set ℂ} [Countable s]
    (m : ℂ → ℕ) :
    ∃ a : ℕ → Option ℂ, (∀ n z, a n = some z → z ∈ s) ∧
      ∀ z, ∃ I : Finset ℕ, (∀ n, n ∈ I ↔ a n = some z) ∧
        (z ∈ s → I.card = m z) ∧ (z ∉ s → I.card = 0) := by
  classical
  let W := (z : s) × Fin (m z)
  obtain ⟨e, he⟩ := Countable.exists_injective_nat W
  let a : ℕ → Option ℂ := fun n ↦
    if h : ∃ w : W, e w = n then some (h.choose.1 : ℂ) else none
  have ha (w : W) : a (e w) = some (w.1 : ℂ) := by
    let h : ∃ v : W, e v = e w := ⟨w, rfl⟩
    rw [show a (e w) = _ from dite_eq_left h, he h.choose_spec]
  have hs : ∀ n z, a n = some z → ∃ w : W, e w = n ∧ (w.1 : ℂ) = z := by
    intro n z h
    dsimp only [a] at h
    split_ifs at h with hn
    · exact ⟨hn.choose, hn.choose_spec, Option.some.inj h⟩
  refine ⟨a, fun n z hn ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨w, _, rfl⟩ := hs n z hn
    exact w.1.2
  by_cases hz : z ∈ s
  · let j : Fin (m z) ↪ ℕ :=
      ⟨fun k ↦ e ⟨⟨z, hz⟩, k⟩, fun k l h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (he h)).2⟩
    refine ⟨Finset.univ.map j, fun n ↦ ?_, fun _ ↦ by simp, fun h ↦ False.elim (h hz)⟩
    rw [Finset.mem_map]
    constructor
    · rintro ⟨k, _, rfl⟩
      exact ha ⟨⟨z, hz⟩, k⟩
    · intro hn
      obtain ⟨⟨⟨x, hx⟩, k⟩, rfl, hk⟩ := hs n z hn
      change x = z at hk
      subst x
      exact ⟨k, Finset.mem_univ _, rfl⟩
  · refine ⟨∅, fun n ↦ ⟨fun hn ↦ by simp at hn, fun hn ↦ ?_⟩,
      fun h ↦ False.elim (hz h), fun _ ↦ rfl⟩
    obtain ⟨w, _, rfl⟩ := hs n z hn
    exact (hz w.1.2).elim

/-- A uniform finite-subset sum bound implies the Blaschke condition for a counted list. -/
private theorem isBlaschkeZeroList_of_finset_bound {a : ℕ → Option ℂ} {m : ℂ → ℕ}
    (hd : ∀ n z, a n = some z → z ∈ D)
    (hcount : ∀ z ∈ D, ∃ I : Finset ℕ, (∀ n, n ∈ I ↔ a n = some z) ∧ I.card = m z)
    {C : ℝ} (hC : ∀ S : Finset ℂ, (↑S : Set ℂ) ⊆ D →
      ∑ z ∈ S, (m z : ℝ) * (1 - ‖z‖) ≤ C) : IsBlaschkeZeroList a := by
  classical
  refine isBlaschkeZeroList_iff.2 ⟨fun n z hn ↦ mem_ball_zero_iff.1 (hd n z hn), ?_⟩
  suffices h : (∑' n, match a n with
      | none => (0 : ℝ≥0∞) | some z => ENNReal.ofReal (1 - ‖z‖)) ≤ ENNReal.ofReal C from
    h.trans_lt ENNReal.ofReal_lt_top
  rw [tsum_eq_iSup_sum, iSup_le_iff]
  intro T
  let I := T.filter fun n ↦ (a n).isSome
  let z := fun n ↦ (a n).getD 0
  have hz (n : ℕ) (hn : n ∈ I) : a n = some (z n) := by
    have := (Finset.mem_filter.1 hn).2
    cases ha : a n <;> simp_all [z]
  have hD (x : ℂ) (hx : x ∈ I.image z) : x ∈ D := by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    exact hd n _ (hz n hn)
  calc
    _ = ∑ n ∈ I, ENNReal.ofReal (1 - ‖z n‖) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      cases ha : a n <;> simp [ha, z]
    _ = ∑ x ∈ I.image z, ENNReal.ofReal
        (((I.filter fun n ↦ z n = x).card : ℝ) * (1 - ‖x‖)) := by
      have h := Finset.sum_fiberwise_eq_sum_filter I (I.image z) z
        (fun n ↦ ENNReal.ofReal (1 - ‖z n‖))
      rw [Finset.filter_true_of_mem (fun n hn ↦ Finset.mem_image_of_mem z hn)] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro x hx
      calc
        _ = ∑ n ∈ I.filter (fun n ↦ z n = x), ENNReal.ofReal (1 - ‖x‖) :=
          Finset.sum_congr rfl fun n hn ↦ by rw [(Finset.mem_filter.1 hn).2]
        _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
            sub_nonneg.mpr (mem_ball_zero_iff.1 (hD x hx)).le), Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (∑ x ∈ I.image z, (m x : ℝ) * (1 - ‖x‖)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun x hx ↦
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (mem_ball_zero_iff.1 (hD x hx)).le))]
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨J, hJ, hcard⟩ := hcount x (hD x hx)
      have hsub : (I.filter fun n ↦ z n = x) ⊆ J := by
        intro n hn
        obtain ⟨hn, heq⟩ := Finset.mem_filter.1 hn
        exact (hJ n).2 ((hz n hn).trans (congrArg some heq))
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_card hsub).trans_eq hcard)
        (sub_nonneg.mpr (mem_ball_zero_iff.1 (hD x hx)).le))
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hC _ hD)

/-- A nonzero Hardy function admits a Blaschke zero list counting its analytic multiplicities. -/
theorem exists_isBlaschkeZeroList_of_memHardyClass {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf : MemHardyClass p f) (hne : ∃ w ∈ D, f w ≠ 0) :
    ∃ a : ℕ → Option ℂ, IsBlaschkeZeroList a ∧
      ∀ z ∈ D, ∃ I : Finset ℕ, (∀ n, n ∈ I ↔ a n = some z) ∧
        I.card = analyticOrderNatAt f z := by
  classical
  let s := {z | f z = 0} ∩ D
  have : DiscreteTopology s := isDiscrete_iff_discreteTopology.1 (isDiscrete_disk_zeros hf.1 hne)
  have : Countable s := countable_of_Lindelof_of_discrete
  obtain ⟨a, ha, hcount⟩ := exists_option_list_of_counted_points (s := s) (analyticOrderNatAt f)
  have hc : ∀ z ∈ D, ∃ I : Finset ℕ, (∀ n, n ∈ I ↔ a n = some z) ∧
      I.card = analyticOrderNatAt f z := by
    intro z hz
    obtain ⟨I, hI, hy, hn⟩ := hcount z
    refine ⟨I, hI, ?_⟩
    by_cases hz' : f z = 0
    · exact hy ⟨hz', hz⟩
    · have hnot : z ∉ s := fun h ↦ hz' h.1
      rw [hn hnot, analyticOrderNatAt,
        ((hf.1.analyticOnNhd isOpen_ball) z hz).analyticOrderAt_eq_zero.2 hz']
      rfl
  obtain ⟨C, hC⟩ := exists_sum_analyticOrderNatAt_mul_radial_defect_le hp hf hne
  exact ⟨a, isBlaschkeZeroList_of_finset_bound (fun n z h ↦ (ha n z h).2) hc hC.2, hc⟩

end CKMA
