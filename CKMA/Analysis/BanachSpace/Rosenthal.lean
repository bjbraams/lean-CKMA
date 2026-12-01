/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.FunctionalAnalysis.Basic
import CKMA.Analysis.BanachSpace.Rosenthal.Galvin
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Rosenthal's ℓ¹ theorem

A bounded sequence in a real normed space has a weakly Cauchy subsequence or a subsequence
equivalent to the standard ℓ¹ basis. If the weak Cauchy alternative fails, some pair of
rational thresholds has persistent upcrossings under unit functionals. Galvin's lemma
produces a subsequence admitting every finite alternating pattern. Leaving one unused
position between retained vectors permits arbitrary finite labels, and the difference of
two unit functionals gives the ℓ¹ lower estimate.

The main result is `CKMA.exists_strictMono_isWeaklyCauchy_or_isEquivalentToEllOneBasis`
(**17.21**). Mathlib's convergence criterion for bounded sequences without upcrossings
gives the weak Cauchy alternative.
-/

noncomputable section

namespace CKMA

open Filter Set Topology
open scoped BigOperators

section Upcrossings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded functional oscillates between the rational thresholds on a set of indices
if it visits both complementary half-lines infinitely often. -/
private def HasDualUpcrossings (x : ℕ → E) (a b : ℚ) (M : Set ℕ) : Prop :=
  ∃ f : E →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧
    (M ∩ {j | f (x j) < (a : ℝ)}).Infinite ∧
    (M ∩ {j | (b : ℝ) < f (x j)}).Infinite

/-- A decreasing sequence of infinite sets admits a diagonal sequence eventually
lying in each set. -/
private theorem exists_strictMono_mem_of_antitone_infinite (M : ℕ → Set ℕ)
    (hM : Antitone M) (hInf : ∀ n, (M n).Infinite) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ i j, i ≤ j → r j ∈ M i := by
  let next (n a : ℕ) : ℕ := (infinite_inter_Ioi_nat (hInf n) a).nonempty.choose
  have hn (n a : ℕ) : next n a ∈ M n ∩ Ioi a :=
    (infinite_inter_Ioi_nat (hInf n) a).nonempty.choose_spec
  let r (n : ℕ) : ℕ :=
    Nat.rec (hInf 0).nonempty.choose (fun i a ↦ next (i + 1) a) n
  have hr (n : ℕ) : r (n + 1) ∈ M (n + 1) ∩ Ioi (r n) := hn (n + 1) (r n)
  have he (n : ℕ) : r n ∈ M n := by
    cases n with
    | zero => exact (hInf 0).nonempty.choose_spec
    | succ n => exact (hr n).1
  exact ⟨r, strictMono_nat_of_lt_succ fun n ↦ (hr n).2,
    fun i j hij ↦ hM hij (he j)⟩

/-- If each pair of rational thresholds is avoided on an eventual tail of a bounded
subsequence, every continuous linear functional is Cauchy along that subsequence. -/
private theorem isWeaklyCauchy_of_eventually_no_upcrossings (x : ℕ → E)
    {C : ℝ} (hC : ∀ j, ‖x j‖ ≤ C) {r : ℕ → ℕ} (hr : StrictMono r)
    (hNo : ∀ a b : ℚ, a < b →
      ∃ M : Set ℕ, ¬ HasDualUpcrossings x a b M ∧ ∀ᶠ j in atTop, r j ∈ M) :
    IsWeaklyCauchy ℝ (x ∘ r) := by
  rw [isWeaklyCauchy_iff]
  intro f
  let R := max 1 ‖f‖
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  let g : E →L[ℝ] ℝ := R⁻¹ • f
  have hg : ‖g‖ ≤ 1 := by
    dsimp only [g]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_iff₀ hR, mul_one]
    exact le_max_right _ _
  let u (j : ℕ) := g (x (r j))
  have hu (j : ℕ) : |u j| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (g.le_of_opNorm_le hg _).trans (by simpa only [one_mul] using hC (r j))
  have hub : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_of_eventually_le (.of_forall fun j ↦ (abs_le.mp (hu j)).2)
  have hlb : IsBoundedUnder (· ≥ ·) atTop u :=
    isBoundedUnder_of_eventually_ge (.of_forall fun j ↦ (abs_le.mp (hu j)).1)
  have huv : ∃ a : ℝ, Tendsto u atTop (𝓝 a) := by
    refine tendsto_of_no_upcrossings Rat.denseRange_cast ?_ hub hlb
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨ha, hb⟩
    obtain ⟨M, hM, hTail⟩ := hNo a b (Rat.cast_lt.mp hab)
    have hLow : {j | u j < (a : ℝ) ∧ r j ∈ M}.Infinite :=
      Nat.frequently_atTop_iff_infinite.mp (ha.and_eventually hTail)
    have hHigh : {j | (b : ℝ) < u j ∧ r j ∈ M}.Infinite :=
      Nat.frequently_atTop_iff_infinite.mp (hb.and_eventually hTail)
    apply hM
    refine ⟨g, hg, (hLow.image hr.injective.injOn).mono ?_,
      (hHigh.image hr.injective.injOn).mono ?_⟩
    · rintro _ ⟨j, ⟨hj, hm⟩, rfl⟩
      exact ⟨hm, hj⟩
    · rintro _ ⟨j, ⟨hj, hm⟩, rfl⟩
      exact ⟨hm, hj⟩
  obtain ⟨a, ha⟩ := huv
  have hfg (y : E) : R * g y = f y := by
    simp only [g, smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  have h := ha.const_mul R
  apply Tendsto.cauchySeq (x := R * a)
  simpa only [u, hfg, Function.comp_apply] using h

/-- Every bounded sequence of vectors satisfies either the weak Cauchy subsequence
property or persistent dual oscillation between one fixed pair of rational thresholds. -/
private theorem exists_persistent_dualUpcrossings (x : ℕ → E) {C : ℝ}
    (hC : ∀ j, ‖x j‖ ≤ C)
    (hNot : ∀ r : ℕ → ℕ, StrictMono r → ¬ IsWeaklyCauchy ℝ (x ∘ r)) :
    ∃ (a b : ℚ) (M : Set ℕ), a < b ∧ M.Infinite ∧
      ∀ N ⊆ M, N.Infinite → HasDualUpcrossings x a b N := by
  by_contra! h
  let q (j : ℕ) : ℚ × ℚ := (Encodable.decode (α := ℚ × ℚ) j).getD (0, 0)
  have hq (p : ℚ × ℚ) : q (Encodable.encode p) = p := by
    dsimp only [q]
    rw [Encodable.encodek]
    rfl
  have step (j : ℕ) (M : Set ℕ) (hi : M.Infinite) : ∃ N ⊆ M, N.Infinite ∧
      ((q j).1 < (q j).2 → ¬ HasDualUpcrossings x (q j).1 (q j).2 N) := by
    by_cases hj : (q j).1 < (q j).2
    · obtain ⟨N, hN, hi, hNo⟩ := h (q j).1 (q j).2 M hj hi
      exact ⟨N, hN, hi, fun _ ↦ hNo⟩
    · exact ⟨M, subset_rfl, hi, fun h ↦ False.elim (hj h)⟩
  let S := {M : Set ℕ // M.Infinite}
  let next (j : ℕ) (M : S) : S := ⟨(step j M.1 M.2).choose, (step j M.1 M.2).choose_spec.2.1⟩
  let s (j : ℕ) : S := Nat.rec ⟨univ, infinite_univ⟩ (fun j M ↦ next j M) j
  have hs (j : ℕ) : (s (j + 1)).1 ⊆ (s j).1 := (step j (s j).1 (s j).2).choose_spec.1
  have hAvoid (j : ℕ) (hj : (q j).1 < (q j).2) :
      ¬ HasDualUpcrossings x (q j).1 (q j).2 (s (j + 1)).1 :=
    (step j (s j).1 (s j).2).choose_spec.2.2 hj
  obtain ⟨r, hR, hTail⟩ := exists_strictMono_mem_of_antitone_infinite
    (fun j ↦ (s j).1) (antitone_nat_of_succ_le hs) (fun j ↦ (s j).2)
  apply hNot r hR
  apply isWeaklyCauchy_of_eventually_no_upcrossings x hC hR
  intro a b hab
  let j := Encodable.encode (a, b)
  have hq' : q j = (a, b) := hq (a, b)
  have hea : ¬ HasDualUpcrossings x a b (s (j + 1)).1 := by
    have hh := hAvoid j (by rw [hq']; exact hab)
    rwa [hq'] at hh
  exact ⟨(s (j + 1)).1, hea,
    eventually_atTop.mpr ⟨j + 1, fun k hk ↦ hTail (j + 1) k hk⟩⟩

end Upcrossings

section Alternation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At each index, parity of the number of preceding indices specifies the desired half-line. -/
private def AlternatesOn (x : ℕ → E) (a b : ℝ) (f : E →L[ℝ] ℝ) (s : Finset ℕ) : Prop :=
  ∀ j ∈ s, (Even (s.filter (· < j)).card → f (x j) < a) ∧
    (¬ Even (s.filter (· < j)).card → b < f (x j))

/-- The order on any finite prefix of a strictly increasing sequence retains the sequence ranks. -/
private theorem IsFinitePrefix.card_filter_lt_eq {g : ℕ → ℕ} (hg : StrictMono g)
    {s : Finset ℕ} (hs : IsFinitePrefix s (range g)) {j : ℕ} (hj : g j ∈ s) :
    (s.filter (· < g j)).card = j := by
  have he : s.filter (· < g j) = (Finset.range j).image g := by
    ext k
    constructor
    · intro hk
      obtain ⟨ki, hki⟩ := hs.1 (Finset.mem_filter.mp hk).1
      refine Finset.mem_image.mpr ⟨ki, Finset.mem_range.mpr ?_, hki⟩
      exact hg.lt_iff_lt.mp (hki.trans_lt (Finset.mem_filter.mp hk).2)
    · intro hk
      obtain ⟨ki, hki, rfl⟩ := Finset.mem_image.mp hk
      have hlt : g ki < g j := hg (Finset.mem_range.mp hki)
      refine Finset.mem_filter.mpr ⟨?_, hlt⟩
      by_contra hn
      exact (hlt.not_ge (hs.2 _ hj _ (mem_range_self _) hn).le)
  rw [he, Finset.card_image_of_injective _ hg.injective, Finset.card_range]

/-- A strictly increasing sequence can choose alternately from two infinite sets of indices. -/
private theorem exists_strictMono_mem_of_alternating_infinite {L U : Set ℕ}
    (hL : L.Infinite) (hU : U.Infinite) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ j, (Even j → r j ∈ L) ∧ (¬ Even j → r j ∈ U) := by
  let S (j : ℕ) := if Even j then L else U
  have hi (j : ℕ) : (S j).Infinite := by by_cases hj : Even j <;> simp [S, hj, hL, hU]
  let g (j n : ℕ) := (infinite_inter_Ioi_nat (hi j) n).nonempty.choose
  have hg (j n : ℕ) : g j n ∈ S j ∩ Ioi n :=
    (infinite_inter_Ioi_nat (hi j) n).nonempty.choose_spec
  let r (j : ℕ) : ℕ := Nat.rec (hi 0).nonempty.choose (fun i a ↦ g (i + 1) a) j
  have hr (j : ℕ) : r (j + 1) ∈ S (j + 1) ∩ Ioi (r j) := hg (j + 1) (r j)
  refine ⟨r, strictMono_nat_of_lt_succ fun j ↦ (hr j).2, fun j ↦ ?_⟩
  have hj : r j ∈ S j := by
    cases j with
    | zero => exact (hi 0).nonempty.choose_spec
    | succ j => exact (hr j).1
  exact ⟨fun h ↦ by simpa [S, h] using hj, fun h ↦ by simpa [S, h] using hj⟩

/-- Persistent upcrossings, together with Galvin's lemma, give an infinite set
on which every finite subset admits an alternating functional. -/
private theorem exists_infinite_forall_exists_alternatesOn (x : ℕ → E) {a b : ℚ} {M : Set ℕ}
    (hM : M.Infinite) (h : ∀ N ⊆ M, N.Infinite → HasDualUpcrossings x a b N) :
    ∃ N : Set ℕ, N.Infinite ∧ ∀ s : Finset ℕ, (s : Set ℕ) ⊆ N →
      ∃ f : E →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ AlternatesOn x a b f s := by
  let bad := {s : Finset ℕ | ¬ ∃ f : E →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ AlternatesOn x a b f s}
  obtain ⟨N, hN, hi, hGalvin⟩ := exists_infinite_galvin_homogeneous bad hM
  rcases hGalvin with hGood | hBad
  · exact ⟨N, hi, fun s hs ↦ not_not.mp (hGood s hs)⟩
  · obtain ⟨f, hf, hlo, hhi⟩ := h N hN hi
    obtain ⟨r, hr, hAlt⟩ := exists_strictMono_mem_of_alternating_infinite hlo hhi
    have hrN : range r ⊆ N := by
      rintro _ ⟨j, rfl⟩
      by_cases hj : Even j
      · exact ((hAlt j).1 hj).1
      · exact ((hAlt j).2 hj).1
    obtain ⟨s, hs, hbad⟩ := hBad (range r) hrN (infinite_range_of_injective hr.injective)
    exfalso
    apply hbad
    refine ⟨f, hf, fun j hj ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hs.1 hj
    rw [hs.card_filter_lt_eq hr hj]
    exact ⟨fun h ↦ ((hAlt i).1 h).2, fun h ↦ ((hAlt i).2 h).2⟩

/-- A new point can be included exactly when the original cardinality has the wrong parity. -/
private theorem even_card_optional_insert {s : Finset ℕ} {a : ℕ} (ha : a ∉ s)
    (P : Prop) [Decidable P] :
    Even (if Even s.card ↔ P then s else insert a s).card ↔ P := by
  by_cases h : Even s.card ↔ P
  · simpa only [ite_eq_left h] using h
  · rw [ite_eq_right h, Finset.card_insert_of_notMem ha, Nat.even_add_one]
    by_cases hP : P <;> by_cases he : Even s.card <;> simp_all

/-- The unused index before each selected point makes it possible to prescribe
arbitrary parities of the selected points in a larger finite set. -/
private theorem exists_finset_prescribed_rank_parity (r : ℕ → ℕ) (hr : StrictMono r)
    (P : ℕ → Prop) (n : ℕ) :
    ∃ s : Finset ℕ, (s : Set ℕ) ⊆ range r ∧ (∀ j ∈ s, j < r (2 * n)) ∧
      ∀ i < n, r (2 * i + 1) ∈ s ∧ (Even (s.filter (· < r (2 * i + 1))).card ↔ P i) := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, hsmall, hp⟩ := ih
    let a := r (2 * n)
    let b := r (2 * n + 1)
    have hab : a < b := hr (by omega)
    have ha : a ∉ s := fun ha ↦ (hsmall a ha).false
    let t := if Even s.card ↔ P n then s else insert a s
    have ht (j : ℕ) (hj : j ∈ t) : j < b := by
      by_cases h : Even s.card ↔ P n
      · exact (hsmall j (by simpa only [t, ite_eq_left h] using hj)).trans hab
      · dsimp only [t] at hj
        rw [ite_eq_right h, Finset.mem_insert] at hj
        exact hj.elim (fun h ↦ h ▸ hab) (fun h ↦ (hsmall j h).trans hab)
    have hsT : s ⊆ t := by
      intro j hj
      by_cases h : Even s.card ↔ P n
      · simpa only [t, ite_eq_left h] using hj
      · simpa only [t, ite_eq_right h] using (show j ∈ insert a s from
          Finset.mem_insert_of_mem hj)
    have htR : (t : Set ℕ) ⊆ range r := by
      by_cases h : Even s.card ↔ P n
      · simpa only [t, ite_eq_left h] using hs
      · simpa only [t, ite_eq_right h, Finset.coe_insert] using
          insert_subset (mem_range_self (2 * n)) hs
    have hpar : Even t.card ↔ P n := even_card_optional_insert ha (P n)
    refine ⟨insert b t, ?_, ?_, fun i hi ↦ ?_⟩
    · rw [Finset.coe_insert]
      exact insert_subset (mem_range_self _) htR
    · intro j hj
      have hb : b < r (2 * (n + 1)) := hr (by omega)
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hb
      · exact (ht j hj).trans hb
    · obtain hi | rfl := lt_or_eq_of_le (Nat.le_of_lt_succ hi)
      · obtain ⟨hiS, hiP⟩ := hp i hi
        have hia : r (2 * i + 1) < a := hr (by omega)
        have hib : r (2 * i + 1) < b := hia.trans hab
        have hF : (insert b t).filter (· < r (2 * i + 1)) = s.filter (· < r (2 * i + 1)) := by
          by_cases h : Even s.card ↔ P n
          · simp [t, h, Finset.filter_insert, hib.not_gt]
          · simp [t, h, Finset.filter_insert, hia.not_gt, hib.not_gt]
        refine ⟨Finset.mem_insert_of_mem (hsT hiS), ?_⟩
        rwa [hF]
      · have hF : (insert b t).filter (· < b) = t := by
          rw [Finset.filter_insert]
          simp [Finset.filter_eq_self.mpr ht]
        refine ⟨Finset.mem_insert_self _ _, ?_⟩
        rwa [hF]

/-- After leaving an unused position before each retained index, functionals can
realize either side of the separating interval independently on finitely many positions. -/
private theorem exists_functional_of_finite_labels (x : ℕ → E) {a b : ℝ} {M : Set ℕ}
    {r : ℕ → ℕ} (hr : StrictMono r) (hrM : range r ⊆ M)
    (hM : ∀ s : Finset ℕ, (s : Set ℕ) ⊆ M → ∃ f : E →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧
      AlternatesOn x a b f s) (P : ℕ → Prop) (n : ℕ) :
    ∃ f : E →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ ∀ i < n,
      (P i → f (x (r (2 * i + 1))) < a) ∧ (¬ P i → b < f (x (r (2 * i + 1)))) := by
  obtain ⟨s, hs, _, hp⟩ := exists_finset_prescribed_rank_parity r hr P n
  obtain ⟨f, hf, hfs⟩ := hM s (hs.trans hrM)
  refine ⟨f, hf, fun i hi ↦ ?_⟩
  obtain ⟨hiS, hiP⟩ := hp i hi
  exact ⟨fun h ↦ (hfs _ hiS).1 (hiP.mpr h), fun h ↦ (hfs _ hiS).2 (fun h' ↦ h (hiP.mp h'))⟩

end Alternation

section Rosenthal

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equivalence to the standard l1 basis, expressed by two-sided finite coefficient estimates.
Completeness then extends the coefficient map to the closed linear span. -/
@[expose]
def IsEquivalentToEllOneBasis (x : ℕ → E) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (a : Fin n → ℝ),
    c * (∑ i, |a i|) ≤ ‖∑ i, a i • x i.val‖ ∧
      ‖∑ i, a i • x i.val‖ ≤ C * ∑ i, |a i|

/-- Unfolding `IsEquivalentToEllOneBasis`. -/
theorem isEquivalentToEllOneBasis_iff {x : ℕ → E} :
    IsEquivalentToEllOneBasis x ↔ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (a : Fin n → ℝ),
      c * (∑ i, |a i|) ≤ ‖∑ i, a i • x i.val‖ ∧ ‖∑ i, a i • x i.val‖ ≤ C * ∑ i, |a i| :=
  Iff.rfl

/-- Independent finite labels give the lower `ℓ¹` estimate. The difference of
two unit functionals selects opposite labels on the positive and negative coefficients. -/
private theorem lower_norm_of_finite_labels (x : ℕ → E) {a b : ℝ}
    {M : Set ℕ} {r : ℕ → ℕ} (hr : StrictMono r) (hrM : range r ⊆ M)
    (hM : ∀ s : Finset ℕ, (s : Set ℕ) ⊆ M → ∃ f : E →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧
      AlternatesOn x a b f s) (n : ℕ) (u : Fin n → ℝ) :
    ((b - a) / 2) * (∑ i, |u i|) ≤ ‖∑ i, u i • x (r (2 * i.val + 1))‖ := by
  let P (i : ℕ) : Prop := ∃ h : i < n, u ⟨i, h⟩ < 0
  have hp (i : Fin n) : P i.val ↔ u i < 0 := by
    constructor
    · rintro ⟨_, h⟩
      exact h
    · exact fun h ↦ ⟨i.isLt, h⟩
  let z (i : Fin n) := x (r (2 * i.val + 1))
  obtain ⟨f, hf, hfZ⟩ := exists_functional_of_finite_labels x hr hrM hM P n
  obtain ⟨g, hg, hgZ⟩ := exists_functional_of_finite_labels x hr hrM hM (fun i ↦ ¬ P i) n
  have hcoef (i : Fin n) : (b - a) * |u i| ≤ u i * (f (z i) - g (z i)) := by
    obtain hi | hi := le_or_gt 0 (u i)
    · have hnot : ¬ P i.val := fun h ↦ hi.not_gt ((hp i).mp h)
      have hlo : g (z i) < a := (hgZ i.val i.isLt).1 hnot
      have hhi : b < f (z i) := (hfZ i.val i.isLt).2 hnot
      rw [abs_of_nonneg hi, mul_comm (b - a)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub hhi.le hlo.le) hi
    · have hyes : P i.val := (hp i).mpr hi
      have hlo : f (z i) < a := (hfZ i.val i.isLt).1 hyes
      have hhi : b < g (z i) := (hgZ i.val i.isLt).2 (not_not.mpr hyes)
      rw [abs_of_neg hi, show (b - a) * -u i = u i * (a - b) by ring]
      exact mul_le_mul_of_nonpos_left (sub_le_sub hlo.le hhi.le) hi.le
  let v := ∑ i, u i • z i
  have hsum : (b - a) * (∑ i, |u i|) ≤ (f - g) v := by
    rw [Finset.mul_sum]
    simp only [v, sub_apply, map_sum, map_smul, smul_eq_mul, mul_sub]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [mul_sub] using hcoef i
  have hnorm : ‖f - g‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have he : (b - a) * (∑ i, |u i|) ≤ 2 * ‖v‖ :=
    hsum.trans ((Real.le_norm_self _).trans ((f - g).le_of_opNorm_le hnorm v))
  simpa only [div_mul_eq_mul_div] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    (he.trans_eq (mul_comm _ _))

/-- The uniform norm bound on the sequence gives its upper `ℓ¹` estimate. -/
private theorem upper_norm_of_uniform_bound (z : ℕ → E) {C : ℝ} (hC : ∀ j, ‖z j‖ ≤ C)
    (n : ℕ) (u : Fin n → ℝ) :
    ‖∑ i, u i • z i.val‖ ≤ C * ∑ i, |u i| := by
  calc
    _ ≤ ∑ i : Fin n, ‖u i • z i.val‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, |u i| * C := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC i.val) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- **17.21**, Rosenthal's l1 theorem over real normed spaces. -/
theorem exists_strictMono_isWeaklyCauchy_or_isEquivalentToEllOneBasis (x : ℕ → E)
    (hx : Bornology.IsBounded (Set.range x)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      (IsWeaklyCauchy ℝ (x ∘ r) ∨ IsEquivalentToEllOneBasis (x ∘ r)) := by
  by_cases h : ∃ r : ℕ → ℕ, StrictMono r ∧ IsWeaklyCauchy ℝ (x ∘ r)
  · obtain ⟨r, hr, hC⟩ := h
    exact ⟨r, hr, Or.inl hC⟩
  have hNot (r : ℕ → ℕ) (hr : StrictMono r) : ¬ IsWeaklyCauchy ℝ (x ∘ r) :=
    fun hC ↦ h ⟨r, hr, hC⟩
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hx
  let C := max B 1
  have hC (j : ℕ) : ‖x j‖ ≤ C := (hB _ (mem_range_self j)).trans (le_max_left _ _)
  obtain ⟨a, b, M, hab, hMi, hM⟩ := exists_persistent_dualUpcrossings x hC hNot
  obtain ⟨N, hNi, hN⟩ := exists_infinite_forall_exists_alternatesOn x hMi hM
  let r := Nat.nth (· ∈ N)
  have hr : StrictMono r := Nat.nth_strictMono hNi
  have hrN : range r ⊆ N := (Nat.range_nth_of_infinite hNi).le
  let t (j : ℕ) := r (2 * j + 1)
  have ht : StrictMono t := fun i j hij ↦ hr (by omega)
  have hab' : (a : ℝ) < b := Rat.cast_lt.mpr hab
  refine ⟨t, ht, Or.inr ⟨((b : ℝ) - a) / 2, C, half_pos (sub_pos.mpr hab'),
    zero_lt_one.trans_le (le_max_right _ _), fun n u ↦ ?_⟩⟩
  exact ⟨lower_norm_of_finite_labels x hr hrN hN n u,
    upper_norm_of_uniform_bound (x ∘ t) (fun j ↦ hC (t j)) n u⟩

end

end Rosenthal

end CKMA
