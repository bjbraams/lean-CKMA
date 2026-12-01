/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Infinite

/-!
# Galvin's lemma for finite sets of natural numbers

For any family of finite sets, every infinite set has an infinite subset on which either all
finite subsets avoid the family or every infinite subset starts with a member of the family.
The fusion argument repeatedly thins infinite tails to decide finitely many prefixes at once.

The main result is `CKMA.exists_infinite_galvin_homogeneous`.
-/

public section

noncomputable section

namespace CKMA

open Set

section Galvin

/-- A finite initial segment of a set of natural numbers contains every point of
the set below any of its own points. -/
@[expose]
def IsFinitePrefix (s : Finset ℕ) (M : Set ℕ) : Prop :=
  (s : Set ℕ) ⊆ M ∧ ∀ i ∈ s, ∀ j ∈ M, j ∉ s → i < j

/-- A finite prefix followed by an initial segment can be concatenated when the
first point of the set is removed. -/
theorem IsFinitePrefix.insert_min {s : Finset ℕ} {M : Set ℕ} {n : ℕ}
    (hs : IsFinitePrefix s (M ∩ Ioi n)) (hn : n ∈ M)
    (hmin : ∀ j ∈ M, n ≤ j) :
    IsFinitePrefix (insert n s) M := by
  constructor
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hn
    · exact (hs.1 hi).1
  · intro i hi j hj hj'
    have hnj : n < j := lt_of_le_of_ne (hmin j hj) (fun h ↦ hj' (h ▸ Finset.mem_insert_self _ _))
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hnj
    · exact hs.2 i hi j ⟨hj, hnj⟩ (fun h ↦ hj' (Finset.mem_insert_of_mem h))

/-- The part of an infinite set of natural numbers above any threshold remains infinite. -/
theorem infinite_inter_Ioi_nat {M : Set ℕ} (hM : M.Infinite) (n : ℕ) :
    (M ∩ Ioi n).Infinite := by
  have he : M ∩ Ioi n = M \ Iic n := by ext x; simp [not_le]
  exact he ▸ hM.sdiff (finite_Iic n)

/-- A tail accepts a prefix if every infinite subset of it has an initial segment
which extends the prefix to a member of the prescribed family. -/
private def GalvinAccepts (A : Set (Finset ℕ)) (s : Finset ℕ) (M : Set ℕ) : Prop :=
  ∀ N ⊆ M, N.Infinite → ∃ t : Finset ℕ, IsFinitePrefix t N ∧ s ∪ t ∈ A

/-- A tail rejects a prefix if none of its infinite subsets accepts it. -/
private def GalvinRejects (A : Set (Finset ℕ)) (s : Finset ℕ) (M : Set ℕ) : Prop :=
  ∀ N ⊆ M, N.Infinite → ¬ GalvinAccepts A s N

/-- Acceptance and rejection persist when passing to subsets. -/
private theorem galvin_decides_mono {A : Set (Finset ℕ)} {s : Finset ℕ} {N M : Set ℕ}
    (hNM : N ⊆ M) (h : GalvinAccepts A s M ∨ GalvinRejects A s M) :
    GalvinAccepts A s N ∨ GalvinRejects A s N := by
  rcases h with ha | hr
  · exact Or.inl fun P hP hi ↦ ha P (hP.trans hNM) hi
  · exact Or.inr fun P hP hi ↦ hr P (hP.trans hNM) hi

/-- An infinite set can be thinned to decide finitely many prefixes simultaneously. -/
private theorem exists_infinite_decides_family (A : Set (Finset ℕ)) (S : Finset (Finset ℕ))
    {M : Set ℕ} (hM : M.Infinite) :
    ∃ N ⊆ M, N.Infinite ∧ ∀ s ∈ S, GalvinAccepts A s N ∨ GalvinRejects A s N := by
  classical
  induction S using Finset.induction_on generalizing M with
  | empty => exact ⟨M, subset_rfl, hM, by simp⟩
  | @insert s S hs ih =>
    obtain ⟨N, hN, hi, hD⟩ := ih hM
    by_cases hr : GalvinRejects A s N
    · refine ⟨N, hN, hi, fun t ht ↦ ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact Or.inr hr
      · exact hD t ht
    · unfold GalvinRejects at hr
      push Not at hr
      obtain ⟨P, hP, hp, ha⟩ := hr
      refine ⟨P, hP.trans hN, hp, fun t ht ↦ ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact Or.inl ha
      · exact galvin_decides_mono hP (hD t ht)

/-- A stage of the fusion construction consists of finitely many chosen points
and an infinite tail deciding all their subsets. -/
private structure GalvinFusion (A : Set (Finset ℕ)) where
  chosen : Finset ℕ
  tail : Set ℕ
  infinite : tail.Infinite
  above : ∀ i ∈ chosen, ∀ j ∈ tail, i < j
  decides : ∀ s ⊆ chosen, GalvinAccepts A s tail ∨ GalvinRejects A s tail

/-- At the initial stage only the empty prefix needs a decision. -/
private def GalvinFusion.start (A : Set (Finset ℕ)) {M : Set ℕ} (hM : M.Infinite) :
    GalvinFusion A := by
  let e := exists_infinite_decides_family A ({∅} : Finset (Finset ℕ)) hM
  exact
    { chosen := ∅
      tail := e.choose
      infinite := e.choose_spec.2.1
      above := by simp
      decides := fun s hs ↦ e.choose_spec.2.2 s (by simpa using hs) }

/-- The first unused point selected at a stage of the fusion. -/
private def GalvinFusion.point {A : Set (Finset ℕ)} (S : GalvinFusion A) : ℕ :=
  S.infinite.nonempty.choose

/-- The point selected at a stage is in its tail. -/
private theorem GalvinFusion.point_mem_tail {A : Set (Finset ℕ)} (S : GalvinFusion A) :
    S.point ∈ S.tail :=
  S.infinite.nonempty.choose_spec

/-- After adjoining the selected point, thin the tail to decide every subset
of the enlarged finite set. -/
private def GalvinFusion.next {A : Set (Finset ℕ)} (S : GalvinFusion A) : GalvinFusion A := by
  let n := S.point
  let K := insert n S.chosen
  let e := exists_infinite_decides_family A K.powerset (infinite_inter_Ioi_nat S.infinite n)
  refine ⟨K, e.choose, e.choose_spec.2.1, ?_, ?_⟩
  · intro i hi j hj
    have hj' := e.choose_spec.1 hj
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hj'.2
    · exact S.above i hi j hj'.1
  · intro s hs
    exact e.choose_spec.2.2 s (Finset.mem_powerset.mpr hs)

/-- Each step inserts its selected point into the chosen set. -/
private theorem GalvinFusion.next_chosen {A : Set (Finset ℕ)} (S : GalvinFusion A) :
    S.next.chosen = insert S.point S.chosen := rfl

/-- The next tail is a subset of the preceding tail. -/
private theorem GalvinFusion.next_tail_subset {A : Set (Finset ℕ)} (S : GalvinFusion A) :
    S.next.tail ⊆ S.tail := fun _ hj ↦
  ((exists_infinite_decides_family A (insert S.point S.chosen).powerset
    (infinite_inter_Ioi_nat S.infinite S.point)).choose_spec.1 hj).1

/-- The initial thinned tail is contained in the given infinite set. -/
private theorem GalvinFusion.start_tail_subset (A : Set (Finset ℕ)) {M : Set ℕ} (hM : M.Infinite) :
    (GalvinFusion.start A hM).tail ⊆ M :=
  (exists_infinite_decides_family A ({∅} : Finset (Finset ℕ)) hM).choose_spec.1

/-- The states obtained by iterating the thinning construction. -/
private def GalvinFusion.iterate (A : Set (Finset ℕ)) {M : Set ℕ} (hM : M.Infinite) :
    ℕ → GalvinFusion A :=
  fun k ↦ GalvinFusion.next^[k] (GalvinFusion.start A hM)

/-- Iterating the fusion once more applies one additional thinning step. -/
private theorem GalvinFusion.iterate_succ (A : Set (Finset ℕ)) {M : Set ℕ} (hM : M.Infinite)
    (k : ℕ) : GalvinFusion.iterate A hM (k + 1) = (GalvinFusion.iterate A hM k).next := by
  rw [GalvinFusion.iterate, Function.iterate_succ_apply']
  rfl

/-- The part of an infinite set after every member of a given finite prefix. -/
private def galvinTail (s : Finset ℕ) (M : Set ℕ) : Set ℕ :=
  {j ∈ M | ∀ i ∈ s, i < j}

/-- The tail after finitely many points is infinite. -/
private theorem infinite_galvinTail {s : Finset ℕ} {M : Set ℕ} (hM : M.Infinite) :
    (galvinTail s M).Infinite := by
  by_cases hs : s.Nonempty
  · refine (infinite_inter_Ioi_nat hM (s.max' hs)).mono ?_
    intro j hj
    exact ⟨hj.1, fun i hi ↦ (Finset.le_max' s i hi).trans_lt hj.2⟩
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simpa [he, galvinTail] using hM

/-- There is a subset all of whose finite prefixes are decided by their subsequent tail. -/
private theorem exists_infinite_galvin_decided (A : Set (Finset ℕ)) {M : Set ℕ} (hM : M.Infinite) :
    ∃ N ⊆ M, N.Infinite ∧
      ∀ s : Finset ℕ, (s : Set ℕ) ⊆ N →
        GalvinAccepts A s (galvinTail s N) ∨ GalvinRejects A s (galvinTail s N) := by
  let S := GalvinFusion.iterate A hM
  let x (k : ℕ) := (S k).point
  have hS (k : ℕ) : S (k + 1) = (S k).next := GalvinFusion.iterate_succ A hM k
  have htail : Antitone (fun k ↦ (S k).tail) := antitone_nat_of_succ_le fun k ↦ by
    simpa only [hS] using (S k).next_tail_subset
  have hchosen : Monotone (fun k ↦ (S k).chosen) := monotone_nat_of_le_succ fun k ↦ by
    rw [hS, GalvinFusion.next_chosen]
    exact Finset.subset_insert _ _
  have hxchosen {i j : ℕ} (hij : i < j) : x i ∈ (S j).chosen := by
    apply hchosen (Nat.succ_le_of_lt hij)
    change x i ∈ (S (i + 1)).chosen
    rw [hS, GalvinFusion.next_chosen]
    exact Finset.mem_insert_self _ _
  have hxtail (i j : ℕ) (hij : i ≤ j) : x j ∈ (S i).tail :=
    htail hij (S j).point_mem_tail
  have hx : StrictMono x := fun i j hij ↦
    (S j).above _ (hxchosen hij) _ (S j).point_mem_tail
  refine ⟨range x, ?_, infinite_range_of_injective hx.injective, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact GalvinFusion.start_tail_subset A hM (hxtail 0 j (Nat.zero_le _))
  · intro s hs
    by_cases he : s.Nonempty
    · obtain ⟨k, hk⟩ := hs (Finset.max'_mem s he)
      have hs' : s ⊆ (S (k + 1)).chosen := by
        intro i hi
        obtain ⟨j, rfl⟩ := hs hi
        exact hxchosen (Nat.lt_succ_of_le (hx.le_iff_le.mp
          ((Finset.le_max' s _ hi).trans_eq hk.symm)))
      apply galvin_decides_mono _ ((S (k + 1)).decides s hs')
      rintro _ ⟨⟨j, rfl⟩, hj⟩
      exact hxtail (k + 1) j (hx.lt_iff_lt.mp (hk.trans_lt (hj _ (Finset.max'_mem s he))))
    · have he' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      subst s
      apply galvin_decides_mono _ ((S 0).decides ∅ (Finset.empty_subset _))
      rintro _ ⟨⟨j, rfl⟩, _⟩
      exact hxtail 0 j (Nat.zero_le _)

/-- A rejected prefix has only finitely many possible next points for which the
extended prefix is accepted by the subsequent tail. -/
private theorem finite_accepted_extensions {A : Set (Finset ℕ)} {s : Finset ℕ} {M : Set ℕ}
    (hR : GalvinRejects A s (galvinTail s M)) :
    {n ∈ galvinTail s M | GalvinAccepts A (insert n s) (M ∩ Ioi n)}.Finite := by
  let T := {n ∈ galvinTail s M | GalvinAccepts A (insert n s) (M ∩ Ioi n)}
  by_contra! hT
  have hinf : T.Infinite := hT
  apply hR T (fun _ hm ↦ hm.1) hinf
  intro L hL hLi
  let n := sInf L
  have hn : n ∈ L := Nat.sInf_mem hLi.nonempty
  have hmin (j : ℕ) (hj : j ∈ L) : n ≤ j := Nat.sInf_le hj
  have ha := (hL hn).2
  obtain ⟨t, ht, ha⟩ := ha (L ∩ Ioi n)
    (fun j hj ↦ ⟨(hL hj.1).1.1, hj.2⟩) (infinite_inter_Ioi_nat hLi n)
  exact ⟨insert n t, ht.insert_min hn hmin, by
    simpa only [Finset.union_insert, Finset.insert_union] using ha⟩

/-- All subsets of the selected points are rejected by the corresponding tails. -/
private def GalvinAvoids (A : Set (Finset ℕ)) (M : Set ℕ) (s : Finset ℕ) : Prop :=
  (s : Set ℕ) ⊆ M ∧ ∀ t ⊆ s, GalvinRejects A t (galvinTail t M)

/-- If every finite subset is decided by its following tail, an avoidance prefix
can be extended by a larger point. Only finitely many next points are excluded. -/
private theorem GalvinAvoids.exists_insert {A : Set (Finset ℕ)} {M : Set ℕ} (hM : M.Infinite)
    (hD : ∀ t : Finset ℕ, (t : Set ℕ) ⊆ M →
      GalvinAccepts A t (galvinTail t M) ∨ GalvinRejects A t (galvinTail t M))
    {s : Finset ℕ} (hs : GalvinAvoids A M s) :
    ∃ n : ℕ, (∀ i ∈ s, i < n) ∧ n ∈ M ∧ GalvinAvoids A M (insert n s) := by
  let F (t : Finset ℕ) := {n ∈ galvinTail t M | GalvinAccepts A (insert n t) (M ∩ Ioi n)}
  have hF : (⋃ t ∈ (s.powerset : Set (Finset ℕ)), F t).Finite :=
    s.powerset.finite_toSet.biUnion fun t ht ↦
      finite_accepted_extensions (hs.2 t (Finset.mem_powerset.mp ht))
  obtain ⟨n, hn, hnF⟩ := ((infinite_galvinTail (s := s) hM).sdiff hF).nonempty
  have hs' : ((insert n s : Finset ℕ) : Set ℕ) ⊆ M := by
    rw [Finset.coe_insert]
    exact insert_subset hn.1 hs.1
  refine ⟨n, hn.2, hn.1, hs', fun t ht ↦ ?_⟩
  by_cases hn' : n ∈ t
  · let r := t.erase n
    have hrs : r ⊆ s := by
      intro i hi
      have hh := Finset.mem_erase.mp hi
      exact (Finset.mem_insert.mp (ht hh.2)).resolve_left hh.1
    have hrt : insert n r = t := Finset.insert_erase hn'
    have hnt : galvinTail t M = M ∩ Ioi n := by
      ext j
      constructor
      · intro hj
        exact ⟨hj.1, hj.2 n hn'⟩
      · intro hj
        refine ⟨hj.1, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp (ht hi) with rfl | hi
        · exact hj.2
        · exact (hn.2 _ hi).trans hj.2
    rcases hD t (Subset.trans (fun _ hi ↦ ht hi) hs') with hA | hR
    · exfalso
      apply hnF
      refine mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨Finset.mem_powerset.mpr hrs, ?_⟩⟩
      exact ⟨⟨hn.1, fun i hi ↦ hn.2 i (hrs hi)⟩, by rwa [hrt, ← hnt]⟩
    · exact hR
  · exact hs.2 t fun i hi ↦
      (Finset.mem_insert.mp (ht hi)).resolve_left (fun h ↦ hn' (h ▸ hi))

/-- Iterating the avoidance-prefix extension gives an infinite set all of whose
finite subsets are rejected. -/
private theorem exists_infinite_GalvinAvoids {A : Set (Finset ℕ)} {M : Set ℕ} (hM : M.Infinite)
    (hD : ∀ t : Finset ℕ, (t : Set ℕ) ⊆ M →
      GalvinAccepts A t (galvinTail t M) ∨ GalvinRejects A t (galvinTail t M))
    (hEmpty : GalvinRejects A ∅ (galvinTail ∅ M)) :
    ∃ N ⊆ M, N.Infinite ∧
      ∀ s : Finset ℕ, (s : Set ℕ) ⊆ N → GalvinRejects A s (galvinTail s M) := by
  let P := {s : Finset ℕ // GalvinAvoids A M s}
  have h0 : GalvinAvoids A M ∅ :=
    ⟨by simp, fun t ht ↦ (Finset.subset_empty.mp ht) ▸ hEmpty⟩
  let x (p : P) := (p.2.exists_insert hM hD).choose
  have hx (p : P) := (p.2.exists_insert hM hD).choose_spec
  let next (p : P) : P := ⟨insert (x p) p.1, (hx p).2.2⟩
  let S (i : ℕ) : P := next^[i] ⟨∅, h0⟩
  let r (i : ℕ) := x (S i)
  have he (i : ℕ) : (S (i + 1)).1 = insert (r i) (S i).1 := by
    dsimp only [S, r]
    rw [Function.iterate_succ_apply']
  have hm : Monotone (fun i ↦ (S i).1) := monotone_nat_of_le_succ fun i ↦ by
    rw [he]
    exact Finset.subset_insert _ _
  have hr {i j : ℕ} (hij : i < j) : r i ∈ (S j).1 := by
    apply hm (Nat.succ_le_of_lt hij)
    change r i ∈ (S (i + 1)).1
    rw [he]
    exact Finset.mem_insert_self _ _
  have hr' : StrictMono r := fun i j hij ↦ (hx (S j)).1 _ (hr hij)
  refine ⟨range r, ?_, infinite_range_of_injective hr'.injective, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact (hx (S j)).2.1
  · intro s hs
    suffices h : ∃ k : ℕ, s ⊆ (S k).1 by
      obtain ⟨k, hk⟩ := h
      exact (S k).2.2 s hk
    induction s using Finset.induction_on with
    | empty => exact ⟨0, Finset.empty_subset _⟩
    | @insert a s _ ih =>
      obtain ⟨j, hj⟩ := hs (Finset.mem_insert_self _ _)
      obtain ⟨k, hk⟩ := ih (fun _ hz ↦ hs (Finset.mem_insert_of_mem hz))
      refine ⟨max (j + 1) k, ?_⟩
      apply Finset.insert_subset_iff.mpr
      exact ⟨hj ▸ hr ((Nat.lt_succ_self j).trans_le (le_max_left _ _)),
        hk.trans (hm (le_max_right _ _))⟩

/-- Galvin's lemma. After thinning an infinite set, either all finite subsets
avoid a given family or every infinite subset starts with a member of that family. -/
theorem exists_infinite_galvin_homogeneous (A : Set (Finset ℕ)) {M : Set ℕ}
    (hM : M.Infinite) :
    ∃ N ⊆ M, N.Infinite ∧
      ((∀ s : Finset ℕ, (s : Set ℕ) ⊆ N → s ∉ A) ∨
        ∀ L ⊆ N, L.Infinite → ∃ s : Finset ℕ, IsFinitePrefix s L ∧ s ∈ A) := by
  obtain ⟨N, hN, hi, hD⟩ := exists_infinite_galvin_decided A hM
  rcases hD ∅ (by simp) with ha | hR
  · refine ⟨N, hN, hi, Or.inr fun L hL hLi ↦ ?_⟩
    obtain ⟨s, hs, hA⟩ := ha L (by simpa [galvinTail] using hL) hLi
    exact ⟨s, hs, by simpa only [Finset.empty_union] using hA⟩
  · obtain ⟨L, hL, hLi, hr⟩ := exists_infinite_GalvinAvoids hi hD hR
    refine ⟨L, hL.trans hN, hLi, Or.inl fun s hs hA ↦ ?_⟩
    apply hr s hs _ subset_rfl (infinite_galvinTail hi)
    exact fun K _ _ ↦ ⟨∅, by simp [IsFinitePrefix], by simpa only [Finset.union_empty] using hA⟩

end Galvin

end CKMA
