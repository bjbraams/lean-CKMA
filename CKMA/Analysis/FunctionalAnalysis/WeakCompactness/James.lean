/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Helly
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# James's weak compactness theorem

For a closed convex subset of a real Banach space, attaining the supremum of every
continuous linear functional implies weak compactness. Banach–Steinhaus supplies
boundedness. A point of the weak-star bidual closure outside the original space gives a
triangular evaluation array, by finite interpolation. Pryce's extraction stabilizes
suprema against the pointwise lower and upper limits of the array's rows. Convex
perturbations then yield a summable series of functionals for which any maximizer would
contradict a weak-star cluster point of the perturbations.

## References

* R. C. James, *Weakly Compact Sets*, Trans. Amer. Math. Soc. **113** (1964), 129–140.
* J. D. Pryce, *Weak compactness in locally convex spaces*, Proc. Amer. Math. Soc.
  **17** (1966), 148–155.
* B. Cascales, O. F. K. Kalenda, and J. Spurný, *A quantitative version of James's
  compactness theorem*, Proc. Edinburgh Math. Soc. **55** (2012), 369–386, §3.
-/

noncomputable section

namespace CKMA

open Bornology Filter Function Metric NormedSpace Set TopologicalSpace Topology

section PryceSubsequence

/-- The upper value of a real function on a set. -/
private def supOn {E : Type*} (s : Set E) (f : E → ℝ) : ℝ := sSup (f '' s)

/-- A pointwise upper bound is an upper bound for the supremum. -/
private theorem supOn_le {E : Type*} {s : Set E} (hs : s.Nonempty)
    {f : E → ℝ} {a : ℝ} (ha : ∀ x ∈ s, f x ≤ a) : supOn s f ≤ a :=
  csSup_le (hs.image f) (by rintro _ ⟨x, hx, rfl⟩; exact ha x hx)

/-- Every value of a bounded-above function is at most its supremum. -/
private theorem le_supOn {E : Type*} {s : Set E} {f : E → ℝ} {a : ℝ}
    (ha : ∀ x ∈ s, f x ≤ a) {x : E} (hx : x ∈ s) : f x ≤ supOn s f :=
  le_csSup ⟨a, by rintro _ ⟨y, hy, rfl⟩; exact ha y hy⟩ (mem_image_of_mem f hx)

/-- Values of a scalar sequence bounded on both sides bound its lower limit. -/
private theorem liminf_mem_Icc_of_forall_mem_Icc {u : ℕ → ℝ} {a b : ℝ}
    (h : ∀ n, u n ∈ Icc a b) : liminf u atTop ∈ Icc a b := by
  have hb₁ : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n ↦ (h n).1)
  have hb₂ : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of_eventually_le (Eventually.of_forall fun n ↦ (h n).2)
  exact ⟨le_liminf_of_le hb₂.isCoboundedUnder_ge (.of_forall fun n ↦ (h n).1),
    liminf_le_of_le hb₁ (fun c hc ↦ by
      obtain ⟨n, hn⟩ := hc.exists
      exact hn.trans (h n).2)⟩

/-- Values of a scalar sequence bounded on both sides bound its upper limit. -/
private theorem limsup_mem_Icc_of_forall_mem_Icc {u : ℕ → ℝ} {a b : ℝ}
    (h : ∀ n, u n ∈ Icc a b) : limsup u atTop ∈ Icc a b := by
  have hb₁ : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n ↦ (h n).1)
  have hb₂ : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of_eventually_le (Eventually.of_forall fun n ↦ (h n).2)
  exact ⟨le_limsup_of_le hb₂ (fun c hc ↦ by
      obtain ⟨n, hn⟩ := hc.exists
      exact (h n).1.trans hn),
    limsup_le_of_le hb₁.isCoboundedUnder_le (.of_forall fun n ↦ (h n).2)⟩

/-- A diagonal extraction from iterated subsequences is eventually a reindexing of each
fixed stage by indices tending to infinity. -/
private theorem exists_diagonal_extraction
    (next : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} → {ψ : ℕ → ℕ // StrictMono ψ}) :
    let ψ (j : ℕ) : {ψ : ℕ → ℕ // StrictMono ψ} :=
      Nat.rec ⟨id, strictMono_id⟩
        (fun j p ↦ ⟨p.val ∘ (next j p).val, p.property.comp (next j p).property⟩) j
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ j, ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      r =ᶠ[atTop] (ψ j).val ∘ m := by
  dsimp only
  let ψ (j : ℕ) : {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩
      (fun j p ↦ ⟨p.val ∘ (next j p).val, p.property.comp (next j p).property⟩) j
  have hψ (j : ℕ) : (ψ (j + 1)).val = (ψ j).val ∘ (next j (ψ j)).val := rfl
  have hsub (j n : ℕ) (hjn : j ≤ n) (a : ℕ) : ∃ b, a ≤ b ∧ (ψ n).val a = (ψ j).val b := by
    induction n, hjn using Nat.le_induction generalizing a with
    | base => exact ⟨a, le_rfl, rfl⟩
    | succ n _ ih =>
      obtain ⟨b, hab, hb⟩ := ih ((next n (ψ n)).val a)
      exact ⟨b, ((next n (ψ n)).property.id_le a).trans hab, by rw [hψ]; exact hb⟩
  refine ⟨fun n ↦ (ψ n).val n, strictMono_nat_of_lt_succ fun n ↦ ?_, fun j ↦ ?_⟩
  · rw [hψ, Function.comp_apply]
    exact ((ψ n).property n.lt_succ_self).trans_le
      ((ψ n).property.monotone ((next n (ψ n)).property.id_le _))
  · choose m hm using fun n ↦ hsub j (max j n) (le_max_left _ _) (max j n)
    refine ⟨m, tendsto_atTop_mono (fun n ↦ (le_max_right j n).trans (hm n).1) tendsto_id, ?_⟩
    filter_upwards [eventually_ge_atTop j] with n hn
    change (ψ n).val n = (ψ j).val (m n)
    simpa only [max_eq_right hn] using (hm n).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pryce's extraction for a countable family of test functions. Each step nearly
maximizes its translated lower limit and extracts convergence at that witness. -/
private theorem exists_strictMono_supOn_sub_liminf_eq_limsup_countable
    {s : Set E} (hs : s.Nonempty) {M : ℝ} (hM : ∀ x ∈ s, ‖x‖ ≤ M)
    (f g : ℕ → StrongDual ℝ E) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ j,
      supOn s (fun x ↦ g j x - liminf (fun n ↦ f (r n) x) atTop) =
        supOn s (fun x ↦ g j x - limsup (fun n ↦ f (r n) x) atTop) := by
  let low (r : ℕ → ℕ) (x : E) := liminf (fun n ↦ f (r n) x) atTop
  let high (r : ℕ → ℕ) (x : E) := limsup (fun n ↦ f (r n) x) atTop
  have habs (n : ℕ) (x : E) (hx : x ∈ s) : |f n x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact ((f n).le_of_opNorm_le (hf n) x).trans (by simpa only [one_mul] using hM x hx)
  have hval (r : ℕ → ℕ) (x : E) (hx : x ∈ s) (n : ℕ) : f (r n) x ∈ Icc (-M) M :=
    abs_le.mp (habs (r n) x hx)
  have hl (r : ℕ → ℕ) (x : E) (hx : x ∈ s) : low r x ∈ Icc (-M) M :=
    liminf_mem_Icc_of_forall_mem_Icc (hval r x hx)
  have hh (r : ℕ → ℕ) (x : E) (hx : x ∈ s) : high r x ∈ Icc (-M) M :=
    limsup_mem_Icc_of_forall_mem_Icc (hval r x hx)
  have hlh (r : ℕ → ℕ) (x : E) (hx : x ∈ s) : low r x ≤ high r x :=
    liminf_le_limsup (isBoundedUnder_of_eventually_le (.of_forall fun n ↦ (hval r x hx n).2))
      (isBoundedUnder_of_eventually_ge (.of_forall fun n ↦ (hval r x hx n).1))
  have hg (j : ℕ) (x : E) (hx : x ∈ s) : g j x ≤ ‖g j‖ * M :=
    (le_abs_self _).trans (((g j).le_opNorm x).trans (mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _)))
  have hgl (j : ℕ) (r : ℕ → ℕ) (x : E) (hx : x ∈ s) :
      g j x - low r x ≤ ‖g j‖ * M + M := by
    linarith only [hg j x hx, (hl r x hx).1]
  have hgh (j : ℕ) (r : ℕ → ℕ) (x : E) (hx : x ∈ s) :
      g j x - high r x ≤ ‖g j‖ * M + M := by
    linarith only [hg j x hx, (hh r x hx).1]
  let e (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  have he (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  have he₀ : Tendsto e atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1) |>.congr
      (fun n ↦ by simp [e, Nat.cast_add])
  have step (i : ℕ) (ψ : {ψ : ℕ → ℕ // StrictMono ψ}) :
      ∃ (ρ : ℕ → ℕ) (x : E), StrictMono ρ ∧ x ∈ s ∧
        supOn s (fun y ↦ g (Nat.unpair i).1 y - low ψ.val y) - e (Nat.unpair i).2 <
          g (Nat.unpair i).1 x - low ψ.val x ∧
        Tendsto (fun n ↦ f (ψ.val (ρ n)) x) atTop (𝓝 (low ψ.val x)) := by
    obtain ⟨_, ⟨x, hx, rfl⟩, hclose⟩ := exists_lt_of_lt_csSup
      (hs.image (fun y ↦ g (Nat.unpair i).1 y - low ψ.val y)) (sub_lt_self _ (he _))
    have hc := MapClusterPt.liminf (f := atTop) (u := fun n ↦ f (ψ.val n) x)
      (isBoundedUnder_of_eventually_le (.of_forall fun n ↦ (hval ψ.val x hx n).2)).isCoboundedUnder_ge
      (isBoundedUnder_of_eventually_ge (.of_forall fun n ↦ (hval ψ.val x hx n).1))
    obtain ⟨ρ, hρ, hlim⟩ := hc.tendsto_subseq
    exact ⟨ρ, x, hρ, hx, hclose, hlim⟩
  choose next x hm hx hclose hlim using step
  let N (i : ℕ) (p : {ψ : ℕ → ℕ // StrictMono ψ}) : {ψ : ℕ → ℕ // StrictMono ψ} := ⟨next i p, hm i p⟩
  let ψ (j : ℕ) : {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩
      (fun j p ↦ ⟨p.val ∘ (N j p).val, p.property.comp (N j p).property⟩) j
  obtain ⟨r, hr, hdiag⟩ := exists_diagonal_extraction N
  refine ⟨r, hr, fun j ↦ le_antisymm ?_ ?_⟩
  · have happ (k : ℕ) :
        supOn s (fun y ↦ g j y - low r y) - e k ≤ supOn s (fun y ↦ g j y - high r y) := by
      let i := Nat.pair j k
      have hi : Nat.unpair i = (j, k) := Nat.unpair_pair _ _
      obtain ⟨m, hmt, hEq⟩ := hdiag (i + 1)
      have hEq' : r =ᶠ[atTop] (ψ i).val ∘ (next i (ψ i) ∘ m) := hEq
      have hsub (y : E) (hy : y ∈ s) : low (ψ i).val y ≤ low r y := by
        have ht := (hm i (ψ i)).tendsto_atTop.comp hmt
        have hlow := ht.liminf_le_liminf_comp (u := fun n ↦ f ((ψ i).val n) y)
          (isBoundedUnder_of_eventually_le (.of_forall fun n ↦ (hval (ψ i).val y hy n).2)).isCoboundedUnder_ge
          (isBoundedUnder_of_eventually_ge (.of_forall fun n ↦ (hval (ψ i).val y hy n).1))
        exact hlow.trans_eq (liminf_congr (hEq'.mono fun n hn ↦ by dsimp [Function.comp_def] at hn ⊢; rw [hn])).symm
      have hsubl : supOn s (fun y ↦ g j y - low r y) ≤ supOn s (fun y ↦ g j y - low (ψ i).val y) :=
        supOn_le hs fun y hy ↦ (sub_le_sub_left (hsub y hy) _).trans
          (le_supOn (hgl j (ψ i).val) hy)
      let y := x i (ψ i)
      have hy : y ∈ s := hx i (ψ i)
      have hyLim : Tendsto (fun n ↦ f (r n) y) atTop (𝓝 (low (ψ i).val y)) :=
        ((hlim i (ψ i)).comp hmt).congr' (hEq'.mono fun n hn ↦ by dsimp [Function.comp_def] at hn ⊢; rw [← hn])
      have hyHigh : high r y = low (ψ i).val y := hyLim.limsup_eq
      have hw := (hclose i (ψ i))
      rw [hi] at hw
      calc
        _ ≤ supOn s (fun y ↦ g j y - low (ψ i).val y) - e k := sub_le_sub_right hsubl _
        _ ≤ g j y - low (ψ i).val y := hw.le
        _ = g j y - high r y := by rw [hyHigh]
        _ ≤ _ := le_supOn (hgh j r) hy
    exact le_of_tendsto (by simpa only [sub_zero] using tendsto_const_nhds.sub he₀)
      (Eventually.of_forall happ)
  · exact supOn_le hs fun x hx ↦ (sub_le_sub_left (hlh r x hx) _).trans
      (le_supOn (hgl j r) hx)

/-- For a fixed additive translation bounded on the set, its translated upper value
is Lipschitz as a function of the linear functional. -/
private theorem continuous_supOn_sub_of_bounded {s : Set E} (hs : s.Nonempty)
    {M C : ℝ} (hM : ∀ x ∈ s, ‖x‖ ≤ M) {v : E → ℝ} (hC : ∀ x ∈ s, -C ≤ v x) :
    Continuous (fun g : StrongDual ℝ E ↦ supOn s (fun x ↦ g x - v x)) := by
  have hM₀ : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hs
    exact (norm_nonneg x).trans (hM x hx)
  let F (g : StrongDual ℝ E) := supOn s (fun x ↦ g x - v x)
  suffices LipschitzWith M.toNNReal F from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro g h
  have hB (a : StrongDual ℝ E) (x : E) (hx : x ∈ s) : a x - v x ≤ ‖a‖ * M + C := by
    have H := (le_abs_self (a x)).trans ((a.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _)))
    linarith only [H, hC x hx]
  have hle (a b : StrongDual ℝ E) : F a - F b ≤ M * ‖a - b‖ := by
    apply sub_le_iff_le_add.mpr
    apply supOn_le hs
    intro x hx
    have H := (le_abs_self ((a - b) x)).trans
      (((a - b).le_opNorm x).trans (mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _)))
    simp only [sub_apply] at H
    linarith only [H, le_supOn (hB b) hx, mul_comm M ‖a - b‖]
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hM₀, abs_le]
  exact ⟨by
    have H := hle h g
    rw [norm_sub_rev h g] at H
    linarith, hle g h⟩

/-- After passing to a subsequence, any two pointwise extremal limits give the same
translated upper value for all functionals in the span of the original sequence. -/
private theorem exists_strictMono_supOn_sub_liminf_eq_limsup
    {s : Set E} (hs : s.Nonempty) {M : ℝ} (hM : ∀ x ∈ s, ‖x‖ ≤ M)
    (f : ℕ → StrongDual ℝ E) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ g ∈ Submodule.span ℝ (range f),
      supOn s (fun x ↦ g x - liminf (fun n ↦ f (r n) x) atTop) =
        supOn s (fun x ↦ g x - limsup (fun n ↦ f (r n) x) atTop) := by
  let L := Submodule.span ℝ (range f)
  let _ : SeparableSpace L := ((countable_range f).isSeparable.span (R := ℝ)).separableSpace
  obtain ⟨g, hg⟩ := exists_dense_seq L
  obtain ⟨r, hr, h⟩ := exists_strictMono_supOn_sub_liminf_eq_limsup_countable hs hM f
    (fun n ↦ (g n : StrongDual ℝ E)) hf
  let low (x : E) := liminf (fun n ↦ f (r n) x) atTop
  let high (x : E) := limsup (fun n ↦ f (r n) x) atTop
  have hseq (x : E) (hx : x ∈ s) (n : ℕ) : f (r n) x ∈ Icc (-M) M := by
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact ((f (r n)).le_of_opNorm_le (hf _) x).trans (by simpa only [one_mul] using hM x hx)
  have hcL := continuous_supOn_sub_of_bounded hs hM (v := low)
    (fun x hx ↦ (liminf_mem_Icc_of_forall_mem_Icc (hseq x hx)).1)
  have hcH := continuous_supOn_sub_of_bounded hs hM (v := high)
    (fun x hx ↦ (limsup_mem_Icc_of_forall_mem_Icc (hseq x hx)).1)
  have heq : EqOn (fun a : L ↦ supOn s (fun x ↦ (a : StrongDual ℝ E) x - low x))
      (fun a : L ↦ supOn s (fun x ↦ (a : StrongDual ℝ E) x - high x)) (range g) := by
    rintro _ ⟨n, rfl⟩
    exact h n
  have H := Continuous.ext_on hg (hcL.comp continuous_subtype_val)
    (hcH.comp continuous_subtype_val) heq
  exact ⟨r, hr, fun a ha ↦ congrFun H ⟨a, ha⟩⟩

end PryceSubsequence

section PrycePerturbation

section ConvexPerturbation

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A uniform strict increase of a convex functional when adding one of a set of
perturbations, with a bound independent of the perturbation chosen. -/
private def HasUniformIncrease (p : V → ℝ) (A : Set V) (u : V) (β r : ℝ) : Prop :=
  ∃ L, p u + β * r < L ∧ ∀ a ∈ A, L ≤ p (u + β • a)

/-- For a convex family of possible perturbations, a nearly minimizing perturbation
preserves the uniform increase at the next step. -/
private theorem exists_hasUniformIncrease_succ {p : V → ℝ} (hp : ConvexOn ℝ univ p)
    {A : Set V} (hA : Convex ℝ A) (hn : A.Nonempty)
    {u : V} {β β' r : ℝ} (hβ : 0 < β) (hβ' : 0 < β')
    (h : HasUniformIncrease p A u β r) :
    ∃ a₀ ∈ A, p u + β * r < p (u + β • a₀) ∧
      HasUniformIncrease p A (u + β • a₀) β' r := by
  obtain ⟨L, hL, hL'⟩ := h
  let I := (fun a ↦ p (u + β • a)) '' A
  let b := sInf I
  have hb : ∀ a ∈ A, b ≤ p (u + β • a) := fun a ha ↦
    csInf_le ⟨L, by rintro _ ⟨v, hv, rfl⟩; exact hL' v hv⟩ (mem_image_of_mem _ ha)
  have hLb : L ≤ b := le_csInf (hn.image _) (by rintro _ ⟨a, ha, rfl⟩; exact hL' a ha)
  have hbgap : 0 < b - p u - β * r := by linarith only [hL, hLb]
  let γ := (β' / β) * (b - p u - β * r)
  have hγ : 0 < γ := mul_pos (div_pos hβ' hβ) hbgap
  obtain ⟨_, ⟨a₀, ha₀, rfl⟩, hclose⟩ := exists_lt_of_csInf_lt (hn.image (fun a ↦ p (u + β • a)))
    (show b < b + γ by linarith only [hγ])
  refine ⟨a₀, ha₀, hL.trans_le (hL' a₀ ha₀), b + γ + β' * r, ?_, ?_⟩
  · linarith only [hclose]
  intro a ha
  have hsum : 0 < β + β' := add_pos hβ hβ'
  let c := β / (β + β')
  let d := β' / (β + β')
  have hc : 0 ≤ c := (div_pos hβ hsum).le
  have hd : 0 ≤ d := (div_pos hβ' hsum).le
  have hcd : c + d = 1 := by dsimp only [c, d]; field_simp
  have hcomm : c * β' = β * d := by dsimp only [c, d]; ring
  have heq : d • u + c • ((u + β • a₀) + β' • a) = u + β • (c • a₀ + d • a) := by
    rw [smul_add, smul_add, smul_add, smul_smul c β, smul_smul c β', smul_smul β c, smul_smul β d,
      hcomm, mul_comm c β]
    have hdu : d • u + c • u = u := by
      rw [← add_smul, add_comm d c, hcd, one_smul]
    calc
      _ = (d • u + c • u) + ((β * c) • a₀ + (β * d) • a) := by abel
      _ = _ := by rw [hdu]
  have hconv := hp.2 (mem_univ u) (mem_univ ((u + β • a₀) + β' • a)) hd hc (by rw [add_comm, hcd])
  rw [heq] at hconv
  have hle : b ≤ d * p u + c * p ((u + β • a₀) + β' • a) :=
    (hb (c • a₀ + d • a) (hA ha₀ ha hc hd hcd)).trans hconv
  have hmain : (β + β') * b ≤ β' * p u + β * p ((u + β • a₀) + β' • a) := by
    have hD : (β + β') * d = β' := by dsimp only [d]; field_simp
    have hC : (β + β') * c = β := by dsimp only [c]; field_simp
    calc
      _ ≤ (β + β') * (d * p u + c * p ((u + β • a₀) + β' • a)) :=
        mul_le_mul_of_nonneg_left hle hsum.le
      _ = _ := by rw [mul_add, ← mul_assoc, ← mul_assoc, hD, hC]
  apply (mul_le_mul_iff_right₀ hβ).mp
  have hγβ : γ * β = β' * (b - p u - β * r) := by
    dsimp only [γ]
    rw [mul_right_comm, div_mul_cancel₀ _ hβ.ne']
  nlinarith only [hmain, hγβ]

/-- Iterating the convex perturbation step gives a choice in each nested set whose
weighted partial sums increase the convex functional by a prescribed amount. -/
private theorem exists_seq_partial_sum_increase {p : V → ℝ} (hp : ConvexOn ℝ univ p)
    (A : ℕ → Set V) (hA : Antitone A) (hC : ∀ n, Convex ℝ (A n))
    (hn : ∀ n, (A n).Nonempty) (β : ℕ → ℝ) (hβ : ∀ n, 0 < β n) {r : ℝ}
    (hstart : HasUniformIncrease p (A 0) 0 (β 0) r) :
    ∃ a : ℕ → V, (∀ n, a n ∈ A n) ∧
      ∀ n, p (∑ i ∈ Finset.range n, β i • a i) + β n * r <
        p (∑ i ∈ Finset.range (n + 1), β i • a i) := by
  let P (n : ℕ) := {u : V // HasUniformIncrease p (A n) u (β n) r}
  have hnext (n : ℕ) (u : P n) : ∃ a ∈ A n,
      p u.val + β n * r < p (u.val + β n • a) ∧
      HasUniformIncrease p (A (n + 1)) (u.val + β n • a) (β (n + 1)) r := by
    obtain ⟨a, ha, hpa, L, hL, hbound⟩ :=
      exists_hasUniformIncrease_succ hp (hC n) (hn n) (hβ n) (hβ (n + 1)) u.property
    exact ⟨a, ha, hpa, L, hL, fun b hb ↦ hbound b (hA n.le_succ hb)⟩
  choose next hmem hinc hvalid using hnext
  let u : (n : ℕ) → P n := Nat.rec ⟨0, hstart⟩
    (fun n v ↦ ⟨v.val + β n • next n v, hvalid n v⟩)
  let a (n : ℕ) := next n (u n)
  have hu (n : ℕ) : (u n).val = ∑ i ∈ Finset.range n, β i • a i := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
  refine ⟨a, fun n ↦ hmem n (u n), fun n ↦ ?_⟩
  rw [← hu, ← hu]
  exact hinc n (u n)

end ConvexPerturbation

end PrycePerturbation

section WeakTriangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Attainment of both signs of every functional implies norm boundedness. -/
private theorem isBounded_of_forall_exists_dual_max {s : Set E}
    (hatt : ∀ f : StrongDual ℝ E, ∃ x ∈ s, ∀ y ∈ s, f y ≤ f x) : IsBounded s := by
  apply (TauCeti.NormedSpace.isBounded_iff_forall_dual_isBounded ℝ).mpr
  intro f
  obtain ⟨x, _, hx⟩ := hatt f
  obtain ⟨y, _, hy⟩ := hatt (-f)
  have hsub : (f : E → ℝ) '' s ⊆ Icc (f y) (f x) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨neg_le_neg_iff.mp (by simpa only [neg_apply] using hy z hz), hx z hz⟩
  exact (isBounded_Icc (a := f y) (b := f x)).subset hsub

/-- A noncompact closed convex set has a point in its weak-star bidual closure outside
the original space. -/
private theorem exists_bidual_outside_of_not_isCompact_toWeakSpace_image {s : Set E}
    (hC : IsClosed s) (hV : Convex ℝ s) (hb : IsBounded s)
    (hK : ¬ IsCompact (toWeakSpace ℝ E '' s)) :
    ∃ φ ∈ closure (inclusionInDoubleDualWeak ℝ E '' (toWeakSpace ℝ E '' s)),
      φ ∉ range (inclusionInDoubleDualWeak ℝ E) := by
  have hclosed : IsClosed (toWeakSpace ℝ E '' s) := by
    rw [← closure_eq_iff_isClosed, ← hV.toWeakSpace_closure ℝ, hC.closure_eq]
  by_contra! h
  apply hK
  rw [← hclosed.closure_eq]
  apply NormedSpace.isCompact_closure_of_isBounded
  · rw [preimage_image_eq _ (toWeakSpace ℝ E).injective]
    exact hb
  · exact h

/-- A noncompact closed bounded convex set admits a triangular evaluation array,
with a uniform positive lower bound on and above the diagonal. -/
private theorem exists_dual_triangular_of_not_isCompact_toWeakSpace_image [CompleteSpace E]
    {s : Set E} (hC : IsClosed s) (hV : Convex ℝ s) (hb : IsBounded s)
    (hK : ¬ IsCompact (toWeakSpace ℝ E '' s)) :
    ∃ θ > (0 : ℝ), ∃ (x : ℕ → E) (f : ℕ → StrongDual ℝ E),
      (∀ j, x j ∈ s) ∧ (∀ i, ‖f i‖ ≤ 1) ∧
      (∀ i j, i ≤ j → θ ≤ f i (x j)) ∧ (∀ i j, j < i → f i (x j) = 0) := by
  obtain ⟨φW, hφW, hφW'⟩ := exists_bidual_outside_of_not_isCompact_toWeakSpace_image hC hV hb hK
  let J := inclusionInDoubleDual ℝ E
  let φ := WeakDual.toStrongDual φW
  let R := LinearMap.range J.toLinearMap
  have hR : IsClosed (R : Set (StrongDual ℝ (StrongDual ℝ E))) :=
    (inclusionInDoubleDualLi ℝ (E := E)).isometry.isUniformInducing.isComplete_range.isClosed
  have hφ : φ ∉ R := by
    rintro ⟨x, hx⟩
    apply hφW'
    refine ⟨toWeakSpace ℝ E x, ?_⟩
    change J x = WeakDual.toStrongDual φW at hx
    simpa only [inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
      WeakDual.toWeakDual_toStrongDual] using congrArg StrongDual.toWeakDual hx
  have hd : 0 < infDist φ (R : Set (StrongDual ℝ (StrongDual ℝ E))) :=
    (hR.notMem_iff_infDist_pos R.nonempty).mp hφ
  obtain ⟨Φ, hΦR, hΦnorm, hΦφ⟩ := Submodule.exists_dual_eq_infDist (𝕜 := ℝ) R φ
  let d := infDist φ (R : Set (StrongDual ℝ (StrongDual ℝ E))) / 2
  have hd' : 0 < d := half_pos hd
  have step (n : ℕ) (p : Fin n → E × StrongDual ℝ E) :
      ∃ q : E × StrongDual ℝ E,
        q.1 ∈ s ∧ ‖q.2‖ ≤ 1 ∧ φ q.2 = d ∧
        d / 2 ≤ q.2 q.1 ∧ (∀ i, q.2 (p i).1 = 0) ∧
        ∀ i, φ (p i).2 - d / 2 ≤ (p i).2 q.1 := by
    let tests : Option (Fin n) → StrongDual ℝ (StrongDual ℝ E) :=
      fun i ↦ i.elim φ fun j ↦ J (p j).1
    obtain ⟨g, hg, htests⟩ := Φ.exists_norm_lt_and_forall_apply_eq tests (by norm_num : (0 : ℝ) < 1)
    let f : StrongDual ℝ E := (2 : ℝ)⁻¹ • g
    have hfn : ‖f‖ ≤ 1 := by
      dsimp only [f]
      rw [norm_smul]
      norm_num [Real.norm_eq_abs]
      linarith
    have hfg : φ f = d := by
      have ht := htests none
      simp only [tests, Option.elim_none] at ht
      rw [show φ f = (2 : ℝ)⁻¹ * φ g by simp [f, smul_eq_mul], ht]
      change Φ φ = infDist φ (R : Set _) at hΦφ
      rw [hΦφ]
      dsimp only [d]
      ring
    have hfx (i : Fin n) : f (p i).1 = 0 := by
      have ht := htests (some i)
      simp only [tests, Option.elim_some] at ht
      have hz : Φ (J (p i).1) = 0 := hΦR _ ⟨(p i).1, rfl⟩
      rw [hz] at ht
      simpa [f, dual_def, J] using congrArg (fun r : ℝ ↦ (2 : ℝ)⁻¹ * r) ht
    let fs : Option (Fin n) → StrongDual ℝ E := fun i ↦ i.elim f (fun j ↦ (p j).2)
    let U : Set (WeakDual ℝ (StrongDual ℝ E)) :=
      ⋂ i, {ψ | φW (fs i) - d / 2 < ψ (fs i)}
    have hU : IsOpen U := isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (WeakDual.eval_continuous (fs i))
    have hφU : φW ∈ U := by
      simp only [U, mem_iInter, mem_ofPred_eq]
      intro i
      linarith
    obtain ⟨_, hxU, ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩ := mem_closure_iff.mp hφW U hU hφU
    have hxs (i : Option (Fin n)) : φ (fs i) - d / 2 < fs i x := by
      have hh := mem_iInter.mp hxU i
      change φW (fs i) - d / 2 < fs i x
      simpa only [mem_ofPred_eq, inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
        StrongDual.toWeakDual_apply, dual_def] using hh
    refine ⟨(x, f), hx, hfn, hfg, ?_, hfx, fun i ↦ (hxs (some i)).le⟩
    have h := hxs none
    simp only [fs, Option.elim_none, hfg] at h
    linarith
  choose next hnext using step
  let p : ℕ → E × StrongDual ℝ E := Nat.strongRec fun n prev ↦ next n fun i ↦ prev i i.isLt
  have hp (n : ℕ) : p n = next n (fun i : Fin n ↦ p i) := Nat.strongRec_eq _ n
  have hn (n : ℕ) := hp n ▸ hnext n (fun i : Fin n ↦ p i)
  refine ⟨d / 2, half_pos hd', fun n ↦ (p n).1, fun n ↦ (p n).2,
    fun n ↦ (hn n).1, fun n ↦ (hn n).2.1, ?_, ?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with rfl | hij
    · exact (hn i).2.2.2.1
    · have h := (hn j).2.2.2.2.2 ⟨i, hij⟩
      change φ (p i).2 - d / 2 ≤ (p i).2 (p j).1 at h
      rw [(hn i).2.2.1] at h
      linarith
  · intro i j hji
    exact (hn i).2.2.2.2.1 ⟨j, hji⟩

end WeakTriangle

section James

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every convex combination from a tail of a scalar sequence satisfies any lower bound
that holds on that tail. -/
private theorem le_eval_of_mem_convexHull_tail {f : ℕ → StrongDual ℝ E}
    {x : E} {a : ℝ} {n : ℕ} (h : ∀ i ≥ n, a ≤ f i x)
    {g : StrongDual ℝ E} (hg : g ∈ convexHull ℝ (f '' Ici n)) :
    a ≤ g x :=
  convexHull_min (t := {g | a ≤ g x}) (by rintro _ ⟨i, hi, rfl⟩; exact h i hi)
    (convex_halfSpace_ge (ContinuousLinearMap.apply ℝ ℝ x).toLinearMap.isLinear a) hg

/-- Every convex combination from a tail of a scalar sequence satisfies any upper bound
that holds on that tail. -/
private theorem eval_le_of_mem_convexHull_tail {f : ℕ → StrongDual ℝ E}
    {x : E} {a : ℝ} {n : ℕ} (h : ∀ i ≥ n, f i x ≤ a)
    {g : StrongDual ℝ E} (hg : g ∈ convexHull ℝ (f '' Ici n)) :
    g x ≤ a :=
  convexHull_min (t := {g | g x ≤ a}) (by rintro _ ⟨i, hi, rfl⟩; exact h i hi)
    (convex_halfSpace_le (ContinuousLinearMap.apply ℝ ℝ x).toLinearMap.isLinear a) hg

/-- A weak-star cluster point of convex tail combinations lies between the pointwise
lower and upper limits of the original sequence. -/
private theorem exists_dual_cluster_between_liminf_limsup {f g : ℕ → StrongDual ℝ E}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, g n ∈ convexHull ℝ (f '' Ici n)) :
    ∃ v : StrongDual ℝ E, ‖v‖ ≤ 1 ∧
      MapClusterPt (StrongDual.toWeakDual v) atTop (fun n ↦ StrongDual.toWeakDual (g n)) ∧
      ∀ x : E, liminf (fun n ↦ f n x) atTop ≤ v x ∧ v x ≤ limsup (fun n ↦ f n x) atTop := by
  have hgn (n : ℕ) : g n ∈ closedBall (0 : StrongDual ℝ E) 1 :=
    convexHull_min (by rintro _ ⟨i, -, rfl⟩; exact mem_closedBall_zero_iff.mpr (hf i))
      (convex_closedBall _ _) (hg n)
  have hm : Filter.map (fun n : ℕ ↦ StrongDual.toWeakDual (g n)) atTop ≤
      𝓟 (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) 1) := by
    apply le_principal_iff.mpr
    change ∀ᶠ n : ℕ in atTop, WeakDual.toStrongDual (StrongDual.toWeakDual (g n)) ∈ closedBall 0 1
    exact Eventually.of_forall (fun n ↦ by
      simpa only [StrongDual.toStrongDual_toWeakDual] using (hgn n))
  obtain ⟨vW, hvn, hvcp⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1).exists_mapClusterPt hm
  let v : StrongDual ℝ E := WeakDual.toStrongDual vW
  have hv : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hvn
  refine ⟨v, hv, by simpa only [v, WeakDual.toWeakDual_toStrongDual] using hvcp, fun x ↦ ?_⟩
  have hvx : MapClusterPt (v x) atTop (fun n ↦ g n x) :=
    ((WeakDual.eval_continuous x).continuousAt.mapClusterPt hvcp.clusterPt).congrFun
      (Eventually.of_forall fun _ ↦ rfl)
  have hB (n : ℕ) : f n x ∈ Icc (-‖x‖) ‖x‖ := by
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    simpa only [one_mul] using (f n).le_of_opNorm_le (hf n) x
  have hb₁ : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ f n x) :=
    isBoundedUnder_of_eventually_ge (.of_forall fun n ↦ (hB n).1)
  have hb₂ : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ f n x) :=
    isBoundedUnder_of_eventually_le (.of_forall fun n ↦ (hB n).2)
  constructor
  · by_contra! h
    obtain ⟨a, hva, ha⟩ := exists_between h
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf ha hb₁)
    have hG : ∀ᶠ n in atTop, a ≤ g n x := (eventually_ge_atTop N).mono fun n hn ↦
      le_eval_of_mem_convexHull_tail (fun i hi ↦ (hN i (hn.trans hi)).le) (hg n)
    exact (hvx.frequently (Iio_mem_nhds hva)) (hG.mono fun _ h' ↦ not_lt.mpr h')
  · by_contra! h
    obtain ⟨a, ha, hav⟩ := exists_between h
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt ha hb₂)
    have hG : ∀ᶠ n in atTop, g n x ≤ a := (eventually_ge_atTop N).mono fun n hn ↦
      eval_le_of_mem_convexHull_tail (fun i hi ↦ (hN i (hn.trans hi)).le) (hg n)
    exact (hvx.frequently (Ioi_mem_nhds hav)) (hG.mono fun _ h' ↦ not_lt.mpr h')

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The upper value respects multiplication by a positive constant. -/
private theorem supOn_mul_of_pos {s : Set E} (hs : s.Nonempty)
    {c : ℝ} (hc : 0 < c) {f : E → ℝ} {C : ℝ} (hC : ∀ x ∈ s, f x ≤ C) :
    supOn s (fun x ↦ c * f x) = c * supOn s f := by
  apply le_antisymm
  · exact supOn_le hs fun x hx ↦ mul_le_mul_of_nonneg_left (le_supOn hC hx) hc.le
  · apply (le_div_iff₀' hc).mp
    exact supOn_le hs fun x hx ↦ (le_div_iff₀' hc).mpr
      (le_supOn (fun y hy ↦ mul_le_mul_of_nonneg_left (hC y hy) hc.le) hx)

/-- The upper value of a functional translated by a fixed bounded function, with a variable
coefficient for the translation. -/
private def translatedUpperValue (s : Set E) (v : E → ℝ) (u : StrongDual ℝ E × ℝ) : ℝ :=
  supOn s (fun x ↦ u.1 x - u.2 * v x)

/-- A bound for the translated function on the original set. -/
private theorem translatedUpperValue_bound {s : Set E} {M : ℝ}
    (hM : ∀ x ∈ s, ‖x‖ ≤ M) {v : E → ℝ} (hv : ∀ x ∈ s, |v x| ≤ M)
    (u : StrongDual ℝ E × ℝ) (x : E) (hx : x ∈ s) :
    u.1 x - u.2 * v x ≤ (‖u.1‖ + |u.2|) * M := by
  have hu := (le_abs_self (u.1 x)).trans
    ((u.1.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _)))
  have ht : -(u.2 * v x) ≤ |u.2| * M := (neg_le_abs (u.2 * v x)).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv x hx) (abs_nonneg _))
  linarith only [hu, ht, add_mul ‖u.1‖ |u.2| M]

/-- The translated upper value is convex on the parameter pair. -/
private theorem convexOn_translatedUpperValue {s : Set E} (hs : s.Nonempty) {M : ℝ}
    (hM : ∀ x ∈ s, ‖x‖ ≤ M) {v : E → ℝ} (hv : ∀ x ∈ s, |v x| ≤ M) :
    ConvexOn ℝ univ (translatedUpperValue s v) := by
  refine ⟨convex_univ, fun u _ w _ a b ha hb _ ↦ ?_⟩
  apply supOn_le hs
  intro x hx
  change (a • u.1 + b • w.1) x - (a * u.2 + b * w.2) * v x ≤
    a * translatedUpperValue s v u + b * translatedUpperValue s v w
  rw [show (a • u.1 + b • w.1) x - (a * u.2 + b * w.2) * v x =
      a * (u.1 x - u.2 * v x) + b * (w.1 x - w.2 * v x) by simp only [add_apply, smul_apply, smul_eq_mul]; ring]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_supOn (translatedUpperValue_bound hM hv u) hx) ha)
    (mul_le_mul_of_nonneg_left (le_supOn (translatedUpperValue_bound hM hv w) hx) hb)

/-- For a stable subsequence, any scalar function between its pointwise limits can replace
the lower limit in the translated upper value along the original linear span. -/
private theorem translatedUpperValue_eq_of_between {s : Set E} (hs : s.Nonempty) {M : ℝ}
    (hM : ∀ x ∈ s, ‖x‖ ≤ M) {L : Submodule ℝ (StrongDual ℝ E)}
    {low high v : E → ℝ} (hlo : ∀ x ∈ s, |low x| ≤ M) (hhi : ∀ x ∈ s, |high x| ≤ M)
    (hv : ∀ x ∈ s, low x ≤ v x ∧ v x ≤ high x)
    (hsame : ∀ g ∈ L, supOn s (fun x ↦ g x - low x) = supOn s (fun x ↦ g x - high x))
    (u : StrongDual ℝ E × ℝ) (hu : u.1 ∈ L) (hc : 0 ≤ u.2) :
    translatedUpperValue s low u = translatedUpperValue s v u := by
  have hV (x : E) (hx : x ∈ s) : |v x| ≤ M :=
    abs_le.mpr ⟨((abs_le.mp (hlo x hx)).1).trans (hv x hx).1,
      (hv x hx).2.trans (abs_le.mp (hhi x hx)).2⟩
  have hleft : translatedUpperValue s high u ≤ translatedUpperValue s v u :=
    supOn_le hs fun x hx ↦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (hv x hx).2 hc) _).trans
      (le_supOn (translatedUpperValue_bound hM hV u) hx)
  have hright : translatedUpperValue s v u ≤ translatedUpperValue s low u :=
    supOn_le hs fun x hx ↦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (hv x hx).1 hc) _).trans
      (le_supOn (translatedUpperValue_bound hM hlo u) hx)
  suffices he : translatedUpperValue s low u = translatedUpperValue s high u from
    le_antisymm (he ▸ hleft) hright
  rcases hc.eq_or_lt with hzero | hc'
  · simp only [translatedUpperValue, ← hzero, zero_mul, sub_zero]
  let w := u.2⁻¹ • u.1
  have hw : w ∈ L := L.smul_mem _ hu
  have he (k : E → ℝ) (hk : ∀ x ∈ s, |k x| ≤ M) :
      translatedUpperValue s k u = u.2 * supOn s (fun x ↦ w x - k x) := by
    have hB : ∀ x ∈ s, w x - k x ≤ (‖w‖ + 1) * M := by
      simpa only [one_mul, abs_one] using translatedUpperValue_bound hM hk (w, 1)
    rw [← supOn_mul_of_pos hs hc' hB]
    unfold translatedUpperValue
    congr 1
    funext x
    simp only [w, smul_apply, smul_eq_mul, mul_sub, ← mul_assoc,
      mul_inv_cancel₀ hc'.ne', one_mul]
  rw [he low hlo, he high hhi, hsame w hw]

/-- A geometrically weighted sequence of bounded functionals whose partial suprema
increase fast enough produces a functional without a maximizer if the summands
have zero as a weak-star cluster point. -/
private theorem not_forall_exists_dual_max_of_weighted_increase {s : Set E} (hs : s.Nonempty)
    {M r q : ℝ} (hM : ∀ x ∈ s, ‖x‖ ≤ M) (hM₀ : 0 ≤ M) (hr : 0 < r)
    (hq : 0 < q) (hq₂ : q ≤ 1 / 2) (hqsmall : 4 * q * M ≤ r / 4)
    {g : ℕ → StrongDual ℝ E} (hg : ∀ n, ‖g n‖ ≤ 1) {v : StrongDual ℝ E} (hv : ‖v‖ ≤ 1)
    (hvc : MapClusterPt (StrongDual.toWeakDual v) atTop (fun n ↦ StrongDual.toWeakDual (g n)))
    (hinc : ∀ n,
      supOn s ((∑ i ∈ Finset.range n, q ^ i • (g i - v) : StrongDual ℝ E) : E → ℝ) + q ^ n * r <
      supOn s ((∑ i ∈ Finset.range (n + 1), q ^ i • (g i - v) : StrongDual ℝ E) : E → ℝ)) :
    ¬ (∀ f : StrongDual ℝ E, ∃ x ∈ s, ∀ y ∈ s, f y ≤ f x) := by
  intro hatt
  let a (n : ℕ) := q ^ n • (g n - v)
  let S (n : ℕ) := ∑ i ∈ Finset.range n, a i
  have hq₁ : q < 1 := by linarith only [hq₂]
  have hsumQ := summable_geometric_of_lt_one hq.le hq₁
  have ha (n : ℕ) : ‖a n‖ ≤ 2 * q ^ n := by
    rw [show a n = q ^ n • (g n - v) by rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hq.le _), mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith only [hg n, hv]))
      (pow_nonneg hq.le _)
  have hsum : Summable a := (hsumQ.mul_left 2).of_norm_bounded ha
  let F := ∑' n, a n
  obtain ⟨x, hx, hmax⟩ := hatt F
  have htail (n : ℕ) : ‖F - S (n + 1)‖ ≤ 2 * q ^ (n + 1) * (1 - q)⁻¹ := by
    have hsplit : S (n + 1) + (∑' k, a (k + (n + 1))) = F :=
      hsum.sum_add_tsum_nat_add (n + 1)
    have hEq : F - S (n + 1) = ∑' k, a (k + (n + 1)) := by
      apply sub_eq_iff_eq_add.mpr
      rw [add_comm]
      exact hsplit.symm
    rw [hEq]
    have hmaj (k : ℕ) : ‖a (k + (n + 1))‖ ≤ 2 * q ^ (n + 1) * q ^ k := by
      convert ha (k + (n + 1)) using 1
      rw [pow_add]
      ring
    have hmajSum := hsumQ.mul_left (2 * q ^ (n + 1))
    have hnormSum : Summable fun k ↦ ‖a (k + (n + 1))‖ :=
      hmajSum.of_norm_bounded fun k ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hmaj k
    calc
      _ ≤ ∑' k, ‖a (k + (n + 1))‖ := norm_tsum_le_tsum_norm hnormSum
      _ ≤ ∑' k, 2 * q ^ (n + 1) * q ^ k := hnormSum.tsum_le_tsum hmaj hmajSum
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq.le hq₁]
  have hpoint (n : ℕ) (y : E) (hy : y ∈ s) :
      |F y - S (n + 1) y| ≤ q ^ n * (r / 4) := by
    have hinv : (1 - q)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (sub_pos.mpr hq₁)]
      linarith only [hq₂]
    have hbd : 2 * q ^ (n + 1) * (1 - q)⁻¹ * M ≤ q ^ n * (r / 4) := by
      calc
        _ ≤ 2 * q ^ (n + 1) * 2 * M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinv (by positivity)) hM₀
        _ = q ^ n * (4 * q * M) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hqsmall (pow_nonneg hq.le _)
    rw [← sub_apply, ← Real.norm_eq_abs]
    exact (((F - S (n + 1)).le_opNorm y).trans
      ((mul_le_mul_of_nonneg_left (hM y hy) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (htail n) hM₀))).trans hbd
  have hforce (n : ℕ) : r / 2 < g n x - v x := by
    have hNear : supOn s (S (n + 1)) ≤ S (n + 1) x + 2 * (q ^ n * (r / 4)) := by
      apply supOn_le hs
      intro y hy
      have hy' := (abs_le.mp (hpoint n y hy)).1
      have hx' := (abs_le.mp (hpoint n x hx)).2
      linarith only [hy', hx', hmax y hy]
    have hSx : S n x ≤ supOn s (S n) := by
      apply le_supOn (a := ‖S n‖ * M) _ hx
      intro y hy
      exact (le_abs_self _).trans
        ((S n).le_opNorm y |>.trans (mul_le_mul_of_nonneg_left (hM y hy) (norm_nonneg _)))
    have hS : S (n + 1) x = S n x + q ^ n * (g n x - v x) := by
      dsimp only [S]
      rw [Finset.sum_range_succ, add_apply]
      simp only [a, smul_apply, smul_eq_mul, sub_apply]
    have hI : supOn s (S n) + q ^ n * r < supOn s (S (n + 1)) := hinc n
    apply (mul_lt_mul_iff_right₀ (pow_pos hq n)).mp
    linarith only [hNear, hSx, hS, hI]
  have hcp : MapClusterPt (v x) atTop (fun n ↦ g n x) :=
    ((WeakDual.eval_continuous x).continuousAt.mapClusterPt hvc.clusterPt).congrFun
      (Eventually.of_forall fun _ ↦ rfl)
  have hneigh : Iio (v x + r / 2) ∈ 𝓝 (v x) := Iio_mem_nhds (lt_add_of_pos_right _ (half_pos hr))
  obtain ⟨n, hn⟩ := (hcp.frequently (eventually_mem_set.mpr hneigh)).exists
  have H := hforce n
  change g n x < v x + r / 2 at hn
  linarith only [hn, H]

/-- A triangular evaluation array with uniformly bounded rows forces some
functional to fail to attain its supremum on the set. -/
private theorem not_forall_exists_dual_max_of_triangular {s : Set E} {M θ : ℝ}
    (hs : s.Nonempty) (hM : ∀ x ∈ s, ‖x‖ ≤ M) (hM₀ : 0 ≤ M) (hθ : 0 < θ)
    (x : ℕ → E) (f : ℕ → StrongDual ℝ E)
    (hx : ∀ n, x n ∈ s) (hf : ∀ n, ‖f n‖ ≤ 1)
    (htri : ∀ i j, i ≤ j → θ ≤ f i (x j)) (hzero : ∀ i j, j < i → f i (x j) = 0) :
    ¬ (∀ f : StrongDual ℝ E, ∃ x ∈ s, ∀ y ∈ s, f y ≤ f x) := by
  obtain ⟨σ, hσ, hstab⟩ := exists_strictMono_supOn_sub_liminf_eq_limsup hs hM f hf
  let F (i : ℕ) := f (σ i)
  let Y (j : ℕ) := x (σ j)
  let low (y : E) := liminf (fun n ↦ F n y) atTop
  let high (y : E) := limsup (fun n ↦ F n y) atTop
  let L := Submodule.span ℝ (range f)
  let K (n : ℕ) := convexHull ℝ (F '' Ici n)
  have hKmono : Antitone K := fun _ _ hnm ↦ convexHull_mono (image_mono (Ici_subset_Ici.mpr hnm))
  have hKne (n : ℕ) : (K n).Nonempty :=
    ⟨F n, subset_convexHull ℝ _ (mem_image_of_mem F (le_refl n))⟩
  have hKL (n : ℕ) : K n ⊆ L := by
    apply convexHull_min _ L.convex
    rintro _ ⟨i, _, rfl⟩
    exact Submodule.subset_span (mem_range_self (σ i))
  have hKnorm (n : ℕ) (g : StrongDual ℝ E) (hg : g ∈ K n) : ‖g‖ ≤ 1 := by
    apply mem_closedBall_zero_iff.mp
    apply convexHull_min (t := closedBall (0 : StrongDual ℝ E) 1) _ (convex_closedBall _ _) hg
    rintro _ ⟨i, -, rfl⟩
    exact mem_closedBall_zero_iff.mpr (hf (σ i))
  have hlo (y : E) (hy : y ∈ s) : |low y| ≤ M := by
    apply abs_le.mpr
    apply liminf_mem_Icc_of_forall_mem_Icc
    intro n
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact ((F n).le_of_opNorm_le (hf (σ n)) y).trans (by simpa only [one_mul] using hM y hy)
  have hhi (y : E) (hy : y ∈ s) : |high y| ≤ M := by
    apply abs_le.mpr
    apply limsup_mem_Icc_of_forall_mem_Icc
    intro n
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact ((F n).le_of_opNorm_le (hf (σ n)) y).trans (by simpa only [one_mul] using hM y hy)
  have hLzero (j : ℕ) : low (Y j) = 0 := by
    have H : Tendsto (fun n ↦ F n (Y j)) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop j] with n hn
      exact (hzero (σ n) (σ j) (hσ hn)).symm
    exact H.liminf_eq
  have hKθ (g : StrongDual ℝ E) (hg : g ∈ K 0) :
      ∃ j, θ ≤ g (Y j) := by
    have hconv : Convex ℝ {g : StrongDual ℝ E | ∀ᶠ j in atTop, θ ≤ g (Y j)} := by
      intro g₁ h₁ g₂ h₂ a b ha hb hab
      filter_upwards [h₁, h₂] with j h₁j h₂j
      simp only [add_apply, smul_apply, smul_eq_mul]
      calc
        θ = a * θ + b * θ := by rw [← add_mul, hab, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁j ha) (mul_le_mul_of_nonneg_left h₂j hb)
    have h := convexHull_min (t := {g | ∀ᶠ j in atTop, θ ≤ g (Y j)}) (by
      rintro _ ⟨i, _, rfl⟩
      exact (eventually_ge_atTop i).mono fun j hij ↦ htri (σ i) (σ j) (hσ.monotone hij)) hconv hg
    exact h.exists
  let A (n : ℕ) : Set (StrongDual ℝ E × ℝ) := (fun g ↦ (g, (1 : ℝ))) '' K n
  let p := translatedUpperValue s low
  have hAmono : Antitone A := fun _ _ hij ↦ image_mono (hKmono hij)
  have hAne (n : ℕ) : (A n).Nonempty := (hKne n).image _
  have hAconv (n : ℕ) : Convex ℝ (A n) := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ a b ha hb hab
    refine ⟨a • g + b • g', convex_convexHull ℝ _ hg hg' ha hb hab, ?_⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, hab]
  let r := θ / 2
  let q := min (1 / 2) (r / (16 * (M + 1)))
  have hr : 0 < r := half_pos hθ
  have hM₁ : 0 < M + 1 := by linarith only [hM₀]
  have hq : 0 < q := lt_min (by norm_num) (div_pos hr (mul_pos (by norm_num) hM₁))
  have hq₂ : q ≤ 1 / 2 := min_le_left _ _
  have hqsmall : 4 * q * M ≤ r / 4 := by
    have H := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hM₁)).mp
      (show q ≤ r / (16 * (M + 1)) from min_le_right _ _)
    nlinarith only [H, hq.le]
  have hp0 : p 0 = 0 := by
    apply le_antisymm (supOn_le hs (fun y _ ↦ by simp))
    obtain ⟨y, hy⟩ := hs
    have H := le_supOn (f := fun x ↦ (0 : StrongDual ℝ E) x - (0 : ℝ) * low x)
      (a := 0) (fun _ _ ↦ by simp) hy
    change 0 ≤ supOn s (fun x ↦ (0 : StrongDual ℝ E) x - (0 : ℝ) * low x)
    simpa only [zero_apply, zero_mul, sub_zero] using H
  have hstart : HasUniformIncrease p (A 0) 0 (q ^ (0 : ℕ)) r := by
    refine ⟨θ, by simpa only [hp0, zero_add, pow_zero, one_mul] using (half_lt_self hθ), ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    rw [pow_zero, one_smul, zero_add]
    obtain ⟨j, hj⟩ := hKθ g hg
    have hY := hx (σ j)
    calc
      θ ≤ g (Y j) := hj
      _ = g (Y j) - 1 * low (Y j) := by rw [hLzero, mul_zero, sub_zero]
      _ ≤ p (g, 1) := le_supOn (translatedUpperValue_bound hM hlo (g, 1)) hY
  obtain ⟨a, ha, hinc⟩ := exists_seq_partial_sum_increase (convexOn_translatedUpperValue hs hM hlo)
    A hAmono hAconv hAne (fun n ↦ q ^ n) (pow_pos hq) hstart
  let g (n : ℕ) := (a n).1
  have ha₁ (n : ℕ) : g n ∈ K n := by
    obtain ⟨u, hu, he⟩ := ha n
    change (a n).1 ∈ K n
    rw [← he]
    exact hu
  have ha₂ (n : ℕ) : (a n).2 = 1 := by
    obtain ⟨u, _, he⟩ := ha n
    exact (congrArg Prod.snd he).symm
  obtain ⟨v, hv, hvc, hbet⟩ := exists_dual_cluster_between_liminf_limsup
    (f := F) (fun i ↦ hf (σ i)) ha₁
  let U (n : ℕ) := ∑ i ∈ Finset.range n, q ^ i • a i
  have hUL (n : ℕ) : (U n).1 ∈ L := by
    simp only [U, Prod.fst_sum, Prod.smul_fst]
    exact L.sum_mem fun i _ ↦ L.smul_mem _ (hKL i (ha₁ i))
  have hU₀ (n : ℕ) : 0 ≤ (U n).2 := by
    simp only [U, Prod.snd_sum, Prod.smul_snd, ha₂, smul_eq_mul, mul_one]
    exact Finset.sum_nonneg fun i _ ↦ pow_nonneg hq.le _
  have hEq (n : ℕ) : p (U n) =
      supOn s ((∑ i ∈ Finset.range n, q ^ i • (g i - v) : StrongDual ℝ E) : E → ℝ) := by
    change translatedUpperValue s low (U n) = _
    rw [translatedUpperValue_eq_of_between hs hM hlo hhi (fun y _ ↦ hbet y) hstab
      (U n) (hUL n) (hU₀ n)]
    unfold translatedUpperValue
    congr 1
    funext y
    simp only [U, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      ha₂, smul_eq_mul, mul_one, sum_apply, smul_apply, sub_apply, g]
    simp only [Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  apply not_forall_exists_dual_max_of_weighted_increase hs hM hM₀ hr hq hq₂ hqsmall
    (fun n ↦ hKnorm n (g n) (ha₁ n)) hv hvc
  intro n
  have H := hinc n
  change p (U n) + q ^ n * r < p (U (n + 1)) at H
  exact hEq n ▸ hEq (n + 1) ▸ H

public section

/-- **15.29**, James's compactness theorem over the real scalars. A closed convex set in a
Banach space is weakly compact if each continuous linear functional attains its maximum.
Attainment of every functional supplies norm boundedness. -/
theorem isCompact_toWeakSpace_image_of_forall_exists_max [CompleteSpace E] {s : Set E}
    (hc : IsClosed s) (hv : Convex ℝ s)
    (hattain : ∀ ℓ : E →L[ℝ] ℝ, ∃ x ∈ s, ∀ y ∈ s, ℓ y ≤ ℓ x) :
    IsCompact (toWeakSpace ℝ E '' s) := by
  by_contra hn
  have hb := isBounded_of_forall_exists_dual_max hattain
  obtain ⟨θ, hθ, x, f, hx, hf, htri, hzero⟩ :=
    exists_dual_triangular_of_not_isCompact_toWeakSpace_image hc hv hb hn
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
  have hs : s.Nonempty := ⟨x 0, hx 0⟩
  exact (not_forall_exists_dual_max_of_triangular hs hM ((norm_nonneg _).trans (hM _ (hx 0))) hθ
    x f hx hf htri hzero) hattain

end

end James

end CKMA
