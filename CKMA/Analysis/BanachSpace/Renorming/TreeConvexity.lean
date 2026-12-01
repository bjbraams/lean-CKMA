/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.BanachSpace.Renorming.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find

/-!
# Uniformly convex renorming from finite dyadic tree heights

If separated midpoint trees have uniformly bounded height at each positive separation
scale, the height functions have a strict midpoint deficit. Product weights on finite
convex combinations preserve a positive deficit in the convex envelope. A positive
geometric mixture combines the scales, and the gauge of a small sublevel set gives
an equivalent uniformly convex seminorm.

The height-function construction follows G. Grelier and M. Raja,
*On uniformly convex functions*, §4 and §7, arXiv:2102.03086.
-/

public section

noncomputable section

namespace CKMA

open Filter Metric Set Topology

section Tree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A complete binary tree of the given height in the closed unit ball. Each internal
node is the midpoint of two children separated by a distance at least `ε`. -/
@[expose]
def HasSeparatedDyadicTree (ε : ℝ) : ℕ → E → Prop
  | 0, x => ‖x‖ ≤ 1
  | n + 1, x =>
    ∃ y z : E, x = (1 / 2 : ℝ) • (y + z) ∧ ε ≤ ‖y - z‖ ∧
      HasSeparatedDyadicTree ε n y ∧ HasSeparatedDyadicTree ε n z

/-- The root of a tree belongs to the unit ball. -/
private theorem HasSeparatedDyadicTree.norm_le {ε : ℝ} {n : ℕ} {x : E}
    (h : HasSeparatedDyadicTree ε n x) : ‖x‖ ≤ 1 := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    obtain ⟨y, z, rfl, _, hy, hz⟩ := h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h := (norm_add_le y z).trans (add_le_add (ih hy) (ih hz))
    linarith

/-- Truncating a tree by one level preserves its root. -/
private theorem HasSeparatedDyadicTree.truncate {ε : ℝ} {n : ℕ} {x : E}
    (h : HasSeparatedDyadicTree ε (n + 1) x) : HasSeparatedDyadicTree ε n x := by
  induction n generalizing x with
  | zero => exact h.norm_le
  | succ n ih =>
    obtain ⟨y, z, he, hsep, hy, hz⟩ := h
    exact ⟨y, z, he, hsep, ih hy, ih hz⟩

/-- A tree may be truncated to any smaller height. -/
private theorem HasSeparatedDyadicTree.of_le {ε : ℝ} {m n : ℕ} {x : E}
    (hmn : m ≤ n) (h : HasSeparatedDyadicTree ε n x) : HasSeparatedDyadicTree ε m x := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih h.truncate

/-- Reflection in the origin preserves a separated tree. -/
private theorem HasSeparatedDyadicTree.neg {ε : ℝ} {n : ℕ} {x : E}
    (h : HasSeparatedDyadicTree ε n x) : HasSeparatedDyadicTree ε n (-x) := by
  induction n generalizing x with
  | zero => change ‖-x‖ ≤ 1; simpa only [norm_neg] using h.norm_le
  | succ n ih =>
    obtain ⟨y, z, rfl, hsep, hy, hz⟩ := h
    refine ⟨-y, -z, by simp only [← neg_add, smul_neg], ?_, ih hy, ih hz⟩
    rw [neg_sub_neg, norm_sub_rev]
    exact hsep

/-- The bounded heights give a bounded even function with a strict midpoint
decrease at the tree separation scale. -/
private theorem exists_midpoint_decreasing_function_of_no_tree {ε : ℝ} {H : ℕ}
    (hH : ∀ x : E, ¬ HasSeparatedDyadicTree ε H x) :
    ∃ (g : E → ℝ) (δ : ℝ), 0 < δ ∧ (∀ x, g (-x) = g x) ∧
      (∀ x, g x ∈ Icc 0 1) ∧
      ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ →
        g ((1 / 2 : ℝ) • (x + y)) ≤ (g x + g y) / 2 - δ := by
  classical
  let h (x : E) := Nat.findGreatest (fun n ↦ HasSeparatedDyadicTree ε n x) H
  let q : ℝ := 1 / 3
  let g (x : E) := q ^ (h x)
  have hq : 0 < q := by norm_num [q]
  have hq₁ : q ≤ 1 := by norm_num [q]
  have hb (x : E) : h x ≤ H := Nat.findGreatest_le _
  have hxH (x : E) (hx : ‖x‖ ≤ 1) : HasSeparatedDyadicTree ε (h x) x :=
    Nat.findGreatest_spec (P := fun n ↦ HasSeparatedDyadicTree ε n x)
      (Nat.zero_le H) (show HasSeparatedDyadicTree ε 0 x from hx)
  have hlt (x : E) (hx : ‖x‖ ≤ 1) : h x < H :=
    lt_of_le_of_ne (hb x) (fun he ↦ hH x (he ▸ hxH x hx))
  refine ⟨g, q ^ H / 6, by positivity, ?_, ?_, ?_⟩
  · intro x
    have he (n : ℕ) : HasSeparatedDyadicTree ε n (-x) = HasSeparatedDyadicTree ε n x :=
      propext ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩
    simp only [g, h, he]
  · intro x
    exact ⟨pow_nonneg hq.le _, pow_le_one₀ hq.le hq₁⟩
  · intro x y hx hy hsep
    let n := min (h x) (h y)
    have hmid : HasSeparatedDyadicTree ε (n + 1) ((1 / 2 : ℝ) • (x + y)) :=
      ⟨x, y, rfl, hsep, (hxH x hx).of_le (min_le_left _ _), (hxH y hy).of_le (min_le_right _ _)⟩
    have hle : n + 1 ≤ h ((1 / 2 : ℝ) • (x + y)) :=
      Nat.le_findGreatest (Nat.succ_le_of_lt ((min_le_left _ _).trans_lt (hlt x hx))) hmid
    have hval : g ((1 / 2 : ℝ) • (x + y)) ≤ q ^ n * q := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one hq.le hq₁ hle
    have hxm : q ^ H ≤ g x := pow_le_pow_of_le_one hq.le hq₁ (hb x)
    have hym : q ^ H ≤ g y := pow_le_pow_of_le_one hq.le hq₁ (hb y)
    rcases le_total (h x) (h y) with hxy | hyx
    · have he : q ^ n = g x := by simp only [n, g, min_eq_left hxy]
      rw [he, show q = 1 / 3 from rfl] at hval
      linarith only [hval, hxm, hym, pow_nonneg hq.le H]
    · have he : q ^ n = g y := by simp only [n, g, min_eq_right hyx]
      rw [he, show q = 1 / 3 from rfl] at hval
      linarith only [hval, hxm, hym, pow_nonneg hq.le H]

end Tree

section Envelope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The graph of a function restricted to a set. -/
private def restrictedGraph (s : Set E) (g : E → ℝ) := (fun x ↦ (x, g x)) '' s

/-- The vertical fiber of the convex hull of a function graph. -/
private def envelopeFiber (s : Set E) (g : E → ℝ) (x : E) :=
  {z : ℝ | (x, z) ∈ convexHull ℝ (restrictedGraph s g)}

/-- The greatest convex minorant on the domain, calculated by infima of vertical fibers. -/
private def convexEnvelopeOn (s : Set E) (g : E → ℝ) (x : E) : ℝ :=
  sInf (envelopeFiber s g x)

/-- Convex combinations of graph values remain between the original bounds. -/
private theorem envelopeFiber_subset {s : Set E} (hs : Convex ℝ s) {g : E → ℝ}
    (hg : ∀ x ∈ s, g x ∈ Icc (0 : ℝ) 1) (x : E) :
    envelopeFiber s g x ⊆ Icc (0 : ℝ) 1 := by
  intro z hz
  have H := convexHull_min (t := s ×ˢ Icc (0 : ℝ) 1)
    (by rintro _ ⟨y, hy, rfl⟩; exact ⟨hy, hg y hy⟩)
    (hs.prod (convex_Icc 0 1)) hz
  exact H.2

/-- A graph point belongs to its own convex hull. -/
private theorem mem_envelopeFiber_self {s : Set E} {g : E → ℝ} {x : E} (hx : x ∈ s) :
    g x ∈ envelopeFiber s g x :=
  subset_convexHull ℝ _ (mem_image_of_mem _ hx)

/-- Every value in the vertical fiber is at least the convex-envelope value. -/
private theorem convexEnvelopeOn_le_of_mem {s : Set E} (hs : Convex ℝ s) {g : E → ℝ}
    (hg : ∀ x ∈ s, g x ∈ Icc (0 : ℝ) 1) {x : E} {z : ℝ}
    (hz : z ∈ envelopeFiber s g x) : convexEnvelopeOn s g x ≤ z :=
  csInf_le ⟨0, fun _ hw ↦ (envelopeFiber_subset hs hg x hw).1⟩ hz

/-- The convex envelope is nonnegative wherever the original function is defined. -/
private theorem convexEnvelopeOn_nonneg {s : Set E} (hs : Convex ℝ s) {g : E → ℝ}
    (hg : ∀ x ∈ s, g x ∈ Icc (0 : ℝ) 1) {x : E} (hx : x ∈ s) :
    0 ≤ convexEnvelopeOn s g x :=
  le_csInf ⟨g x, mem_envelopeFiber_self hx⟩ fun _ hz ↦ (envelopeFiber_subset hs hg x hz).1

/-- The convex envelope is convex by taking approximate infima in each fiber. -/
private theorem convexOn_convexEnvelopeOn {s : Set E} (hs : Convex ℝ s) {g : E → ℝ}
    (hg : ∀ x ∈ s, g x ∈ Icc (0 : ℝ) 1) : ConvexOn ℝ s (convexEnvelopeOn s g) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt ⟨g x, mem_envelopeFiber_self hx⟩
    (lt_add_of_pos_right (convexEnvelopeOn s g x) hε)
  obtain ⟨v, hv, hvy⟩ := exists_lt_of_csInf_lt ⟨g y, mem_envelopeFiber_self hy⟩
    (lt_add_of_pos_right (convexEnvelopeOn s g y) hε)
  have hsum : a * u + b * v ∈ envelopeFiber s g (a • x + b • y) :=
    (convex_convexHull ℝ (restrictedGraph s g)) hu hv ha hb hab
  have H := convexEnvelopeOn_le_of_mem hs hg hsum
  rw [smul_eq_mul, smul_eq_mul]
  nlinarith only [H, mul_le_mul_of_nonneg_left hux.le ha,
    mul_le_mul_of_nonneg_left hvy.le hb, congrArg (fun t : ℝ ↦ t * ε) hab]

/-- The convex envelope inherits symmetry of the original graph. -/
private theorem convexEnvelopeOn_neg {s : Set E} {g : E → ℝ}
    (hs : ∀ x ∈ s, -x ∈ s) (hg : ∀ x, g (-x) = g x) (x : E) :
    convexEnvelopeOn s g (-x) = convexEnvelopeOn s g x := by
  let L : (E × ℝ) →ₗ[ℝ] (E × ℝ) :=
    (-(LinearMap.fst ℝ E ℝ)).prod (LinearMap.snd ℝ E ℝ)
  let A := convexHull ℝ (restrictedGraph s g)
  have hL : A ⊆ L ⁻¹' A := by
    refine convexHull_min ?_ ((convex_convexHull ℝ _).linear_preimage L)
    · rintro _ ⟨y, hy, rfl⟩
      change (-y, g y) ∈ A
      rw [← hg y]
      exact subset_convexHull ℝ _ (mem_image_of_mem _ (hs y hy))
  have hF (y : E) : envelopeFiber s g y ⊆ envelopeFiber s g (-y) :=
    fun z hz ↦ hL hz
  have he : envelopeFiber s g (-x) = envelopeFiber s g x :=
    (by simpa only [neg_neg] using hF (-x) : envelopeFiber s g (-x) ⊆ envelopeFiber s g x).antisymm (hF x)
  rw [convexEnvelopeOn, convexEnvelopeOn, he]

/-- The infimum in a vertical fiber can be approximated by a finite convex
combination of graph points with the prescribed horizontal coordinate. -/
private theorem exists_convexCombination_lt_convexEnvelopeOn_add {s : Set E} {g : E → ℝ}
    {x : E} (hx : x ∈ s) {η : ℝ} (hη : 0 < η) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (u : ι → E),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, u i ∈ s) ∧
        (∑ i, w i • u i = x) ∧ (∑ i, w i * g (u i) < convexEnvelopeOn s g x + η) := by
  obtain ⟨z, hz, hzlt⟩ := exists_lt_of_csInf_lt ⟨g x, mem_envelopeFiber_self hx⟩
    (lt_add_of_pos_right (convexEnvelopeOn s g x) hη)
  obtain ⟨ι, hι, w, v, hw, hw₁, hv, hEq⟩ := mem_convexHull_iff_exists_fintype.mp hz
  let u := fun i ↦ (v i).1
  have huv (i : ι) : u i ∈ s ∧ g (u i) = (v i).2 := by
    obtain ⟨y, hy, he⟩ := hv i
    dsimp only [u]
    rw [← he]
    exact ⟨hy, rfl⟩
  refine ⟨ι, hι, w, u, hw, hw₁, fun i ↦ (huv i).1, ?_, ?_⟩
  · simpa only [Prod.fst_sum, Prod.smul_fst] using congrArg Prod.fst hEq
  · have H := congrArg Prod.snd hEq
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, ← (huv _).2] at H
    exact H ▸ hzlt

/-- Product weights preserve the first marginal sum. -/
private theorem sum_prod_mul_smul_left {ι κ V : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℝ V]
    (w : ι → ℝ) (v : κ → ℝ) (u : ι → V) (hv : ∑ j, v j = 1) :
    (∑ p : ι × κ, (w p.1 * v p.2) • u p.1) = ∑ i, w i • u i := by
  simp only [Fintype.sum_prod_type, mul_smul, ← Finset.smul_sum, ← Finset.sum_smul, hv, one_smul]

/-- Product weights preserve the second marginal sum. -/
private theorem sum_prod_mul_smul_right {ι κ V : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℝ V]
    (w : ι → ℝ) (v : κ → ℝ) (u : κ → V) (hw : ∑ i, w i = 1) :
    (∑ p : ι × κ, (w p.1 * v p.2) • u p.2) = ∑ j, v j • u j := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [mul_comm (w _), mul_smul, ← Finset.smul_sum, ← Finset.sum_smul, hw, one_smul]

/-- On the unit ball, taking the convex envelope keeps a positive midpoint
deficit at twice the separation scale. Two nearly optimal convex combinations
are coupled using product weights, and a separated barycenter pair forces
positive mass on separated pairs of points. -/
private theorem convexEnvelopeOn_midpoint_le_sub {g : E → ℝ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (hmid : ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ →
      g ((1 / 2 : ℝ) • (x + y)) ≤ (g x + g y) / 2 - δ)
    {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : 2 * ε ≤ ‖x - y‖) :
    let F := convexEnvelopeOn (closedBall (0 : E) 1) g
    F ((1 / 2 : ℝ) • (x + y)) ≤ (F x + F y) / 2 - δ * ε / 4 := by
  classical
  let B := closedBall (0 : E) 1
  let F := convexEnvelopeOn B g
  let η := δ * ε / 4
  have hη : 0 < η := by dsimp only [η]; positivity
  have hB : Convex ℝ B := convex_closedBall 0 1
  have hC : ConvexOn ℝ B F := convexOn_convexEnvelopeOn hB (fun z _ ↦ hg z)
  have hle (z : E) (hz : z ∈ B) : F z ≤ g z :=
    convexEnvelopeOn_le_of_mem hB (fun z _ ↦ hg z) (mem_envelopeFiber_self hz)
  obtain ⟨ι, hι, w, u, hw, hw₁, hu, hsumU, hcostU⟩ :=
    exists_convexCombination_lt_convexEnvelopeOn_add (g := g) (mem_closedBall_zero_iff.mpr hx) hη
  obtain ⟨κ, hκ, v, z, hv, hv₁, hz, hsumZ, hcostZ⟩ :=
    exists_convexCombination_lt_convexEnvelopeOn_add (g := g) (mem_closedBall_zero_iff.mpr hy) hη
  let W (p : ι × κ) := w p.1 * v p.2
  have hW (p : ι × κ) : 0 ≤ W p := mul_nonneg (hw _) (hv _)
  have hW₁ : ∑ p, W p = 1 := by
    simp only [W, Fintype.sum_prod_type, ← Finset.mul_sum, hv₁, mul_one, hw₁]
  let a (p : ι × κ) := u p.1
  let b (p : ι × κ) := z p.2
  let c (p : ι × κ) := (1 / 2 : ℝ) • (a p + b p)
  let d (p : ι × κ) := ‖a p - b p‖
  let I (p : ι × κ) : ℝ := if ε ≤ d p then 1 else 0
  let P := ∑ p, W p * I p
  have hc (p : ι × κ) : c p ∈ B := by
    dsimp only [c]
    rw [smul_add]
    exact hB (hu p.1) (hz p.2) (by norm_num) (by norm_num) (by norm_num)
  have hA : ∑ p, W p • a p = x := (sum_prod_mul_smul_left w v u hv₁).trans hsumU
  have hBsum : ∑ p, W p • b p = y := (sum_prod_mul_smul_right w v z hw₁).trans hsumZ
  have hCsum : ∑ p, W p • c p = (1 / 2 : ℝ) • (x + y) := by
    simp only [c, smul_comm (W _), ← Finset.smul_sum, smul_add, Finset.sum_add_distrib, hA, hBsum]
  have hDsum : ∑ p, W p • (a p - b p) = x - y := by
    simp only [smul_sub, Finset.sum_sub_distrib, hA, hBsum]
  have hnorm : ‖x - y‖ ≤ ∑ p : ι × κ, W p * d p := by
    rw [← hDsum]
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hW _)] using
      (norm_sum_le Finset.univ fun p : ι × κ ↦ W p • (a p - b p))
  have hdi (p : ι × κ) : d p ≤ ε + 2 * I p := by
    by_cases h : ε ≤ d p
    · have hleDist : d p ≤ 2 := (norm_sub_le _ _).trans (by
        have h₁ := mem_closedBall_zero_iff.mp (hu p.1)
        have h₂ := mem_closedBall_zero_iff.mp (hz p.2)
        change ‖u p.1‖ + ‖z p.2‖ ≤ 2
        linarith only [h₁, h₂])
      simp only [I, ite_eq_left h, mul_one]
      linarith only [hleDist, hε]
    · simpa only [I, ite_eq_right h, mul_zero, add_zero] using le_of_lt (lt_of_not_ge h)
  have hmass : ε / 2 ≤ P := by
    have H := Finset.sum_le_sum (s := Finset.univ) fun p _ ↦
      mul_le_mul_of_nonneg_left (hdi p) (hW p)
    have hsum : ∑ p, W p * (ε + 2 * I p) = ε + 2 * P := by
      have hpoint (p : ι × κ) : W p * (ε + 2 * I p) = W p * ε + 2 * (W p * I p) := by ring
      simp only [hpoint, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hW₁, one_mul, P]
    rw [hsum] at H
    linarith only [hxy, hnorm, H]
  have hcost (p : ι × κ) :
      F (c p) ≤ (g (a p) + g (b p)) / 2 - δ * I p := by
    by_cases h : ε ≤ d p
    · simpa only [I, ite_eq_left h, mul_one] using (hle _ (hc p)).trans
        (hmid (a p) (b p) (mem_closedBall_zero_iff.mp (hu p.1)) (mem_closedBall_zero_iff.mp (hz p.2)) h)
    · have H : F ((1 / 2 : ℝ) • a p + (1 / 2 : ℝ) • b p) ≤
          (1 / 2 : ℝ) • F (a p) + (1 / 2 : ℝ) • F (b p) :=
        hC.2 (hu p.1) (hz p.2) (by norm_num) (by norm_num) (by norm_num)
      rw [← smul_add] at H
      simp only [I, ite_eq_right h, mul_zero, sub_zero, smul_eq_mul] at H ⊢
      linarith only [H, hle _ (hu p.1), hle _ (hz p.2)]
  have hjensen : F ((1 / 2 : ℝ) • (x + y)) ≤ ∑ p, W p * F (c p) := by
    rw [← hCsum]
    exact hC.map_sum_le (fun p _ ↦ hW p) hW₁ (fun p _ ↦ hc p)
  have hupper := Finset.sum_le_sum (s := Finset.univ) fun p _ ↦
    mul_le_mul_of_nonneg_left (hcost p) (hW p)
  have hUcost : ∑ p, W p * g (a p) = ∑ i, w i * g (u i) :=
    sum_prod_mul_smul_left w v (fun i ↦ g (u i)) hv₁
  have hZcost : ∑ p, W p * g (b p) = ∑ j, v j * g (z j) :=
    sum_prod_mul_smul_right w v (fun j ↦ g (z j)) hw₁
  have hCostSum : ∑ p, W p * ((g (a p) + g (b p)) / 2 - δ * I p) =
      ((∑ i, w i * g (u i)) + (∑ j, v j * g (z j))) / 2 - δ * P := by
    have hpoint (p : ι × κ) :
        W p * ((g (a p) + g (b p)) / 2 - δ * I p) =
          (W p * g (a p) + W p * g (b p)) / 2 - δ * (W p * I p) := by ring
    simp_rw [hpoint]
    simp only [Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul,
      Finset.sum_add_distrib, hUcost, hZcost, ← Finset.mul_sum, P]
  rw [hCostSum] at hupper
  have hDel := mul_le_mul_of_nonneg_left hmass hδ.le
  change F ((1 / 2 : ℝ) • (x + y)) ≤ (F x + F y) / 2 - η
  change ∑ i, w i * g (u i) < F x + η at hcostU
  change ∑ i, v i * g (z i) < F y + η at hcostZ
  dsimp only [η] at *
  linarith only [hjensen, hupper, hcostU, hcostZ, hDel]

end Envelope


section ConvexFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At each scale, the convex envelope of the tree-depth function is symmetric,
between zero and one, and has a positive midpoint deficit. -/
private theorem exists_convexOn_midpoint_deficit_of_no_tree {ε : ℝ} (hε : 0 < ε)
    {H : ℕ} (hH : ∀ x : E, ¬ HasSeparatedDyadicTree ε H x) :
    let B := closedBall (0 : E) 1
    ∃ (f : E → ℝ) (δ : ℝ), 0 < δ ∧ ConvexOn ℝ B f ∧ (∀ x, f (-x) = f x) ∧
      (∀ x ∈ B, f x ∈ Icc 0 1) ∧
      ∀ x ∈ B, ∀ y ∈ B, 2 * ε ≤ ‖x - y‖ →
        f ((1 / 2 : ℝ) • (x + y)) ≤ (f x + f y) / 2 - δ := by
  obtain ⟨g, δ, hδ, hgn, hgb, hmid⟩ := exists_midpoint_decreasing_function_of_no_tree hH
  let B := closedBall (0 : E) 1
  let f := convexEnvelopeOn B g
  have hB : Convex ℝ B := convex_closedBall 0 1
  have hGb : ∀ x ∈ B, g x ∈ Icc 0 1 := fun x _ ↦ hgb x
  have hneg (x : E) (hx : x ∈ B) : -x ∈ B := by
    simpa only [B, mem_closedBall_zero_iff, norm_neg] using hx
  refine ⟨f, δ * ε / 4, by positivity, convexOn_convexEnvelopeOn hB hGb,
    convexEnvelopeOn_neg hneg hgn, fun x hx ↦ ⟨convexEnvelopeOn_nonneg hB hGb hx, ?_⟩, ?_⟩
  · exact (convexEnvelopeOn_le_of_mem hB hGb (mem_envelopeFiber_self hx)).trans (hgb x).2
  · intro x hx y hy hxy
    exact convexEnvelopeOn_midpoint_le_sub hε hδ hgb hmid (mem_closedBall_zero_iff.mp hx)
      (mem_closedBall_zero_iff.mp hy) hxy

/-- A summable positive mixture of the scale-wise convex functions has a positive
midpoint deficit at every positive separation scale. Adding the ambient norm
gives a well-shaped sublevel set for the gauge construction. -/
private theorem exists_convexOn_uniform_midpoint_deficit_of_no_tall_tree
    (h : ∀ ε > (0 : ℝ), ∃ n : ℕ, ∀ x : E, ¬ HasSeparatedDyadicTree ε n x) :
    let B := closedBall (0 : E) 1
    ∃ F : E → ℝ, ConvexOn ℝ B F ∧ (∀ x, F (-x) = F x) ∧ F 0 = 0 ∧
      (∀ x ∈ B, ‖x‖ ≤ F x ∧ F x ≤ 2) ∧
      ∀ ε > 0, ∃ d > 0, ∀ x ∈ B, ∀ y ∈ B, ε ≤ ‖x - y‖ →
        F ((1 / 2 : ℝ) • (x + y)) ≤ (F x + F y) / 2 - d := by
  let B := closedBall (0 : E) 1
  let e (i : ℕ) := ((i : ℝ) + 1)⁻¹
  have he (i : ℕ) : 0 < e i := by dsimp only [e]; positivity
  have he₀ : Tendsto e atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1) |>.congr
      (fun n ↦ by simp [e, Nat.cast_add])
  have hex (i : ℕ) := exists_convexOn_midpoint_deficit_of_no_tree (he i) (h (e i) (he i)).choose_spec
  choose f δ hδ hCv hNeg hBnd hD using hex
  let w (i : ℕ) := (1 / 2 : ℝ) ^ i * (1 / 2)
  have hw (i : ℕ) : 0 < w i := by dsimp only [w]; positivity
  have hwSum : Summable w := (summable_geometric_two).mul_right _
  have hwOne : ∑' i, w i = 1 := by
    dsimp only [w]
    rw [tsum_mul_right, tsum_geometric_two]
    norm_num
  let U (x : E) := ∑' i, w i * f i x
  have hSummable (x : E) (hx : x ∈ B) : Summable (fun i ↦ w i * f i x) := by
    apply hwSum.of_norm_bounded
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw i).le (hBnd i x hx).1)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hBnd i x hx).2 (hw i).le
  have hU₀ (x : E) (hx : x ∈ B) : 0 ≤ U x :=
    tsum_nonneg fun i ↦ mul_nonneg (hw i).le (hBnd i x hx).1
  have hU₁ (x : E) (hx : x ∈ B) : U x ≤ 1 := by
    rw [← hwOne]
    apply (hSummable x hx).tsum_le_tsum _ hwSum
    intro i
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hBnd i x hx).2 (hw i).le
  have hUneg (x : E) : U (-x) = U x := by simp only [U, hNeg]
  have hB : Convex ℝ B := convex_closedBall _ _
  have hUC : ConvexOn ℝ B U := by
    refine ⟨hB, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hz : a • x + b • y ∈ B := hB hx hy ha hb hab
    have haS := (hSummable x hx).mul_left a
    have hbS := (hSummable y hy).mul_left b
    rw [smul_eq_mul, smul_eq_mul]
    calc
      _ ≤ ∑' i, (a * (w i * f i x) + b * (w i * f i y)) := by
        apply (hSummable _ hz).tsum_le_tsum _ (haS.add hbS)
        intro i
        have H := hCv i |>.2 hx hy ha hb hab
        simp only [smul_eq_mul] at H
        exact (mul_le_mul_of_nonneg_left H (hw i).le).trans_eq (by ring)
      _ = _ := by rw [haS.tsum_add hbS, tsum_mul_left, tsum_mul_left]
  have hUmin (x : E) (hx : x ∈ B) : U 0 ≤ U x := by
    have hnx : -x ∈ B := by simpa only [B, mem_closedBall_zero_iff, norm_neg] using hx
    have H : U ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x)) ≤
        (1 / 2 : ℝ) • U x + (1 / 2 : ℝ) • U (-x) :=
      hUC.2 hx hnx (by norm_num) (by norm_num) (by norm_num)
    rw [← smul_add, add_neg_cancel, smul_zero, hUneg] at H
    simp only [smul_eq_mul] at H
    linarith only [H]
  let F (x : E) := ‖x‖ + (U x - U 0)
  have hFC : ConvexOn ℝ B F := by
    have hcN : ConvexOn ℝ B (norm : E → ℝ) := convexOn_norm hB
    exact hcN.add (hUC.sub (concaveOn_const _ hB))
  have h0B : (0 : E) ∈ B := by simp [B]
  refine ⟨F, hFC, fun x ↦ by simp only [F, hUneg, norm_neg], by simp [F],
    fun x hx ↦ ⟨by linarith only [hUmin x hx], ?_⟩, ?_⟩
  · have H := mem_closedBall_zero_iff.mp hx
    dsimp only [F]
    linarith only [hU₁ x hx, hU₀ 0 h0B, H]
  · intro ε hε
    obtain ⟨j, hj⟩ := (he₀.eventually (Iio_mem_nhds (half_pos hε))).exists
    have hj' : 2 * e j ≤ ε := by change e j < ε / 2 at hj; linarith
    refine ⟨w j * δ j, mul_pos (hw j) (hδ j), fun x hx y hy hxy ↦ ?_⟩
    let m := (1 / 2 : ℝ) • (x + y)
    have hm : m ∈ B := by
      dsimp only [m]
      rw [smul_add]
      exact hB hx hy (by norm_num) (by norm_num) (by norm_num)
    let gap (i : ℕ) := if i = j then w j * δ j else 0
    have hgap : Summable gap := (hasSum_ite_eq _ _).summable
    have hgapSum : ∑' i, gap i = w j * δ j := by simp [gap]
    have hSummand (i : ℕ) :
        w i * f i m + gap i ≤ (1 / 2 : ℝ) * (w i * f i x) + (1 / 2 : ℝ) * (w i * f i y) := by
      by_cases hi : i = j
      · subst i
        have H := mul_le_mul_of_nonneg_left (hD j x hx y hy (hj'.trans hxy)) (hw j).le
        simp only [gap, ite_eq_left rfl]
        linarith only [H]
      · have H : f i ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤
            (1 / 2 : ℝ) • f i x + (1 / 2 : ℝ) • f i y :=
          (hCv i).2 hx hy (by norm_num) (by norm_num) (by norm_num)
        rw [← smul_add] at H
        simp only [smul_eq_mul] at H
        have H' := mul_le_mul_of_nonneg_left H (hw i).le
        simp only [gap, ite_eq_right hi, add_zero]
        linarith only [H']
    have hL := (hSummable m hm).add hgap
    have hR₁ := (hSummable x hx).mul_left (1 / 2)
    have hR₂ := (hSummable y hy).mul_left (1 / 2)
    have HD := hL.tsum_le_tsum hSummand (hR₁.add hR₂)
    rw [(hSummable m hm).tsum_add hgap, hgapSum, hR₁.tsum_add hR₂, tsum_mul_left,
      tsum_mul_left] at HD
    change U m + w j * δ j ≤ (1 / 2 : ℝ) * U x + (1 / 2 : ℝ) * U y at HD
    have hn : ‖m‖ ≤ (‖x‖ + ‖y‖) / 2 := by
      rw [show m = (1 / 2 : ℝ) • (x + y) by rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith only [norm_add_le x y]
    change F m ≤ _
    dsimp only [F]
    linarith only [HD, hn]

end ConvexFunctions


section Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The gauge of a small sublevel set of an even convex function with positive
midpoint deficits is an equivalent uniformly convex seminorm. -/
private theorem exists_uniformlyConvexSeminorm_of_convexOn_midpoint_deficit
    {F : E → ℝ} (hC : ConvexOn ℝ (closedBall (0 : E) 1) F)
    (hneg : ∀ x, F (-x) = F x) (h0 : F 0 = 0)
    (hBnd : ∀ x ∈ closedBall (0 : E) 1, ‖x‖ ≤ F x ∧ F x ≤ 2)
    (hUC : ∀ ε > 0, ∃ d > 0, ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
      ε ≤ ‖x - y‖ → F ((1 / 2 : ℝ) • (x + y)) ≤ (F x + F y) / 2 - d) :
    ∃ N : Seminorm ℝ E, IsEquivalentNorm N ∧ IsUniformlyConvexSeminorm N := by
  let B := closedBall (0 : E) 1
  let D := closedBall (0 : E) (1 / 2)
  let U := ball (0 : E) (3 / 4)
  let K := {x ∈ D | F x ≤ (1 / 2 : ℝ)}
  have hD₁ : D ⊆ B := closedBall_subset_closedBall (by norm_num)
  have hDU : D ⊆ U := closedBall_subset_ball (by norm_num)
  have hUB : U ⊆ B := (ball_subset_ball (by norm_num)).trans ball_subset_closedBall
  have hLip : LipschitzOnWith 16 F U := by
    have H := (hC.subset ((ball_subset_closedBall : ball (0 : E) 1 ⊆ closedBall 0 1)) (convex_ball _ _)
      ).lipschitzOnWith_of_abs_le (ε := (1 / 4 : ℝ)) (M := 2) (by norm_num) (fun x hx ↦ by
        have h := hBnd x ((ball_subset_closedBall : ball (0 : E) 1 ⊆ closedBall 0 1) hx)
        rw [abs_of_nonneg ((norm_nonneg _).trans h.1)]
        exact h.2)
    convert H using 1 <;> norm_num [U, Real.toNNReal_of_nonneg]
  have hOnD : ContinuousOn F D := hLip.continuousOn.mono hDU
  have hKclosed : IsClosed K := by
    let W := {x : D | F (x : E) ≤ (1 / 2 : ℝ)}
    have hW : IsClosed W := isClosed_le (continuousOn_iff_continuous_domRestrict.mp hOnD) continuous_const
    have hh := (show IsClosed D from isClosed_closedBall).isClosedMap_subtype_val _ hW
    have he : Subtype.val '' W = K := by
      ext x
      exact ⟨fun ⟨y, hy, he⟩ ↦ he ▸ ⟨y.property, hy⟩,
        fun ⟨hx, hxF⟩ ↦ ⟨⟨x, hx⟩, hxF, rfl⟩⟩
    exact he ▸ hh
  have hKconv : Convex ℝ K := (hC.subset hD₁ (convex_closedBall _ _)).convex_le _
  have hKbal : Balanced ℝ K := (balanced_iff_neg_mem hKconv).mpr (by
    intro x hx
    refine ⟨?_, ?_⟩
    · simpa only [D, mem_closedBall_zero_iff, norm_neg] using hx.1
    · rw [hneg]
      exact hx.2)
  have hKn : K ∈ 𝓝 (0 : E) := by
    have hU : U ∈ 𝓝 (0 : E) := ball_mem_nhds _ (by norm_num)
    have hF : ContinuousAt F 0 := hLip.continuousOn.continuousAt hU
    have hsub : {x : E | F x ≤ (1 / 2 : ℝ)} ∈ 𝓝 (0 : E) :=
      hF.tendsto (Iic_mem_nhds (show F 0 < (1 / 2 : ℝ) by rw [h0]; norm_num))
    exact inter_mem (closedBall_mem_nhds _ (by norm_num)) hsub
  have hKa : Absorbent ℝ K := absorbent_nhds_zero hKn
  obtain ⟨ρ, hρ, hρK⟩ := Metric.mem_nhds_iff.mp hKn
  let N := gaugeSeminorm hKbal hKconv hKa
  have hN₁ (x : E) : ‖x‖ ≤ N x := by
    change ‖x‖ ≤ gauge K x
    simpa only [div_one] using le_gauge_of_subset_closedBall hKa zero_le_one (fun y hy ↦ hD₁ hy.1) (x := x)
  have hN₂ (x : E) : N x ≤ ρ⁻¹ * ‖x‖ :=
    (le_inv_mul_iff₀ hρ).mpr (mul_gauge_le_norm hρK)
  have hNball (x : E) : N x ≤ 1 ↔ x ∈ K := by
    change gauge K x ≤ 1 ↔ x ∈ K
    rw [gauge_le_one_iff_mem_closure hKconv hKn, hKclosed.closure_eq]
  refine ⟨N, ⟨1, ρ⁻¹, one_pos, inv_pos.mpr hρ, fun x ↦ ⟨by simpa only [one_mul] using hN₁ x, hN₂ x⟩⟩, ?_⟩
  intro ε hε
  obtain ⟨d, hd, hdec⟩ := hUC (ρ * ε) (mul_pos hρ hε)
  let δ : ℝ := min (1 / 8) (d / 32)
  let q : ℝ := 1 - δ
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hq : 0 < q := by dsimp only [q, δ]; linarith only [min_le_left (1 / 8 : ℝ) (d / 32)]
  have hq₀ : (7 / 8 : ℝ) ≤ q := by dsimp only [q, δ]; linarith only [min_le_left (1 / 8 : ℝ) (d / 32)]
  have hδd : 16 * δ ≤ d := by have H := min_le_right (1 / 8 : ℝ) (d / 32); linarith only [H, hd]
  refine ⟨δ, hδ, fun x y hx hy hxy ↦ ?_⟩
  have hxK := (hNball x).mp hx
  have hyK := (hNball y).mp hy
  have hdist : ρ * ε ≤ ‖x - y‖ :=
    (le_inv_mul_iff₀ hρ).mp (hxy.trans (hN₂ (x - y)))
  let z := (1 / 2 : ℝ) • (x + y)
  have hz : z ∈ K := by
    dsimp only [z]
    rw [smul_add]
    exact hKconv hxK hyK (by norm_num) (by norm_num) (by norm_num)
  have hFz : F z ≤ 1 / 2 - d := by
    have H := hdec x (hD₁ hxK.1) y (hD₁ hyK.1) hdist
    exact H.trans (by linarith only [hxK.2, hyK.2])
  let b := q⁻¹ • z
  have hzn : ‖z‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hz.1
  have hbU : b ∈ U := by
    change b ∈ ball (0 : E) (3 / 4)
    rw [mem_ball_zero_iff]
    change ‖q⁻¹ • z‖ < 3 / 4
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq), ← div_eq_inv_mul, div_lt_iff₀ hq]
    linarith only [hq₀, hzn]
  have hbdist : ‖b - z‖ ≤ δ := by
    have he : b - z = (δ / q) • z := by
      change q⁻¹ • z - z = (δ / q) • z
      have hcoef : q⁻¹ - 1 = δ / q := by
        apply (eq_div_iff hq.ne').mpr
        rw [sub_mul, inv_mul_cancel₀ hq.ne', one_mul]
        dsimp only [q]
        ring
      rw [← hcoef, sub_smul, one_smul]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ hq)]
    calc
      _ ≤ (δ / q) * q := mul_le_mul_of_nonneg_left (hzn.trans (by linarith only [hq₀])) (div_nonneg hδ.le hq.le)
      _ = _ := div_mul_cancel₀ _ hq.ne'
  have hFdiff := hLip.dist_le_mul b hbU z (hDU hz.1)
  have hFbd : F b ≤ 1 / 2 := by
    have hFabs : |F b - F z| ≤ (16 : ℝ) * ‖b - z‖ := by
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_ofNat] at hFdiff
      simpa only [Real.norm_eq_abs] using hFdiff
    have H := (le_abs_self _).trans (hFabs.trans (mul_le_mul_of_nonneg_left hbdist (by norm_num)))
    linarith only [H, hδd, hFz]
  have hbK : b ∈ K := ⟨mem_closedBall_zero_iff.mpr ((hBnd b (hUB hbU)).1.trans hFbd), hFbd⟩
  have hbN := (hNball b).mpr hbK
  have hzb : q • b = z := smul_inv_smul₀ hq.ne' z
  change N z ≤ q
  rw [← hzb, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hq]
  exact (mul_le_mul_of_nonneg_left hbN hq.le).trans_eq (mul_one q)

/-- Bounded heights of separated dyadic trees at every positive separation scale
give an equivalent uniformly convex seminorm. -/
theorem exists_equivalent_uniformlyConvexSeminorm_of_no_tall_separatedDyadicTree
    (h : ∀ ε > (0 : ℝ), ∃ n : ℕ, ∀ x : E, ¬ HasSeparatedDyadicTree ε n x) :
    ∃ N : Seminorm ℝ E, IsEquivalentNorm N ∧ IsUniformlyConvexSeminorm N := by
  obtain ⟨F, hC, hneg, h0, hBnd, hUC⟩ := exists_convexOn_uniform_midpoint_deficit_of_no_tall_tree h
  exact exists_uniformlyConvexSeminorm_of_convexOn_midpoint_deficit hC hneg h0 hBnd hUC

end Gauge

end CKMA
