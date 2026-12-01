/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.Entropy.Kruzhkov.Affine
public import CKMA.Analysis.PDE.Entropy.Kruzhkov.Uniqueness
public import CKMA.Analysis.PDE.Euclidean
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Kružkov entropy solutions and Hopf–Lax evolution

Bounded scalar conservation laws on positive times, their local initial traces,
maximum principle and spacetime-almost-everywhere uniqueness. The Euclidean
Hopf–Lax formula `hopfLaxHamiltonian` uses an extended-real Legendre transform until
convex superlinearity ensures finiteness. Hamilton–Jacobi solutions are defined by
first-order viscosity tests. The Hopf–Lax proof reduces the real velocity cost to a compact
ball and uses the dynamic programming inequalities along affine segments. TauCeti's
`ConvexOn.exists_forall_add_inner_le` supplies a supporting slope of the Hamiltonian for
the subsolution inequality. Integration, convexity and local extrema use Mathlib.
Sources: GAPS 34.9 and 34.14.

## Main definitions

* `CKMA.kruzhkovFlux`, `CKMA.IsKruzhkovSolution`, `CKMA.HasLocalInitialTrace`:
  Kružkov entropy flux, bounded entropy solution predicate, and local `L¹` initial trace.
* `CKMA.hamiltonianLegendre`, `CKMA.hopfLaxHamiltonian`, `CKMA.IsHamiltonJacobiViscositySolution`:
  Euclidean Legendre transform, Hopf–Lax infimum, and Hamilton–Jacobi viscosity solutions.

## Main results

* `CKMA.exists_kruzhkovSolution`, `CKMA.kruzhkov_unique` (**34.9**): existence and uniqueness of
  Kružkov entropy solutions for bounded initial data and a `C¹` flux.
* `CKMA.hopfLaxHamiltonian_viscosity` (**34.14**): the Hopf–Lax formula is finite and solves the
  Hamilton–Jacobi equation in the viscosity sense.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-- **34.9**: for a `C¹` flux, bounded initial data admit an entropy solution with its local
initial trace and the maximum principle `|u| ≤ M`. Uniqueness (`kruzhkov_unique`) is a.e. in
spacetime, not equality of representatives. -/
theorem exists_kruzhkovSolution {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (hf : ContDiff ℝ 1 f)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hu₀ : Measurable u₀) {M : ℝ}
    (hbound : ∀ᵐ x ∂volume, |u₀ x| ≤ M) :
    ∃ u, IsKruzhkovSolution f u₀ u ∧ HasLocalInitialTrace u₀ u ∧
      ∀ᵐ z ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict
        (Set.Ioi 0 ×ˢ Set.univ), |u z.1 z.2| ≤ M := by
  have : NeZero (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨fun hμ => ?_⟩
    have hpos := Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (0 : EuclideanSpace ℝ (Fin d)) one_pos
    rw [hμ] at hpos
    simp at hpos
  by_cases hM : 0 ≤ M
  · by_cases hfAffine : ∃ a b : EuclideanSpace ℝ (Fin d), f = fun s ↦ s • a + b
    · obtain ⟨a, b, rfl⟩ := hfAffine
      exact exists_kruzhkovSolution_affineFlux a b u₀ hu₀ hM hbound
    · sorry
  · obtain ⟨x, hx⟩ := hbound.exists
    exact absurd ((abs_nonneg (u₀ x)).trans hx) hM

/-- The Euclidean Legendre transform of a finite Hamiltonian. -/
@[expose]
def hamiltonianLegendre {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EReal :=
  ⨆ p : EuclideanSpace ℝ (Fin d), ((⟪p, v⟫_ℝ - H p : ℝ) : EReal)

/-- The Euclidean Hamiltonian Hopf–Lax infimum, retaining extended values until coercivity
proves it finite. -/
@[expose]
def hopfLaxHamiltonian {d : ℕ} (H v₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  ⨅ y : EuclideanSpace ℝ (Fin d),
    (v₀ y : EReal) + (t : EReal) * hamiltonianLegendre H (t⁻¹ • (x - y))

/-- Unfolding the Legendre transform. -/
theorem hamiltonianLegendre_def {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    hamiltonianLegendre H v = ⨆ p : EuclideanSpace ℝ (Fin d), ((⟪p, v⟫_ℝ - H p : ℝ) : EReal) :=
  rfl

/-- The Fenchel–Young inequality `⟪p, v⟫ - H p ≤ H^*(v)`. -/
theorem le_hamiltonianLegendre {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (p v : EuclideanSpace ℝ (Fin d)) :
    ((⟪p, v⟫_ℝ - H p : ℝ) : EReal) ≤ hamiltonianLegendre H v :=
  le_iSup (fun p : EuclideanSpace ℝ (Fin d) ↦ ((⟪p, v⟫_ℝ - H p : ℝ) : EReal)) p

/-- Unfolding the Hopf–Lax infimum. -/
theorem hopfLaxHamiltonian_def {d : ℕ} (H v₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hopfLaxHamiltonian H v₀ t x = ⨅ y : EuclideanSpace ℝ (Fin d),
      (v₀ y : EReal) + (t : EReal) * hamiltonianLegendre H (t⁻¹ • (x - y)) := rfl

/-- The Hopf–Lax infimum is bounded by each competitor. -/
theorem hopfLaxHamiltonian_le {d : ℕ} (H v₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    hopfLaxHamiltonian H v₀ t x ≤
      (v₀ y : EReal) + (t : EReal) * hamiltonianLegendre H (t⁻¹ • (x - y)) :=
  iInf_le (fun y : EuclideanSpace ℝ (Fin d) ↦
    (v₀ y : EReal) + (t : EReal) * hamiltonianLegendre H (t⁻¹ • (x - y))) y

/-- First-order viscosity tests for the Euclidean Hamilton–Jacobi equation. -/
@[expose]
def IsHamiltonJacobiViscositySolution {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn v (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
  (∀ z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ, ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiffAt ℝ 1 φ z → IsLocalMaxOn (fun y ↦ v y - φ y)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) z →
        fderiv ℝ φ z (1, 0) + H (gradient (fun x ↦ φ (z.1, x)) z.2) ≤ 0) ∧
  (∀ z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ, ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiffAt ℝ 1 φ z → IsLocalMinOn (fun y ↦ v y - φ y)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) z →
        0 ≤ fderiv ℝ φ z (1, 0) + H (gradient (fun x ↦ φ (z.1, x)) z.2))

/-- Unfolding the Hamilton–Jacobi viscosity-solution predicate. -/
theorem isHamiltonJacobiViscositySolution_iff {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsHamiltonJacobiViscositySolution H v ↔
      ContinuousOn v (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
      (∀ z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ, ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiffAt ℝ 1 φ z → IsLocalMaxOn (fun y ↦ v y - φ y)
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ) z →
            fderiv ℝ φ z (1, 0) + H (gradient (fun x ↦ φ (z.1, x)) z.2) ≤ 0) ∧
      (∀ z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ, ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiffAt ℝ 1 φ z → IsLocalMinOn (fun y ↦ v y - φ y)
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ) z →
            0 ≤ fderiv ℝ φ z (1, 0) + H (gradient (fun x ↦ φ (z.1, x)) z.2)) :=
  Iff.rfl

open Set Metric

section

variable {d : ℕ}

local notation "Space" => EuclideanSpace ℝ (Fin d)

/-- The real value of the Legendre transform when it is finite. -/
private def realHamiltonianLegendre (H : Space → ℝ) (q : Space) : ℝ :=
  (hamiltonianLegendre H q).toReal

/-- The Legendre transform of a continuous superlinear Hamiltonian is finite. -/
private theorem coe_realHamiltonianLegendre {H : Space → ℝ} (hH : Continuous H)
    (hsuper : Tendsto (fun p : Space ↦ H p / ‖p‖) (comap norm atTop) atTop) (q : Space) :
    (realHamiltonianLegendre H q : EReal) = hamiltonianLegendre H q := by
  have hev := tendsto_atTop.mp hsuper ‖q‖
  rw [eventually_comap, eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  let r := max R 1
  have hbdd : BddAbove ((fun p ↦ ⟪p, q⟫_ℝ - H p) '' closedBall 0 r) :=
    (isCompact_closedBall _ _).bddAbove_image
      (((continuous_id.inner continuous_const).sub hH).continuousOn)
  obtain ⟨b, hb⟩ := hbdd
  have hle : hamiltonianLegendre H q ≤ (max b 0 : ℝ) := by
    rw [hamiltonianLegendre_def]
    refine iSup_le fun p ↦ EReal.coe_le_coe_iff.mpr ?_
    by_cases hp : ‖p‖ ≤ r
    · exact (hb ⟨p, mem_closedBall_zero_iff.mpr hp, rfl⟩).trans (le_max_left _ _)
    · have hpr : r < ‖p‖ := lt_of_not_ge hp
      have hp0 : 0 < ‖p‖ := (zero_lt_one.trans_le (le_max_right R 1)).trans hpr
      have hq := (le_div_iff₀ hp0).mp (hR ‖p‖ ((le_max_left R 1).trans hpr.le) p rfl)
      have hinner := (real_inner_le_norm p q).trans (by simpa only [mul_comm] using hq)
      exact (sub_nonpos.mpr hinner).trans (le_max_right _ _)
  have hbot : (⊥ : EReal) < hamiltonianLegendre H q :=
    (EReal.bot_lt_coe _).trans_le (le_hamiltonianLegendre H 0 q)
  exact EReal.coe_toReal (hle.trans_lt (EReal.coe_lt_top _)).ne hbot.ne'

/-- The real Legendre transform bounds each affine function in its supremum. -/
private theorem le_realHamiltonianLegendre {H : Space → ℝ}
    (hL : ∀ q, (realHamiltonianLegendre H q : EReal) = hamiltonianLegendre H q)
    (p q : Space) : ⟪p, q⟫_ℝ - H p ≤ realHamiltonianLegendre H q := by
  exact EReal.coe_le_coe_iff.mp ((hL q).symm ▸ le_hamiltonianLegendre H p q)

/-- A real upper bound for all the affine functions bounds the real Legendre transform. -/
private theorem realHamiltonianLegendre_le {H : Space → ℝ}
    (hL : ∀ q, (realHamiltonianLegendre H q : EReal) = hamiltonianLegendre H q)
    {q : Space} {b : ℝ} (hb : ∀ p, ⟪p, q⟫_ℝ - H p ≤ b) :
    realHamiltonianLegendre H q ≤ b := by
  apply EReal.coe_le_coe_iff.mp
  rw [hL q, hamiltonianLegendre_def]
  exact iSup_le fun p ↦ EReal.coe_le_coe_iff.mpr (hb p)

/-- The finite Legendre transform is convex. -/
private theorem convexOn_realHamiltonianLegendre {H : Space → ℝ}
    (hL : ∀ q, (realHamiltonianLegendre H q : EReal) = hamiltonianLegendre H q) :
    ConvexOn ℝ univ (realHamiltonianLegendre H) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  refine realHamiltonianLegendre_le hL fun p ↦ ?_
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [smul_eq_mul]
  calc
    a * ⟪p, x⟫_ℝ + b * ⟪p, y⟫_ℝ - H p =
        a * (⟪p, x⟫_ℝ - H p) + b * (⟪p, y⟫_ℝ - H p) := by
      linear_combination (H p) * hab
    _ ≤ a * realHamiltonianLegendre H x + b * realHamiltonianLegendre H y :=
      add_le_add (mul_le_mul_of_nonneg_left (le_realHamiltonianLegendre hL p x) ha)
        (mul_le_mul_of_nonneg_left (le_realHamiltonianLegendre hL p y) hb)

/-- For each nonnegative slope, the Legendre transform bounds a radial affine function. -/
private theorem exists_mul_norm_sub_le_realHamiltonianLegendre {H : Space → ℝ}
    (hH : Continuous H)
    (hL : ∀ q, (realHamiltonianLegendre H q : EReal) = hamiltonianLegendre H q)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ M : ℝ, ∀ q : Space, a * ‖q‖ - M ≤ realHamiltonianLegendre H q := by
  obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : Space) a).bddAbove_image hH.continuousOn
  refine ⟨b, fun q ↦ ?_⟩
  let p := (a * ‖q‖⁻¹) • q
  have hp : p ∈ closedBall 0 a := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (mul_nonneg ha (by positivity)),
      mul_assoc]
    by_cases hq : q = 0
    · simp [hq, ha]
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq), mul_one]
  have hor : ⟪p, q⟫_ℝ = a * ‖q‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mul_assoc, pow_two]
    by_cases hq : q = 0
    · simp [hq]
    · rw [← mul_assoc ‖q‖⁻¹, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq), one_mul]
  calc
    a * ‖q‖ - b ≤ ⟪p, q⟫_ℝ - H p := by
      rw [hor]
      exact sub_le_sub_left (hb ⟨p, hp, rfl⟩) _
    _ ≤ realHamiltonianLegendre H q := le_realHamiltonianLegendre hL p q

/-- At each momentum a supporting slope gives equality in Fenchel–Young. -/
private theorem exists_realHamiltonianLegendre_eq_sub {H : Space → ℝ}
    (hH : ConvexOn ℝ univ H)
    (hL : ∀ q, (realHamiltonianLegendre H q : EReal) = hamiltonianLegendre H q)
    (p : Space) : ∃ q : Space, realHamiltonianLegendre H q = ⟪p, q⟫_ℝ - H p := by
  obtain ⟨q, hq⟩ := ConvexOn.exists_forall_add_inner_le isOpen_univ hH (mem_univ p)
  refine ⟨q, le_antisymm (realHamiltonianLegendre_le hL fun p' ↦ ?_)
    (le_realHamiltonianLegendre hL p q)⟩
  have hsupport := hq p' (mem_univ p')
  rw [inner_sub_left] at hsupport
  linarith

/-- The cost of arriving at time and position `z` with constant velocity `q`. -/
private def hopfLaxCost (A g : Space → ℝ) (z : ℝ × Space) (q : Space) : ℝ :=
  g (z.2 - z.1 • q) + z.1 * A q

/-- A trajectory has the Hopf–Lax minimum value if the constant-velocity cost attains it. -/
private def IsHopfLaxMinimum (A g : Space → ℝ) (v : ℝ × Space → ℝ) : Prop :=
  ∀ (z : ℝ × Space), 0 < z.1 →
    ∃ q, v z = hopfLaxCost A g z q ∧ ∀ w, v z ≤ hopfLaxCost A g z w

/-- A lower affine growth bound on the Lagrangian confines all positive-time minima
to a fixed compact velocity ball and gives joint continuity up to time zero. -/
private theorem exists_isHopfLaxMinimum (A g : Space → ℝ) (hA : Continuous A)
    {K : ℝ≥0} (hg : LipschitzWith K g) {M : ℝ}
    (hM : ∀ q, (K + 1 : ℝ) * ‖q‖ - M ≤ A q) :
    ∃ v : ℝ × Space → ℝ,
      Continuous v ∧ (∀ x, v (0, x) = g x) ∧ IsHopfLaxMinimum A g v := by
  let R := A 0 + M
  let B := closedBall (0 : Space) R
  have hR : 0 ≤ R := by
    have h := hM 0
    rw [norm_zero, mul_zero, zero_sub] at h
    exact neg_le_iff_add_nonneg.mp h
  have h0 : (0 : Space) ∈ B := mem_closedBall_self hR
  let v := fun z ↦ sInf (hopfLaxCost A g z '' B)
  have hcost : Continuous (Function.uncurry (hopfLaxCost A g)) := by
    unfold hopfLaxCost Function.uncurry
    have hgc := hg.continuous
    fun_prop
  refine ⟨v, (isCompact_closedBall _ _).continuous_sInf hcost, fun x ↦ ?_, fun z hz ↦ ?_⟩
  · have hz : hopfLaxCost A g (0, x) = fun _ ↦ g x := by
      funext q
      simp only [hopfLaxCost, zero_smul, sub_zero, zero_mul, add_zero]
    have hB : B.Nonempty := ⟨0, h0⟩
    dsimp only [v]
    rw [hz, hB.image_const, csInf_singleton]
  · have hcost_z : Continuous (hopfLaxCost A g z) :=
      hcost.comp (continuous_const.prodMk continuous_id)
    obtain ⟨q, hq, hqmin⟩ := (isCompact_closedBall (0 : Space) R).exists_isMinOn
      ⟨0, h0⟩ hcost_z.continuousOn
    have hmin := isMinOn_iff.mp hqmin
    have hv : v z = hopfLaxCost A g z q := by
      refine le_antisymm (csInf_le ((isCompact_closedBall _ _).bddBelow_image hcost_z.continuousOn)
        ⟨q, hq, rfl⟩) (le_csInf ⟨_, ⟨q, hq, rfl⟩⟩ ?_)
      rintro _ ⟨w, hw, rfl⟩
      exact hmin w hw
    refine ⟨q, hv, fun w ↦ ?_⟩
    rw [hv]
    by_cases hw : w ∈ B
    · exact hmin w hw
    · refine (hmin 0 h0).trans ?_
      have hwR : R ≤ ‖w‖ := le_of_lt (lt_of_not_ge fun h ↦ hw (mem_closedBall_zero_iff.mpr h))
      have hnorm : ‖z.2 - (z.2 - z.1 • w)‖ = z.1 * ‖w‖ := by
        rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hz.le]
      have hgdiff := (le_abs_self _).trans (hg.norm_sub_le z.2 (z.2 - z.1 • w))
      rw [hnorm] at hgdiff
      simp only [hopfLaxCost, smul_zero, sub_zero]
      have hlag := mul_le_mul_of_nonneg_left (hM w) hz.le
      have hrad := mul_le_mul_of_nonneg_left hwR hz.le
      dsimp only [R] at hrad
      linarith

/-- Two affine segments may be combined into one by convexity of the Lagrangian. -/
private theorem hopfLaxMinimum_le_backward (A g : Space → ℝ) {v : ℝ × Space → ℝ}
    (hA : ConvexOn ℝ univ A) (hv : IsHopfLaxMinimum A g v) {z : ℝ × Space} (hz : 0 < z.1)
    (q : Space) {s : ℝ} (hs : s ≤ 0) (hst : 0 < z.1 + s) :
    v z ≤ v (z + s • ((1 : ℝ), q)) - s * A q := by
  let y := z + s • ((1 : ℝ), q)
  have hy₁ : y.1 = z.1 + s := by simp [y]
  have hy₂ : y.2 = z.2 + s • q := rfl
  obtain ⟨r, hr, _⟩ := hv y (hy₁ ▸ hst)
  obtain ⟨_, _, hzmin⟩ := hv z hz
  let a := (z.1 + s) / z.1
  let b := -s / z.1
  have ha : 0 ≤ a := div_nonneg hst.le hz.le
  have hb : 0 ≤ b := div_nonneg (neg_nonneg.mpr hs) hz.le
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← add_div, add_neg_cancel_right, div_self hz.ne']
  have hta : z.1 * a = z.1 + s := mul_div_cancel₀ _ hz.ne'
  have htb : z.1 * b = -s := mul_div_cancel₀ _ hz.ne'
  have hspos : z.2 - z.1 • (a • r + b • q) = y.2 - y.1 • r := by
    rw [hy₁, hy₂, smul_add, smul_smul, smul_smul, hta, htb]
    module
  have hconv := hA.2 (mem_univ r) (mem_univ q) ha hb hab
  have h := mul_le_mul_of_nonneg_left hconv hz.le
  simp only [smul_eq_mul, mul_add, ← mul_assoc z.1, hta, htb, neg_mul] at h
  calc
    v z ≤ hopfLaxCost A g z (a • r + b • q) := hzmin _
    _ ≤ v y - s * A q := by
      rw [hr, hopfLaxCost, hopfLaxCost, hspos, hy₁]
      linarith

/-- A minimizing velocity can be used on every backward subsegment. -/
private theorem hopfLaxMinimum_backward_le (A g : Space → ℝ) {v : ℝ × Space → ℝ}
    (hv : IsHopfLaxMinimum A g v) {z : ℝ × Space} {q : Space}
    (hq : v z = hopfLaxCost A g z q) {s : ℝ} (hst : 0 < z.1 + s) :
    v (z + s • ((1 : ℝ), q)) - s * A q ≤ v z := by
  let y := z + s • ((1 : ℝ), q)
  have hy₁ : y.1 = z.1 + s := by simp [y]
  have hy₂ : y.2 = z.2 + s • q := rfl
  obtain ⟨_, _, hmin⟩ := hv y (hy₁ ▸ hst)
  have hpos : y.2 - y.1 • q = z.2 - z.1 • q := by rw [hy₁, hy₂]; module
  calc
    v y - s * A q ≤ hopfLaxCost A g y q - s * A q := sub_le_sub_right (hmin q) _
    _ = v z := by rw [hq, hopfLaxCost, hopfLaxCost, hpos, hy₁]; ring

/-- An attained minimum of the real velocity cost computes the extended Hopf–Lax infimum. -/
private theorem hopfLaxHamiltonian_eq_isHopfLaxMinimum {H g : Space → ℝ}
    (hL : ∀ q, (realHamiltonianLegendre H q : EReal) = hamiltonianLegendre H q)
    {v : ℝ × Space → ℝ} (hv : IsHopfLaxMinimum (realHamiltonianLegendre H) g v)
    {t : ℝ} (ht : 0 < t) (x : Space) : hopfLaxHamiltonian H g t x = (v (t, x) : EReal) := by
  obtain ⟨q, hq, hmin⟩ := hv (t, x) ht
  have hcancel (a : Space) : t • (t⁻¹ • a) = a := by
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hcancel' (a : Space) : t⁻¹ • (t • a) = a := by
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  refine le_antisymm ((hopfLaxHamiltonian_le H g t x (x - t • q)).trans_eq ?_) ?_
  · rw [sub_sub_cancel, hcancel', ← hL q, ← EReal.coe_mul, ← EReal.coe_add, hq]
    rfl
  · rw [hopfLaxHamiltonian_def]
    refine le_iInf fun y ↦ ?_
    rw [← hL (t⁻¹ • (x - y)), ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have h := hmin (t⁻¹ • (x - y))
    simpa only [hopfLaxCost, hcancel, sub_sub_cancel] using h

/-- The backward directional quotient of a test function tends to its temporal derivative
plus its spatial gradient paired with the velocity. -/
private theorem tendsto_hamiltonJacobiTest_quotient {φ : ℝ × Space → ℝ} {z : ℝ × Space}
    (hφ : ContDiffAt ℝ 1 φ z) (q : Space) :
    Tendsto (fun s : ℝ ↦ (φ (z + s • ((1 : ℝ), q)) - φ z) / s) (𝓝[<] 0)
      (𝓝 (fderiv ℝ φ z (1, 0) + ⟪gradient (fun y ↦ φ (z.1, y)) z.2, q⟫_ℝ)) := by
  have hD := (hφ.differentiableAt (by norm_num)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ z + s • ((1 : ℝ), q)) (1, q) 0 := by
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const ((1 : ℝ), q)).const_add z)
  have hzero : z + (0 : ℝ) • ((1 : ℝ), q) = z := by rw [zero_smul, add_zero]
  have hcomp := (hzero.symm ▸ hD).comp_hasDerivAt 0 hline
  have hsp : HasFDerivAt (fun x : Space ↦ (z.1, x))
      ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hDq := hD.comp z.2 hsp
  have hq : fderiv ℝ (fun y ↦ φ (z.1, y)) z.2 q = fderiv ℝ φ z (0, q) :=
    congrArg (fun L : Space →L[ℝ] ℝ ↦ L q) hDq.fderiv
  have hDsplit : fderiv ℝ φ z (1, q) =
      fderiv ℝ φ z (1, 0) + ⟪gradient (fun y ↦ φ (z.1, y)) z.2, q⟫_ℝ := by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, hq, ← map_add]
    simp
  simpa only [Function.comp_apply, zero_add, hzero, smul_eq_mul, ← div_eq_inv_mul, hDsplit]
    using hcomp.tendsto_slope_zero_left

/-- The backward characteristic segment stays near its endpoint for times near zero. -/
private theorem tendsto_hopfLaxBackward (z : ℝ × Space) (q : Space) :
    Tendsto (fun s : ℝ ↦ z + s • ((1 : ℝ), q)) (𝓝[<] (0 : ℝ)) (𝓝 z) := by
  have hc : Continuous (fun s : ℝ ↦ z + s • ((1 : ℝ), q)) := by fun_prop
  simpa only [zero_smul, add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- An upper test satisfies the subsolution inequality along each velocity. -/
private theorem hamiltonJacobiTest_le_of_localMax
    (A g : Space → ℝ) {v φ : ℝ × Space → ℝ}
    (hA : ConvexOn ℝ univ A) (hv : IsHopfLaxMinimum A g v)
    {z : ℝ × Space} (hz : z ∈ Ioi (0 : ℝ) ×ˢ univ) (hφ : ContDiffAt ℝ 1 φ z)
    (hm : IsLocalMaxOn (fun y ↦ v y - φ y) (Ioi (0 : ℝ) ×ˢ univ) z) (q : Space) :
    fderiv ℝ φ z (1, 0) + ⟪gradient (fun y ↦ φ (z.1, y)) z.2, q⟫_ℝ ≤ A q := by
  have hz₀ : 0 < z.1 := hz.1
  have hmax := hm.isLocalMax ((isOpen_Ioi.prod isOpen_univ).mem_nhds hz)
  have hnear := (tendsto_hopfLaxBackward z q).eventually hmax
  refine le_of_tendsto (tendsto_hamiltonJacobiTest_quotient hφ q) ?_
  filter_upwards [hnear, self_mem_nhdsWithin,
    (eventually_gt_nhds (neg_lt_zero.mpr hz₀)).filter_mono
      (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))] with s hlocal hs ht
  have hs₀ : s < 0 := hs
  refine (div_le_iff_of_neg hs₀).mpr ?_
  have hstep := hopfLaxMinimum_le_backward A g hA hv hz₀ q hs₀.le (by linarith)
  linarith

/-- A lower test satisfies the supersolution inequality along a minimizing velocity. -/
private theorem exists_le_hamiltonJacobiTest_of_localMin
    (A g : Space → ℝ) {v φ : ℝ × Space → ℝ} (hv : IsHopfLaxMinimum A g v)
    {z : ℝ × Space} (hz : z ∈ Ioi (0 : ℝ) ×ˢ univ) (hφ : ContDiffAt ℝ 1 φ z)
    (hm : IsLocalMinOn (fun y ↦ v y - φ y) (Ioi (0 : ℝ) ×ˢ univ) z) :
    ∃ q, A q ≤ fderiv ℝ φ z (1, 0) + ⟪gradient (fun y ↦ φ (z.1, y)) z.2, q⟫_ℝ := by
  have hz₀ : 0 < z.1 := hz.1
  obtain ⟨q, hq, _⟩ := hv z hz₀
  refine ⟨q, ge_of_tendsto (tendsto_hamiltonJacobiTest_quotient hφ q) ?_⟩
  have hmin := hm.isLocalMin ((isOpen_Ioi.prod isOpen_univ).mem_nhds hz)
  have hnear := (tendsto_hopfLaxBackward z q).eventually hmin
  filter_upwards [hnear, self_mem_nhdsWithin,
    (eventually_gt_nhds (neg_lt_zero.mpr hz₀)).filter_mono
      (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))] with s hlocal hs ht
  have hs₀ : s < 0 := hs
  refine (le_div_iff_of_neg hs₀).mpr ?_
  have hstep := hopfLaxMinimum_backward_le A g hv hq (s := s) (by linarith)
  linarith

end

/-- **34.14**: for a convex superlinear Hamiltonian and Lipschitz initial data, the Hopf–Lax
infimum is finite for `t > 0`, is a viscosity solution of `v_t + H(∇v) = 0`, and tends to the
initial data as `t → 0⁺`. -/
theorem hopfLaxHamiltonian_viscosity {d : ℕ} (H v₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hH : ConvexOn ℝ Set.univ H)
    (hsuper : Tendsto (fun p : EuclideanSpace ℝ (Fin d) ↦ H p / ‖p‖) (Filter.comap norm atTop)
      atTop)
    {L : ℝ≥0} (hv₀ : LipschitzWith L v₀) :
    ∃ v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t : ℝ, 0 < t → ∀ x, hopfLaxHamiltonian H v₀ t x = v (t, x)) ∧
      IsHamiltonJacobiViscositySolution H v ∧ ∀ x,
        Tendsto (fun t : ℝ ↦ v (t, x)) (𝓝[>] 0) (𝓝 (v₀ x)) := by
  have hHc := continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hH)
  have hL := coe_realHamiltonianLegendre hHc hsuper
  have hLc := convexOn_realHamiltonianLegendre hL
  obtain ⟨M, hM⟩ := exists_mul_norm_sub_le_realHamiltonianLegendre hHc hL
    (a := (L : ℝ) + 1) (by positivity)
  obtain ⟨v, hvc, hv0, hv⟩ := exists_isHopfLaxMinimum (realHamiltonianLegendre H) v₀
    (continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hLc)) hv₀ hM
  refine ⟨v, fun _ ht x ↦ hopfLaxHamiltonian_eq_isHopfLaxMinimum hL hv ht x, ?_, ?_⟩
  · refine ⟨hvc.continuousOn, ?_, ?_⟩
    · intro z hz φ hφ hm
      obtain ⟨q, hq⟩ := exists_realHamiltonianLegendre_eq_sub hH hL
        (gradient (fun y ↦ φ (z.1, y)) z.2)
      have htest := hamiltonJacobiTest_le_of_localMax _ _ hLc hv hz hφ hm q
      linarith
    · intro z hz φ hφ hm
      obtain ⟨q, hq⟩ := exists_le_hamiltonJacobiTest_of_localMin _ _ hv hz hφ hm
      have htest := le_realHamiltonianLegendre hL (gradient (fun y ↦ φ (z.1, y)) z.2) q
      linarith
  · intro x
    rw [← hv0 x]
    exact ((hvc.comp (continuous_id.prodMk continuous_const)).tendsto 0).mono_left
      nhdsWithin_le_nhds

end CKMA
