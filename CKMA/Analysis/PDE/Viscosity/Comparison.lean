/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.Viscosity.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.Analysis.Convex.Alexandrov
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Comparison for viscosity solutions with autonomous second-order part

Upper and lower quadratic convolutions have second-order expansions almost everywhere by
Alexandrov's theorem. Jensen's upper-contact argument locates a common expansion point
with arbitrarily small affine slope. The Hessian jets there are ordered, and continuity
controls the difference in the gradient variables once the Hessians have been bounded.

* `CKMA.viscosity_comparison` (**33.23**): comparison for positive zeroth order on bounded
  open domains.
-/

public section

noncomputable section

namespace CKMA

open Set Metric Filter MeasureTheory Asymptotics ContinuousLinearMap InnerProductSpace
open scoped NNReal ENNReal InnerProductSpace RealInnerProductSpace Topology

section Comparison

variable {d : ℕ}
local notation "Space" => EuclideanSpace ℝ (Fin d)
local notation "LinearJet" => Space →L[ℝ] ℝ
local notation "Endo" => Space →L[ℝ] Space

/-- The upper quadratic convolution over the compact closure of the domain. -/
private def comparisonSupConvolution (K : Set Space) (a : ℝ) (u : Space → ℝ) (x : Space) : ℝ :=
  sSup ((fun y ↦ u y - a * ‖x - y‖ ^ 2) '' K)

private lemma exists_comparisonSupConvolution_eq {K : Set Space} (hK : IsCompact K)
    (hK₀ : K.Nonempty) {u : Space → ℝ} (hu : ContinuousOn u K) (a : ℝ) (x : Space) :
    ∃ y ∈ K, comparisonSupConvolution K a u x = u y - a * ‖x - y‖ ^ 2 := by
  let f (y : Space) := u y - a * ‖x - y‖ ^ 2
  have hf : ContinuousOn f K := hu.sub ((continuous_const.mul
    ((continuous_const.sub continuous_id).norm.pow 2)).continuousOn)
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hK₀ hf
  have h : IsGreatest (f '' K) (f y) := ⟨mem_image_of_mem _ hy, fun z ⟨z', hz', he⟩ ↦
    he ▸ hmax hz'⟩
  exact ⟨y, hy, h.csSup_eq⟩

private lemma le_comparisonSupConvolution {K : Set Space} (hK : IsCompact K) {u : Space → ℝ}
    (hu : ContinuousOn u K) (a : ℝ) (x : Space) {y : Space} (hy : y ∈ K) :
    u y - a * ‖x - y‖ ^ 2 ≤ comparisonSupConvolution K a u x :=
  le_csSup ((hK.image_of_continuousOn (hu.sub
    ((continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).continuousOn))).bddAbove)
    (mem_image_of_mem _ hy)

private lemma comparisonSupConvolution_ge_self {K : Set Space} (hK : IsCompact K)
    {u : Space → ℝ} (hu : ContinuousOn u K) (a : ℝ) {x : Space} (hx : x ∈ K) :
    u x ≤ comparisonSupConvolution K a u x := by
  simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero]
    using le_comparisonSupConvolution hK hu a x hx

/-- Removing the common quadratic term writes the convolution as a supremum of affine maps. -/
private lemma convexOn_comparisonSupConvolution_add_sq {K : Set Space} (hK : IsCompact K)
    (hK₀ : K.Nonempty) {u : Space → ℝ} (hu : ContinuousOn u K) (a : ℝ) :
    ConvexOn ℝ univ (fun x ↦ comparisonSupConvolution K a u x + a * ‖x‖ ^ 2) := by
  let F (x : Space) := comparisonSupConvolution K a u x + a * ‖x‖ ^ 2
  let g (y x : Space) := u y - a * ‖y‖ ^ 2 + 2 * a * ⟪x, y⟫_ℝ
  have he (x y : Space) :
      u y - a * ‖x - y‖ ^ 2 + a * ‖x‖ ^ 2 = g y x := by
    rw [norm_sub_sq_real]
    simp only [g]
    ring
  have hle (x : Space) {y : Space} (hy : y ∈ K) : g y x ≤ F x := by
    rw [← he]
    exact add_le_add (le_comparisonSupConvolution hK hu a x hy) le_rfl
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t hs ht hst
  obtain ⟨z, hz, h⟩ := exists_comparisonSupConvolution_eq hK hK₀ hu a (s • x + t • y)
  change F (s • x + t • y) ≤ s * F x + t * F y
  have hEq : F (s • x + t • y) = g z (s • x + t • y) := by
    simp only [F, h, he]
  rw [hEq]
  calc
    _ = s * g z x + t * g z y := by
      simp only [g, inner_add_left, real_inner_smul_left]
      linear_combination -(u z - a * ‖z‖ ^ 2) * hst
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hle x hz) hs)
      (mul_le_mul_of_nonneg_left (hle y hz) ht)

private lemma continuous_comparisonSupConvolution {K : Set Space} (hK : IsCompact K)
    (hK₀ : K.Nonempty) {u : Space → ℝ} (hu : ContinuousOn u K) (a : ℝ) :
    Continuous (comparisonSupConvolution K a u) := by
  have hc := (convexOn_comparisonSupConvolution_add_sq hK hK₀ hu a).continuousOn
    (isOpen_univ : IsOpen (univ : Set Space))
  have hd : Continuous (fun x : Space ↦ comparisonSupConvolution K a u x + a * ‖x‖ ^ 2) :=
    continuousOn_univ.mp hc
  convert hd.sub ((continuous_const (y := a)).mul (continuous_norm.pow 2)) using 1
  funext x
  simp

/-- Optimizers of the quadratic convolution lie arbitrarily close to the center for sufficiently
large penalty. The same choice gives uniform approximation on the compact set. -/
private lemma exists_penalty_close_optimizers {K : Set Space} (hK : IsCompact K)
    {u v : Space → ℝ} (hu : ContinuousOn u K) (hv : ContinuousOn v K)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ g ∈ ({u, v} : Set (Space → ℝ)),
      ∀ x ∈ K, ∀ y ∈ K,
      comparisonSupConvolution K a g x = g y - a * ‖x - y‖ ^ 2 →
        dist x y < δ ∧ comparisonSupConvolution K a g x < g x + ε := by
  obtain ⟨Mu, hMu⟩ := hK.bddAbove_image hu.norm
  obtain ⟨Mv, hMv⟩ := hK.bddAbove_image hv.norm
  let M := max 1 (max Mu Mv)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBound (g : Space → ℝ) (hg : g ∈ ({u, v} : Set (Space → ℝ))) (x : Space)
      (hx : x ∈ K) : |g x| ≤ M := by
    rcases (show g = u ∨ g = v from by simpa using hg) with rfl | rfl
    · exact (hMu (mem_image_of_mem _ hx)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hMv (mem_image_of_mem _ hx)).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨δu, hδu, hU⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hu) ε hε
  obtain ⟨δv, hδv, hV⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hv) ε hε
  let ρ := min δ (min δu δv)
  have hρ : 0 < ρ := lt_min hδ (lt_min hδu hδv)
  refine ⟨(2 * M + 1) / ρ ^ 2, by positivity, ?_⟩
  intro g hg x hx y hy he
  have hc : ContinuousOn g K := by
    rcases (show g = u ∨ g = v from by simpa using hg) with rfl | rfl
    · exact hu
    · exact hv
  let a := (2 * M + 1) / ρ ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have he' : comparisonSupConvolution K a g x = g y - a * ‖x - y‖ ^ 2 := he
  have hLe := comparisonSupConvolution_ge_self hK hc a hx
  rw [he'] at hLe
  have hL : a * ‖x - y‖ ^ 2 ≤ 2 * M := by linarith [(abs_le.mp (hBound g hg x hx)).1,
    (abs_le.mp (hBound g hg y hy)).2]
  have hD : dist x y < ρ := by
    rw [dist_eq_norm]
    by_contra! h
    have hsq := pow_le_pow_left₀ hρ.le h 2
    have hBound := mul_le_mul_of_nonneg_left hsq ha.le
    have haρ : a * ρ ^ 2 = 2 * M + 1 := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨hD.trans_le (min_le_left _ _), ?_⟩
  have hClose : dist (g x) (g y) < ε := by
    rcases (show g = u ∨ g = v from by simpa using hg) with rfl | rfl
    · exact hU x hx y hy (hD.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    · exact hV x hx y hy (hD.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [Real.dist_eq] at hClose
  rw [he']
  linarith [neg_abs_le (g x - g y), mul_nonneg ha.le (sq_nonneg ‖x - y‖)]

private lemma comparisonSlope_eq_of_eventually_inner_le_sq {x p q : Space} {C : ℝ}
    (h : ∀ᶠ y in 𝓝 x, ⟪q - p, y - x⟫_ℝ - C * ‖y - x‖ ^ 2 ≤ 0) : q = p := by
  have hMax : IsLocalMax (fun y ↦ ⟪q - p, y - x⟫_ℝ - C * ‖y - x‖ ^ 2) x := by
    change ∀ᶠ y in 𝓝 x, ⟪q - p, y - x⟫_ℝ - C * ‖y - x‖ ^ 2 ≤
      ⟪q - p, x - x⟫_ℝ - C * ‖x - x‖ ^ 2
    simpa using h
  have hLin : HasFDerivAt (fun y : Space ↦ ⟪q - p, y - x⟫_ℝ) (innerSL ℝ (q - p)) x :=
    (innerSL ℝ (q - p)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
  have hSq : HasFDerivAt (fun z : Space ↦ ‖z - x‖ ^ 2) (0 : LinearJet) x := by
    have hd : HasFDerivAt (fun z : Space ↦ z - x) (ContinuousLinearMap.id ℝ Space) x :=
      (hasFDerivAt_id x).sub_const x
    simpa only [sub_self, map_zero, ContinuousLinearMap.zero_comp, nsmul_zero] using hd.norm_sq
  have hS : HasFDerivAt (fun y : Space ↦ C * ‖y - x‖ ^ 2) (0 : LinearJet) x := by
    simpa only [smul_zero] using hSq.const_mul C
  have hD : HasFDerivAt (fun y : Space ↦ ⟪q - p, y - x⟫_ℝ - C * ‖y - x‖ ^ 2)
      (innerSL ℝ (q - p)) x := by
    simpa only [sub_zero, Pi.sub_def] using hLin.sub hS
  have hEq := hMax.fderiv_eq_zero
  rw [hD.fderiv] at hEq
  have he := congrArg (fun L : LinearJet ↦ L (q - p)) hEq
  have hpq : q = p := by
    change ⟪q - p, q - p⟫_ℝ = 0 at he
    exact sub_eq_zero.mp (inner_self_eq_zero.mp he)
  exact hpq

/-- A semiconvex function has a supporting lower parabola at every interior upper contact. -/
private lemma semiconvex_lower_parabola_of_upper_contact {K : Set Space}
    {w : Space → ℝ} {C : ℝ}
    (hw : ConvexOn ℝ univ (fun x ↦ w x + C * ‖x‖ ^ 2))
    {x p : Space} (hx : x ∈ interior K)
    (hp : ∀ y ∈ K, w y ≤ w x + ⟪p, y - x⟫_ℝ) :
    ∀ y, w x + ⟪p, y - x⟫_ℝ - C * ‖y - x‖ ^ 2 ≤ w y := by
  obtain ⟨g, hG⟩ := hw.exists_forall_add_inner_le isOpen_univ (mem_univ x)
  let q := g - (2 * C) • x
  have hLow (y : Space) : w x + ⟪q, y - x⟫_ℝ - C * ‖y - x‖ ^ 2 ≤ w y := by
    have h := hG y (mem_univ y)
    have hSq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      rw [← norm_add_sq_real]
      rw [add_comm x, sub_add_cancel]
    simp only [q, inner_sub_left, real_inner_smul_left]
    rw [hSq] at h
    rw [real_inner_comm g (y - x)] at h
    linarith
  have hpq : q = p := comparisonSlope_eq_of_eventually_inner_le_sq (x := x) (C := C) (by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    rw [inner_sub_left]
    linarith [hLow y, hp y hy])
  simpa only [hpq] using hLow


/-- Jensen's upper-contact argument: among the maxima obtained by all sufficiently small
affine perturbations, one belongs to any prescribed set of full measure. -/
private lemma exists_upperContact_mem_ae_of_semiconvex
    {K S : Set Space} (hS : IsCompact S) (hSK : S ⊆ interior K)
    {w : Space → ℝ} {C τ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ)
    (hw : ConvexOn ℝ univ (fun x ↦ w x + C * ‖x‖ ^ 2))
    (hMax : ∀ p ∈ ball (0 : Space) τ,
      ∃ x ∈ S, ∀ y ∈ K, w y ≤ w x + ⟪p, y - x⟫_ℝ)
    {P : Space → Prop} (hP : ∀ᵐ x ∂(volume : Measure Space), P x) :
    ∃ x ∈ S, P x ∧ ∃ p ∈ ball (0 : Space) τ, ∀ y ∈ K, w y ≤ w x + ⟪p, y - x⟫_ℝ := by
  classical
  let T := {x : Space | x ∈ S ∧ ∃ p ∈ ball (0 : Space) τ, ∀ y ∈ K, w y ≤ w x + ⟪p, y - x⟫_ℝ}
  let slope (x : Space) : Space := if hx : x ∈ T then Classical.choose hx.2 else 0
  have hSlope {x : Space} (hx : x ∈ T) :
      slope x ∈ ball (0 : Space) τ ∧ ∀ y ∈ K, w y ≤ w x + ⟪slope x, y - x⟫_ℝ := by
    simpa only [slope, dite_eq_left hx] using Classical.choose_spec hx.2
  obtain ⟨r, hr, hR⟩ := hS.exists_cthickening_subset_open isOpen_interior hSK
  let C' : ℝ≥0 := ⟨2 * C + 2 * τ / r, by positivity⟩
  have hLip : LipschitzOnWith C' slope T := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    by_cases hxy : dist x y ≤ r
    · by_cases he : x = y
      · simp [he]
      by_cases hp : slope x = slope y
      · rw [hp, dist_self]
        exact mul_nonneg C'.coe_nonneg dist_nonneg
      have hpNorm : 0 < ‖slope x - slope y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
      let h := (dist x y / ‖slope x - slope y‖) • (slope x - slope y)
      have hh : ‖h‖ = dist x y := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg dist_nonneg hpNorm.le),
          div_mul_cancel₀ _ hpNorm.ne']
      have hKh : x + h ∈ K := interior_subset (hR (mem_cthickening_of_dist_le _ x r _ hx.1 (by
        rw [dist_eq_norm, add_sub_cancel_left, hh]
        exact hxy)))
      have hLow₁ := semiconvex_lower_parabola_of_upper_contact hw (hSK hx.1) (hSlope hx).2 (x + h)
      have hLow₂ := semiconvex_lower_parabola_of_upper_contact hw (hSK hy.1) (hSlope hy).2 x
      have hUp := (hSlope hy).2 (x + h) hKh
      rw [add_sub_cancel_left, hh] at hLow₁
      rw [← dist_eq_norm] at hLow₂
      rw [show x + h - y = (x - y) + h by abel, inner_add_right] at hUp
      have hKey : ⟪slope x - slope y, h⟫_ℝ ≤ 2 * C * dist x y ^ 2 := by
        rw [inner_sub_left]
        linarith
      have hInner : ⟪slope x - slope y, h⟫_ℝ = ‖slope x - slope y‖ * dist x y := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
      rw [hInner] at hKey
      have hDist : 0 < dist x y := dist_pos.mpr he
      have hL : ‖slope x - slope y‖ ≤ 2 * C * dist x y := by
        apply le_of_mul_le_mul_right _ hDist
        nlinarith
      rw [dist_eq_norm (slope x) (slope y)]
      exact hL.trans (mul_le_mul_of_nonneg_right (by
        change 2 * C ≤ 2 * C + 2 * τ / r
        linarith [div_nonneg (show 0 ≤ 2 * τ by positivity) hr.le]) dist_nonneg)
    · have hnx : ‖slope x‖ < τ := mem_ball_zero_iff.mp (hSlope hx).1
      have hny : ‖slope y‖ < τ := mem_ball_zero_iff.mp (hSlope hy).1
      rw [dist_eq_norm (slope x) (slope y)]
      calc
        ‖slope x - slope y‖ ≤ ‖slope x‖ + ‖slope y‖ := norm_sub_le _ _
        _ ≤ 2 * τ := by linarith
        _ = (2 * τ / r) * r := by field_simp
        _ ≤ (2 * τ / r) * dist x y :=
          mul_le_mul_of_nonneg_left (le_of_not_ge hxy) (by positivity)
        _ ≤ (C' : ℝ) * dist x y := mul_le_mul_of_nonneg_right (by
          change 2 * τ / r ≤ 2 * C + 2 * τ / r
          linarith) dist_nonneg
  have hSur : ball (0 : Space) τ ⊆ slope '' T := by
    intro p hp
    obtain ⟨x, hx, hp'⟩ := hMax p hp
    have hxT : x ∈ T := ⟨hx, p, hp, hp'⟩
    refine ⟨x, hxT, ?_⟩
    have hLow := semiconvex_lower_parabola_of_upper_contact hw (hSK hx) (hSlope hxT).2
    apply comparisonSlope_eq_of_eventually_inner_le_sq (x := x) (C := C)
    filter_upwards [mem_interior_iff_mem_nhds.mp (hSK hx)] with y hy
    rw [inner_sub_left]
    linarith [hLow y, hp' y hy]
  by_contra hn
  have hBad : T ⊆ {x | ¬P x} := by
    intro x hx hPx
    exact hn ⟨x, hx.1, hPx, hx.2⟩
  have hNull : (volume : Measure Space) T = 0 := measure_mono_null hBad (ae_iff.mp hP)
  have he := hLip.addHaar_image_eq_zero (volume : Measure Space) (volume : Measure Space) le_rfl hNull
  exact (ne_of_gt (measure_ball_pos (volume : Measure Space) 0 hτ)) (measure_mono_null hSur he)

/-- The bilinear Hessian corresponding to an endomorphism of Euclidean space. -/
private def comparisonHessian (A : Endo) : HessianJet d :=
  (innerSL ℝ : Space →L[ℝ] LinearJet).comp A

private lemma comparisonHessian_apply (A : Endo) (h k : Space) :
    comparisonHessian A h k = ⟪A h, k⟫_ℝ := rfl

/-- A second-order Taylor expansion with symmetric quadratic term. -/
private def HasSecondOrderExpansion (u : Space → ℝ) (x p : Space) (A : Endo) : Prop :=
  HasFDerivAt u (innerSL ℝ p) x ∧ A.IsSymmetric ∧
    (fun z ↦ u z - u x - ⟪p, z - x⟫_ℝ - ⟪A (z - x), z - x⟫_ℝ / 2)
      =o[𝓝 x] fun z ↦ ‖z - x‖ ^ 2

/-- Alexandrov's theorem applied to a semiconvex function shifted by a common quadratic. -/
private lemma ae_exists_comparisonExpansion (a : ℝ) {u : Space → ℝ}
    (hu : ConvexOn ℝ univ (fun x ↦ u x + a * ‖x‖ ^ 2)) :
    ∀ᵐ x ∂(volume : Measure Space), ∃ (p : Space) (A : Endo), A.IsPositive ∧
      HasSecondOrderExpansion u x p (A - (2 * a) • ContinuousLinearMap.id ℝ Space) := by
  let F (x : Space) := u x + a * ‖x‖ ^ 2
  filter_upwards [hu.ae_existsUnique_isPositive_isLittleO (μ := (volume : Measure Space))]
    with x h
  obtain ⟨hd, A, ⟨hA, ht⟩, -⟩ := h (mem_univ x)
  let p := gradient F x - (2 * a) • x
  let B := A - (2 * a) • ContinuousLinearMap.id ℝ Space
  have hCoeff : B.IsSymmetric := by
    intro v w
    change ⟪A v - (2 * a) • v, w⟫_ℝ = ⟪v, A w - (2 * a) • w⟫_ℝ
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hA.isSymmetric.apply_clm]
  refine ⟨p, A, hA, ?_, hCoeff, ?_⟩
  · have hF : HasFDerivAt F (innerSL ℝ (gradient F x)) x := hd.hasGradientAt.hasFDerivAt
    have hQ := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul a
    have he : (fun z : Space ↦ F z - a * ‖z‖ ^ 2) = u := by funext z; simp [F]
    have hP : (innerSL ℝ (gradient F x)) - a • (2 • innerSL ℝ x) = innerSL ℝ p := by
      simp only [p, map_sub, map_smul, two_nsmul, smul_add, ← add_smul]
      congr 2
      ring
    have H := hF.sub hQ
    rw [← hP]
    simpa only [Pi.sub_def, he] using H
  · change (fun z ↦ F z - F x - ⟪gradient F x, z - x⟫_ℝ - ⟪A (z - x), z - x⟫_ℝ / 2)
      =o[𝓝 x] fun z ↦ ‖z - x‖ ^ 2 at ht
    convert ht using 1
    funext y
    have hSq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      rw [← norm_add_sq_real, add_comm x, sub_add_cancel]
    change u y - u x - ⟪p, y - x⟫_ℝ - ⟪B (y - x), y - x⟫_ℝ / 2 =
      F y - F x - ⟪gradient F x, y - x⟫_ℝ - ⟪A (y - x), y - x⟫_ℝ / 2
    have hQ : ⟪B (y - x), y - x⟫_ℝ = ⟪A (y - x), y - x⟫_ℝ - (2 * a) * ‖y - x‖ ^ 2 := by
      change ⟪A (y - x) - (2 * a) • (y - x), y - x⟫_ℝ = _
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hF : F y - F x = u y + a * ‖y‖ ^ 2 - (u x + a * ‖x‖ ^ 2) := rfl
    rw [hQ, hF, hSq]
    simp only [p, inner_sub_left, real_inner_smul_left]
    ring

private def comparisonPolynomial (r : ℝ) (x p : Space) (A : Endo) (z : Space) : ℝ :=
  r + ⟪p, z - x⟫_ℝ + ⟪A (z - x), z - x⟫_ℝ / 2

private lemma contDiff_comparisonPolynomial (r : ℝ) (x p : Space) (A : Endo) :
    ContDiff ℝ 2 (comparisonPolynomial r x p A) := by
  have h := contDiff_id.sub (contDiff_const (c := x) : ContDiff ℝ 2 (fun _ : Space ↦ x))
  exact (contDiff_const.add ((innerSL ℝ p).contDiff.comp h)).add
    (((A.contDiff.comp h).inner ℝ h).div_const 2)

private lemma fderiv_comparisonPolynomial {r : ℝ} {x p z : Space} {A : Endo}
    (hA : A.IsSymmetric) :
    fderiv ℝ (comparisonPolynomial r x p A) z =
      innerSL ℝ p + comparisonHessian A (z - x) := by
  have hId : HasFDerivAt (fun y : Space ↦ y - x) (ContinuousLinearMap.id ℝ Space) z :=
    (hasFDerivAt_id z).sub_const x
  have hLin : HasFDerivAt (fun y : Space ↦ ⟪p, y - x⟫_ℝ) (innerSL ℝ p) z :=
    (innerSL ℝ p).hasFDerivAt.comp z hId
  have hA' : HasFDerivAt (fun y ↦ A (y - x)) A z := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using
      A.hasFDerivAt.comp z hId
  have hQuad := (hA'.inner ℝ hId).const_mul ((2 : ℝ)⁻¹)
  have h := ((hasFDerivAt_const (𝕜 := ℝ) r z).add hLin).add hQuad
  have he : HasFDerivAt (comparisonPolynomial r x p A)
      (innerSL ℝ p + comparisonHessian A (z - x)) z := by
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    · ext v
      simp only [add_apply, zero_add, smul_apply, ContinuousLinearMap.comp_apply, comparisonHessian_apply]
      change ⟪p, v⟫_ℝ + (2 : ℝ)⁻¹ * (⟪A (z - x), v⟫_ℝ + ⟪A v, z - x⟫_ℝ) =
        ⟪p, v⟫_ℝ + ⟪A (z - x), v⟫_ℝ
      rw [hA.apply_clm v (z - x), real_inner_comm (A (z - x)) v]
      ring
    · simp [comparisonPolynomial, div_eq_mul_inv, mul_comm]
  exact he.fderiv

private lemma fderiv_fderiv_comparisonPolynomial {r : ℝ} {x p z : Space} {A : Endo}
    (hA : A.IsSymmetric) :
    fderiv ℝ (fderiv ℝ (comparisonPolynomial r x p A)) z = comparisonHessian A := by
  have he : fderiv ℝ (comparisonPolynomial r x p A) =
      fun y ↦ innerSL ℝ p + comparisonHessian A (y - x) :=
    funext fun _ ↦ fderiv_comparisonPolynomial hA
  rw [he]
  have hz : HasFDerivAt (fun y : Space ↦ y - x) (ContinuousLinearMap.id ℝ Space) z :=
    (hasFDerivAt_id z).sub_const x
  have h := (comparisonHessian A).hasFDerivAt.comp z hz
  have hd : HasFDerivAt (fun y ↦ innerSL ℝ p + comparisonHessian A (y - x))
      (comparisonHessian A) z := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using h.const_add (innerSL ℝ p)
  exact hd.fderiv

/-- A quadratic test shifted to a maximizing point of the convolution yields the viscosity
inequality at the Alexandrov jet. -/
private lemma comparison_viscosity_of_supConvolution_expansion
    {Ω K : Set Space} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (hK : IsCompact K)
    {G : Space → ℝ → LinearJet → HessianJet d → ℝ}
    {u : Space → ℝ} (hu : ContinuousOn u K) (hus : IsViscositySubsolution G Ω u)
    {a : ℝ} {x y p : Space} {A : Endo} (hy : y ∈ Ω)
    (hG : Continuous (G y (u y) (innerSL ℝ p)))
    (hEq : comparisonSupConvolution K a u x = u y - a * ‖x - y‖ ^ 2)
    (hExp : HasSecondOrderExpansion (comparisonSupConvolution K a u) x p A) :
    G y (u y) (innerSL ℝ p) (comparisonHessian A) ≤ 0 := by
  let U := comparisonSupConvolution K a u
  let B (δ : ℝ) : Endo := A + (2 * δ) • ContinuousLinearMap.id ℝ Space
  have hSymm (δ : ℝ) : (B δ).IsSymmetric := by
    intro s t
    change ⟪A s + (2 * δ) • s, t⟫_ℝ = ⟪s, A t + (2 * δ) • t⟫_ℝ
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [hExp.2.1.apply_clm]
  have hδ (δ : ℝ) (hδ : 0 < δ) :
      G y (u y) (innerSL ℝ p) (comparisonHessian (B δ)) ≤ 0 := by
    let ψ := comparisonPolynomial (u y) y p (B δ)
    have hTouch : IsLocalMaxOn (fun z ↦ u z - ψ z) Ω y := by
      have hShift : Tendsto (fun z : Space ↦ z - y + x) (𝓝 y) (𝓝 x) := by
        have h : Continuous (fun z : Space ↦ z - y + x) :=
          (continuous_id.sub continuous_const).add continuous_const
        simpa only [sub_self, zero_add] using h.tendsto y
      have he := hShift.eventually ((Asymptotics.isLittleO_iff.mp hExp.2.2) hδ)
      change ∀ᶠ z in 𝓝[Ω] y, u z - ψ z ≤ u y - ψ y
      rw [hΩ.nhdsWithin_eq hy]
      filter_upwards [he, hΩ.mem_nhds hy] with z hz hzΩ
      have hSub : z - y + x - x = z - y := add_sub_cancel_right _ _
      change ‖U (z - y + x) - U x - ⟪p, z - y + x - x⟫_ℝ -
        ⟪A (z - y + x - x), z - y + x - x⟫_ℝ / 2‖ ≤ δ * ‖‖z - y + x - x‖ ^ 2‖ at hz
      rw [hSub, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)] at hz
      have hBound := le_comparisonSupConvolution hK hu a (z - y + x) (hΩK hzΩ)
      rw [show z - y + x - z = x - y by abel] at hBound
      have hVal : u y - ψ y = 0 := by simp [ψ, comparisonPolynomial]
      rw [hVal]
      unfold ψ comparisonPolynomial
      simp only [B, add_apply, smul_apply, id_apply, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      have hE : U x = u y - a * ‖x - y‖ ^ 2 := hEq
      linarith [le_abs_self (U (z - y + x) - U x - ⟪p, z - y⟫_ℝ - ⟪A (z - y), z - y⟫_ℝ / 2)]
    have h := hus.2 y hy ψ (contDiff_comparisonPolynomial _ _ _ _).contDiffAt hTouch
    rw [show ψ = comparisonPolynomial (u y) y p (B δ) from rfl, fderiv_comparisonPolynomial (hSymm δ),
      fderiv_fderiv_comparisonPolynomial (hSymm δ), sub_self, map_zero, add_zero] at h
    exact h
  have hCont : Continuous (fun δ ↦ G y (u y) (innerSL ℝ p) (comparisonHessian (B δ))) := by
    have hCLM : Continuous (fun T : Endo ↦ comparisonHessian T) :=
      ((innerSL ℝ : Space →L[ℝ] LinearJet).postcomp Space).continuous
    exact hG.comp (hCLM.comp (continuous_const.add
      ((continuous_const.mul continuous_id).smul continuous_const)))
  have ht := (hCont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
  have he := le_of_tendsto ht (eventually_nhdsWithin_of_forall (fun δ h ↦ hδ δ h))
  have hB : B 0 = A := by
    apply ContinuousLinearMap.ext
    intro v
    change A v + (2 * (0 : ℝ)) • v = A v
    rw [mul_zero, zero_smul, add_zero]
  change G y (u y) (innerSL ℝ p) (comparisonHessian (B 0)) ≤ 0 at he
  rwa [hB] at he

/-- At an affine upper contact, the gradients sum to the slope and the Hessians sum to a
nonpositive form. -/
private lemma comparisonExpansion_contact_order {u v : Space → ℝ} {x p q s : Space} {A B : Endo}
    (hu : HasSecondOrderExpansion u x p A) (hv : HasSecondOrderExpansion v x q B)
    (hs : ∀ᶠ y in 𝓝 x, u y + v y ≤ u x + v x + ⟪s, y - x⟫_ℝ) :
    p + q = s ∧ ∀ h : Space, ⟪A h, h⟫_ℝ + ⟪B h, h⟫_ℝ ≤ 0 := by
  have hMax : IsLocalMax (fun y ↦ u y + v y - ⟪s, y - x⟫_ℝ) x := by
    filter_upwards [hs] with y hy
    simp only [sub_self, inner_zero_right, sub_zero]
    linarith
  have hLin : HasFDerivAt (fun y : Space ↦ ⟪s, y - x⟫_ℝ) (innerSL ℝ s) x :=
    (innerSL ℝ s).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
  have hD : HasFDerivAt (fun y ↦ u y + v y - ⟪s, y - x⟫_ℝ) (innerSL ℝ (p + q - s)) x := by
    simpa only [Pi.add_def, Pi.sub_def, map_add, map_sub] using (hu.1.add hv.1).sub hLin
  have hZ := hMax.fderiv_eq_zero
  rw [hD.fderiv, ← (innerSL ℝ).map_zero] at hZ
  have hs' : p + q = s := sub_eq_zero.mp (innerSL_inj.mp hZ)
  refine ⟨hs', fun h ↦ ?_⟩
  have he (ε : ℝ) (hε : 0 < ε) : ⟪A h, h⟫_ℝ + ⟪B h, h⟫_ℝ ≤ 4 * ε * ‖h‖ ^ 2 := by
    have huε := Asymptotics.isLittleO_iff.mp hu.2.2 hε
    have hvε := Asymptotics.isLittleO_iff.mp hv.2.2 hε
    have hApprox : ∀ᶠ y in 𝓝 x, ⟪A (y - x), y - x⟫_ℝ + ⟪B (y - x), y - x⟫_ℝ
        ≤ 4 * ε * ‖y - x‖ ^ 2 := by
      filter_upwards [huε, hvε, hs] with y hyu hyv hy
      change ‖u y - u x - ⟪p, y - x⟫_ℝ - ⟪A (y - x), y - x⟫_ℝ / 2‖ ≤
        ε * ‖‖y - x‖ ^ 2‖ at hyu
      change ‖v y - v x - ⟪q, y - x⟫_ℝ - ⟪B (y - x), y - x⟫_ℝ / 2‖ ≤
        ε * ‖‖y - x‖ ^ 2‖ at hyv
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)] at hyu hyv
      rw [← hs', inner_add_left] at hy
      linarith [neg_abs_le (u y - u x - ⟪p, y - x⟫_ℝ - ⟪A (y - x), y - x⟫_ℝ / 2),
        neg_abs_le (v y - v x - ⟪q, y - x⟫_ℝ - ⟪B (y - x), y - x⟫_ℝ / 2)]
    have hPath : Tendsto (fun t : ℝ ↦ x + t • h) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have hC : Continuous (fun t : ℝ ↦ x + t • h) := continuous_const.add (continuous_id.smul continuous_const)
      simpa only [zero_smul, add_zero] using (hC.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
    have hT := (hPath.eventually hApprox).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))
    obtain ⟨t, hL, ht⟩ := hT.exists
    have ht' : 0 < t := ht
    change ⟪A (x + t • h - x), x + t • h - x⟫_ℝ + ⟪B (x + t • h - x), x + t • h - x⟫_ℝ
      ≤ 4 * ε * ‖x + t • h - x‖ ^ 2 at hL
    simp only [add_sub_cancel_left, map_smul, real_inner_smul_left, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht'] at hL
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht')
    nlinarith
  have hT : Tendsto (fun ε : ℝ ↦ 4 * ε * ‖h‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hC : Continuous (fun ε : ℝ ↦ 4 * ε * ‖h‖ ^ 2) :=
      (continuous_const.mul continuous_id).mul continuous_const
    simpa only [mul_zero, zero_mul] using
      (hC.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
  exact ge_of_tendsto hT (eventually_nhdsWithin_of_forall (fun ε hε ↦ he ε hε))

private lemma norm_le_of_positive_of_quadratics {A : Endo} (hA : A.IsPositive) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x : Space, ⟪A x, x⟫_ℝ ≤ C * ‖x‖ ^ 2) : ‖A‖ ≤ C := by
  rw [A.norm_eq_iSup_rayleighQuotient hA.isSymmetric]
  apply ciSup_le
  intro x
  change |⟪A x, x⟫_ℝ / ‖x‖ ^ 2| ≤ C
  rw [abs_of_nonneg (div_nonneg (hA.inner_nonneg_left x) (sq_nonneg _))]
  by_cases hx : x = 0
  · simpa [hx] using hC
  · exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).2 (h x)

/-- A convolution optimizer gives the gradient by differentiating its touching parabola. -/
private lemma comparisonGradient_eq_of_optimizer {K : Set Space} (hK : IsCompact K)
    {u : Space → ℝ} (hu : ContinuousOn u K) {a : ℝ} {x y p : Space} {A : Endo} (hy : y ∈ K)
    (hEq : comparisonSupConvolution K a u x = u y - a * ‖x - y‖ ^ 2)
    (hExp : HasSecondOrderExpansion (comparisonSupConvolution K a u) x p A) :
    p = -(2 * a) • (x - y) := by
  let ψ (z : Space) := u y - a * ‖z - y‖ ^ 2
  have hZ : IsLocalMin (fun z ↦ comparisonSupConvolution K a u z - ψ z) x := by
    apply Filter.Eventually.of_forall
    intro z
    have h := le_comparisonSupConvolution hK hu a z hy
    change comparisonSupConvolution K a u x - ψ x ≤ comparisonSupConvolution K a u z - ψ z
    rw [hEq, show ψ x = u y - a * ‖x - y‖ ^ 2 from rfl, sub_self]
    exact sub_nonneg.mpr h
  have hId : HasFDerivAt (fun z : Space ↦ z - y) (ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id x).sub_const y
  have hψ : HasFDerivAt ψ (innerSL ℝ (-(2 * a) • (x - y))) x := by
    have hd := (hasFDerivAt_const (𝕜 := ℝ) (u y) x).sub (hId.norm_sq.const_mul a)
    have hD₁ : (0 : LinearJet) - a • (2 • (innerSL ℝ (x - y)).comp (ContinuousLinearMap.id ℝ Space)) =
        innerSL ℝ (-(2 * a) • (x - y)) := by
      rw [map_smul (innerSL ℝ)]
      simp only [zero_sub, ContinuousLinearMap.comp_id, two_nsmul, smul_add, ← add_smul, neg_smul]
      congr 2
      ring
    exact (hd.congr_fderiv hD₁).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  have hd := hExp.1.sub hψ
  have h := hZ.fderiv_eq_zero
  change fderiv ℝ (comparisonSupConvolution K a u - ψ) x = 0 at h
  rw [hd.fderiv, sub_eq_zero] at h
  exact innerSL_inj.mp h

private lemma isViscositySubsolution_neg_of_supersolution {Ω : Set Space}
    {G : Space → ℝ → LinearJet → HessianJet d → ℝ} {v : Space → ℝ}
    (hv : IsViscositySupersolution G Ω v) :
    IsViscositySubsolution (fun x r p X ↦ -G x (-r) (-p) (-X)) Ω (fun x ↦ -v x) := by
  refine ⟨hv.1.neg, ?_⟩
  intro x hx φ hφ hMax
  have hMin : IsLocalMinOn (fun y ↦ v y - -φ y) Ω x := by
    filter_upwards [hMax] with y hy
    change -v y - φ y ≤ -v x - φ x at hy
    change v x - -φ x ≤ v y - -φ y
    linarith
  have h := hv.2 x hx (fun y ↦ -φ y) hφ.neg hMin
  have hF : fderiv ℝ (fun y ↦ -φ y) = -fderiv ℝ φ :=
    funext fun _ ↦ fderiv_neg
  rw [hF, fderiv_neg] at h
  simpa only [neg_neg, Pi.neg_apply] using (neg_nonpos.mpr h)

/-- **33.23**: comparison for positive zeroth order and an autonomous degenerate elliptic part. -/
theorem viscosity_comparison {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {γ : ℝ} (hγ : 0 < γ)
    (G₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → HessianJet d → ℝ)
    (hGc : Continuous (fun z : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × HessianJet d ↦ G₀ z.1 z.2))
    (hGe : IsDegenerateElliptic (fun _ _ p X ↦ G₀ p X))
    (f u v : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContinuousOn f (closure Ω))
    (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (hus : IsViscositySubsolution (fun x r p X ↦ γ * r + G₀ p X - f x) Ω u)
    (hvs : IsViscositySupersolution (fun x r p X ↦ γ * r + G₀ p X - f x) Ω v)
    (hboundary : ∀ x ∈ frontier Ω, u x ≤ v x) : ∀ x ∈ Ω, u x ≤ v x := by
  intro x₀ hx₀
  by_contra! hGap
  let m := u x₀ - v x₀
  have hm : 0 < m := sub_pos.mpr hGap
  let K := closure Ω
  have hΩK : Ω ⊆ K := subset_closure
  have hx₀K := hΩK hx₀
  have hK : IsCompact K := hΩb.isCompact_closure
  have hK₀ : K.Nonempty := ⟨x₀, hx₀K⟩
  let S := {x ∈ K | m / 4 ≤ u x - v x}
  have hS : IsCompact S := hK.of_isClosed_subset (isClosed_closure.isClosed_le
    continuousOn_const (hu.sub hv)) (fun _ h ↦ h.1)
  have hSΩ : S ⊆ Ω := by
    intro x hx
    by_contra hxo
    have hfr : x ∈ frontier Ω := ⟨hx.1, by simpa [hΩ.interior_eq] using hxo⟩
    linarith [hboundary x hfr, hx.2]
  obtain ⟨ρ, hρ, hρS⟩ := hS.exists_cthickening_subset_open hΩ hSΩ
  obtain ⟨ρf, hρf, hFU⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf) (γ * m / 8) (by positivity)
  let δ := min ρ (ρf / 2)
  have hδ : 0 < δ := lt_min hρ (half_pos hρf)
  obtain ⟨a, ha, hActive⟩ := exists_penalty_close_optimizers hK hu hv.neg hδ (show 0 < m / 8 by positivity)
  let U := comparisonSupConvolution K a u
  let W := comparisonSupConvolution K a (fun x ↦ -v x)
  let w := fun x ↦ U x + W x
  have hUconv := convexOn_comparisonSupConvolution_add_sq hK hK₀ hu a
  have hWconv := convexOn_comparisonSupConvolution_add_sq hK hK₀ hv.neg a
  have hwconv : ConvexOn ℝ univ (fun x ↦ w x + (2 * a) * ‖x‖ ^ 2) := by
    convert hUconv.add hWconv using 1
    funext x
    change U x + W x + (2 * a) * ‖x‖ ^ 2 = (U x + a * ‖x‖ ^ 2) + (W x + a * ‖x‖ ^ 2)
    ring
  have hw : Continuous w := (continuous_comparisonSupConvolution hK hK₀ hu a).add
    (continuous_comparisonSupConvolution hK hK₀ hv.neg a)
  have hw₀ : m ≤ w x₀ := by
    have h := comparisonSupConvolution_ge_self hK hu a hx₀K
    have h' := comparisonSupConvolution_ge_self hK hv.neg a hx₀K
    change u x₀ ≤ U x₀ at h
    change -v x₀ ≤ W x₀ at h'
    change u x₀ - v x₀ ≤ U x₀ + W x₀
    linarith
  have hwUpper (x : Space) (hx : x ∈ K) : w x < u x - v x + m / 4 := by
    obtain ⟨y, hy, he⟩ := exists_comparisonSupConvolution_eq hK hK₀ hu a x
    obtain ⟨z, hz, hz'⟩ := exists_comparisonSupConvolution_eq hK hK₀ hv.neg a x
    have hU : U x < u x + m / 8 := (hActive u (by simp) x hx y hy he).2
    have hV : W x < -v x + m / 8 := (hActive (-v) (by simp) x hx z hz hz').2
    change U x + W x < _
    linarith
  obtain ⟨D, hD₁, hD⟩ := (Metric.isBounded_iff_exists_ge 1).mp hK.isBounded
  have hD₀ : 0 ≤ D := zero_le_one.trans hD₁
  let N := max (2 * a * D) (6 * a)
  let T := closedBall (0 : Space × Endo) N
  have hNegHess : Continuous (fun X : HessianJet d ↦ -X) := by
    let h : IsTopologicalAddGroup (HessianJet d) := inferInstance
    exact h.toContinuousNeg.continuous_neg
  let G (z : Space × Endo) := G₀ (innerSL ℝ z.1) (-comparisonHessian z.2)
  have hT : IsCompact T := isCompact_closedBall _ _
  have hGcT : Continuous G := by
    have hJ : Continuous (fun Y : Endo ↦ comparisonHessian Y) :=
      ((innerSL ℝ : Space →L[ℝ] LinearJet).postcomp Space).continuous
    exact hGc.comp (((innerSL ℝ : Space →L[ℝ] LinearJet).continuous.comp continuous_fst).prodMk
      (hNegHess.comp (hJ.comp continuous_snd)))
  obtain ⟨ρG, hρG, hGU⟩ := Metric.uniformContinuousOn_iff.mp
    (hT.uniformContinuousOn_of_continuous hGcT.continuousOn)
    (γ * m / 8) (by positivity)
  let τ := min ρG (m / (4 * (D + 1)))
  have hτ : 0 < τ := lt_min hρG (by positivity)
  have hSlopeMax (s : Space) (hs : s ∈ ball 0 τ) :
      ∃ x ∈ S, ∀ y ∈ K, w y ≤ w x + ⟪s, y - x⟫_ℝ := by
    let ψ (y : Space) := w y - ⟪s, y⟫_ℝ
    have hψ : Continuous ψ := hw.sub (innerSL ℝ s).continuous
    obtain ⟨x, hx, hM⟩ := hK.exists_isMaxOn hK₀ hψ.continuousOn
    have hProp (y : Space) (hy : y ∈ K) : w y ≤ w x + ⟪s, y - x⟫_ℝ := by
      have h := hM hy
      change w y - ⟪s, y⟫_ℝ ≤ w x - ⟪s, x⟫_ℝ at h
      rw [inner_sub_right]
      linarith
    have hsN := mem_ball_zero_iff.mp hs
    have hI : ⟪s, x₀ - x⟫_ℝ ≤ m / 4 := by
      have hN : ‖x₀ - x‖ ≤ D := (dist_eq_norm x₀ x) ▸ hD hx₀K hx
      have hsB : ‖s‖ ≤ m / (4 * (D + 1)) := hsN.le.trans (min_le_right _ _)
      calc
        _ ≤ ‖s‖ * ‖x₀ - x‖ := real_inner_le_norm _ _
        _ ≤ (m / (4 * (D + 1))) * D := mul_le_mul hsB hN (norm_nonneg _) (by positivity)
        _ ≤ m / 4 := by
          have hd : 0 < 4 * (D + 1) := by positivity
          rw [div_mul_eq_mul_div, div_le_iff₀ hd]
          nlinarith
    have hxL : 3 * m / 4 ≤ w x := by linarith [hProp x₀ hx₀K]
    exact ⟨x, ⟨hx, by linarith [hwUpper x hx]⟩, hProp⟩
  have hSK : S ⊆ interior K := hSΩ.trans (by
    rw [← hΩ.interior_eq]
    exact interior_mono subset_closure)
  have hJet := (ae_exists_comparisonExpansion a hUconv).and (ae_exists_comparisonExpansion a hWconv)
  obtain ⟨x, hxS, ⟨⟨p, A, hA, hAX⟩, ⟨q, B, hB, hBY⟩⟩, s, hs, hUpper⟩ :=
    exists_upperContact_mem_ae_of_semiconvex hS hSK (by positivity) hτ hwconv hSlopeMax hJet
  have hxK : x ∈ K := hxS.1
  have hxL : 3 * m / 4 ≤ w x := by
    have hsN : ‖s‖ ≤ m / (4 * (D + 1)) :=
      (mem_ball_zero_iff.mp hs).le.trans (min_le_right _ _)
    have hN : ‖x₀ - x‖ ≤ D := (dist_eq_norm x₀ x) ▸ hD hx₀K hxK
    have hI := (real_inner_le_norm s (x₀ - x)).trans (mul_le_mul hsN hN (norm_nonneg _) (by positivity))
    have hD' : 0 < 4 * (D + 1) := by positivity
    have hB : m / (4 * (D + 1)) * D ≤ m / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hD']
      nlinarith
    linarith [hUpper x₀ hx₀K, hI.trans hB]
  let X := A - (2 * a) • ContinuousLinearMap.id ℝ Space
  let Y := B - (2 * a) • ContinuousLinearMap.id ℝ Space
  have hX : HasSecondOrderExpansion U x p X := hAX
  have hY : HasSecondOrderExpansion W x q Y := hBY
  obtain ⟨hsEq, hXY⟩ := comparisonExpansion_contact_order hX hY
    (by filter_upwards [mem_interior_iff_mem_nhds.mp (hSK hxS)] with y hy using hUpper y hy)
  have hEll : G₀ (innerSL ℝ p) (-comparisonHessian Y) ≤ G₀ (innerSL ℝ p) (comparisonHessian X) := by
    apply hGe x 0 (innerSL ℝ p)
    intro z
    change -⟪Y z, z⟫_ℝ - ⟪X z, z⟫_ℝ ≥ 0
    linarith [hXY z]
  have hBn : ‖B‖ ≤ 4 * a := norm_le_of_positive_of_quadratics hB (by positivity) (fun z ↦ by
    have h := hXY z
    change ⟪A z - (2 * a) • z, z⟫_ℝ + ⟪B z - (2 * a) • z, z⟫_ℝ ≤ 0 at h
    simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    linarith [hA.inner_nonneg_left z])
  have hYn : ‖Y‖ ≤ 6 * a := by
    calc
      _ ≤ ‖B‖ + ‖(2 * a) • ContinuousLinearMap.id ℝ Space‖ := norm_sub_le _ _
      _ ≤ 4 * a + 2 * a := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * a)]
        exact add_le_add hBn (mul_le_of_le_one_right (by positivity) norm_id_le)
      _ = _ := by ring
  obtain ⟨y, hy, hyEq⟩ := exists_comparisonSupConvolution_eq hK hK₀ hu a x
  obtain ⟨z, hz, hzEq⟩ := exists_comparisonSupConvolution_eq hK hK₀ hv.neg a x
  have hyD : dist x y < δ := (hActive u (by simp) x hxK y hy hyEq).1
  have hzD : dist x z < δ := (hActive (-v) (by simp) x hxK z hz hzEq).1
  have hyΩ : y ∈ Ω := hρS (mem_cthickening_of_dist_le _ x ρ _ hxS (by
    rw [dist_comm]; exact hyD.le.trans (min_le_left _ _)))
  have hzΩ : z ∈ Ω := hρS (mem_cthickening_of_dist_le _ x ρ _ hxS (by
    rw [dist_comm]; exact hzD.le.trans (min_le_left _ _)))
  have hpNorm : ‖p‖ ≤ 2 * a * D := by
    rw [comparisonGradient_eq_of_optimizer hK hu hy hyEq hX,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (show 0 ≤ 2 * a by positivity), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hD hxK hy) (by positivity)
  have hqNorm : ‖-q‖ ≤ 2 * a * D := by
    rw [norm_neg, comparisonGradient_eq_of_optimizer hK hv.neg hz hzEq hY,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (show 0 ≤ 2 * a by positivity), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hD hxK hz) (by positivity)
  have hDistG : dist (p, Y) (-q, Y) < ρG := by
    rw [Prod.dist_eq, dist_self Y, max_eq_left dist_nonneg, dist_eq_norm, sub_neg_eq_add, hsEq]
    exact (mem_ball_zero_iff.mp hs).trans_le (min_le_left _ _)
  have hGDiff := hGU (p, Y)
    (mem_closedBall_zero_iff.mpr (max_le (hpNorm.trans (le_max_left _ _)) (hYn.trans (le_max_right _ _))))
    (-q, Y)
    (mem_closedBall_zero_iff.mpr (max_le (hqNorm.trans (le_max_left _ _)) (hYn.trans (le_max_right _ _))))
    hDistG
  have hGDiff' : dist (G₀ (innerSL ℝ p) (-comparisonHessian Y)) (G₀ (-(innerSL ℝ q)) (-comparisonHessian Y)) <
      γ * m / 8 := by
    simpa only [G, map_neg] using hGDiff
  have hyz : dist y z < ρf := by
    have h := dist_triangle y x z
    rw [dist_comm y x] at h
    have hδf : δ ≤ ρf / 2 := min_le_right _ _
    linarith
  have hFDiff := hFU y hy z hz hyz
  have hNeg := isViscositySubsolution_neg_of_supersolution hvs
  have hUy := comparison_viscosity_of_supConvolution_expansion hΩ hΩK hK hu hus hyΩ
    ((continuous_const.add (hGc.comp (continuous_const.prodMk continuous_id))).sub continuous_const) hyEq hX
  have hWz := comparison_viscosity_of_supConvolution_expansion hΩ hΩK hK hv.neg hNeg hzΩ
    (((continuous_const.add (hGc.comp (continuous_const.prodMk hNegHess))).sub continuous_const).neg) hzEq hY
  have hUle : U x ≤ u y := by
    change U x = u y - a * ‖x - y‖ ^ 2 at hyEq
    rw [hyEq]
    exact sub_le_self _ (by positivity)
  have hWle : W x ≤ -v z := by
    change W x = -v z - a * ‖x - z‖ ^ 2 at hzEq
    rw [hzEq]
    exact sub_le_self _ (by positivity)
  change γ * u y + G₀ (innerSL ℝ p) (comparisonHessian X) - f y ≤ 0 at hUy
  change -(γ * -(-v z) + G₀ (-(innerSL ℝ q)) (-comparisonHessian Y) - f z) ≤ 0 at hWz
  rw [neg_neg] at hWz
  rw [Real.dist_eq] at hGDiff' hFDiff
  have hMass := mul_le_mul_of_nonneg_left (add_le_add hUle hWle) hγ.le
  change 3 * m / 4 ≤ U x + W x at hxL
  have hMassLow := mul_le_mul_of_nonneg_left hxL hγ.le
  nlinarith [neg_abs_le (G₀ (innerSL ℝ p) (-comparisonHessian Y) - G₀ (-(innerSL ℝ q)) (-comparisonHessian Y)),
    le_abs_self (f y - f z)]

end Comparison

end CKMA
