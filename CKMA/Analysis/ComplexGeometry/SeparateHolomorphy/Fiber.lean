/-
Copyright (c) 2026 Bastiaan J Braams and CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, CKMA contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import CKMA.Analysis.ComplexGeometry.SeparateHolomorphy.Submean
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.ParameterSeries

/-!
# Bounds for holomorphic functions on cylinders

A function jointly holomorphic on a cylinder whose fiber slices are holomorphic on a
larger disk is locally bounded on the larger cylinder. The coefficients in its fiber
Taylor series are holomorphic in the base by TauCeti's parameter-dependent Cauchy
integral. Hartogs's lemma applied to roots of the coefficients gives the larger
radius of convergence locally uniformly in the base.

## Main result

* `CKMA.exists_eventually_norm_le_of_fiber_analytic`: local bounds on the larger cylinder.

Adapted from lean-SCV's `SeveralComplexVariables.SeparateAnalytic.FiberExtension`
(Bastiaan J. Braams). The Cauchy coefficient estimates use TauCeti's
`norm_cauchyPowerSeries_le_of_bound`.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped Real Topology NNReal ENNReal

namespace CKMA

/-- A root of an exponential-type bound is bounded by a root of the constant times the reciprocal
radius. -/
private theorem rpow_inv_succ_le_of_le_mul_pow {x M ρ : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) (hρ : 0 < ρ)
    (n : ℕ) (h : x ≤ M * ρ⁻¹ ^ (n + 1)) :
    x ^ ((n + 1 : ℕ) : ℝ)⁻¹ ≤ M ^ ((n + 1 : ℕ) : ℝ)⁻¹ * ρ⁻¹ := by
  calc x ^ ((n + 1 : ℕ) : ℝ)⁻¹ ≤ (M * ρ⁻¹ ^ (n + 1)) ^ ((n + 1 : ℕ) : ℝ)⁻¹ :=
        Real.rpow_le_rpow hx h (by positivity)
    _ = M ^ ((n + 1 : ℕ) : ℝ)⁻¹ * ρ⁻¹ := by
        rw [Real.mul_rpow hM (by positivity),
          Real.pow_rpow_inv_natCast (inv_nonneg.mpr hρ.le) n.succ_ne_zero]

/-- A sequence with a uniform exponential bound and an eventual geometric bound has a single
geometric majorant. -/
private theorem le_geometric_of_bounds {a : ℕ → ℝ} {M s q : ℝ} {N : ℕ} (hM : 0 ≤ M) (hs : 0 ≤ s)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (h1 : ∀ k, a k ≤ M * s ^ k)
    (h2 : ∀ k, N + 1 ≤ k → a k ≤ q ^ k) (k : ℕ) :
    a k ≤ max 1 (M * max 1 s ^ N / q ^ N) * q ^ k := by
  have hqk : 0 ≤ q ^ k := pow_nonneg hq0.le k
  by_cases hk : N + 1 ≤ k
  · exact (h2 k hk).trans (le_mul_of_one_le_left hqk (le_max_left _ _))
  · have hkN : k ≤ N := by omega
    have hqN : q ^ N ≤ q ^ k := pow_le_pow_of_le_one hq0.le hq1 hkN
    have hC₀ : M * s ^ k ≤ M * max 1 s ^ N :=
      mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hs (le_max_right 1 s) k).trans
        (pow_le_pow_right₀ (le_max_left 1 s) hkN)) hM
    have hqN0 : 0 < q ^ N := pow_pos hq0 N
    calc a k ≤ M * max 1 s ^ N := (h1 k).trans hC₀
      _ = M * max 1 s ^ N / q ^ N * q ^ N := by field_simp
      _ ≤ M * max 1 s ^ N / q ^ N * q ^ k :=
          mul_le_mul_of_nonneg_left hqN (div_nonneg (by positivity) hqN0.le)
      _ ≤ max 1 (M * max 1 s ^ N / q ^ N) * q ^ k :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hqk


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Radii for the geometric majorant in Hartogs' fiber extension: an intermediate circle `σ < ρ` and
a contraction ratio `q < 1`. -/
theorem exists_hartogs_fiber_radii {b w₁ : ℂ} {R : ℝ} (hdist : dist w₁ b < R) :
    ∃ σ ρ ε q : ℝ, dist w₁ b < σ ∧ σ < ρ ∧ ρ < R ∧ 0 < σ ∧ 0 < ρ ∧ 0 < ε ∧
      0 < q ∧ q < 1 ∧ q = σ * (ρ⁻¹ + ε) := by
  obtain ⟨ρ, hρ₁, hρR⟩ := exists_between hdist
  have hρ : 0 < ρ := dist_nonneg.trans_lt hρ₁
  set σ : ℝ := (dist w₁ b + ρ) / 2
  have hσ₁ : dist w₁ b < σ := by dsimp [σ]; linarith
  have hσρ : σ < ρ := by dsimp [σ]; linarith
  have hσ0 : 0 < σ := by
    dsimp [σ]
    nlinarith [dist_nonneg (x := w₁) (y := b)]
  set ε : ℝ := (1 - σ / ρ) / (2 * σ)
  have hσρ' : σ / ρ < 1 := (div_lt_one hρ).mpr hσρ
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  set q : ℝ := σ * (ρ⁻¹ + ε)
  have hq_eq : q = (1 + σ / ρ) / 2 := by
    dsimp [q, ε]; field_simp; ring
  have hq1 : q < 1 := by rw [hq_eq]; linarith
  have hq0 : 0 < q := by rw [hq_eq]; positivity
  exact ⟨σ, ρ, ε, q, hσ₁, hσρ, hρR, hσ0, hρ, hε0, hq0, hq1, rfl⟩

/-- Fiber Taylor coefficients of a function of a base variable and a fiber variable, computed by
Cauchy's formula on the circle of radius `r` about `b` in the fiber. -/
private def fiberCoeff (f : E × ℂ → F) (b : ℂ) (r : ℝ) (k : ℕ) (z : E) : F :=
  cauchyPowerSeries (fun w => f (z, w)) b r k (fun _ => 1)

omit [CompleteSpace F] in
/-- The fiber coefficients are analytic in the base variable wherever the function is jointly
analytic on a cylinder containing the integration circle. -/
private theorem analyticOnNhd_fiberCoeff {D : Set E} {b : ℂ} {r ε₁ : ℝ}
    (hr : 0 < r) (hrε : r < ε₁) {f : E × ℂ → F}
    (hf : AnalyticOnNhd ℂ f (D ×ˢ ball b ε₁)) (k : ℕ) :
    AnalyticOnNhd ℂ (fiberCoeff f b r k) D := by
  intro z hz
  have han : AnalyticAt ℂ (fun q ↦
      ∮ w in C(b, r), (1 / (w - b)) ^ k • (w - b)⁻¹ • f (q, w)) z := by
    refine TauCeti.analyticAt_circleIntegral
      (f := fun q : E × ℂ ↦ (1 / (q.2 - b)) ^ k • (q.2 - b)⁻¹ • f q) ?_
    intro w hw
    have hdist : dist w b = r := (mem_sphere.mp hw).trans (abs_of_pos hr)
    have hwball : w ∈ ball b ε₁ := mem_ball.mpr (hdist.trans_lt hrε)
    have hwb : w - b ≠ 0 := by
      intro heq
      rw [sub_eq_zero.mp heq, dist_self] at hdist
      exact hr.ne' hdist.symm
    have hsub : AnalyticAt ℂ (fun q : E × ℂ ↦ q.2 - b) (z, w) :=
      analyticAt_snd.sub analyticAt_const
    exact ((analyticAt_const.div hsub hwb).pow k).smul
      ((hsub.inv hwb).smul (hf _ ⟨hz, hwball⟩))
  have heq : fiberCoeff f b r k = fun q ↦
      (2 * Real.pi * I : ℂ)⁻¹ •
        ∮ w in C(b, r), (1 / (w - b)) ^ k • (w - b)⁻¹ • f (q, w) :=
    funext fun q ↦ cauchyPowerSeries_apply (fun w ↦ f (q, w)) b r k 1
  rw [heq]
  exact han.const_smul

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace F] in
/-- A bound on a closed cylinder bounds all fiber coefficients over its base. -/
private theorem norm_fiberCoeff_le {f : E × ℂ → F} {b : ℂ} {r M : ℝ} (hr : 0 < r) {z : E}
    (hM : ∀ w ∈ closedBall b r, ‖f (z, w)‖ ≤ M) (k : ℕ) :
    ‖fiberCoeff f b r k z‖ ≤ M * r⁻¹ ^ k :=
  calc
    ‖fiberCoeff f b r k z‖ ≤ ‖cauchyPowerSeries (fun w ↦ f (z, w)) b r k‖ * 1 ^ k := by
      apply ContinuousMultilinearMap.le_opNorm_mul_pow_of_le
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp
    _ ≤ M * r⁻¹ ^ k := by
      rw [one_pow, mul_one]
      exact TauCeti.norm_cauchyPowerSeries_le_of_bound hr
        (fun w hw ↦ hM w (sphere_subset_closedBall hw)) k

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
/-- The Cauchy power series of a holomorphic function on a positive-radius closed
disc converges to the function on the open disc. -/
private theorem hasFPowerSeriesOnBall_cauchyPowerSeries_of_analyticOnNhd
    {g : ℂ → F} {b : ℂ} {r : ℝ} (hr : 0 < r) (hg : AnalyticOnNhd ℂ g (closedBall b r)) :
    HasFPowerSeriesOnBall g (cauchyPowerSeries g b r) b (ENNReal.ofReal r) := by
  lift r to ℝ≥0 using hr.le
  rw [ENNReal.ofReal_coe_nnreal]
  exact hg.differentiableOn.hasFPowerSeriesOnBall (by exact_mod_cast hr)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
/-- Fiber coefficients are independent of the radius when the fiber function is analytic on both
closed discs. -/
private theorem fiberCoeff_eq_of_radii {f : E × ℂ → F} {b : ℂ} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    {z : E} (hgr : AnalyticOnNhd ℂ (fun w => f (z, w)) (closedBall b r))
    (hgρ : AnalyticOnNhd ℂ (fun w => f (z, w)) (closedBall b ρ)) (k : ℕ) :
    fiberCoeff f b r k z = cauchyPowerSeries (fun w => f (z, w)) b ρ k (fun _ => 1) := by
  unfold fiberCoeff
  rw [(hasFPowerSeriesOnBall_cauchyPowerSeries_of_analyticOnNhd hr
    hgr).hasFPowerSeriesAt.eq_formalMultilinearSeries
    (hasFPowerSeriesOnBall_cauchyPowerSeries_of_analyticOnNhd hρ hgρ).hasFPowerSeriesAt]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace F] in
/-- The `(n + 1)`-th roots of the fiber coefficients are bounded by `M * r⁻¹` when the fiber
function is bounded by `M ≥ 1` on the closed disc. -/
private theorem norm_fiberCoeff_rpow_inv_succ_le {f : E × ℂ → F} {b : ℂ} {r M : ℝ} (hr : 0 < r)
    (hM : 1 ≤ M) {z : E} (hMz : ∀ w ∈ closedBall b r, ‖f (z, w)‖ ≤ M) (n : ℕ) :
    ‖fiberCoeff f b r (n + 1) z‖ ^ ((n + 1 : ℕ) : ℝ)⁻¹ ≤ M * r⁻¹ := by
  have hM0 : 0 < M := by linarith
  refine (rpow_inv_succ_le_of_le_mul_pow (norm_nonneg _) hM0.le hr n
    (norm_fiberCoeff_le hr hMz (n + 1))).trans ?_
  gcongr
  exact Real.rpow_le_self_of_one_le hM (inv_le_one_of_one_le₀ (by exact_mod_cast n.succ_pos))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
/-- Hartogs' growth lemma for the fiber coefficients: when the fiber function is analytic on
the closed disc of radius `ρ`, the `(n + 1)`-th roots of its coefficients are eventually below
`ρ⁻¹ + δ`. -/
private theorem eventually_norm_fiberCoeff_rpow_inv_succ_le {f : E × ℂ → F} {b : ℂ} {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) {z : E}
    (hgr : AnalyticOnNhd ℂ (fun w => f (z, w)) (closedBall b r))
    (hgρ : AnalyticOnNhd ℂ (fun w => f (z, w)) (closedBall b ρ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ‖fiberCoeff f b r (n + 1) z‖ ^ ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ρ⁻¹ + δ := by
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall b ρ).exists_bound_of_continuousOn hgρ.continuousOn
  have hM₃0 : 0 < max M₂ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hcoef : ∀ n : ℕ, ‖fiberCoeff f b r (n + 1) z‖ ^ ((n + 1 : ℕ) : ℝ)⁻¹ ≤
      (max M₂ 1) ^ ((n + 1 : ℕ) : ℝ)⁻¹ * ρ⁻¹ := by
    intro n
    apply rpow_inv_succ_le_of_le_mul_pow (norm_nonneg _) hM₃0.le hρ
    rw [fiberCoeff_eq_of_radii hr hρ hgr hgρ]
    exact norm_fiberCoeff_le (f := f) hρ
      (fun w hw => (hM₂ w hw).trans (le_max_left _ _)) _
  have hroot : Tendsto (fun n : ℕ => (max M₂ 1) ^ ((n + 1 : ℕ) : ℝ)⁻¹)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.rpow
      (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)) (Or.inl hM₃0.ne'))
  have ht := (hroot.mul_const ρ⁻¹).eventually
    (eventually_le_nhds (show 1 * ρ⁻¹ < ρ⁻¹ + δ by linarith))
  filter_upwards [ht] with n hn using (hcoef n).trans hn

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
/-- The geometric majorant: at a point of the disc of radius `σ`, the fiber Taylor series is
bounded by a geometric series once its coefficients obey the crude bound `M * r⁻¹ ^ k` for all
`k` and the sharp bound `(ρ⁻¹ + ε) ^ k` from index `N + 1` on. -/
private theorem norm_le_of_fiberCoeff_bounds {f : E × ℂ → F} {b : ℂ} {r ρ σ q ε M : ℝ} {N : ℕ}
    (hr : 0 < r) (hρ : 0 < ρ) (hσ0 : 0 < σ) (hσρ : σ < ρ) (hq0 : 0 < q) (hq1 : q < 1)
    (hq : q = σ * (ρ⁻¹ + ε)) (hM : 0 ≤ M) {z : E}
    (hgr : AnalyticOnNhd ℂ (fun w => f (z, w)) (closedBall b r))
    (hgρ : AnalyticOnNhd ℂ (fun w => f (z, w)) (closedBall b ρ))
    (hMz : ∀ w ∈ closedBall b r, ‖f (z, w)‖ ≤ M)
    (hbig : ∀ k, N + 1 ≤ k → ‖fiberCoeff f b r k z‖ ≤ (ρ⁻¹ + ε) ^ k)
    {w : ℂ} (hwσ : ‖w - b‖ < σ) :
    ‖f (z, w)‖ ≤ max 1 (M * max 1 (σ / r) ^ N / q ^ N) * (1 - q)⁻¹ := by
  have hps := hasFPowerSeriesOnBall_cauchyPowerSeries_of_analyticOnNhd hρ hgρ
  have hsum := hps.hasSum (y := w - b) (by
    change edist (w - b) 0 < ENNReal.ofReal ρ
    rw [edist_lt_ofReal, dist_zero_right]
    exact hwσ.trans hσρ)
  rw [add_sub_cancel] at hsum
  have hterm (k : ℕ) : (cauchyPowerSeries (fun w => f (z, w)) b ρ k fun _ => w - b) =
      (w - b) ^ k • fiberCoeff f b r k z := by
    rw [fiberCoeff_eq_of_radii hr hρ hgr hgρ]
    simp only [cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const,
      one_pow, one_smul]
  refine hsum.norm_le_of_bounded ((hasSum_geometric_of_lt_one hq0.le hq1).mul_left _) ?_
  apply le_geometric_of_bounds (s := σ / r) hM (by positivity) hq0 hq1.le
  · intro k
    rw [hterm, norm_smul, norm_pow]
    calc ‖w - b‖ ^ k * ‖fiberCoeff f b r k z‖ ≤ σ ^ k * (M * r⁻¹ ^ k) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwσ.le k)
            (norm_fiberCoeff_le hr hMz k) (norm_nonneg _) (by positivity)
      _ = M * (σ / r) ^ k := by rw [div_pow, inv_pow]; ring
  · intro k hk
    rw [hterm, norm_smul, norm_pow, hq, mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwσ.le k) (hbig k hk)
      (norm_nonneg _) (by positivity)

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Hartogs's lemma upgrades the coefficient bounds on each fiber to an eventual geometric
bound uniform in the base near the center. -/
private theorem exists_eventually_norm_fiberCoeff_le {D : Set E} {b : ℂ} {z₁ : E}
    {r ε₁ ρ ε M₁ : ℝ} (hr0 : 0 < r) (hrε : r < ε₁) (hρ : 0 < ρ) (hε0 : 0 < ε)
    {f : E × ℂ → F} (hf : AnalyticOnNhd ℂ f (D ×ˢ ball b ε₁)) (hrD : closedBall z₁ r ⊆ D)
    (hM₁1 : 1 ≤ M₁) (hM₁' : ∀ z ∈ closedBall z₁ r, ∀ w ∈ closedBall b r, ‖f (z, w)‖ ≤ M₁)
    (hgr : ∀ z ∈ closedBall z₁ r, AnalyticOnNhd ℂ (fun w ↦ f (z, w)) (closedBall b r))
    (hgρ : ∀ z ∈ closedBall z₁ r, AnalyticOnNhd ℂ (fun w ↦ f (z, w)) (closedBall b ρ)) :
    ∃ r' > 0, ∃ N : ℕ, ∀ k, N + 1 ≤ k → ∀ z ∈ ball z₁ r',
      ‖fiberCoeff f b r k z‖ ≤ (ρ⁻¹ + ε) ^ k := by
  have hp0 : ∀ n : ℕ, (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := fun n => by positivity
  have hcan : ∀ n : ℕ, AnalyticOnNhd ℂ (fiberCoeff f b r (n + 1)) (closedBall z₁ r) :=
    fun n => (analyticOnNhd_fiberCoeff hr0 hrε hf (n + 1)).mono hrD
  obtain ⟨r', hr'0, hev⟩ := eventually_norm_rpow_lt_on_ball hr0 hp0 hcan
    (fun n z hz => norm_fiberCoeff_rpow_inv_succ_le hr0 hM₁1 (hM₁' z hz) n)
    (fun z hz δ hδ =>
      eventually_norm_fiberCoeff_rpow_inv_succ_le hr0 hρ (hgr z hz) (hgρ z hz) hδ)
    hε0
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨r', hr'0, N, ?_⟩
  intro k hk z hz
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have := hN n (by omega) z hz
  rw [Real.rpow_inv_lt_iff_of_pos (norm_nonneg _) (by positivity) (by positivity),
    Real.rpow_natCast] at this
  exact this.le

/-- **Hartogs' fiber extension lemma.** A function jointly analytic on a thin cylinder over
an open base, whose fiber slices are analytic on a larger disc, is locally bounded on the
larger cylinder. The fiber Taylor series is dominated by a geometric series near each point,
by Hartogs' lemma applied to the roots of the fiber coefficients. -/
theorem exists_eventually_norm_le_of_fiber_analytic {D : Set E} (hD : IsOpen D) {b : ℂ}
    {ε₁ R : ℝ} (hε₁ : 0 < ε₁) {f : E × ℂ → F} (hf : AnalyticOnNhd ℂ f (D ×ˢ ball b ε₁))
    (hfib : ∀ z ∈ D, AnalyticOnNhd ℂ (fun w => f (z, w)) (ball b R))
    {z₁ : E} (hz₁ : z₁ ∈ D) {w₁ : ℂ} (hw₁ : w₁ ∈ ball b R) :
    ∃ M : ℝ, ∀ᶠ q in 𝓝 (z₁, w₁), ‖f q‖ ≤ M := by
  have hdist : dist w₁ b < R := mem_ball.mp hw₁
  obtain ⟨σ, ρ, ε, q, hσ₁, hσρ, hρR, hσ0, hρ, hε0, hq0, hq1, hq⟩ :=
    exists_hartogs_fiber_radii hdist
  obtain ⟨r₀, hr₀, hr₀D⟩ := nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hz₁)
  set r : ℝ := min r₀ (ε₁ / 2)
  have hr0 : 0 < r := lt_min hr₀ (by positivity)
  have hrε : r < ε₁ := (min_le_right _ _).trans_lt (by linarith)
  have hrD : closedBall z₁ r ⊆ D :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hr₀D
  have hcyl : closedBall z₁ r ×ˢ closedBall b r ⊆ D ×ˢ ball b ε₁ :=
    prod_mono hrD (closedBall_subset_ball hrε)
  obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall z₁ r).prod
    (isCompact_closedBall b r)).exists_bound_of_continuousOn (hf.continuousOn.mono hcyl)
  set M₁ : ℝ := max M₀ 1
  have hM₁1 : 1 ≤ M₁ := le_max_right _ _
  have hM₁' : ∀ z ∈ closedBall z₁ r, ∀ w ∈ closedBall b r, ‖f (z, w)‖ ≤ M₁ :=
    fun z hz w hw => (hM₀ (z, w) ⟨hz, hw⟩).trans (le_max_left _ _)
  -- slice analyticity on the small and large closed discs
  have hgr : ∀ z ∈ D, AnalyticOnNhd ℂ (fun w => f (z, w)) (closedBall b r) := by
    intro z hz w hw
    exact (hf (z, w) ⟨hz, closedBall_subset_ball hrε hw⟩).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hgρ : ∀ z ∈ D, AnalyticOnNhd ℂ (fun w => f (z, w)) (closedBall b ρ) :=
    fun z hz => (hfib z hz).mono (closedBall_subset_ball hρR)
  obtain ⟨r', hr'0, N, hbig⟩ := exists_eventually_norm_fiberCoeff_le hr0 hrε hρ hε0
    hf hrD hM₁1 hM₁' (fun z hz ↦ hgr z (hrD hz)) (fun z hz ↦ hgρ z (hrD hz))
  -- the geometric majorant on a neighborhood
  refine ⟨max 1 (M₁ * max 1 (σ / r) ^ N / q ^ N) * (1 - q)⁻¹, ?_⟩
  have hopen : IsOpen (ball z₁ (min r' r) ×ˢ ball b σ) := isOpen_ball.prod isOpen_ball
  have hmem : (z₁, w₁) ∈ ball z₁ (min r' r) ×ˢ ball b σ :=
    ⟨mem_ball_self (lt_min hr'0 hr0), mem_ball.mpr hσ₁⟩
  filter_upwards [hopen.mem_nhds hmem]
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  have hzr' : z ∈ ball z₁ r' := ball_subset_ball (min_le_left _ _) hz
  have hzr : z ∈ closedBall z₁ r := ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hz)
  have hzD : z ∈ D := hrD hzr
  have hwσ : ‖w - b‖ < σ := by rwa [← dist_eq_norm]
  exact norm_le_of_fiberCoeff_bounds hr0 hρ hσ0 hσρ hq0 hq1 hq (by linarith) (hgr z hzD)
    (hgρ z hzD) (hM₁' z hzr) (fun k hk => hbig k hk z hzr') hwσ

end CKMA
