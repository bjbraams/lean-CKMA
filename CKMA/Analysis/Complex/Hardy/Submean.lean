/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Hardy.Poisson
public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Poisson submean inequalities on the disk

Positive powers of the modulus of a holomorphic function satisfy the local
sub-mean inequality, by taking a local holomorphic branch of the power
away from the zeros. Comparison with the harmonic Poisson extension gives
an upper bound in terms of the circle values of the power.

Source: GAPS 42.1.
-/

public noncomputable section

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace CKMA

/-- A small ball around a nonzero value of a holomorphic function admits a branch of its positive
power after dividing by its value at the centre. -/
private theorem exists_branch_ball_of_ne_zero {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {x : ℂ} (hx : x ∈ U) (hne : f x ≠ 0) :
    ∃ δ > 0, ball x δ ⊆ U ∧ ∀ z ∈ ball x δ, f z / f x ∈ slitPlane := by
  have hxU := hU.mem_nhds hx
  have hc : ContinuousAt (fun z ↦ f z / f x) x :=
    (hf.continuousOn.continuousAt hxU).div_const _
  have hx1 : f x / f x ∈ slitPlane := by simp [hne]
  obtain ⟨δ, hδ, hball⟩ :=
    nhds_basis_ball.mem_iff.1 (inter_mem hxU (hc (isOpen_slitPlane.mem_nhds hx1)))
  exact ⟨δ, hδ, fun z hz ↦ (hball hz).1, fun z hz ↦ (hball hz).2⟩

/-- The sub-mean inequality for the norm of a harmonic complex function on a closed ball. -/
private theorem norm_le_setAverage_of_harmonic {v : ℂ → ℂ} {x : ℂ} {r : ℝ}
    (hv : HarmonicOnNhd v (closedBall x r)) (hr : 0 < r) :
    ‖v x‖ ≤ ⨍ y in ball x r, ‖v y‖ := by
  rw [← hv.setAverage_ball_eq (μ := volume) hr]
  conv_lhs => rw [setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
  rw [setAverage_eq, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (inv_nonneg.2 measureReal_nonneg)

/-- A positive real power of the norm of a holomorphic function is subharmonic. -/
theorem subharmonicOn_norm_rpow {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {p : ℝ} (hp : 0 < p) :
    TauCeti.SubharmonicOn (fun z ↦ ‖f z‖ ^ p) U := by
  refine ⟨hf.continuousOn.norm.rpow_const (fun _ _ ↦ Or.inr hp.le), fun x hx ↦ ?_⟩
  by_cases hne : f x = 0
  · apply Eventually.frequently
    filter_upwards with r
    simp only [hne, norm_zero, Real.zero_rpow hp.ne']
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨δ, hδ, hδU, hδf⟩ := exists_branch_ball_of_ne_zero hU hf hx hne
  let v : ℂ → ℂ := fun z ↦ (f z / f x) ^ (p : ℂ)
  have hv : AnalyticOnNhd ℂ v (ball x δ) :=
    ((hf.mono hδU).div_const (f x)).cpow_const hδf |>.analyticOnNhd isOpen_ball
  have hvnorm (z : ℂ) : ‖f z‖ ^ p = ‖f x‖ ^ p * ‖v z‖ := by
    dsimp [v]
    rw [Complex.norm_cpow_real, norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _),
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos (norm_pos_iff.2 hne) _).ne']
  apply Eventually.frequently
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hball : closedBall x r ⊆ ball x δ :=
    Metric.closedBall_subset_ball hr.2
  have hm := norm_le_setAverage_of_harmonic
    (fun z hz ↦ (hv z (hball hz)).harmonicAt) hr.1
  rw [hvnorm x, show (fun z ↦ ‖f z‖ ^ p) = (fun z ↦ ‖f x‖ ^ p * ‖v z‖) from
    funext hvnorm, average_const_mul]
  exact mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (norm_nonneg _) _)

/-- The extension takes the Poisson integral in the disk and the boundary data on the circle. -/
private def poissonExtension (g : ℂ → ℝ) (c : ℂ) (R : ℝ) : ℂ → ℝ := by
  classical
  exact (ball c R).piecewise (TauCeti.planarPoissonIntegral g c R) g

/-- Patching the Poisson extension with its continuous boundary data gives a continuous
function on the closed disk. -/
private theorem continuousOn_poissonExtension {g : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ContinuousOn g (sphere c R)) :
    ContinuousOn (poissonExtension g c R) (closedBall c R) := by
  classical
  let B := ball c R
  let P := TauCeti.planarPoissonIntegral g c R
  let H := poissonExtension g c R
  have hB : EqOn H P B := fun z hz ↦ piecewise_eq_of_mem _ _ _ hz
  have hS : EqOn H g (sphere c R) := fun z hz ↦
    piecewise_eq_of_notMem _ _ _ (Set.disjoint_left.mp sphere_disjoint_ball hz)
  have hgR : ContinuousOn g (sphere c |R|) := by rwa [abs_of_pos hR]
  have hP : HarmonicOnNhd P B :=
    fun z hz ↦ TauCeti.harmonicOnNhd_planarPoissonIntegral hgR.circleIntegrable' z
      (by simpa only [abs_of_pos hR, mem_compl_iff] using
        Set.disjoint_right.mp sphere_disjoint_ball hz)
  have hH : ContinuousOn H B := hP.continuousOn.congr hB
  intro z hz
  change ContinuousWithinAt H _ z
  have hclosed : closedBall c R = B ∪ sphere c R := by
    ext w
    simp only [B, mem_closedBall, mem_union, mem_ball, mem_sphere]
    exact le_iff_lt_or_eq
  rw [hclosed] at hz
  obtain hzB | hzS := hz
  · exact (hH.continuousAt (isOpen_ball.mem_nhds hzB)).continuousWithinAt
  have hHB : ContinuousWithinAt H B z := by
    change Tendsto H _ (𝓝 (H z))
    rw [hS hzS]
    have hp : Tendsto P (𝓝[B] z) (𝓝 (g z)) := by
      simpa only [P, B, abs_of_pos hR] using
        TauCeti.tendsto_planarPoissonIntegral hgR (by simpa only [abs_of_pos hR] using hzS)
    refine hp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using (hB hw).symm
  have hHS : ContinuousWithinAt H (sphere c R) z := (hg.congr hS) z hzS
  simpa only [hclosed] using hHB.union hHS

/-- The Poisson integral of the boundary data majorizes a continuous subharmonic function
in a disk. -/
theorem le_planarPoissonIntegral_of_subharmonic {u : ℂ → ℝ} {c z : ℂ} {R : ℝ}
    (hu : TauCeti.SubharmonicOn u (ball c R))
    (huc : ContinuousOn u (closedBall c R)) (hz : z ∈ ball c R) :
    u z ≤ TauCeti.planarPoissonIntegral u c R z := by
  classical
  have hR : 0 < R := pos_of_mem_ball hz
  let B := ball c R
  let P := TauCeti.planarPoissonIntegral u c R
  let H := poissonExtension u c R
  have huc' := huc.mono sphere_subset_closedBall
  have hHc : ContinuousOn H (closedBall c R) := continuousOn_poissonExtension hR huc'
  have huR : ContinuousOn u (sphere c |R|) := by rwa [abs_of_pos hR]
  have hB : EqOn H P B := fun w hw ↦ piecewise_eq_of_mem _ _ _ hw
  have hH : HarmonicOnNhd H B := by
    intro w hw
    have hws : w ∉ sphere c R := Set.disjoint_right.mp sphere_disjoint_ball hw
    have hP : HarmonicAt P w := TauCeti.harmonicOnNhd_planarPoissonIntegral
      huR.circleIntegrable' w (by simpa only [abs_of_pos hR, mem_compl_iff] using hws)
    exact (harmonicAt_congr_nhds (Filter.Eventually.mono (isOpen_ball.mem_nhds hw) hB)).2 hP
  change u z ≤ P z
  rw [← hB hz]
  apply hu.le_of_le_sphere huc hH hHc _ z (ball_subset_closedBall hz)
  intro w hw
  exact (piecewise_eq_of_notMem _ _ _ (Set.disjoint_left.mp sphere_disjoint_ball hw)).ge

local notation "μ" => normalizedAngularMeasure

/-- The Poisson extension of the boundary values of a positive power of the norm of a
holomorphic function dominates that power in the disk. -/
theorem norm_rpow_le_angularPoissonIntegral {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall (0 : ℂ) 1)) {p : ℝ} (hp : 0 < p)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ^ p ≤ ∫ t, angularPoissonKernel z t * ‖f (unitCirclePoint t)‖ ^ p ∂μ := by
  have h := le_planarPoissonIntegral_of_subharmonic
    (subharmonicOn_norm_rpow isOpen_ball (hf.mono ball_subset_closedBall) hp)
    (hf.continuousOn.norm.rpow_const (fun _ _ ↦ Or.inr hp.le)) hz
  simpa only [TauCeti.planarPoissonIntegral_def, integral_normalizedAngularMeasure,
    Real.circleAverage_def, angularPoissonKernel_eq_poissonKernel, circleMap, zero_add, ofReal_one,
    one_mul, unitCirclePoint_def, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] using h


/-- Dilations by radii between zero and one take the closed unit disk into the open disk. -/
theorem mul_mem_complexUnitDisk_of_mem_closedBall {r : ℝ} (hr : r ∈ Ico 0 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : (r : ℂ) * z ∈ complexUnitDisk := by
  change (r : ℂ) * z ∈ ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_right hr.1 (mem_closedBall_zero_iff.mp hz)).trans_lt hr.2

/-- A fixed interior radial restriction of a holomorphic disk function is continuous in angle. -/
theorem continuous_radial_of_differentiableOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f complexUnitDisk) {r : ℝ} (hr : r ∈ Ico 0 1) :
    Continuous (fun t ↦ f ((r : ℂ) * unitCirclePoint t)) :=
  hf.continuousOn.comp_continuous (by unfold unitCirclePoint; fun_prop) fun t ↦
    mul_mem_complexUnitDisk_of_mem_closedBall hr (mem_closedBall_zero_iff.2
      (norm_unitCirclePoint t).le)

/-- Poisson submajorization of the radial data for any positive exponent. -/
theorem norm_radial_rpow_le_angularPoissonIntegral {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f complexUnitDisk) {p : ℝ} (hp : 0 < p)
    {r : ℝ} (hr : r ∈ Ico 0 1) {z : ℂ} (hz : z ∈ complexUnitDisk) :
    ‖f ((r : ℂ) * z)‖ ^ p ≤
      ∫ t, angularPoissonKernel z t * ‖f ((r : ℂ) * unitCirclePoint t)‖ ^ p ∂μ := by
  have hd : DifferentiableOn ℂ (fun w : ℂ ↦ f ((r : ℂ) * w)) (closedBall 0 1) :=
    hf.comp (by fun_prop) (fun _ hw ↦ mul_mem_complexUnitDisk_of_mem_closedBall hr hw)
  exact norm_rpow_le_angularPoissonIntegral hd hp hz

end CKMA
