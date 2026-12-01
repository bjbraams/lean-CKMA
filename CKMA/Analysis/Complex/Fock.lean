/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.LogOneAddNormSq
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Fock sampling and uniform planar density

Entire functions are measured in Gaussian-weighted L² area with parameter `α > 0`.
Separated planar sets have lower and upper uniform densities defined through extended
node counts. Stable weighted point sampling is characterized by lower uniform density
strictly greater than `α/π`.

Source: GAPS 42.82.

## Main definitions

* `CKMA.fockMeasure`, `CKMA.MemFockClass`, `CKMA.fockEnergy`: Gaussian area measure, Fock space
  membership, and Fock energy.
* `CKMA.IsPlanarSeparated`, `CKMA.planarNodeCount`: uniform separation and ball node count.
* `CKMA.lowerPlanarDensity`, `CKMA.upperPlanarDensity`: lower and upper Beurling planar densities.
* `CKMA.fockSamplingEnergy`: discrete Gaussian-weighted sampling energy.

## Main results

* `CKMA.exists_fockSamplingEnergy_le`: a uniform upper sampling bound on separated sets.
* `CKMA.fock_sampling_iff`: Seip–Wallstén density characterization of Fock sampling sets.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal ComplexConjugate

/-- The normalized Gaussian area measure for Fock space. -/
@[expose]
def fockMeasure (α : ℝ) : Measure ℂ :=
  volume.withDensity (fun z ↦ ENNReal.ofReal ((α / Real.pi) * Real.exp (-α * ‖z‖ ^ 2)))

/-- The Fock measure has density `(α / π) e^{-α |z|²}` with respect to area. -/
theorem fockMeasure_def (α : ℝ) : fockMeasure α =
    volume.withDensity (fun z ↦ ENNReal.ofReal ((α / Real.pi) * Real.exp (-α * ‖z‖ ^ 2))) :=
  rfl

/-- Entire Gaussian-square-integrable functions. -/
@[expose]
def MemFockClass (α : ℝ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ MemLp f 2 (fockMeasure α)

/-- Fock-space membership is entirety with square integrability for the Fock measure. -/
theorem memFockClass_iff {α : ℝ} {f : ℂ → ℂ} :
    MemFockClass α f ↔ Differentiable ℂ f ∧ MemLp f 2 (fockMeasure α) :=
  Iff.rfl

/-- Fock square energy, preserving infinite values. -/
@[expose]
def fockEnergy (α : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂fockMeasure α

/-- The Fock energy is the lower integral of `‖f‖²` against the Fock measure. -/
theorem fockEnergy_def (α : ℝ) (f : ℂ → ℂ) :
    fockEnergy α f = ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂fockMeasure α :=
  rfl

/-- A uniformly separated planar set. -/
@[expose]
def IsPlanarSeparated (Λ : Set ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → δ ≤ dist z w

/-- A set is separated when distinct points are at least a fixed positive distance apart. -/
theorem isPlanarSeparated_iff {Λ : Set ℂ} :
    IsPlanarSeparated Λ ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → δ ≤ dist z w :=
  Iff.rfl

/-- Planar counting with value `∞` if infinitely many nodes occur in a ball. -/
@[expose]
def planarNodeCount (Λ : Set ℂ) (c : ℂ) (r : ℝ) : ℝ≥0∞ :=
  ∑' z : Λ, if ‖z.1 - c‖ < r then 1 else 0

/-- The node count is the extended number of points of `Λ` in the open ball of radius `r`. -/
theorem planarNodeCount_def (Λ : Set ℂ) (c : ℂ) (r : ℝ) :
    planarNodeCount Λ c r = ∑' z : Λ, if ‖z.1 - c‖ < r then 1 else 0 :=
  rfl

/-- Lower uniform planar density, using a liminf rather than an assumed limit. -/
@[expose]
def lowerPlanarDensity (Λ : Set ℂ) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ⨅ c : ℂ, planarNodeCount Λ c r / ENNReal.ofReal (Real.pi * r ^ 2)) atTop

/-- The lower density is the `liminf` of the smallest normalized node count in balls of radius
`r`. -/
theorem lowerPlanarDensity_def (Λ : Set ℂ) : lowerPlanarDensity Λ =
    liminf (fun r : ℝ ↦ ⨅ c : ℂ, planarNodeCount Λ c r / ENNReal.ofReal (Real.pi * r ^ 2)) atTop :=
  rfl

/-- Upper uniform planar density. -/
@[expose]
def upperPlanarDensity (Λ : Set ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ⨆ c : ℂ, planarNodeCount Λ c r / ENNReal.ofReal (Real.pi * r ^ 2)) atTop

/-- The upper density is the `limsup` of the largest normalized node count in balls of radius
`r`. -/
theorem upperPlanarDensity_def (Λ : Set ℂ) : upperPlanarDensity Λ =
    limsup (fun r : ℝ ↦ ⨆ c : ℂ, planarNodeCount Λ c r / ENNReal.ofReal (Real.pi * r ^ 2)) atTop :=
  rfl

/-- The weighted discrete sampling square norm. -/
@[expose]
def fockSamplingEnergy (α : ℝ) (Λ : Set ℂ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∑' z : Λ, ENNReal.ofReal (‖f z.1‖ ^ 2 * Real.exp (-α * ‖z.1‖ ^ 2))

/-- The sampling energy is the weighted sum of `‖f‖²` over the nodes. -/
theorem fockSamplingEnergy_def (α : ℝ) (Λ : Set ℂ) (f : ℂ → ℂ) : fockSamplingEnergy α Λ f =
    ∑' z : Λ, ENNReal.ofReal (‖f z.1‖ ^ 2 * Real.exp (-α * ‖z.1‖ ^ 2)) :=
  rfl

private def fockTwist (α : ℝ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp ((α : ℂ) * ((‖c‖ ^ 2 / 2 : ℝ) : ℂ) - (α : ℂ) * conj c * z) * f z

private lemma norm_sq_fockTwist (α : ℝ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    ‖fockTwist α c f z‖ ^ 2 =
      Real.exp (α * ‖z - c‖ ^ 2) * (‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) := by
  let s : ℂ := (α : ℂ) * ((‖c‖ ^ 2 / 2 : ℝ) : ℂ) - (α : ℂ) * conj c * z
  have hre : s.re + s.re = α * ‖z - c‖ ^ 2 + -α * ‖z‖ ^ 2 := by
    simp only [s, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    ring
  change ‖Complex.exp s * f z‖ ^ 2 = _
  rw [norm_mul, mul_pow, Complex.norm_exp, pow_two (Real.exp _), ← Real.exp_add, hre, Real.exp_add]
  ring

private lemma fock_weighted_value_le_integral {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (c : ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ENNReal.ofReal (‖f c‖ ^ 2 * Real.exp (-α * ‖c‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (α * ρ ^ 2) / (Real.pi * ρ ^ 2)) *
        ∫⁻ z in Metric.ball c ρ, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) := by
  let w (z : ℂ) := ‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)
  let g := fockTwist α c f
  have hg : Differentiable ℂ g := by
    unfold g fockTwist
    fun_prop
  have hgr : ContDiff ℝ 2 g := contDiff_iff_contDiffAt.mpr fun z ↦
    (hg.analyticAt z).contDiffAt.restrict_scalars ℝ
  have hgc : ContDiff ℝ 2 (fun z ↦ ‖g z‖ ^ 2) := hgr.norm_sq ℂ
  have hV : volume.real (Metric.ball c ρ) = Real.pi * ρ ^ 2 := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hρ.le, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
  have hcenter : ‖g c‖ ^ 2 = w c := by simp [g, norm_sq_fockTwist, w]
  have hMean : (Real.pi * ρ ^ 2) * w c ≤ ∫ z in Metric.ball c ρ, ‖g z‖ ^ 2 := by
    rw [← hV, ← hcenter]
    apply TauCeti.mul_le_setIntegral_ball_of_laplacian_nonneg (μ := volume)
      hgc.contDiffOn hgc.continuous.continuousOn
    intro z hz
    rw [TauCeti.laplacian_norm_sq_of_analyticAt (hg.analyticAt z)]
    positivity
  have hw (z : ℂ) : 0 ≤ w z := by dsimp [w]; positivity
  have hfc := hf.continuous
  have hwc : Continuous w := by unfold w; fun_prop
  have hwInt : IntegrableOn w (Metric.ball c ρ) :=
    (hwc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  have hmono : (∫ z in Metric.ball c ρ, ‖g z‖ ^ 2) ≤
      Real.exp (α * ρ ^ 2) * ∫ z in Metric.ball c ρ, w z := by
    rw [← integral_const_mul]
    apply integral_mono_ae
      ((hgc.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        Metric.ball_subset_closedBall) (hwInt.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hz' : ‖z - c‖ ≤ ρ := by
      exact (by simpa only [Metric.mem_ball, dist_eq_norm] using hz : ‖z - c‖ < ρ).le
    rw [show ‖g z‖ ^ 2 = Real.exp (α * ‖z - c‖ ^ 2) * w z from norm_sq_fockTwist α c f z]
    apply mul_le_mul_of_nonneg_right _ (hw _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hz' _) hα.le)
  have hc : 0 < Real.pi * ρ ^ 2 := by positivity
  have H : w c ≤ (Real.exp (α * ρ ^ 2) / (Real.pi * ρ ^ 2)) *
      ∫ z in Metric.ball c ρ, w z := by
    calc
      _ ≤ (Real.exp (α * ρ ^ 2) * ∫ z in Metric.ball c ρ, w z) / (Real.pi * ρ ^ 2) :=
        (le_div_iff₀ hc).mpr (by simpa only [mul_comm (w c)] using hMean.trans hmono)
      _ = _ := by ring
  have Hint := ofReal_integral_eq_lintegral_ofReal hwInt (Filter.Eventually.of_forall hw)
  change ENNReal.ofReal (w c) ≤ _ * ∫⁻ z in Metric.ball c ρ, ENNReal.ofReal (w z)
  rw [← Hint, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal H

private lemma fockEnergy_weighted_integral {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ}
    (hf : Continuous f) :
    fockEnergy α f =
      ENNReal.ofReal (α / Real.pi) *
        ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) := by
  have hW : Continuous (fun z : ℂ ↦ ‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) := by fun_prop
  have hden : Measurable (fun z : ℂ ↦
      ENNReal.ofReal ((α / Real.pi) * Real.exp (-α * ‖z‖ ^ 2))) := by fun_prop
  have hf2 : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖f z‖ ^ 2)) := by fun_prop
  rw [fockEnergy_def, fockMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hden hf2,
    ← lintegral_const_mul _ hW.measurable.ennreal_ofReal]
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ α / Real.pi * Real.exp (-α * ‖z‖ ^ 2)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ α / Real.pi)]
  congr 1
  ring

/-- Uniform separation alone supplies the upper sampling bound for the Fock Gaussian weight. -/
theorem exists_fockSamplingEnergy_le {α : ℝ} (hα : 0 < α) {Λ : Set ℂ}
    (hΛ : IsPlanarSeparated Λ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {f : ℂ → ℂ}, Differentiable ℂ f →
      fockSamplingEnergy α Λ f ≤ ENNReal.ofReal B * fockEnergy α f := by
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  let ρ := δ / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let B := Real.exp (α * ρ ^ 2) / (α * ρ ^ 2)
  let C := Real.exp (α * ρ ^ 2) / (Real.pi * ρ ^ 2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : ENNReal.ofReal C = ENNReal.ofReal B * ENNReal.ofReal (α / Real.pi) := by
    rw [← ENNReal.ofReal_mul hB.le]
    congr 1
    dsimp [B, C]
    field_simp [Real.pi_ne_zero, hα.ne', hρ.ne']
  refine ⟨B, hB, fun {f} hf ↦ ?_⟩
  let w (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))
  have hd : Set.PairwiseDisjoint (Set.univ : Set Λ) (fun z ↦ Metric.ball z.1 ρ) := by
    intro z _ y _ hzy
    apply Metric.ball_disjoint_ball
    have H := hsep z.1 z.2 y.1 y.2 (fun h ↦ hzy (Subtype.ext h))
    exact (by dsimp [ρ]; linarith : ρ + ρ ≤ δ).trans H
  rw [fockSamplingEnergy_def, tsum_eq_iSup_sum, fockEnergy_weighted_integral hα hf.continuous,
    ← mul_assoc, ← hC]
  apply iSup_le
  intro s
  calc
    _ ≤ ∑ z ∈ s, ENNReal.ofReal C * ∫⁻ y in Metric.ball z.1 ρ, w y :=
      Finset.sum_le_sum fun z _ ↦ fock_weighted_value_le_integral hα hρ z.1 hf
    _ = ENNReal.ofReal C * ∫⁻ y in ⋃ z ∈ s, Metric.ball z.1 ρ, w y := by
      rw [← Finset.mul_sum, lintegral_biUnion_finset
        (fun z hz y hy hzy ↦ hd (Set.mem_univ z) (Set.mem_univ y) hzy)
        (fun _ _ ↦ measurableSet_ball)]
    _ ≤ _ := mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _

/-- **42.82**: strict lower-density characterization of Fock sampling on separated sets. -/
theorem fock_sampling_iff {α : ℝ} (hα : 0 < α) {Λ : Set ℂ} (hΛ : IsPlanarSeparated Λ) :
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ f : ℂ → ℂ, MemFockClass α f →
      ENNReal.ofReal A * fockEnergy α f ≤ fockSamplingEnergy α Λ f ∧
      fockSamplingEnergy α Λ f ≤ ENNReal.ofReal B * fockEnergy α f) ↔
      ENNReal.ofReal (α / Real.pi) < lowerPlanarDensity Λ := by
  sorry

end CKMA
