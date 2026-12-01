/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Hardy.Poisson
public import Mathlib.Analysis.Complex.Poisson

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Circle
import TauCeti.Analysis.Complex.Herglotz

/-!
# Herglotz integrals in angular coordinates

The Herglotz representation for functions with positive real part is transported to
finite measures on the half-open angular period of the circle.

Source: GAPS 42.7.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace CKMA

local notation "D" => complexUnitDisk
local notation "σ" => normalizedAngularMeasure
local notation "J" => Ioc (0 : ℝ) (2 * Real.pi)

/-- Argument of a point on the circle, chosen in the half-open positive angular period. -/
private def circlePeriodArg (ζ : Circle) : ℝ :=
  if 0 < Complex.arg (ζ : ℂ) then Complex.arg (ζ : ℂ) else Complex.arg (ζ : ℂ) + 2 * π

/-- The angular coordinate of a circle point lies in the prescribed period. -/
private theorem circlePeriodArg_mem (ζ : Circle) : circlePeriodArg ζ ∈ J := by
  unfold circlePeriodArg
  have h₁ := Complex.neg_pi_lt_arg (ζ : ℂ)
  have h₂ := Complex.arg_le_pi (ζ : ℂ)
  split_ifs with h
  · exact ⟨h, by linarith [Real.pi_pos]⟩
  · exact ⟨by linarith [Real.pi_pos], by linarith [le_of_not_gt h]⟩

/-- Choosing the angular coordinate recovers the original point on the circle. -/
private theorem unitCirclePoint_circlePeriodArg (ζ : Circle) :
    unitCirclePoint (circlePeriodArg ζ) = (ζ : ℂ) := by
  have hh : unitCirclePoint (Complex.arg (ζ : ℂ)) = (ζ : ℂ) :=
    congrArg (fun z : Circle ↦ (z : ℂ)) (Circle.exp_arg ζ)
  unfold circlePeriodArg
  split_ifs
  · exact hh
  · have H := Circle.periodic_exp (Complex.arg (ζ : ℂ))
    exact (congrArg (fun z : Circle ↦ (z : ℂ)) H).trans hh

/-- The angular coordinate is measurable. -/
private theorem measurable_circlePeriodArg : Measurable circlePeriodArg := by
  have hm : Measurable (fun ζ : Circle ↦ Complex.arg (ζ : ℂ)) :=
    Complex.measurable_arg.comp Circle.measurable_coe
  exact Measurable.ite (measurableSet_lt measurable_const hm) hm (hm.add_const _)

/-- The Herglotz kernel is uniformly bounded in the angular variable for each interior
point. -/
theorem continuous_and_norm_bound_angularHerglotzKernel {z : ℂ} (hz : z ∈ D) :
    Continuous (fun t ↦ herglotzRieszKernel 0 z (unitCirclePoint t)) ∧
      ∀ t, ‖herglotzRieszKernel 0 z (unitCirclePoint t)‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) := by
  have hn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hne (t : ℝ) : unitCirclePoint t - z ≠ 0 := by
    refine sub_ne_zero.2 fun he ↦ ?_
    rw [← he, norm_unitCirclePoint] at hn
    exact (lt_irrefl _) hn
  simp only [herglotzRieszKernel_def, sub_zero]
  have hc : Continuous unitCirclePoint := by unfold unitCirclePoint; fun_prop
  refine ⟨(hc.add continuous_const).div (hc.sub continuous_const) hne, fun t ↦ ?_⟩
  rw [norm_div]
  exact (div_le_div_of_nonneg_right
    ((norm_add_le _ _).trans_eq (by rw [norm_unitCirclePoint])) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (sub_pos.2 hn)
        (one_sub_norm_le_norm_unitCirclePoint_sub z t))

/-- The angular Herglotz kernel is integrable against every finite angular measure. -/
theorem integrable_angularHerglotzKernel {z : ℂ} (hz : z ∈ D)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun t ↦ herglotzRieszKernel 0 z (unitCirclePoint t)) ν := by
  obtain ⟨hc, hB⟩ := continuous_and_norm_bound_angularHerglotzKernel hz
  exact (memLp_top_of_bound hc.aestronglyMeasurable _ (ae_of_all _ hB)).integrable le_top

/-- Multiplication by the angular Herglotz kernel preserves integrability of real data. -/
theorem integrable_angularHerglotzKernel_mul {h : ℝ → ℝ} (hh : Integrable h σ)
    {z : ℂ} (hz : z ∈ D) :
    Integrable (fun t ↦ herglotzRieszKernel 0 z (unitCirclePoint t) * (h t : ℂ)) σ := by
  obtain ⟨hc, hB⟩ := continuous_and_norm_bound_angularHerglotzKernel hz
  refine (hh.norm.const_mul ((1 + ‖z‖) / (1 - ‖z‖))).mono'
    (hc.aestronglyMeasurable.mul hh.ofReal.aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hB t) (norm_nonneg _)

/-- The real part of the angular Herglotz kernel is the angular Poisson kernel. -/
theorem re_angularHerglotzKernel (z : ℂ) (t : ℝ) :
    (herglotzRieszKernel 0 z (unitCirclePoint t)).re = angularPoissonKernel z t := by
  rw [angularPoissonKernel_eq_poissonKernel, poissonKernel_eq_re_herglotzRieszKernel]
  rfl

/-- Real part of the Herglotz integral of a finite angular measure. -/
theorem re_integral_angularHerglotzKernel {z : ℂ} (hz : z ∈ D)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    (∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) ∂ν).re =
      ∫ t, angularPoissonKernel z t ∂ν := by
  change Complex.reCLM (∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) ∂ν) = _
  rw [← Complex.reCLM.integral_comp_comm (integrable_angularHerglotzKernel hz ν)]
  simp only [Complex.reCLM_apply, re_angularHerglotzKernel]

/-- Real part of the Herglotz integral of an integrable angular density. -/
theorem re_integral_angularHerglotzKernel_mul {h : ℝ → ℝ} (hh : Integrable h σ)
    {z : ℂ} (hz : z ∈ D) :
    (∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) * (h t : ℂ) ∂σ).re =
      ∫ t, angularPoissonKernel z t * h t ∂σ := by
  change Complex.reCLM (∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) * (h t : ℂ) ∂σ) = _
  rw [← Complex.reCLM.integral_comp_comm (integrable_angularHerglotzKernel_mul hh hz)]
  simp only [Complex.reCLM_apply, mul_re, ofReal_re, ofReal_im, mul_zero,
    sub_zero, re_angularHerglotzKernel]

/-- The positive Herglotz representation can be expressed using a measure carried by one
half-open angular period. -/
theorem exists_isFiniteMeasure_eq_angularHerglotzIntegral_add {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F D) (hre : ∀ z ∈ D, 0 ≤ (F z).re) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν Jᶜ = 0 ∧ ∀ z ∈ D,
      F z = (∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) ∂ν) + ((F 0).im : ℂ) * I := by
  obtain ⟨μ, hμ, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add hF hre
  let ν := μ.map circlePeriodArg
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ _
  refine ⟨ν, inferInstance, ?_, fun z hz ↦ ?_⟩
  · have hset : circlePeriodArg ⁻¹' Jᶜ = ∅ := by
      ext ζ
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact circlePeriodArg_mem ζ
    rw [Measure.map_apply measurable_circlePeriodArg measurableSet_Ioc.compl, hset, measure_empty]
  rw [hrep z hz, Measure.herglotzTransform_def,
    integral_map measurable_circlePeriodArg.aemeasurable
      (continuous_and_norm_bound_angularHerglotzKernel hz).1.aestronglyMeasurable]
  congr 1
  apply integral_congr_ae
  filter_upwards with ζ
  simp only [unitCirclePoint_circlePeriodArg, herglotzRieszKernel_def, sub_zero]

end CKMA
