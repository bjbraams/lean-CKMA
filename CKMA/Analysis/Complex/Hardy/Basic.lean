/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Angular measure and analytic Hardy classes

Normalized Lebesgue measure on one period defines the radial means on the disk.
The Hardy gauge takes the supremum of the radial means for finite exponents and
the disk supremum for the bounded class. Nontangential convergence uses Stolz
regions with arbitrary aperture greater than one.

Source: GAPS 42.1.
-/

public noncomputable section

open Complex Filter Function Metric Set Topology MeasureTheory
open scoped ENNReal ComplexConjugate Real

namespace CKMA

/-- The angular parametrization of the unit circle. -/
@[expose]
def unitCirclePoint (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

/-- The circle point at angle `t` is `exp (t i)`. -/
theorem unitCirclePoint_def (t : ℝ) : unitCirclePoint t = Complex.exp ((t : ℂ) * Complex.I) :=
  rfl

/-- Circle points have norm one. -/
theorem norm_unitCirclePoint (t : ℝ) : ‖unitCirclePoint t‖ = 1 := by
  rw [unitCirclePoint, Complex.norm_exp_ofReal_mul_I]

/-- Normalized angular measure, on a half-open period so each circle point is represented once. -/
@[expose]
def normalizedAngularMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

/-- The normalized angular measure is `(2π)⁻¹` times Lebesgue measure on `(0, 2π]`. -/
theorem normalizedAngularMeasure_def : normalizedAngularMeasure =
    (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi)) :=
  rfl

/-- The radial `p`th mean, retaining infinite values. -/
@[expose]
def hardyRadialMean (p : ℝ) (f : ℂ → ℂ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, (ENNReal.ofReal ‖f ((r : ℂ) * unitCirclePoint t)‖) ^ p ∂normalizedAngularMeasure

/-- The radial mean is the normalized angular integral of `‖f (r e^{it})‖ ^ p`. -/
theorem hardyRadialMean_def (p : ℝ) (f : ℂ → ℂ) (r : ℝ) : hardyRadialMean p f r =
    ∫⁻ t, (ENNReal.ofReal ‖f ((r : ℂ) * unitCirclePoint t)‖) ^ p ∂normalizedAngularMeasure :=
  rfl

/-- The analytic Hardy gauge for finite positive exponents. -/
@[expose]
def hardyGauge (p : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  (⨆ (r : ℝ) (_hr : 0 ≤ r ∧ r < 1), hardyRadialMean p f r) ^ (1 / p)

/-- The Hardy gauge is the `p`th root of the supremum of the radial means over `0 ≤ r < 1`. -/
theorem hardyGauge_def (p : ℝ) (f : ℂ → ℂ) :
    hardyGauge p f = (⨆ (r : ℝ) (_hr : 0 ≤ r ∧ r < 1), hardyRadialMean p f r) ^ (1 / p) :=
  rfl

/-- The positive power of the Hardy gauge recovers the supremum of the radial means. -/
theorem hardyGauge_rpow {p : ℝ} (hp : 0 < p) (f : ℂ → ℂ) :
    (hardyGauge p f) ^ p = ⨆ (r : ℝ) (_hr : 0 ≤ r ∧ r < 1), hardyRadialMean p f r := by
  rw [hardyGauge_def, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

/-- Membership of the analytic Hardy class; theorems require `p>0`. -/
@[expose]
def MemHardyClass (p : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f complexUnitDisk ∧ hardyGauge p f ≠ ∞

/-- Hardy-class membership is holomorphy on the disk with a finite gauge. -/
theorem memHardyClass_iff {p : ℝ} {f : ℂ → ℂ} :
    MemHardyClass p f ↔ DifferentiableOn ℂ f complexUnitDisk ∧ hardyGauge p f ≠ ∞ :=
  Iff.rfl

/-- The extended supremum norm of a function on the disk. -/
@[expose]
def diskSupGauge (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ (z : ℂ) (_hz : z ∈ complexUnitDisk), ENNReal.ofReal ‖f z‖

/-- The disk gauge is the extended supremum of `‖f‖` over the disk. -/
theorem diskSupGauge_def (f : ℂ → ℂ) :
    diskSupGauge f = ⨆ (z : ℂ) (_hz : z ∈ complexUnitDisk), ENNReal.ofReal ‖f z‖ :=
  rfl

/-- Bounded holomorphic functions on the disk. -/
@[expose]
def MemHardyInfinity (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f complexUnitDisk ∧ diskSupGauge f ≠ ∞

/-- Membership in `H^∞` is holomorphy on the disk with a finite supremum. -/
theorem memHardyInfinity_iff {f : ℂ → ℂ} :
    MemHardyInfinity f ↔ DifferentiableOn ℂ f complexUnitDisk ∧ diskSupGauge f ≠ ∞ :=
  Iff.rfl

/-- A nontangential boundary limit, required in every fixed Stolz region. -/
@[expose]
def HasNontangentialLimit (f : ℂ → ℂ) (ζ L : ℂ) : Prop :=
  ∀ A : ℝ, 1 < A → Tendsto f
    (𝓝[{z ∈ complexUnitDisk | ‖z - ζ‖ ≤ A * (1 - ‖z‖)}] ζ) (𝓝 L)

/-- A nontangential limit is a limit within every Stolz region `‖z - ζ‖ ≤ A (1 - ‖z‖)`. -/
theorem hasNontangentialLimit_iff {f : ℂ → ℂ} {ζ L : ℂ} :
    HasNontangentialLimit f ζ L ↔ ∀ A : ℝ, 1 < A → Tendsto f
      (𝓝[{z ∈ complexUnitDisk | ‖z - ζ‖ ≤ A * (1 - ‖z‖)}] ζ) (𝓝 L) :=
  Iff.rfl

/-- Normalized angular measure on one period is a probability measure. -/
theorem isProbabilityMeasure_normalizedAngularMeasure :
    IsProbabilityMeasure normalizedAngularMeasure := by
  constructor
  rw [normalizedAngularMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integration over normalized angular measure is the normalized interval integral. -/
theorem integral_normalizedAngularMeasure (f : ℝ → E) :
    ∫ t, f t ∂normalizedAngularMeasure = (2 * π)⁻¹ • ∫ t in (0 : ℝ)..2 * π, f t := by
  rw [normalizedAngularMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), intervalIntegral.integral_of_le (by positivity)]

/-- Almost every angle for the normalized measure lies in the prescribed angular period. -/
theorem ae_mem_period_normalizedAngularMeasure :
    ∀ᵐ t ∂normalizedAngularMeasure, t ∈ Ioc (0 : ℝ) (2 * π) := by
  rw [ae_iff, normalizedAngularMeasure_def, smul_apply, Measure.restrict_apply'
    measurableSet_Ioc]
  have hset : {a : ℝ | a ∉ Ioc 0 (2 * π)} ∩ Ioc 0 (2 * π) = ∅ := compl_inter_self _
  rw [hset, measure_empty, smul_zero]

/-- The normalized measure is absolutely continuous with respect to angular Lebesgue measure. -/
theorem normalizedAngularMeasure_absolutelyContinuous : normalizedAngularMeasure ≪ volume := by
  rw [normalizedAngularMeasure_def]
  exact Measure.absolutelyContinuous_restrict.smul_left _

/-- Almost every representative angle lies in the interior of its period. -/
theorem ae_mem_open_period_normalizedAngularMeasure :
    ∀ᵐ t ∂normalizedAngularMeasure, t ∈ Ioo (0 : ℝ) (2 * π) := by
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 2 * π := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton (2 * π)
  filter_upwards [ae_mem_period_normalizedAngularMeasure,
    normalizedAngularMeasure_absolutelyContinuous.ae_le hne] with t ht ht'
  exact ⟨ht.1, lt_of_le_of_ne ht.2 ht'⟩

/-- A bounded disk function is pointwise bounded by the real value of its supremum gauge. -/
theorem norm_le_diskSupGauge_toReal {f : ℂ → ℂ} (hfin : diskSupGauge f ≠ ∞)
    {z : ℂ} (hz : z ∈ complexUnitDisk) : ‖f z‖ ≤ (diskSupGauge f).toReal := by
  have hle : ENNReal.ofReal ‖f z‖ ≤ diskSupGauge f :=
    le_iSup_of_le z (le_iSup_of_le hz le_rfl)
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hfin hle

end CKMA
