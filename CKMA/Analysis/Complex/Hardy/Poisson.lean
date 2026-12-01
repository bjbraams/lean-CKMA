/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Hardy.Basic
public import Mathlib.Analysis.Complex.Poisson

import CKMA.Analysis.Complex.Hardy.Radial
import CKMA.Analysis.Complex.Univalent.CirclePairing
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Poisson representation in angular coordinates

The Poisson formula for a radial restriction passes to the boundary by dominated
convergence along the almost everywhere convergent radial subsequence. The
positive kernel has mass one, so the interior supremum of the extension is
bounded by the essential supremum of the data. On a Stolz region the kernel is
bounded by a translated and rescaled inverse-square kernel in the angular
coordinate.

Source: GAPS 42.1. The representation uses Mathlib's
`DiffContOnCl.circleAverage_poissonKernel_smul`.
-/

public noncomputable section

open Complex Filter Function Metric Set Topology MeasureTheory
open scoped ENNReal ComplexConjugate Real

namespace CKMA

/-- The angular Poisson kernel for the disk is the kernel on the parametrized unit circle. -/
def angularPoissonKernel (z : ℂ) (t : ℝ) : ℝ :=
  poissonKernel 0 z (unitCirclePoint t)

/-- The angular kernel is the disk Poisson kernel evaluated at the circle point. -/
theorem angularPoissonKernel_eq_poissonKernel (z : ℂ) (t : ℝ) :
    angularPoissonKernel z t = poissonKernel 0 z (unitCirclePoint t) := by
  rw [angularPoissonKernel]

/-- The angular kernel is a quotient of squared distances. -/
theorem angularPoissonKernel_def (z : ℂ) (t : ℝ) :
    angularPoissonKernel z t = (1 - ‖z‖ ^ 2) / ‖unitCirclePoint t - z‖ ^ 2 := by
  rw [angularPoissonKernel, poissonKernel_def, sub_zero, sub_zero, norm_unitCirclePoint, one_pow]

/-- Every point of the unit circle is at distance at least (1-|z|) from an interior point. -/
theorem one_sub_norm_le_norm_unitCirclePoint_sub (z : ℂ) (t : ℝ) :
    1 - ‖z‖ ≤ ‖unitCirclePoint t - z‖ := by
  simpa only [norm_unitCirclePoint] using norm_sub_norm_le (unitCirclePoint t) z

/-- The angular Poisson kernel is continuous, nonnegative and bounded for a fixed disk point. -/
theorem angularPoissonKernel_properties {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Continuous (angularPoissonKernel z) ∧
      ∀ t, 0 ≤ angularPoissonKernel z t ∧ angularPoissonKernel z t ≤ 1 / (1 - ‖z‖) ^ 2 := by
  have hz1 := mem_ball_zero_iff.mp hz
  have hδ := sub_pos.mpr hz1
  have hden (t : ℝ) : 0 < ‖unitCirclePoint t - z‖ :=
    hδ.trans_le (one_sub_norm_le_norm_unitCirclePoint_sub z t)
  constructor
  · rw [show angularPoissonKernel z = (fun t ↦
      (1 - ‖z‖ ^ 2) / ‖unitCirclePoint t - z‖ ^ 2) from funext (angularPoissonKernel_def z)]
    have hc : Continuous (fun t : ℝ ↦ ‖unitCirclePoint t - z‖ ^ 2) := by
      unfold unitCirclePoint
      fun_prop
    exact (continuous_const : Continuous (fun _ : ℝ ↦ 1 - ‖z‖ ^ 2)).div hc
      (fun t ↦ pow_ne_zero 2 (hden t).ne')
  · intro t
    rw [angularPoissonKernel_def]
    have hnum : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    refine ⟨div_nonneg hnum (sq_nonneg _), ?_⟩
    exact (div_le_div_of_nonneg_right (sub_le_self 1 (sq_nonneg _)) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hδ)
        (pow_le_pow_left₀ hδ.le (one_sub_norm_le_norm_unitCirclePoint_sub z t) 2))

/-- The Poisson formula on the unit disk applied to a radial restriction of a holomorphic
function. -/
theorem integral_angularPoissonKernel_smul_radial {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr : r ∈ Ioo 0 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (∫ t, angularPoissonKernel z t • f ((r : ℂ) * unitCirclePoint t)
      ∂normalizedAngularMeasure) = f ((r : ℂ) * z) := by
  have hscale : MapsTo (fun w : ℂ ↦ (r : ℂ) * w) (closedBall 0 1) (ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.mp hw)).trans_lt hr.2
  have hfd : DifferentiableOn ℂ (fun w : ℂ ↦ f ((r : ℂ) * w)) (closedBall 0 1) :=
    hf.comp (by fun_prop) hscale
  have hF : DiffContOnCl ℂ (fun w : ℂ ↦ f ((r : ℂ) * w)) (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball _ one_ne_zero]
  have h := hF.circleAverage_poissonKernel_smul hz
  rw [integral_normalizedAngularMeasure, ← h]
  simp only [Real.circleAverage, circleMap_zero_eq, ofReal_one, one_mul,
    angularPoissonKernel, unitCirclePoint_def]
  rfl

/-- The angular Poisson kernel integrates to one for every interior point. -/
theorem integral_angularPoissonKernel {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∫ t, angularPoissonKernel z t ∂normalizedAngularMeasure = 1 := by
  have h := integral_angularPoissonKernel_smul_radial
    (f := fun _ ↦ (1 : ℂ)) (differentiableOn_const _)
    (r := 1 / 2) (by constructor <;> norm_num) hz
  apply ofReal_injective
  simp only [Complex.real_smul, mul_one, integral_complex_ofReal, ofReal_one] at h ⊢
  exact h

/-- A bounded holomorphic disk function is the Poisson extension of a bounded measurable
boundary function supported on the chosen angular period. -/
theorem exists_poissonIntegral_of_memHardyInfinity {f : ℂ → ℂ} (hf : MemHardyInfinity f) :
    ∃ g : ℝ → ℂ, Measurable g ∧ (∀ t ∉ Ioc (0 : ℝ) (2 * π), g t = 0) ∧
      (∀ᵐ t ∂normalizedAngularMeasure, ‖g t‖ ≤ (diskSupGauge f).toReal) ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z =
        ∫ t, angularPoissonKernel z t • g t ∂normalizedAngularMeasure := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  obtain ⟨r, hr, hrt, g, hg, hgs, hb, hF⟩ := exists_seq_tendsto_ae_radial_of_memHardyInfinity hf
  let F n := fun t ↦ f ((r n : ℂ) * unitCirclePoint t)
  refine ⟨g, hg, hgs, hb, fun z hz ↦ ?_⟩
  let b := 1 / (1 - ‖z‖) ^ 2
  let K := angularPoissonKernel z
  let M := (diskSupGauge f).toReal
  obtain ⟨hKc, hKb⟩ := angularPoissonKernel_properties hz
  have hFn n : AEStronglyMeasurable (fun t ↦ K t • F n t) normalizedAngularMeasure :=
    (hKc.smul (continuous_radial_and_norm_le hf (hr n)).1).aestronglyMeasurable
  have hBound (n : ℕ) : ∀ᵐ t ∂normalizedAngularMeasure, ‖K t • F n t‖ ≤ b * M := by
    refine ae_of_all _ (fun t ↦ ?_)
    have hpoint := hKb t
    rw [norm_smul, Real.norm_of_nonneg hpoint.1]
    exact mul_le_mul hpoint.2 ((continuous_radial_and_norm_le hf (hr n)).2 t)
      (norm_nonneg _) (by positivity)
  have hlim : ∀ᵐ t ∂normalizedAngularMeasure,
      Tendsto (fun n ↦ K t • F n t) atTop (𝓝 (K t • g t)) := by
    filter_upwards [hF] with t ht
    exact tendsto_const_nhds.smul ht
  have hI := tendsto_integral_of_dominated_convergence (fun _ ↦ b * M)
    hFn (integrable_const _) hBound hlim
  have hIEq (n : ℕ) : (∫ t, K t • F n t ∂normalizedAngularMeasure) = f ((r n : ℂ) * z) :=
    integral_angularPoissonKernel_smul_radial hf.1 (hr n) hz
  simp_rw [hIEq] at hI
  have hzr : Tendsto (fun n ↦ (r n : ℂ) * z) atTop (𝓝 z) := by
    simpa only [ofReal_one, one_mul, Function.comp_def] using
      (continuous_ofReal.continuousAt.tendsto.comp hrt).mul_const z
  have hcont := (hf.1.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
  exact tendsto_nhds_unique (hcont.tendsto.comp hzr) hI


/-- The chord length between two angular boundary points is a sine of half their difference. -/
theorem norm_unitCirclePoint_sub (s t : ℝ) :
    ‖unitCirclePoint s - unitCirclePoint t‖ = 2 * |Real.sin ((s - t) / 2)| := by
  have heq : unitCirclePoint s =
      Complex.exp (I * ((s - t : ℝ) : ℂ)) * unitCirclePoint t := by
    rw [unitCirclePoint_def, unitCirclePoint_def, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = ‖(Complex.exp (I * ((s - t : ℝ) : ℂ)) - 1) * unitCirclePoint t‖ := by
      rw [sub_mul, one_mul, ← heq]
    _ = _ := by
      rw [norm_mul, norm_unitCirclePoint, mul_one, norm_exp_I_mul_ofReal_sub_one,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- On angular differences of at most pi, the chord controls the angular distance. -/
theorem abs_sub_le_mul_norm_unitCirclePoint_sub {s t : ℝ} (hst : |s - t| ≤ π) :
    |s - t| ≤ (π / 2) * ‖unitCirclePoint s - unitCirclePoint t‖ := by
  have hh : |(s - t) / 2| ≤ π / 2 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have h := Real.mul_abs_le_abs_sin hh
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [norm_unitCirclePoint_sub]
  calc
    |s - t| = π * (2 / π * (|s - t| / 2)) := by field_simp [Real.pi_ne_zero]
    _ ≤ π * |Real.sin ((s - t) / 2)| := mul_le_mul_of_nonneg_left h Real.pi_pos.le
    _ = (π / 2) * (2 * |Real.sin ((s - t) / 2)|) := by ring

/-- Two distinct angles whose positive difference is less than one period give distinct circle
points. -/
theorem norm_unitCirclePoint_sub_pos {s t : ℝ} (hst : s ≠ t) (hper : |s - t| < 2 * π) :
    0 < ‖unitCirclePoint s - unitCirclePoint t‖ := by
  rw [norm_unitCirclePoint_sub]
  have hb : |(s - t) / 2| < π := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hn : Real.sin ((s - t) / 2) ≠ 0 := by
    rcases (div_ne_zero (sub_ne_zero.mpr hst) two_ne_zero).lt_or_gt with hneg | hpos
    · have hsin := Real.sin_pos_of_pos_of_lt_pi (x := -((s - t) / 2)) (neg_pos.mpr hneg)
        (by rwa [abs_of_neg hneg] at hb)
      rw [Real.sin_neg, neg_pos] at hsin
      exact hsin.ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by rwa [abs_of_pos hpos] at hb)).ne'
  exact mul_pos two_pos (abs_pos.mpr hn)

/-- A compact angular interval away from an interior angle is a positive chord distance away
from its boundary point. -/
theorem exists_pos_le_norm_unitCirclePoint_sub_of_notMem_ball {t r : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (2 * π)) (hr : 0 < r) (hrt : r ≤ t) :
    ∃ c > 0, ∀ s ∈ Icc (0 : ℝ) (2 * π), s ∉ ball t r →
      c ≤ ‖unitCirclePoint s - unitCirclePoint t‖ := by
  let S := Icc (0 : ℝ) (2 * π) ∩ (ball t r)ᶜ
  have hS : IsCompact S := isCompact_Icc.inter_right isOpen_ball.isClosed_compl
  have hS0 : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, (mul_pos two_pos Real.pi_pos).le⟩, ?_⟩
    rw [mem_compl_iff, mem_ball, dist_comm, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact not_lt_of_ge hrt
  have hcc : Continuous (fun s : ℝ ↦ ‖unitCirclePoint s - unitCirclePoint t‖) := by
    unfold unitCirclePoint
    fun_prop
  obtain ⟨u, hu, hmin⟩ := hS.exists_isMinOn ⟨0, hS0⟩ hcc.continuousOn
  have hne : u ≠ t := fun he ↦ hu.2 (he ▸ mem_ball_self hr)
  have hdiff : |u - t| < 2 * π := abs_lt.mpr ⟨by linarith [ht.2, hu.1.1],
    by linarith [ht.1, hu.1.2]⟩
  exact ⟨_, norm_unitCirclePoint_sub_pos hne hdiff, fun s hs hsb ↦ hmin ⟨hs, hsb⟩⟩

/-- In a fixed Stolz region the angular Poisson kernel is bounded by an inverse-square kernel
centered at the boundary angle. -/
theorem angularPoissonKernel_le_inverseSq {A : ℝ} (hA : 0 ≤ A) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) {s t : ℝ}
    (hzA : ‖z - unitCirclePoint t‖ ≤ A * (1 - ‖z‖)) (hst : |s - t| ≤ π) :
    angularPoissonKernel z s ≤
      (2 * (1 + (π / 2) * (1 + A)) ^ 2) *
        ((1 - ‖z‖) / ((1 - ‖z‖) + |s - t|) ^ 2) := by
  let d := 1 - ‖z‖
  let B := 1 + π / 2 * (1 + A)
  let x := ‖unitCirclePoint s - z‖
  have hd : 0 < d := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hx : d ≤ x := one_sub_norm_le_norm_unitCirclePoint_sub z s
  have hB : 0 < B := by dsimp only [B]; positivity
  have hchord : ‖unitCirclePoint s - unitCirclePoint t‖ ≤ (1 + A) * x := by
    have htri := dist_triangle (unitCirclePoint s) z (unitCirclePoint t)
    simp only [dist_eq_norm] at htri
    exact htri.trans (by nlinarith [hzA, mul_le_mul_of_nonneg_left hx hA])
  have hang := abs_sub_le_mul_norm_unitCirclePoint_sub hst
  have hsum : d + |s - t| ≤ B * x := by
    have h := hang.trans (mul_le_mul_of_nonneg_left hchord Real.pi_div_two_pos.le)
    dsimp only [B]
    linarith
  have hnum : 1 - ‖z‖ ^ 2 ≤ 2 * d := by
    dsimp only [d]
    nlinarith [sq_nonneg (‖z‖ - 1)]
  have hden : 0 < (d + |s - t|) ^ 2 := sq_pos_of_pos (add_pos_of_pos_of_nonneg hd (abs_nonneg _))
  rw [angularPoissonKernel_def]
  calc
    _ ≤ (2 * d) / x ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = (2 * B ^ 2 * d) / (B * x) ^ 2 := by
      rw [mul_pow]
      field_simp [hB.ne', (hd.trans_le hx).ne']
    _ ≤ (2 * B ^ 2 * d) / (d + |s - t|) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hden
        (pow_le_pow_left₀ (by positivity : 0 ≤ d + |s - t|) hsum 2)
    _ = _ := by rw [← mul_div_assoc]

/-- At a positive chord distance from a boundary point, the kernel is bounded by a constant
times the radial gap for nearby disk points. -/
theorem angularPoissonKernel_le_of_le_chord {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    {c s t : ℝ} (hc : 0 < c) (hzt : ‖z - unitCirclePoint t‖ ≤ c / 2)
    (hchord : c ≤ ‖unitCirclePoint s - unitCirclePoint t‖) :
    angularPoissonKernel z s ≤ 2 * (1 - ‖z‖) / (c / 2) ^ 2 := by
  have hz1 := mem_ball_zero_iff.mp hz
  have hdist : c / 2 ≤ ‖unitCirclePoint s - z‖ := by
    have htri := dist_triangle (unitCirclePoint s) z (unitCirclePoint t)
    simp only [dist_eq_norm] at htri
    linarith
  have hnum : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith [sq_nonneg (‖z‖ - 1)]
  rw [angularPoissonKernel_def]
  refine (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans ?_
  exact div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos (half_pos hc))
    (pow_le_pow_left₀ (half_pos hc).le hdist 2)

/-- The nonnegative angular kernel also has mass one in the lower integral. -/
theorem lintegral_angularPoissonKernel {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∫⁻ s, ENNReal.ofReal (angularPoissonKernel z s) ∂normalizedAngularMeasure = 1 := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  obtain ⟨hc, hK⟩ := angularPoissonKernel_properties hz
  have hI : Integrable (angularPoissonKernel z) normalizedAngularMeasure := by
    refine (integrable_const (1 / (1 - ‖z‖) ^ 2)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_of_nonneg (hK s).1]
    exact (hK s).2
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun s ↦ (hK s).1),
    integral_angularPoissonKernel hz, ENNReal.ofReal_one]

/-- The interior supremum of a Poisson extension is bounded by the essential supremum of its
boundary data. -/
theorem diskSupGauge_le_eLpNorm_of_poissonIntegral {f : ℂ → ℂ} {g : ℝ → ℂ} (hg : Measurable g)
    (hrep : ∀ z ∈ ball (0 : ℂ) 1, f z =
      ∫ s, angularPoissonKernel z s • g s ∂normalizedAngularMeasure) :
    diskSupGauge f ≤ eLpNorm g ∞ normalizedAngularMeasure := by
  rw [diskSupGauge_def, eLpNorm_exponent_top hg.aestronglyMeasurable]
  refine iSup_le fun z ↦ iSup_le fun hz ↦ ?_
  rw [hrep z hz, ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hKm : Measurable (fun s : ℝ ↦ ENNReal.ofReal (angularPoissonKernel z s)) :=
    ENNReal.measurable_ofReal.comp (angularPoissonKernel_properties hz).1.measurable
  calc
    _ ≤ ∫⁻ s, ENNReal.ofReal (angularPoissonKernel z s) *
        eLpNormEssSup g normalizedAngularMeasure ∂normalizedAngularMeasure := by
      apply lintegral_mono_ae
      filter_upwards [eNorm_ae_le_eLpNormEssSup g normalizedAngularMeasure] with s hs
      rw [eNorm_smul, Real.eNorm_eq_ofReal ((angularPoissonKernel_properties hz).2 s).1]
      exact mul_le_mul_right hs _
    _ = _ := by
      rw [lintegral_mul_const _ hKm, lintegral_angularPoissonKernel hz, one_mul]

end CKMA
