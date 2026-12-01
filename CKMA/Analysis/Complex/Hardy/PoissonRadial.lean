/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Hardy.Poisson
public import Mathlib.MeasureTheory.Function.UniformIntegrable

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Poisson smoothing on radial circles

The angular Poisson kernel is symmetric on every concentric circle and
preserves the angular integral. A threshold decomposition bounds its
integrals on small sets uniformly over the radius. Weighted
Cauchy–Schwarz bounds the square of a Poisson average by the corresponding
average of the square.

Source: GAPS 42.1.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace CKMA

local notation "μ" => normalizedAngularMeasure

/-- The angular kernel on a radial restriction is symmetric in its two angles. -/
theorem angularPoissonKernel_radial_comm (r s t : ℝ) :
    angularPoissonKernel ((r : ℂ) * unitCirclePoint s) t =
      angularPoissonKernel ((r : ℂ) * unitCirclePoint t) s := by
  have heq : ‖unitCirclePoint t - (r : ℂ) * unitCirclePoint s‖ ^ 2 =
      ‖unitCirclePoint s - (r : ℂ) * unitCirclePoint t‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_sub]
    simp only [Complex.normSq_eq_norm_sq, norm_unitCirclePoint, one_pow,
      mul_one, map_mul, conj_ofReal, Complex.mul_re, Complex.mul_im, conj_re, conj_im,
      ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  simp only [angularPoissonKernel_def, norm_mul, norm_unitCirclePoint, mul_one, heq]

/-- At each disk point the angular Poisson kernel is a bounded multiplier on L¹. -/
theorem integrable_angularPoissonKernel_mul {h : ℝ → ℝ} (hh : Integrable h μ)
    {z : ℂ} (hz : z ∈ complexUnitDisk) :
    Integrable (fun t ↦ angularPoissonKernel z t * h t) μ := by
  obtain ⟨hc, hP⟩ := angularPoissonKernel_properties hz
  refine (hh.norm.const_mul (1 / (1 - ‖z‖) ^ 2)).mono'
    (hc.aestronglyMeasurable.mul hh.aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (hP t).1]
  exact mul_le_mul_of_nonneg_right (hP t).2 (norm_nonneg _)

/-- The angular kernel at a fixed radius is jointly measurable and uniformly bounded in both
angular arguments. -/
private theorem angularPoissonKernel_radial_bounded {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Measurable (fun x : ℝ × ℝ ↦ angularPoissonKernel ((r : ℂ) * unitCirclePoint x.1) x.2) ∧
      ∀ s t : ℝ, 0 ≤ angularPoissonKernel ((r : ℂ) * unitCirclePoint s) t ∧
        angularPoissonKernel ((r : ℂ) * unitCirclePoint s) t ≤ 1 / (1 - r) ^ 2 := by
  constructor
  · simp_rw [angularPoissonKernel_def, unitCirclePoint_def]
    fun_prop
  intro s t
  have hn : ‖(r : ℂ) * unitCirclePoint s‖ = r := by
    rw [norm_mul, norm_unitCirclePoint, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
  have hz : (r : ℂ) * unitCirclePoint s ∈ ball 0 1 :=
    mem_ball_zero_iff.mpr (by rw [hn]; exact hr.2)
  simpa only [hn] using (angularPoissonKernel_properties hz).2 t

/-- The angular kernel times integrable data is integrable on the product of two angular
periods at any fixed radius inside the disk. -/
private theorem integrable_prod_angularPoissonKernel_mul_radial {h : ℝ → ℝ} (hh : Integrable h μ)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Integrable (fun x : ℝ × ℝ ↦
      angularPoissonKernel ((r : ℂ) * unitCirclePoint x.1) x.2 * h x.2) (Measure.prod μ μ) := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  obtain ⟨hm, hB⟩ := angularPoissonKernel_radial_bounded hr
  refine ((hh.norm.comp_snd μ).const_mul (1 / (1 - r) ^ 2)).mono'
    (hm.aestronglyMeasurable.mul (hh.comp_snd μ).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (hB x.1 x.2).1]
  exact mul_le_mul_of_nonneg_right (hB x.1 x.2).2 (norm_nonneg _)

/-- The Poisson averages of integrable data are integrable over every interior circle. -/
theorem integrable_angularPoissonIntegral_radial {h : ℝ → ℝ} (hh : Integrable h μ)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Integrable (fun s ↦ ∫ t, angularPoissonKernel ((r : ℂ) * unitCirclePoint s) t * h t ∂μ) μ := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  exact (integrable_prod_angularPoissonKernel_mul_radial hh hr).integral_prod_left

/-- Angular averaging of Poisson-smoothed integrable data preserves the integral. -/
theorem integral_integral_angularPoissonKernel_mul_radial {h : ℝ → ℝ} (hh : Integrable h μ)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    (∫ s, ∫ t, angularPoissonKernel ((r : ℂ) * unitCirclePoint s) t * h t ∂μ ∂μ) =
      ∫ t, h t ∂μ := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  have hi := integrable_prod_angularPoissonKernel_mul_radial hh hr
  rw [integral_integral_swap hi]
  apply MeasureTheory.integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have hz : (r : ℂ) * unitCirclePoint t ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_unitCirclePoint, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact hr.2
  simp_rw [angularPoissonKernel_radial_comm r _ t]
  rw [integral_mul_const, integral_angularPoissonKernel hz, one_mul]

/-- The angular Poisson integral of square-integrable data satisfies the weighted
Cauchy–Schwarz inequality with mass-one weight. -/
theorem sq_integral_angularPoissonKernel_mul_le {h : ℝ → ℝ} (hh : MemLp h 2 μ)
    {z : ℂ} (hz : z ∈ complexUnitDisk) :
    (∫ t, angularPoissonKernel z t * h t ∂μ) ^ 2 ≤
      ∫ t, angularPoissonKernel z t * h t ^ 2 ∂μ := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  obtain ⟨hPc, hP⟩ := angularPoissonKernel_properties hz
  let A (t : ℝ) := √(angularPoissonKernel z t)
  let B (t : ℝ) := A t * h t
  have hAsq (t : ℝ) : A t ^ 2 = angularPoissonKernel z t := Real.sq_sqrt (hP t).1
  have hBsq (t : ℝ) : B t ^ 2 = angularPoissonKernel z t * h t ^ 2 := by
    rw [show B t = A t * h t from rfl, mul_pow, hAsq]
  have hAB (t : ℝ) : A t * B t = angularPoissonKernel z t * h t := by
    rw [show B t = A t * h t from rfl, ← mul_assoc, ← pow_two, hAsq]
  have hc : AEStronglyMeasurable A μ := hPc.sqrt.aestronglyMeasurable
  have hAi : MemLp A 2 μ := (memLp_two_iff_integrable_sq hc).2 (by
    simp only [hAsq]
    simpa only [mul_one] using integrable_angularPoissonKernel_mul (integrable_const 1) hz)
  have hBm : AEStronglyMeasurable B μ := hc.mul hh.aestronglyMeasurable
  have hBi : MemLp B 2 μ := (memLp_two_iff_integrable_sq hBm).2 (by
    simp only [hBsq]
    exact integrable_angularPoissonKernel_mul hh.integrable_sq hz)
  simpa only [hAsq, hBsq, hAB, integral_angularPoissonKernel hz, one_mul] using
    TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hAi hBi

/-- The integrals of the positive tails of nonnegative integrable data can be made arbitrarily
small by taking the threshold large. -/
private theorem exists_integral_posTail_lt {h : ℝ → ℝ} (hh : Integrable h μ)
    (h₀ : ∀ t, 0 ≤ h t) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, (∫ t, max (h t - C) 0 ∂μ) < ε := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  let G (n : ℕ) (t : ℝ) := max (h t - ((n : ℝ) + 1)) 0
  have hGm (n : ℕ) : AEStronglyMeasurable (G n) μ :=
    ((hh.sub (integrable_const ((n : ℝ) + 1))).pos_part).aestronglyMeasurable
  have hGb (n : ℕ) (t : ℝ) : ‖G n t‖ ≤ h t := by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (by positivity)) (h₀ t)
  have hGt (t : ℝ) : Tendsto (fun n ↦ G n t) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (h t)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    symm
    exact max_eq_right (sub_nonpos.2 (hN.trans (by exact_mod_cast
      (hn.trans (Nat.le_succ n)))))
  have hI : Tendsto (fun n ↦ ∫ t, G n t ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence h hGm hh
      (fun n ↦ ae_of_all _ (hGb n)) (ae_of_all _ hGt)
  obtain ⟨n, hn⟩ := (hI.eventually_lt_const hε).exists
  exact ⟨(n : ℝ) + 1, by positivity, hn⟩

/-- The set integral of nonnegative Poisson-smoothed data is bounded by the contribution from
a fixed threshold plus the full positive tail beyond that threshold. -/
private theorem setIntegral_angularPoissonIntegral_le {h : ℝ → ℝ} (hh : Integrable h μ)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) {C : ℝ} (s : Set ℝ) :
    (∫ u in s, ∫ t, angularPoissonKernel ((r : ℂ) * unitCirclePoint u) t * h t ∂μ ∂μ)
      ≤ C * Measure.real μ s + ∫ t, max (h t - C) 0 ∂μ := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  let H : ℝ → ℝ := fun t ↦ max (h t - C) 0
  have hH : Integrable H μ := (hh.sub (integrable_const C)).pos_part
  let P (g : ℝ → ℝ) (u : ℝ) :=
    ∫ t, angularPoissonKernel ((r : ℂ) * unitCirclePoint u) t * g t ∂μ
  have hPh := integrable_angularPoissonIntegral_radial hh hr
  have hPH := integrable_angularPoissonIntegral_radial hH hr
  have hbound (u : ℝ) : P h u ≤ C + P H u := by
    have hu : (r : ℂ) * unitCirclePoint u ∈ complexUnitDisk := by
      change (r : ℂ) * unitCirclePoint u ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, norm_mul, norm_unitCirclePoint, mul_one, norm_real,
        Real.norm_eq_abs, abs_of_nonneg hr.1]
      exact hr.2
    have hC := integrable_angularPoissonKernel_mul (h := fun _ ↦ C) (integrable_const C) hu
    have hPu := integrable_angularPoissonKernel_mul hH hu
    calc
      _ ≤ ∫ t, angularPoissonKernel ((r : ℂ) * unitCirclePoint u) t * (C + H t) ∂μ :=
        integral_mono (integrable_angularPoissonKernel_mul hh hu)
          (integrable_angularPoissonKernel_mul ((integrable_const C).add hH) hu)
          (fun t ↦ mul_le_mul_of_nonneg_left
            (by dsimp only [H]; linarith [le_max_left (h t - C) 0])
            ((angularPoissonKernel_properties hu).2 t).1)
      _ = _ := by
        simp only [P, mul_add]
        rw [integral_add hC hPu, integral_mul_const, integral_angularPoissonKernel hu, one_mul]
  change (∫ u in s, P h u ∂μ) ≤ _
  calc
    _ ≤ ∫ u in s, C + P H u ∂μ :=
      integral_mono hPh.integrableOn ((integrable_const C).add hPH).integrableOn hbound
    _ = C * Measure.real μ s + ∫ u in s, P H u ∂μ := by
      rw [integral_add (integrable_const C) hPH.integrableOn, setIntegral_const, smul_eq_mul,
        mul_comm (Measure.real μ s)]
    _ ≤ _ := by
      apply add_le_add_right
      have hPHpos (u : ℝ) : 0 ≤ P H u :=
        integral_nonneg fun t ↦ mul_nonneg ((angularPoissonKernel_radial_bounded hr).2 u t).1
          (le_max_right _ _)
      exact (setIntegral_le_integral hPH (ae_of_all _ hPHpos)).trans_eq
        (integral_integral_angularPoissonKernel_mul_radial hH hr)

/-- The angular Poisson averages of fixed nonnegative integrable data are uniformly integrable
over all interior radii. -/
theorem unifIntegrable_angularPoissonIntegral_radial {h : ℝ → ℝ} (hh : Integrable h μ)
    (h₀ : ∀ t, 0 ≤ h t) :
    UnifIntegrable (fun r : Ico (0 : ℝ) 1 ↦ fun s ↦
      ∫ t, angularPoissonKernel ((r.1 : ℂ) * unitCirclePoint s) t * h t ∂μ) 1 μ := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  refine unifIntegrable_iff'.2 fun ε hε ↦ ?_
  by_cases hfin : ε = ∞
  · exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ hfin ▸ le_top⟩
  let e := ε.toReal / 2
  have he : 0 < e := half_pos (ENNReal.toReal_pos hε.ne' hfin)
  obtain ⟨C, hC, htail⟩ := exists_integral_posTail_lt hh h₀ he
  refine ⟨ENNReal.ofReal (e / C), ENNReal.ofReal_pos.2 (div_pos he hC), fun r s _ hs ↦ ?_⟩
  let P (u : ℝ) := ∫ t, angularPoissonKernel ((r.1 : ℂ) * unitCirclePoint u) t * h t ∂μ
  have hp := integrable_angularPoissonIntegral_radial hh r.2
  have hp₀ (u : ℝ) : 0 ≤ P u := integral_nonneg fun t ↦
    mul_nonneg ((angularPoissonKernel_radial_bounded r.2).2 u t).1 (h₀ t)
  have hs' : Measure.real μ s ≤ e / C := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg he.le hC.le))
  have hsC : C * Measure.real μ s ≤ e := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp hs'
  have hb := setIntegral_angularPoissonIntegral_le hh r.2 (C := C) s
  change eLpNorm P 1 (Measure.restrict μ s) ≤ _
  have hnorm : (∫ u in s, ‖P u‖ ∂μ) = ∫ u in s, P u ∂μ :=
    MeasureTheory.integral_congr_ae (ae_of_all _ fun u ↦ Real.norm_of_nonneg (hp₀ u))
  rw [eLpNorm_one_eq_lintegral_eNorm hp.integrableOn.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hp.integrableOn,
    hnorm, ← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (by dsimp only [e] at hsC htail; linarith)

end CKMA
