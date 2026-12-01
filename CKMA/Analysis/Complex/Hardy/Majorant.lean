/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Hardy.Poisson
public import Mathlib.Analysis.Complex.Poisson

import CKMA.Analysis.Complex.Hardy.Submean
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Harmonic majorants of finite Hardy functions

The half-power of the modulus of a finite Hardy function has radial
restrictions bounded in real L². A weak limit of those restrictions is the
boundary data of a Poisson majorant. The Herglotz–Riesz integral realizes
that majorant as the real part of a holomorphic function.

Source: GAPS 42.1.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal InnerProductSpace Interval

namespace CKMA

local notation "μ" => normalizedAngularMeasure

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every bounded sequence in a real Hilbert space has a weak limit along a filter finer than
the cofinite filter. -/
private theorem exists_tendsto_inner_of_norm_bounded (u : ℕ → H) (C : ℝ) (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ (l : Filter ℕ), l.NeBot ∧ l ≤ atTop ∧ ∃ x : H, ‖x‖ ≤ C ∧ ∀ y : H,
      Tendsto (fun n ↦ ⟪u n, y⟫_ℝ) l (𝓝 ⟪x, y⟫_ℝ) := by
  let v : ℕ → WeakDual ℝ H := fun n ↦
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (u n))
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hv : ∀ n, v n ∈ WeakDual.toStrongDual ⁻¹'
      closedBall (0 : StrongDual ℝ H) C := by
    intro n
    simpa [v] using hu n
  have hmap : (↑(l.map v) : Filter (WeakDual ℝ H)) ≤
      𝓟 (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) C) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact Filter.eventually_map.2 (Filter.Eventually.of_forall hv)
  obtain ⟨v₀, hv₀B, hv₀⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) C).ultrafilter_le_nhds (l.map v) hmap
  have hn : ‖WeakDual.toStrongDual v₀‖ ≤ C := mem_closedBall_zero_iff.1 hv₀B
  refine ⟨l, inferInstance, Ultrafilter.of_le _,
    (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual v₀), ?_, fun y ↦ ?_⟩
  · simpa only [LinearIsometryEquiv.norm_map] using hn
  have hv₀' : Tendsto v ↑l (𝓝 v₀) := by
    rwa [Tendsto, ← Ultrafilter.coe_map]
  simpa only [Function.comp_def, v, StrongDual.toWeakDual_apply,
    InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_symm_apply,
    WeakDual.toStrongDual_apply]
    using (WeakDual.eval_continuous y).continuousAt.tendsto.comp hv₀'
end

/-- A finite Hardy gauge bounds the supremum of the powered radial means. -/
theorem iSup_hardyRadialMean_ne_top {f : ℂ → ℂ} {p : ℝ}
    (hp : 0 < p) (hf : MemHardyClass p f) :
    (⨆ (r : ℝ) (_hr : 0 ≤ r ∧ r < 1), hardyRadialMean p f r) ≠ ∞ := by
  intro htop
  exact hf.2 (by rw [hardyGauge_def, htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hp)])

/-- The positive power of a holomorphic radial norm is integrable on each smaller circle. -/
theorem integrable_norm_rpow_radial_of_differentiableOn {f : ℂ → ℂ} {p : ℝ}
    (hp : 0 < p) (hf : DifferentiableOn ℂ f complexUnitDisk) {r : ℝ} (hr : r ∈ Ico 0 1) :
    Integrable (fun t ↦ ‖f ((r : ℂ) * unitCirclePoint t)‖ ^ p) μ := by
  have hc := (continuous_radial_of_differentiableOn hf hr).norm.rpow_const
    (fun _ ↦ Or.inr hp.le)
  rw [normalizedAngularMeasure_def]
  apply Integrable.smul_measure _
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne')
  exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- The angular integral of the powered radial norm is the radial mean. -/
theorem hardyRadialMean_eq_ofReal_integral_of_differentiableOn {f : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : DifferentiableOn ℂ f complexUnitDisk) {r : ℝ} (hr : r ∈ Ico 0 1) :
    hardyRadialMean p f r =
      ENNReal.ofReal (∫ t, ‖f ((r : ℂ) * unitCirclePoint t)‖ ^ p ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_rpow_radial_of_differentiableOn hp hf hr)
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _), hardyRadialMean_def]
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- The positive power of a radial norm is integrable for a Hardy function. -/
theorem integrable_norm_rpow_radial {f : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : MemHardyClass p f) {r : ℝ} (hr : r ∈ Ico 0 1) :
    Integrable (fun t ↦ ‖f ((r : ℂ) * unitCirclePoint t)‖ ^ p) μ :=
  integrable_norm_rpow_radial_of_differentiableOn hp hf.1 hr

/-- The angular integral of the powered radial norm is the radial mean of a Hardy function. -/
theorem hardyRadialMean_eq_ofReal_integral {f : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : MemHardyClass p f) {r : ℝ} (hr : r ∈ Ico 0 1) :
    hardyRadialMean p f r =
      ENNReal.ofReal (∫ t, ‖f ((r : ℂ) * unitCirclePoint t)‖ ^ p ∂μ) :=
  hardyRadialMean_eq_ofReal_integral_of_differentiableOn hp hf.1 hr

/-- The powered norms with half the Hardy exponent lie in a bounded ball of real L². -/
private theorem exists_bound_memLp_norm_rpow_half {f : ℂ → ℂ} {p : ℝ}
    (hp : 0 < p) (hf : MemHardyClass p f) :
    ∃ C : ℝ, C ^ 2 = (⨆ (r : ℝ) (_hr : 0 ≤ r ∧ r < 1), hardyRadialMean p f r).toReal ∧
      ∀ r ∈ Ico (0 : ℝ) 1, ∃ h : MemLp (fun t ↦ ‖f ((r : ℂ) * unitCirclePoint t)‖ ^ (p / 2)) 2 μ,
        ‖h.toLp _‖ ≤ C := by
  let S := ⨆ (r : ℝ) (_hr : 0 ≤ r ∧ r < 1), hardyRadialMean p f r
  refine ⟨√S.toReal, Real.sq_sqrt ENNReal.toReal_nonneg, fun r hr ↦ ?_⟩
  let F : ℝ → ℝ := fun t ↦ ‖f ((r : ℂ) * unitCirclePoint t)‖ ^ (p / 2)
  have hF0 (t : ℝ) : 0 ≤ F t := Real.rpow_nonneg (norm_nonneg _) _
  have hFs (t : ℝ) : F t ^ 2 = ‖f ((r : ℂ) * unitCirclePoint t)‖ ^ p := by
    dsimp [F]
    rw [← Real.rpow_mul_natCast (norm_nonneg _) (p / 2) (2 : ℕ)]
    norm_num
  have hFc : Continuous F :=
    (continuous_radial_of_differentiableOn hf.1 hr).norm.rpow_const (fun _ ↦ Or.inr (by positivity))
  have hF : MemLp F 2 μ := (memLp_two_iff_integrable_sq hFc.aestronglyMeasurable).2
    (by simpa only [hFs] using integrable_norm_rpow_radial hp hf hr)
  refine ⟨hF, (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_⟩
  rw [hF.norm_toLp_sq, Real.sq_sqrt ENNReal.toReal_nonneg]
  simp only [Real.norm_of_nonneg (hF0 _), hFs]
  have hle : hardyRadialMean p f r ≤ S := le_iSup_of_le r (le_iSup_of_le hr le_rfl)
  have hle' := ENNReal.toReal_mono (iSup_hardyRadialMean_ne_top hp hf) hle
  rwa [hardyRadialMean_eq_ofReal_integral hp hf hr,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))] at hle'

/-- The real L² pairing equals the integral of a product of chosen representatives. -/
private theorem inner_real_Lp_eq_integral {u v : Lp ℝ 2 μ} {g h : ℝ → ℝ}
    (hu : (u : ℝ → ℝ) =ᵐ[μ] g) (hv : (v : ℝ → ℝ) =ᵐ[μ] h) :
    ⟪u, v⟫_ℝ = ∫ t, h t * g t ∂μ := by
  rw [L2.inner_def]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [hu, hv] with t hut hvt
  rw [hut, hvt]
  rfl

/-- The integral of the squared modulus of a representative of a real L² class is its squared
norm, expressed in extended nonnegative reals. -/
private theorem lintegral_ofReal_norm_sq_eq_of_ae_eq_Lp {x : Lp ℝ 2 μ} {h : ℝ → ℝ}
    (heq : (x : ℝ → ℝ) =ᵐ[μ] h) :
    (∫⁻ t, (ENNReal.ofReal ‖h t‖) ^ 2 ∂μ) = ENNReal.ofReal (‖x‖ ^ 2) := by
  have hh : MemLp h 2 μ := (Lp.memLp x).ae_eq heq
  have heq₂ : (∫ t, h t ^ 2 ∂μ) = ‖x‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact MeasureTheory.integral_congr_ae (heq.mono fun t ht ↦ by
      simp only [ht, Real.norm_eq_abs, sq_abs])
  rw [← heq₂, ofReal_integral_eq_lintegral_ofReal hh.integrable_sq
    (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun t ↦ by
    rw [← ENNReal.ofReal_pow (norm_nonneg _) 2, Real.norm_eq_abs, sq_abs]

/-- The half-power of the norm of a finite Hardy function has a Poisson majorant with real L²
boundary data whose squared norm is bounded by the Hardy energy. -/
theorem exists_poisson_majorant_bound_of_memHardyClass {f : ℂ → ℂ} {p : ℝ}
    (hp : 0 < p) (hf : MemHardyClass p f) :
    ∃ h : ℝ → ℝ, Measurable h ∧ MemLp h 2 μ ∧
      (∫⁻ t, (ENNReal.ofReal ‖h t‖) ^ 2 ∂μ) ≤
        (⨆ (r : ℝ) (_hr : 0 ≤ r ∧ r < 1), hardyRadialMean p f r) ∧
      ∀ z ∈ complexUnitDisk, ‖f z‖ ^ (p / 2) ≤ ∫ t, angularPoissonKernel z t * h t ∂μ := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  obtain ⟨C, hCeq, hC⟩ := exists_bound_memLp_norm_rpow_half hp hf
  obtain ⟨r, _, hr, hrt⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  let F (n : ℕ) (t : ℝ) := ‖f ((r n : ℂ) * unitCirclePoint t)‖ ^ (p / 2)
  choose hF hbound using fun n ↦ hC (r n) (Ioo_subset_Ico_self (hr n))
  let u (n : ℕ) := (hF n).toLp (F n)
  obtain ⟨l, hl, hle, x, hx, hweak⟩ := exists_tendsto_inner_of_norm_bounded u C hbound
  let h := (Lp.aestronglyMeasurable x).mk (x : ℝ → ℝ)
  have heq : (x : ℝ → ℝ) =ᵐ[μ] h := (Lp.aestronglyMeasurable x).ae_eq_mk
  refine ⟨h, (Lp.aestronglyMeasurable x).stronglyMeasurable_mk.measurable,
    (Lp.memLp x).ae_eq heq, ?_, fun z hz ↦ ?_⟩
  · rw [lintegral_ofReal_norm_sq_eq_of_ae_eq_Lp heq]
    calc
      _ ≤ ENNReal.ofReal (C ^ 2) := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hx 2)
      _ = _ := by rw [hCeq, ENNReal.ofReal_toReal (iSup_hardyRadialMean_ne_top hp hf)]
  obtain ⟨hc, hP⟩ := angularPoissonKernel_properties hz
  have hK : MemLp (angularPoissonKernel z) 2 μ :=
    (memLp_top_of_bound hc.aestronglyMeasurable _ (ae_of_all _ fun t ↦
      by simpa only [Real.norm_of_nonneg (hP t).1] using (hP t).2)).mono_exponent le_top
  let k := hK.toLp (angularPoissonKernel z)
  have hlin : Tendsto (fun n ↦ ∫ t, angularPoissonKernel z t * F n t ∂μ) l
      (𝓝 (∫ t, angularPoissonKernel z t * h t ∂μ)) := by
    rw [← inner_real_Lp_eq_integral heq hK.coeFn_toLp]
    exact (hweak k).congr (fun n ↦ inner_real_Lp_eq_integral (hF n).coeFn_toLp hK.coeFn_toLp)
  have hcz : ContinuousAt (fun w ↦ ‖f w‖ ^ (p / 2)) z :=
    (hf.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).norm.rpow_const
      (Or.inr (by positivity))
  have hrz : Tendsto (fun n ↦ (r n : ℂ) * z) l (𝓝 z) := by
    simpa only [Function.comp_apply, ofReal_one, one_mul] using
      ((continuous_ofReal.continuousAt.tendsto.comp (hrt.mono_left hle)).mul_const z)
  exact le_of_tendsto_of_tendsto (hcz.tendsto.comp hrz) hlin
    (Eventually.of_forall fun n ↦
      norm_radial_rpow_le_angularPoissonIntegral hf.1 (half_pos hp) (Ioo_subset_Ico_self (hr n)) hz)

/-- A positive half-power of the norm has a Poisson majorant with square-integrable data. -/
theorem exists_poisson_majorant_of_memHardyClass {f : ℂ → ℂ} {p : ℝ}
    (hp : 0 < p) (hf : MemHardyClass p f) :
    ∃ h : ℝ → ℝ, Measurable h ∧ MemLp h 2 μ ∧ ∀ z ∈ complexUnitDisk,
      ‖f z‖ ^ (p / 2) ≤ ∫ t, angularPoissonKernel z t * h t ∂μ := by
  obtain ⟨h, hm, hLp, _, hmajor⟩ := exists_poisson_majorant_bound_of_memHardyClass hp hf
  exact ⟨h, hm, hLp, hmajor⟩

/-- The angular parametrization is injective on the half-open period of the angular measure. -/
private theorem injOn_circleMap_unit : InjOn (circleMap 0 1) (Ioc 0 (2 * π)) := by
  simpa only [uIoc_of_le Real.two_pi_pos.le] using
    (injOn_circleMap_of_abs_sub_le (c := 0) (R := 1) (a := 0) (b := 2 * π) one_ne_zero
      (by rw [zero_sub, abs_neg, abs_of_nonneg Real.two_pi_pos.le]))

/-- The normalized circle Herglotz average is the corresponding angular integral. -/
private theorem circleAverage_herglotzRieszKernel_eq_integral {g : ℂ → ℝ} {h : ℝ → ℝ}
    (heq : EqOn (g ∘ circleMap 0 1) h (Ioc 0 (2 * π))) (z : ℂ) :
    circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • (g ζ : ℂ)) 0 1 =
      ∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) * (h t : ℂ) ∂μ := by
  rw [integral_normalizedAngularMeasure, circleAverage_def]
  apply congrArg (fun x : ℂ ↦ ((2 * π)⁻¹ : ℝ) • x)
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp only
  rw [show g (circleMap 0 1 t) = h t from heq ht]
  simp only [smul_eq_mul, circleMap, unitCirclePoint_def, zero_add, ofReal_one, one_mul]

/-- The angular Herglotz integral is holomorphic on the unit disk, with the angular
Poisson integral as its real part. -/
theorem exists_differentiableOn_eq_angularHerglotzIntegral {h : ℝ → ℝ} (hh : Integrable h μ) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H complexUnitDisk ∧
      (∀ z ∈ complexUnitDisk, (H z).re = ∫ t, angularPoissonKernel z t * h t ∂μ) ∧
      ∀ z ∈ complexUnitDisk,
        H z = ∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) * (h t : ℂ) ∂μ := by
  let ρ := invFunOn (circleMap 0 1) (Ioc 0 (2 * π))
  let g : ℂ → ℝ := h ∘ ρ
  have heq : EqOn (g ∘ circleMap 0 1) h (Ioc 0 (2 * π)) := fun t ht ↦ by
    exact congrArg h (injOn_circleMap_unit.leftInvOn_invFunOn ht)
  have hhi : IntegrableOn h (Ioc 0 (2 * π)) := by
    rw [normalizedAngularMeasure_def, integrable_smul_measure
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne')]
      at hh
    exact hh
  have hg : CircleIntegrable g 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).2
    exact hhi.congr_fun heq.symm measurableSet_Ioc
  have hgc : CircleIntegrable (fun ζ ↦ (g ζ : ℂ)) 0 1 := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hg ⊢
    exact Complex.ofRealCLM.integrable_comp hg
  refine ⟨fun z ↦ circleAverage
    (fun ζ ↦ herglotzRieszKernel 0 z ζ • (g ζ : ℂ)) 0 1, ?_, ?_, ?_⟩
  · apply (differentiableOn_circleAverage_herglotzRieszKernel_smul hgc).mono
    intro z hz
    simpa only [mem_compl_iff, abs_one] using disjoint_right.mp sphere_disjoint_ball hz
  · intro z hz
    have hz' : z ∉ sphere (0 : ℂ) |(1 : ℝ)| := by
      simpa only [abs_one] using disjoint_right.mp sphere_disjoint_ball hz
    rw [re_circleAverage_herglotzRieszKernel_smul hg hz',
      integral_normalizedAngularMeasure, circleAverage_def]
    congr 1
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [smul_eq_mul, ← poissonKernel_eq_re_herglotzRieszKernel, Pi.mul_apply]
    rw [show g (circleMap 0 1 t) = h t from heq ht]
    simp only [angularPoissonKernel_eq_poissonKernel, circleMap, unitCirclePoint_def,
      zero_add, ofReal_one, one_mul]
  · exact fun z _ ↦ circleAverage_herglotzRieszKernel_eq_integral heq z

/-- An integrable real angular function has a holomorphic Poisson extension as a real part. -/
theorem exists_differentiableOn_re_eq_angularPoissonIntegral {h : ℝ → ℝ} (hh : Integrable h μ) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H complexUnitDisk ∧ ∀ z ∈ complexUnitDisk,
      (H z).re = ∫ t, angularPoissonKernel z t * h t ∂μ := by
  obtain ⟨H, hH, hre, _⟩ := exists_differentiableOn_eq_angularHerglotzIntegral hh
  exact ⟨H, hH, hre⟩

end CKMA
