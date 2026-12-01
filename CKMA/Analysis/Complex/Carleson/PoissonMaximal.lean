/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Carleson.Shadow
public import CKMA.Analysis.Complex.Hardy.Poisson
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import CKMA.Analysis.Complex.Hardy.Nontangential
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Controlling Poisson averages by a maximal function

Each interior point casts an interval of angles of radius equal to its
distance from the unit circle. On that interval the Poisson extension is
bounded by the maximal function on the angular line. Three adjacent periods
of the angular data suffice to estimate the full integral.

Source: GAPS 42.20.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace CKMA

local notation "σ" => normalizedAngularMeasure
local notation "T" => (2 * Real.pi)

/-- Cut the absolute value of the angular data off outside one period. -/
private def angularDataInPeriod (h : ℝ → ℝ) : ℝ → ℝ≥0∞ :=
  (Ioc 0 T).indicator fun t ↦ ENNReal.ofReal ‖h t‖

/-- Extend the angular data to one adjacent period on each side by translation. -/
def angularDataInThreePeriods (h : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  angularDataInPeriod h (t + T) + angularDataInPeriod h t + angularDataInPeriod h (t - T)

/-- The extension is the sum of the cut-off angular modulus and its two neighboring translates. -/
theorem angularDataInThreePeriods_def (h : ℝ → ℝ) (t : ℝ) :
    angularDataInThreePeriods h t =
      let A : ℝ → ℝ≥0∞ := (Ioc 0 T).indicator fun s ↦ ENNReal.ofReal ‖h s‖
      A (t + T) + A t + A (t - T) := by
  rw [angularDataInThreePeriods, angularDataInPeriod]

/-- A finite collection of translates of cut-off measurable angular data is measurable. -/
theorem measurable_angularDataInThreePeriods {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable (angularDataInThreePeriods h) := by
  have hm : Measurable (angularDataInPeriod h) :=
    (ENNReal.measurable_ofReal.comp hh.norm).indicator measurableSet_Ioc
  exact ((hm.comp (measurable_id.add_const T)).add hm).add
    (hm.comp (measurable_id.sub_const T))

/-- The non-normalized integral of the cut-off angular powers is the normalized integral
times the angular period. -/
private theorem lintegral_angularDataInPeriod_pow (h : ℝ → ℝ) {k : ℕ} (hk : k ≠ 0) :
    (∫⁻ t, (angularDataInPeriod h t) ^ k) = ENNReal.ofReal T *
      ∫⁻ t, (ENNReal.ofReal ‖h t‖) ^ k ∂σ := by
  have hfun : (fun t ↦ (angularDataInPeriod h t) ^ k) =
      (Ioc 0 T).indicator (fun t ↦ (ENNReal.ofReal ‖h t‖) ^ k) := by
    funext t
    by_cases ht : t ∈ Ioc 0 T <;> simp [angularDataInPeriod, ht, hk]
  rw [hfun, lintegral_indicator measurableSet_Ioc, normalizedAngularMeasure_def,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel
      (ENNReal.ofReal_ne_zero_iff.mpr Real.two_pi_pos) ENNReal.ofReal_ne_top, one_mul]

/-- Translation preserves the integral against Lebesgue measure. -/
private theorem lintegral_add_right_eq {f : ℝ → ℝ≥0∞} (hf : Measurable f) (s : ℝ) :
    (∫⁻ t, f (t + s)) = ∫⁻ t, f t :=
  (measurePreserving_add_right volume s).lintegral_comp hf

/-- The three-period extension has finite first moment when the angular data are integrable. -/
theorem lintegral_angularDataInThreePeriods_lt_top {h : ℝ → ℝ} (hm : Measurable h)
    (hh : Integrable h σ) :
    (∫⁻ t, angularDataInThreePeriods h t) < ∞ := by
  let A := angularDataInPeriod h
  have hAm : Measurable A := (ENNReal.measurable_ofReal.comp hm.norm).indicator measurableSet_Ioc
  have hAi : (∫⁻ t, A t) < ∞ := by
    have := lintegral_angularDataInPeriod_pow h (one_ne_zero : (1 : ℕ) ≠ 0)
    simp only [pow_one] at this
    rw [show (∫⁻ t, A t) = ∫⁻ t, angularDataInPeriod h t from rfl, this]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by simpa only [ofReal_norm] using hasFiniteIntegral_iff_eNorm.1 hh.hasFiniteIntegral)
  change (∫⁻ t, A (t + T) + A t + A (t - T)) < ∞
  have hAminus : Measurable (fun t ↦ A (t - T)) := hAm.comp (measurable_id.sub_const T)
  rw [lintegral_add_right _ hAminus, lintegral_add_right _ hAm,
    lintegral_add_right_eq hAm T]
  simp only [sub_eq_add_neg]
  rw [lintegral_add_right_eq hAm (-T)]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hAi, hAi⟩, hAi⟩

/-- The square of a sum of three nonnegative values is bounded by four times the sum of squares. -/
private theorem ennreal_add_add_sq_le (a b c : ℝ≥0∞) :
    (a + b + c) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have h2 (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two] using
      ENNReal.rpow_add_le_mul_rpow_add_rpow x y (show (1 : ℝ) ≤ 2 by norm_num)
  calc
    _ ≤ 2 * ((a + b) ^ 2 + c ^ 2) := h2 _ _
    _ ≤ 2 * (2 * (a ^ 2 + b ^ 2) + 2 * c ^ 2) := by
      gcongr
      · exact h2 _ _
      · exact le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    _ = _ := by ring

/-- The squared integral of the three-period extension is bounded by a fixed multiple of the
angular squared norm. -/
theorem lintegral_angularDataInThreePeriods_sq_le {h : ℝ → ℝ} (hm : Measurable h) :
    (∫⁻ t, (angularDataInThreePeriods h t) ^ 2) ≤
      (12 * ENNReal.ofReal T) * ∫⁻ t, (ENNReal.ofReal ‖h t‖) ^ 2 ∂σ := by
  let A := angularDataInPeriod h
  let F (t : ℝ) := A t ^ 2
  have hAm : Measurable A := (ENNReal.measurable_ofReal.comp hm.norm).indicator measurableSet_Ioc
  have hF : Measurable F := hAm.pow_const 2
  have hbound (t : ℝ) : (angularDataInThreePeriods h t) ^ 2 ≤
      4 * (F (t + T) + F t + F (t + -T)) := by
    simpa only [angularDataInThreePeriods, sub_eq_add_neg, A, F] using
      ennreal_add_add_sq_le (A (t + T)) (A t) (A (t + -T))
  refine (lintegral_mono hbound).trans_eq ?_
  have hFplus : Measurable (fun t ↦ F (t + T)) := hF.comp (measurable_id.add_const T)
  have hFminus : Measurable (fun t ↦ F (t + -T)) := hF.comp (measurable_id.add_const (-T))
  have hm' : Measurable (fun t ↦ F (t + T) + F t + F (t + -T)) :=
    (hFplus.add hF).add hFminus
  rw [lintegral_const_mul _ hm',
    lintegral_add_right _ hFminus, lintegral_add_right _ hF,
    lintegral_add_right_eq hF T, lintegral_add_right_eq hF (-T)]
  have heq : (∫⁻ t, F t) = ENNReal.ofReal T * ∫⁻ t, (ENNReal.ofReal ‖h t‖) ^ 2 ∂σ :=
    lintegral_angularDataInPeriod_pow h (by norm_num)
  rw [heq]
  ring

/-- Integration of the inverse-square kernel against nonnegative data is controlled by the
centered maximal function at the same angle. -/
theorem lintegral_poissonInverseSq_mul_le_maximalFunction {a : ℝ → ℝ≥0∞}
    (ham : Measurable a) (hai : (∫⁻ t, a t) < ∞) {d t : ℝ} (hd : 0 < d) :
    (∫⁻ u, ENNReal.ofReal (d / (d + |u - t|) ^ 2) * a u) ≤
      4 * TauCeti.maximalFunction volume a t := by
  let M := TauCeti.maximalFunction volume a t
  change _ ≤ 4 * M
  by_cases hM : M = ∞
  · rw [hM, ENNReal.mul_top (by norm_num)]
    exact le_top
  let ν := (volume : Measure ℝ).withDensity a
  let _ : IsFiniteMeasure ν :=
    ⟨by simpa only [ν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hai⟩
  have hm (r : ℝ) (hr : 0 < r) : ν (ball t r) ≤ ENNReal.ofReal ((2 * M.toReal) * r) := by
    rw [show ν = (volume : Measure ℝ).withDensity a from rfl,
      withDensity_apply _ measurableSet_ball]
    have hn : volume (ball t r) ≠ ∞ := by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
    have hbound := TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction
      (μ := volume) (f := a) (x := t) hr hn
    simp only [eNorm_eq_self] at hbound
    refine hbound.trans_eq ?_
    rw [Real.volume_ball, show TauCeti.maximalFunction volume a t = M from rfl,
      ← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r)]
    simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    congr 1
    ring
  have hk : Measurable (fun u ↦ ENNReal.ofReal (d / (d + |u - t|) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have h := lintegral_poissonInverseSq_le_of_measure_ball_le (ν := ν) hd
    (mul_nonneg two_pos.le ENNReal.toReal_nonneg) hm
  rw [show ν = (volume : Measure ℝ).withDensity a from rfl,
    lintegral_withDensity_eq_lintegral_mul volume ham hk] at h
  calc
    _ = ∫⁻ u, a u * ENNReal.ofReal (d / (d + |u - t|) ^ 2) := lintegral_congr fun _ ↦ mul_comm _ _
    _ ≤ ENNReal.ofReal (2 * (2 * M.toReal)) := h
    _ = _ := by
      rw [show 2 * (2 * M.toReal) = 4 * M.toReal by ring,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_toReal hM]
      norm_num

/-- Inverse-square kernel on the real angular line. -/
private def angularInverseSq (d t u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (d / (d + |u - t|) ^ 2)

/-- The inverse-square kernel is measurable on the line. -/
private theorem measurable_angularInverseSq (d t : ℝ) : Measurable (angularInverseSq d t) := by
  unfold angularInverseSq
  exact ENNReal.measurable_ofReal.comp (by fun_prop)

/-- A full period leaves the angular Poisson kernel unchanged. -/
private theorem periodic_angularPoissonKernel (z : ℂ) :
    Periodic (angularPoissonKernel z) T := by
  intro t
  rw [angularPoissonKernel_eq_poissonKernel, angularPoissonKernel_eq_poissonKernel,
    periodic_unitCirclePoint]

/-- At least one of the three adjacent copies of an angle is within half a period of any
angle in the original period. -/
private theorem abs_sub_le_pi_or_adjacent {s a : ℝ} (hs : s ∈ Icc 0 T) (ha : a ∈ Icc 0 T) :
    |s - a| ≤ π ∨ |s + T - a| ≤ π ∨ |s - T - a| ≤ π := by
  by_cases hclose : |s - a| ≤ π
  · exact Or.inl hclose
  by_cases hsa : s ≤ a
  · refine Or.inr (Or.inl (abs_le.2 ⟨?_, ?_⟩))
    · linarith [hs.1, ha.2, Real.pi_pos]
    rw [abs_of_nonpos (sub_nonpos.2 hsa)] at hclose
    linarith
  refine Or.inr (Or.inr (abs_le.2 ⟨?_, ?_⟩))
  · rw [abs_of_nonneg (sub_nonneg.2 (le_of_not_ge hsa))] at hclose
    linarith
  linarith [hs.2, ha.1, Real.pi_pos]

/-- At the selected angle of an interior point, the chord to the boundary has length equal
to the radial gap. -/
private theorem norm_sub_unitCirclePoint_carlesonAngle {z : ℂ} (hz : z ∈ complexUnitDisk) :
    ‖z - unitCirclePoint (carlesonAngle z)‖ = 1 - ‖z‖ := by
  have heq : z - unitCirclePoint (carlesonAngle z) =
      ((‖z‖ : ℂ) - 1) * unitCirclePoint (carlesonAngle z) := by
    rw [sub_mul, one_mul, norm_mul_unitCirclePoint_carlesonAngle]
  rw [heq, norm_mul, norm_unitCirclePoint, mul_one, ← ofReal_one,
    ← ofReal_sub, norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.2 (mem_ball_zero_iff.1 hz).le)]
  ring

/-- At every angle in the shadow of a disk point, the Poisson kernel is bounded by the
corresponding inverse-square kernel for nearby angular representatives. -/
private theorem ofReal_angularPoissonKernel_le_angularInverseSq {z : ℂ}
    (hz : z ∈ complexUnitDisk) {s t : ℝ} (ht : t ∈ ball (carlesonAngle z) (1 - ‖z‖))
    (hs : |s - carlesonAngle z| ≤ π) :
    ENNReal.ofReal (angularPoissonKernel z s) ≤
      ENNReal.ofReal (8 * (1 + π) ^ 2) * angularInverseSq (1 - ‖z‖) t s := by
  let d := 1 - ‖z‖
  let a := carlesonAngle z
  have hd : 0 < d := sub_pos.2 (mem_ball_zero_iff.1 hz)
  have ht' : |a - t| < d := by
    simpa only [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using ht
  have hscale : d + |s - t| ≤ 2 * (d + |s - a|) := by
    have htri := dist_triangle s a t
    simp only [Real.dist_eq] at htri
    linarith [abs_nonneg (s - a)]
  have hst : 0 < d + |s - t| := add_pos_of_pos_of_nonneg hd (abs_nonneg _)
  have hsa : 0 < d + |s - a| := add_pos_of_pos_of_nonneg hd (abs_nonneg _)
  have hK : d / (d + |s - a|) ^ 2 ≤ 4 * (d / (d + |s - t|) ^ 2) := by
    calc
      _ = 4 * (d / (2 * (d + |s - a|)) ^ 2) := by
        field_simp [hsa.ne']
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hd.le (sq_pos_of_pos hst)
        (pow_le_pow_left₀ hst.le hscale 2)) (by norm_num)
  have hza : ‖z - unitCirclePoint a‖ ≤ 1 * d := by
    rw [one_mul]
    exact (norm_sub_unitCirclePoint_carlesonAngle hz).le
  have h := angularPoissonKernel_le_inverseSq (A := 1) zero_le_one hz hza hs
  have hconst : 2 * (1 + π / 2 * (1 + 1)) ^ 2 = 2 * (1 + π) ^ 2 := by ring
  rw [hconst] at h
  dsimp only [angularInverseSq]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * (1 + π) ^ 2)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 2 * (1 + π) ^ 2 * (d / (d + |s - a|) ^ 2) := h
    _ ≤ 2 * (1 + π) ^ 2 * (4 * (d / (d + |s - t|) ^ 2)) :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    _ = _ := by ring

/-- The angular packet at any representative is controlled by one of the three inverse-square
translates. -/
private theorem poisson_mul_angularDataInPeriod_le {h : ℝ → ℝ} {z : ℂ}
    (hz : z ∈ complexUnitDisk) {t : ℝ} (ht : t ∈ ball (carlesonAngle z) (1 - ‖z‖)) (s : ℝ) :
    ENNReal.ofReal (angularPoissonKernel z s) * angularDataInPeriod h s ≤
      ENNReal.ofReal (8 * (1 + π) ^ 2) *
        ((angularInverseSq (1 - ‖z‖) t (s + T) + angularInverseSq (1 - ‖z‖) t s +
          angularInverseSq (1 - ‖z‖) t (s - T)) * angularDataInPeriod h s) := by
  by_cases hs : s ∈ Ioc 0 T
  · let K := angularInverseSq (1 - ‖z‖) t
    let B := ENNReal.ofReal (8 * (1 + π) ^ 2)
    have hdiff := abs_sub_le_pi_or_adjacent (Ioc_subset_Icc_self hs) (carlesonAngle_mem_Icc z)
    have hbound : ENNReal.ofReal (angularPoissonKernel z s) ≤
        B * (K (s + T) + K s + K (s - T)) := by
      rcases hdiff with h₀ | h₁ | h₂
      · exact (ofReal_angularPoissonKernel_le_angularInverseSq hz ht h₀).trans
          (mul_le_mul_right ((le_add_of_nonneg_left (by positivity : 0 ≤ K (s + T))).trans
            (le_add_of_nonneg_right (by positivity : 0 ≤ K (s - T)))) B)
      · rw [← periodic_angularPoissonKernel z s]
        exact (ofReal_angularPoissonKernel_le_angularInverseSq hz ht h₁).trans
          (mul_le_mul_right ((le_add_of_nonneg_right (by positivity : 0 ≤ K s)).trans
            (le_add_of_nonneg_right (by positivity : 0 ≤ K (s - T)))) B)
      · rw [← (periodic_angularPoissonKernel z).sub_eq s]
        exact (ofReal_angularPoissonKernel_le_angularInverseSq hz ht h₂).trans
          (mul_le_mul_right (le_add_of_nonneg_left (by positivity : 0 ≤ K (s + T) + K s)) B)
    dsimp only [B, K] at hbound
    rw [← mul_assoc]
    exact mul_le_mul_left hbound _
  · simp [angularDataInPeriod, hs]

/-- The sum of three translated kernel integrals is the integral against three translates
of the angular data. -/
private theorem lintegral_sum_translated_kernel_mul_angularDataInPeriod {h : ℝ → ℝ}
    (hh : Measurable h) {K : ℝ → ℝ≥0∞} (hK : Measurable K) :
    (∫⁻ s, (K (s + T) + K s + K (s - T)) * angularDataInPeriod h s) =
      ∫⁻ s, K s * angularDataInThreePeriods h s := by
  let A := angularDataInPeriod h
  have hA : Measurable A := (ENNReal.measurable_ofReal.comp hh.norm).indicator measurableSet_Ioc
  have hPlus : Measurable (fun s ↦ K s * A (s + T)) :=
    hK.mul (hA.comp (measurable_id.add_const T))
  have hMinus : Measurable (fun s ↦ K s * A (s - T)) :=
    hK.mul (hA.comp (measurable_id.sub_const T))
  have hAMinus : Measurable (fun s ↦ K (s - T) * A s) :=
    (hK.comp (measurable_id.sub_const T)).mul hA
  have heqPlus : (∫⁻ s, K (s + T) * A s) = ∫⁻ s, K s * A (s - T) := by
    simpa only [add_sub_cancel_right] using lintegral_add_right_eq hMinus T
  have heqMinus : (∫⁻ s, K (s - T) * A s) = ∫⁻ s, K s * A (s + T) := by
    simpa only [← sub_eq_add_neg, sub_add_cancel] using lintegral_add_right_eq hPlus (-T)
  have hmid : Measurable (fun s ↦ K s * A s) := hK.mul hA
  change (∫⁻ s, (K (s + T) + K s + K (s - T)) * A s) =
    ∫⁻ s, K s * (A (s + T) + A s + A (s - T))
  simp_rw [add_mul, mul_add]
  rw [lintegral_add_right _ hAMinus, lintegral_add_right _ hmid, lintegral_add_right _ hMinus,
    lintegral_add_right _ hmid, heqPlus, heqMinus]
  ac_rfl

/-- The Poisson averaging of nonnegative angular data is bounded on each angular shadow
by the centered maximal function of the three-period extension. -/
theorem lintegral_angularPoissonKernel_mul_le_maximalFunction {h : ℝ → ℝ}
    (hm : Measurable h) (hh : Integrable h σ) {z : ℂ} (hz : z ∈ complexUnitDisk)
    {t : ℝ} (ht : t ∈ ball (carlesonAngle z) (1 - ‖z‖)) :
    (∫⁻ s, ENNReal.ofReal (angularPoissonKernel z s) * ENNReal.ofReal ‖h s‖ ∂σ) ≤
      ENNReal.ofReal (32 * (1 + π) ^ 2) * TauCeti.maximalFunction volume
        (angularDataInThreePeriods h) t := by
  let K := angularInverseSq (1 - ‖z‖) t
  let M := TauCeti.maximalFunction volume (angularDataInThreePeriods h) t
  have hσ : (ENNReal.ofReal T)⁻¹ ≤ 1 := by
    apply ENNReal.inv_le_one.2
    exact (ENNReal.ofReal_one.symm.trans_le
      (ENNReal.ofReal_le_ofReal (by linarith [Real.pi_gt_three])))
  have hcut : (∫⁻ s, ENNReal.ofReal (angularPoissonKernel z s) * ENNReal.ofReal ‖h s‖ ∂σ) =
      (ENNReal.ofReal T)⁻¹ *
        ∫⁻ s, ENNReal.ofReal (angularPoissonKernel z s) * angularDataInPeriod h s := by
    rw [normalizedAngularMeasure_def, lintegral_smul_measure, smul_eq_mul,
      ← lintegral_indicator measurableSet_Ioc]
    congr 1
    apply lintegral_congr
    intro s
    by_cases hs : s ∈ Ioc 0 T <;> simp [angularDataInPeriod, hs]
  have hK : Measurable K := measurable_angularInverseSq _ _
  have hKm : Measurable (fun s ↦
      (K (s + T) + K s + K (s - T)) * angularDataInPeriod h s) := by
    have hA : Measurable (angularDataInPeriod h) :=
      (ENNReal.measurable_ofReal.comp hm.norm).indicator measurableSet_Ioc
    exact (((hK.comp (measurable_id.add_const T)).add hK).add
      (hK.comp (measurable_id.sub_const T))).mul hA
  calc
    _ ≤ ∫⁻ s, ENNReal.ofReal (angularPoissonKernel z s) * angularDataInPeriod h s := by
      rw [hcut]
      exact mul_le_of_le_one_left (by positivity) hσ
    _ ≤ ∫⁻ s, ENNReal.ofReal (8 * (1 + π) ^ 2) *
        ((K (s + T) + K s + K (s - T)) * angularDataInPeriod h s) :=
      lintegral_mono (poisson_mul_angularDataInPeriod_le hz ht)
    _ ≤ ENNReal.ofReal (8 * (1 + π) ^ 2) * (4 * M) := by
      rw [lintegral_const_mul _ hKm, lintegral_sum_translated_kernel_mul_angularDataInPeriod hm hK]
      exact mul_le_mul_right (lintegral_poissonInverseSq_mul_le_maximalFunction
        (measurable_angularDataInThreePeriods hm)
        (lintegral_angularDataInThreePeriods_lt_top hm hh)
        (sub_pos.2 (mem_ball_zero_iff.1 hz))) _
    _ = _ := by
      have hfour : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
      rw [← mul_assoc, hfour, ← ENNReal.ofReal_mul (by positivity),
        show 8 * (1 + π) ^ 2 * 4 = 32 * (1 + π) ^ 2 by ring]

end CKMA
