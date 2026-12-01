/-
Copyright (c) 2026 Stefan Kebekus and CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus, CKMA contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Topology.DiscreteSubset

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Circle averages of logarithmic pole bounds

Fractional inverse distances have uniformly bounded circle averages, including for a
pole on the circle. Taking a square root and applying Jensen's inequality controls the
positive logarithm of a weighted sum of inverse distances.

* `CKMA.circleAverage_norm_sub_const_rpow_le` gives a uniform fractional-power estimate.
* `CKMA.circleAverage_posLog_norm_le_of_le_add_sum_inv_norm_sub` gives the logarithmic estimate.

Adapted from the circle estimates, logarithmic derivative estimates and Jensen inequality
in [ProjectVD](https://github.com/kebekus/ProjectVD), revision
f79f01e5ee817e2f30145c2fd05cfc9256c11f4d.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Real Set Topology
open scoped BigOperators

namespace CKMA

/-- On a finite sum of nonnegative inputs, powers of exponent at most one are
subadditive. -/
theorem rpow_finsetSum_le_sum_rpow {ι : Type*} (s : Finset ι) {x : ι → ℝ} {p : ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hp : 0 < p) (hp₁ : p ≤ 1) :
    (∑ i ∈ s, x i) ^ p ≤ ∑ i ∈ s, x i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp.ne']
  | insert i s hi ih =>
    have hxi : 0 ≤ x i := hx i (Finset.mem_insert_self _ _)
    have hxs : ∀ j ∈ s, 0 ≤ x j := fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Real.rpow_add_le_add_rpow hxi (Finset.sum_nonneg hxs) hp.le hp₁).trans
      (add_le_add le_rfl (ih hxs))

section FractionalPowers

variable {a c : ℂ} {r p θ : ℝ}

/-!
## The Majorant
-/

/-- Jordan's inequality, in the form needed for the majorant. -/
private lemma div_mul_le_mul_abs_sin (hr : 0 ≤ r) (h₁ : 0 ≤ θ) (h₂ : θ ≤ π) :
    r / (2 * π) * θ ≤ r * |Real.sin (θ / 2)| := by
  have h := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
  calc r / (2 * π) * θ ≤ r * (2 / π * (θ / 2)) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        field_simp
        nlinarith [mul_nonneg hr h₁, pi_pos]
    _ ≤ r * |Real.sin (θ / 2)| := by gcongr; exact h.trans (le_abs_self _)

/-- Pointwise majorization of the rotated integrand. -/
private lemma rpow_norm_circleMap_le (hr : 0 < r) (hp : p ≤ 0) (hθ : θ ∈ Ioo 0 (2 * π)) :
    ‖circleMap 0 r (θ + a.arg) - a‖ ^ p
      ≤ (r / (2 * π) * θ) ^ p + (r / (2 * π) * (2 * π - θ)) ^ p := by
  obtain ⟨h₁, h₂⟩ := hθ
  have hlow := mul_abs_sin_le_norm_circleMap_zero_sub r (θ + a.arg) a
  rw [add_sub_cancel_right] at hlow
  rcases le_total θ π with h | h
  · refine le_add_of_le_of_nonneg ?_ (rpow_nonneg (mul_nonneg (by positivity) (by linarith)) _)
    exact rpow_le_rpow_of_nonpos (by positivity)
      ((div_mul_le_mul_abs_sin hr.le h₁.le h).trans hlow) hp
  · rw [show θ / 2 = π - (2 * π - θ) / 2 by ring, Real.sin_pi_sub] at hlow
    refine le_add_of_nonneg_of_le (rpow_nonneg (by positivity) _) ?_
    exact rpow_le_rpow_of_nonpos (mul_pos (by positivity) (by linarith))
      ((div_mul_le_mul_abs_sin hr.le (by linarith) (by linarith)).trans hlow) hp

private lemma intervalIntegrable_majorant_left (hr : 0 < r) (hp : -1 < p) :
    IntervalIntegrable (fun θ : ℝ ↦ (r / (2 * π) * θ) ^ p) volume 0 (2 * π) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' hp (a := 0) (b := r)).comp_mul_left
    (c := r / (2 * π))
  simpa [show r / (r / (2 * π)) = 2 * π by field_simp] using h

private lemma intervalIntegrable_majorant_right (hr : 0 < r) (hp : -1 < p) :
    IntervalIntegrable (fun θ : ℝ ↦ (r / (2 * π) * (2 * π - θ)) ^ p) volume 0 (2 * π) := by
  simpa using ((intervalIntegrable_majorant_left hr hp).comp_sub_left (2 * π)).symm

private lemma integral_majorant (hr : 0 < r) (hp : -1 < p) :
    ∫ θ in (0:ℝ)..2 * π, ((r / (2 * π) * θ) ^ p + (r / (2 * π) * (2 * π - θ)) ^ p)
      = 4 * π / (p + 1) * r ^ p := by
  have hp' : 0 < p + 1 := by linarith
  have e : ∫ θ in (0:ℝ)..2 * π, (r / (2 * π) * (2 * π - θ)) ^ p
      = ∫ θ in (0:ℝ)..2 * π, (r / (2 * π) * θ) ^ p := by
    simpa using intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * π)
      (fun θ ↦ (r / (2 * π) * θ) ^ p) (2 * π)
  rw [intervalIntegral.integral_add (intervalIntegrable_majorant_left hr hp)
      (intervalIntegrable_majorant_right hr hp), e,
    intervalIntegral.integral_comp_mul_left (fun x ↦ x ^ p) (by positivity), mul_zero,
    show r / (2 * π) * (2 * π) = r by field_simp, integral_rpow (Or.inl hp),
    zero_rpow hp'.ne', sub_zero, smul_eq_mul, rpow_add hr, rpow_one]
  field_simp
  ring

/-- The rotated integrand is interval integrable. -/
private lemma intervalIntegrable_shifted (hr : 0 < r) (hp₁ : -1 < p) (hp₂ : p ≤ 0) :
    IntervalIntegrable (fun θ ↦ ‖circleMap 0 r (θ + a.arg) - a‖ ^ p) volume 0 (2 * π) := by
  refine ((intervalIntegrable_majorant_left hr hp₁).add
    (intervalIntegrable_majorant_right hr hp₁)).mono_fun' ?_ ?_
  · have : Continuous fun θ ↦ ‖circleMap 0 r (θ + a.arg) - a‖ := by fun_prop
    exact (this.measurable.pow_const p).aestronglyMeasurable
  · rw [uIoc_of_le two_pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, EventuallyLE,
      ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with θ hθ
    rw [norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
    exact rpow_norm_circleMap_le hr hp₂ hθ

/-!
## Main Results
-/

private lemma norm_circleMap_sub_eq (c a : ℂ) (r θ : ℝ) :
    ‖circleMap c r θ - a‖ = ‖circleMap 0 r θ - (a - c)‖ := by
  rw [← circleMap_sub_center c r θ]
  ring_nf

/-- If `-1 < p`, then `‖· - a‖ ^ p` is circle integrable, for every center, radius and point `a`. -/
@[fun_prop]
theorem circleIntegrable_norm_sub_const_rpow (hp : -1 < p) (r : ℝ) :
    CircleIntegrable (‖· - a‖ ^ p) c r := by
  rcases lt_or_ge 0 p with hp₀ | hp₀
  · exact (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp₀.le).continuousOn.circleIntegrable'
  -- Positive radius: shift the angle by `arg (a - c)` and use periodicity
  have main {s : ℝ} (hs : 0 < s) : CircleIntegrable (‖· - a‖ ^ p) c s := by
    have hper : Function.Periodic (fun θ ↦ ‖circleMap 0 s θ - (a - c)‖ ^ p) (2 * π) :=
      fun θ ↦ by simp [periodic_circleMap 0 s θ]
    have h := (IntervalIntegrable.comp_add_right_iff
      (f := fun θ ↦ ‖circleMap 0 s θ - (a - c)‖ ^ p) (c := (a - c).arg) (a := 0) (b := 2 * π)).1
      (intervalIntegrable_shifted hs hp hp₀)
    rw [zero_add, add_comm (2 * π)] at h
    simpa [CircleIntegrable, norm_circleMap_sub_eq c a s]
      using (hper.intervalIntegrable_iff (t₂ := 0)).1 h
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [← neg_neg r, circleIntegrable_neg_radius]
    exact main (neg_pos.2 hr)
  · simp
  · exact main hr

/-- If `-1 < p ≤ 0`, then the circle average of `‖· - a‖ ^ p` over a circle of nonzero radius `r`
is bounded by `2 / (p + 1) * |r| ^ p`, uniformly in the center and in `a`. -/
theorem circleAverage_norm_sub_const_rpow_le (hr : r ≠ 0) (hp₁ : -1 < p) (hp₂ : p ≤ 0) :
    circleAverage (‖· - a‖ ^ p) c r ≤ 2 / (p + 1) * |r| ^ p := by
  have hr' : 0 < |r| := abs_pos.2 hr
  rw [← circleAverage_abs_radius, circleAverage_eq_integral_add (a - c).arg, smul_eq_mul]
  simp only [norm_circleMap_sub_eq c a |r|]
  calc (2 * π)⁻¹ * ∫ θ in 0..2 * π, ‖circleMap 0 |r| (θ + (a - c).arg) - (a - c)‖ ^ p
      ≤ (2 * π)⁻¹ * (4 * π / (p + 1) * |r| ^ p) := by
        gcongr
        rw [← integral_majorant hr' hp₁]
        exact intervalIntegral.integral_mono_on_of_le_Ioo two_pi_pos.le
          (intervalIntegrable_shifted hr' hp₁ hp₂)
          ((intervalIntegrable_majorant_left hr' hp₁).add
            (intervalIntegrable_majorant_right hr' hp₁))
          fun θ hθ ↦ rpow_norm_circleMap_le hr' hp₂ hθ
    _ = 2 / (p + 1) * |r| ^ p := by
        field_simp
        ring

end FractionalPowers

private lemma circleIntegrable_posLog_comp {u : ℂ → ℝ} {r : ℝ} (hu : CircleIntegrable u 0 r) :
    CircleIntegrable (log⁺ ∘ u) 0 r := by
  apply IntervalIntegrable.mono_fun (IntervalIntegrable.abs hu)
  · exact continuous_posLog.comp_aestronglyMeasurable
      (intervalIntegrable_iff.1 hu).aestronglyMeasurable
  · filter_upwards with θ
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_abs]
    rw [abs_of_nonneg posLog_nonneg]
    exact posLog_le_abs _

private lemma circleIntegrable_log_one_add {u : ℂ → ℝ} {r : ℝ}
    (h₀ : ∀ z ∈ sphere (0 : ℂ) |r|, 0 ≤ u z) (hu : CircleIntegrable u 0 r) :
    CircleIntegrable (fun z ↦ Real.log (1 + u z)) 0 r := by
  apply IntervalIntegrable.mono_fun (IntervalIntegrable.abs hu)
  · apply AEMeasurable.aestronglyMeasurable
    exact Real.measurable_log.comp_aemeasurable
      (aemeasurable_const.add (intervalIntegrable_iff.1 hu).aestronglyMeasurable.aemeasurable)
  · filter_upwards with θ
    have h₁ : 0 ≤ u (circleMap 0 r θ) := h₀ _ (circleMap_mem_sphere' 0 r θ)
    have h₂ := log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 + u (circleMap 0 r θ))
    simp only [Real.norm_eq_abs, abs_abs]
    rw [abs_of_nonneg (log_nonneg (by linarith))]
    calc Real.log (1 + u (circleMap 0 r θ))
        ≤ u (circleMap 0 r θ) := by linarith
      _ ≤ |u (circleMap 0 r θ)| := le_abs_self _

private lemma concaveOn_log_one_add : ConcaveOn ℝ (Ici 0) (fun x ↦ Real.log (1 + x)) :=
  (strictConcaveOn_log_Ioi.concaveOn.translate_right 1).subset
    (fun x hx ↦ by simpa using by linarith [mem_Ici.1 hx]) (convex_Ici 0)

/--
**Jensen's inequality for circle averages**: for a nonnegative circle-integrable function `u`, the
circle average of `log⁺ u` is at most `log⁺` of the circle average, up to an additive constant `log
2`.
-/
theorem circleAverage_posLog_le_posLog_circleAverage {u : ℂ → ℝ} {r : ℝ}
    (h₀ : ∀ z ∈ sphere (0 : ℂ) |r|, 0 ≤ u z) (hu : CircleIntegrable u 0 r) :
    circleAverage (log⁺ ∘ u) 0 r ≤ log⁺ (circleAverage u 0 r) + Real.log 2 := by
  have hInt : CircleIntegrable (fun z ↦ Real.log (1 + u z)) 0 r :=
    circleIntegrable_log_one_add h₀ hu
  have hIntP : CircleIntegrable (log⁺ ∘ u) 0 r := circleIntegrable_posLog_comp hu
  have step₁ : circleAverage (log⁺ ∘ u) 0 r ≤ circleAverage (fun z ↦ Real.log (1 + u z)) 0 r :=
    circleAverage_mono hIntP hInt (fun z hz ↦ posLog_le_log_one_add (h₀ z hz))
  -- Jensen's inequality, applied to the interval average over `Ι 0 (2 * π)`
  have step₂ : circleAverage (fun z ↦ Real.log (1 + u z)) 0 r
      ≤ Real.log (1 + circleAverage u 0 r) := by
    rw [circleAverage_eq_intervalAverage, circleAverage_eq_intervalAverage]
    exact concaveOn_log_one_add.le_map_set_average
      (ContinuousOn.log (by fun_prop)
        (fun x hx ↦ by simp only [mem_Ici] at hx; exact (by linarith : (0:ℝ) < 1 + x).ne'))
      isClosed_Ici (by simp [uIoc_of_le Real.two_pi_pos.le, Real.pi_pos])
      (by rw [uIoc_of_le Real.two_pi_pos.le]; exact measure_Ioc_lt_top.ne)
      (ae_restrict_of_forall_mem measurableSet_uIoc
        fun θ _ ↦ h₀ _ (circleMap_mem_sphere' 0 r θ))
      (intervalIntegrable_iff.1 hu) (intervalIntegrable_iff.1 hInt)
  have step₃ := log_one_add_le_posLog (x := circleAverage u 0 r)
  linarith

/-- Circle averages respect inequalities that hold away from a discrete subset of the circle.
Compare `circleAverage_mono`, which requires the inequality everywhere on the circle. -/
theorem circleAverage_mono_codiscreteWithin {f₁ f₂ : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : R ≠ 0)
    (hf₁ : CircleIntegrable f₁ c R) (hf₂ : CircleIntegrable f₂ c R)
    (h : f₁ ≤ᶠ[codiscreteWithin (sphere c |R|)] f₂) :
    circleAverage f₁ c R ≤ circleAverage f₂ c R := by
  rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul]
  gcongr
  exact intervalIntegral.integral_mono_ae_restrict (by positivity) hf₁ hf₂
    (ae_restrict_le_codiscreteWithin measurableSet_Icc
      (codiscreteWithin_mono (subset_univ _) (circleMap_preimage_codiscrete hR h)))

/-- The nonnegative majorant obtained by taking a square root of the kernel bound. -/
private def inverseDistancePowerMajorant (s : Finset ℂ) (m : ℂ → ℝ) (K : ℝ) : ℂ → ℝ :=
  (fun _ ↦ K ^ (2⁻¹ : ℝ)) + ∑ a ∈ s, m a • (‖· - a‖ ^ (-(2 : ℝ)⁻¹))

/-- The majorant consists of a constant and a finite sum of fractional inverse distances. -/
private theorem inverseDistancePowerMajorant_apply (s : Finset ℂ) (m : ℂ → ℝ) (K : ℝ) (w : ℂ) :
    inverseDistancePowerMajorant s m K w =
      K ^ (2⁻¹ : ℝ) + ∑ a ∈ s, m a * ‖w - a‖ ^ (-(2 : ℝ)⁻¹) := by
  simp only [inverseDistancePowerMajorant, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]

/-- Taking square roots separates a constant and finitely many inverse distances. -/
private theorem rpow_le_inverseDistancePowerMajorant {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x)
    {s : Finset ℂ} {m : ℂ → ℝ} (hm : ∀ a ∈ s, 1 ≤ m a) {w : ℂ}
    (h : x ≤ K + ∑ a ∈ s, m a * ‖w - a‖⁻¹) :
    x ^ (2⁻¹ : ℝ) ≤ inverseDistancePowerMajorant s m K w := by
  rw [inverseDistancePowerMajorant_apply]
  have hm₀ (a) (ha : a ∈ s) : 0 ≤ m a := zero_le_one.trans (hm a ha)
  have hterm : ∀ a ∈ s, 0 ≤ m a * ‖w - a‖⁻¹ :=
    fun a ha ↦ mul_nonneg (hm₀ a ha) (inv_nonneg.2 (norm_nonneg _))
  calc x ^ (2⁻¹ : ℝ)
      ≤ (K + ∑ a ∈ s, m a * ‖w - a‖⁻¹) ^ (2⁻¹ : ℝ) :=
        rpow_le_rpow hx h (by norm_num)
    _ ≤ K ^ (2⁻¹ : ℝ) + (∑ a ∈ s, m a * ‖w - a‖⁻¹) ^ (2⁻¹ : ℝ) :=
        Real.rpow_add_le_add_rpow hK (Finset.sum_nonneg hterm) (by norm_num) (by norm_num)
    _ ≤ K ^ (2⁻¹ : ℝ) + ∑ a ∈ s, (m a * ‖w - a‖⁻¹) ^ (2⁻¹ : ℝ) := by
        gcongr
        exact rpow_finsetSum_le_sum_rpow s hterm (by norm_num) (by norm_num)
    _ ≤ K ^ (2⁻¹ : ℝ) + ∑ a ∈ s, m a * ‖w - a‖ ^ (-(2 : ℝ)⁻¹) := by
        gcongr with a ha
        rw [mul_rpow (hm₀ a ha) (inv_nonneg.2 (norm_nonneg _)), inv_rpow (norm_nonneg _),
          ← rpow_neg (norm_nonneg _)]
        gcongr
        exact rpow_le_self_of_one_le (hm a ha) (by norm_num)

/-- A finite sum of fractional inverse distances is circle integrable with a uniform
average bound obtained term by term. -/
private theorem circleIntegrable_and_average_inverseDistancePowerMajorant
    {K r : ℝ} (hr : 0 < r) {s : Finset ℂ} {m : ℂ → ℝ} (hm : ∀ a ∈ s, 0 ≤ m a) :
    CircleIntegrable (inverseDistancePowerMajorant s m K) 0 r ∧
      circleAverage (inverseDistancePowerMajorant s m K) 0 r ≤
        K ^ (2⁻¹ : ℝ) + 4 * (∑ a ∈ s, m a) * r ^ (-(2 : ℝ)⁻¹) := by
  have int_terms : ∀ a ∈ s, CircleIntegrable (m a • (‖· - a‖ ^ (-(2 : ℝ)⁻¹))) 0 r :=
    fun a _ ↦ (circleIntegrable_norm_sub_const_rpow (by norm_num) r).const_smul
  unfold inverseDistancePowerMajorant
  refine ⟨(circleIntegrable_const _ _ _).add (CircleIntegrable.sum _ int_terms), ?_⟩
  rw [circleAverage_add (circleIntegrable_const _ _ _) (CircleIntegrable.sum _ int_terms),
    circleAverage_const, circleAverage_sum int_terms]
  gcongr
  calc ∑ a ∈ s, circleAverage (m a • (‖· - a‖ ^ (-(2 : ℝ)⁻¹))) 0 r
      = ∑ a ∈ s, m a * circleAverage (‖· - a‖ ^ (-(2 : ℝ)⁻¹)) 0 r := by
        simp only [circleAverage_smul, smul_eq_mul]
    _ ≤ ∑ a ∈ s, m a * (4 * r ^ (-(2 : ℝ)⁻¹)) := by
        apply Finset.sum_le_sum
        intro a ha
        have h := circleAverage_norm_sub_const_rpow_le (a := a) (c := 0) hr.ne'
          (p := -(2 : ℝ)⁻¹) (by norm_num) (by norm_num)
        rw [abs_of_pos hr, show 2 / (-(2 : ℝ)⁻¹ + 1) = 4 by norm_num] at h
        exact mul_le_mul_of_nonneg_left h (hm a ha)
    _ = 4 * (∑ a ∈ s, m a) * r ^ (-(2 : ℝ)⁻¹) := by rw [← Finset.sum_mul]; ring

/-- The log of the upper bound for the fractional distance average separates into terms
for the constant, total mass and radius. -/
private theorem two_mul_posLog_rpow_add_le {K N r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) :
    2 * log⁺ (K ^ (2⁻¹ : ℝ) + 4 * N * r ^ (-(2 : ℝ)⁻¹)) ≤
      log⁺ K + 2 * log⁺ N + log⁺ r⁻¹ + 6 * Real.log 2 := by
  have e₁ : log⁺ (K ^ (2⁻¹ : ℝ)) = 2⁻¹ * log⁺ K :=
    posLog_rpow (neg_one_lt_zero.le.trans hK) (by norm_num)
  have e₂ : log⁺ (r ^ (-(2 : ℝ)⁻¹)) = 2⁻¹ * log⁺ r⁻¹ := by
    rw [rpow_neg hr.le, ← inv_rpow hr.le,
      posLog_rpow (neg_one_lt_zero.le.trans (inv_nonneg.2 hr.le)) (by norm_num)]
  have e₃ : log⁺ (4 * N * r ^ (-(2 : ℝ)⁻¹)) ≤ 2 * Real.log 2 + log⁺ N + 2⁻¹ * log⁺ r⁻¹ := by
    have h₄ := posLog_nat_mul (n := 4) (x := N)
    push_cast at h₄
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h := posLog_mul (x := 4 * N) (y := r ^ (-(2 : ℝ)⁻¹))
    rw [e₂] at h
    linarith
  have e₄ : log⁺ (K ^ (2⁻¹ : ℝ) + 4 * N * r ^ (-(2 : ℝ)⁻¹)) ≤
      Real.log 2 + log⁺ (K ^ (2⁻¹ : ℝ)) + log⁺ (4 * N * r ^ (-(2 : ℝ)⁻¹)) := posLog_add
  rw [e₁] at e₄
  linarith

/-- A norm bounded by a constant plus weighted inverse distances has a logarithmic
average bounded in terms of the constant, total weight, and radius. -/
theorem circleAverage_posLog_norm_le_of_le_add_sum_inv_norm_sub {E : Type*}
    [NormedAddCommGroup E] {F : ℂ → E} {r K : ℝ} {s : Finset ℂ} {m : ℂ → ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (hm : ∀ a ∈ s, 1 ≤ m a)
    (hF : CircleIntegrable (fun w ↦ log⁺ ‖F w‖) 0 r)
    (h : ∀ᶠ w in codiscreteWithin (sphere (0 : ℂ) r), ‖F w‖ ≤ K + ∑ a ∈ s, m a * ‖w - a‖⁻¹) :
    circleAverage (fun w ↦ log⁺ ‖F w‖) 0 r
      ≤ log⁺ K + 2 * log⁺ (∑ a ∈ s, m a) + log⁺ r⁻¹ + 8 * Real.log 2 := by
  have hm₀ (a) (ha : a ∈ s) : 0 ≤ m a := zero_le_one.trans (hm a ha)
  let g := inverseDistancePowerMajorant s m K
  have hg (w : ℂ) : 0 ≤ g w := by
    dsimp only [g]
    rw [inverseDistancePowerMajorant_apply]
    exact add_nonneg (rpow_nonneg hK _)
      (Finset.sum_nonneg fun a ha ↦ mul_nonneg (hm₀ a ha) (rpow_nonneg (norm_nonneg _) _))
  obtain ⟨hint, hA⟩ := circleIntegrable_and_average_inverseDistancePowerMajorant (K := K) hr hm₀
  have hpt : ∀ᶠ w in codiscreteWithin (sphere (0 : ℂ) r), log⁺ ‖F w‖ ≤ 2 * log⁺ (g w) := by
    filter_upwards [h] with w hw
    have h₁ := rpow_le_inverseDistancePowerMajorant hK (norm_nonneg _) hm hw
    have h₂ := posLog_le_posLog (neg_one_lt_zero.le.trans (rpow_nonneg (norm_nonneg _) _)) h₁
    rw [posLog_rpow (neg_one_lt_zero.le.trans (norm_nonneg _)) (by norm_num)] at h₂
    linarith
  have hintg : CircleIntegrable (fun w ↦ log⁺ (g w)) 0 r := circleIntegrable_posLog_comp hint
  calc
    _ ≤ circleAverage (fun w ↦ 2 * log⁺ (g w)) 0 r :=
      circleAverage_mono_codiscreteWithin hr.ne' hF (by fun_prop) (by rwa [abs_of_pos hr])
    _ = 2 * circleAverage (fun w ↦ log⁺ (g w)) 0 r :=
      circleAverage_fun_smul (𝕜 := ℝ) (a := (2 : ℝ)) (f := fun z ↦ log⁺ (g z))
    _ ≤ 2 * (log⁺ (circleAverage g 0 r) + Real.log 2) := mul_le_mul_of_nonneg_left
      (circleAverage_posLog_le_posLog_circleAverage (fun z _ ↦ hg z) hint) (by norm_num)
    _ ≤ 2 * (log⁺ (K ^ (2⁻¹ : ℝ) + 4 * (∑ a ∈ s, m a) * r ^ (-(2 : ℝ)⁻¹)) + Real.log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (posLog_le_posLog (neg_one_lt_zero.le.trans
        (circleAverage_nonneg_of_nonneg fun z _ ↦ hg z)) hA) le_rfl
    _ ≤ _ := by linarith [two_mul_posLog_rpow_add_le (N := ∑ a ∈ s, m a) hK hr]

end CKMA
