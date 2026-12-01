/-
Copyright (c) 2026 Stefan Kebekus, CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus, CKMA contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated

import CKMA.Analysis.Complex.EntireGrowth.LogDerivative
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.SecondMainTheorem

/-!
# Counting distinct fibres of entire functions

The excess over the distinct point count in each fibre contributes to the zeros of the
derivative. Combining this with the first main theorem and the proximity separation
inequality gives the second main estimate for finitely many distinct finite targets.

* `CKMA.exists_truncated_second_main_inequality_entire` gives the finite-target inequality.
* `CKMA.sum_truncatedLogCounting_le_logCounting_sub` bounds the shared fibres by zeros of a
  nonzero difference.

The divisor and proximity estimates adapt DivisorDeriv and ProximityEstimates from
[ProjectVD](https://github.com/kebekus/ProjectVD),
revision f79f01e5ee817e2f30145c2fd05cfc9256c11f4d.
-/

public noncomputable section

open Complex Filter Function MeromorphicOn Metric Real Set ValueDistribution
open scoped BigOperators

namespace CKMA

/-- An entire function gives a meromorphic function on the whole plane. -/
theorem meromorphic_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Meromorphic f :=
  fun z ↦ (hf.analyticAt z).meromorphicAt

/-- At a point where an entire function is nonzero its divisor coefficient is zero. -/
theorem divisor_eq_zero_of_analyticAt_of_ne_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hne : f z ≠ 0) :
    divisor f univ z = 0 := by
  have he : meromorphicOrderAt f z = 0 := by
    rw [hf.meromorphicOrderAt_eq, hf.analyticOrderAt_eq_zero.2 hne]
    rfl
  simp [divisor_def, he]

/-- At a zero of a nonzero entire function the divisor coefficient is at least one. -/
theorem one_le_divisor_of_differentiable_of_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) {z : ℂ} (hz : f z = 0) :
    1 ≤ divisor f univ z := by
  have hn := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z hf.analyticAt).not.2 hne
  have hp := (hf.analyticAt z).analyticOrderAt_eq_zero.not.2 (not_ne_iff.2 hz)
  have he : meromorphicOrderAt f z ≠ ⊤ := by
    rw [(hf.analyticAt z).meromorphicOrderAt_eq]
    simpa using hn
  have hpos : 0 < meromorphicOrderAt f z := by
    apply lt_of_le_of_ne (hf.analyticAt z).meromorphicOrderAt_nonneg
    rw [(hf.analyticAt z).meromorphicOrderAt_eq, ne_comm]
    exact (ENat.map_natCast_eq_zero (α := ℤ)).not.2 hp
  rw [divisor_apply (meromorphic_of_differentiable hf).meromorphicOn (mem_univ z)]
  lift meromorphicOrderAt f z to ℤ using he with n hEq
  rw [WithTop.untop₀_coe]
  exact Int.add_one_le_iff.2 (by exact_mod_cast hpos)

/-- Subtracting the truncated count of one fibre leaves only multiple zeros of the function.
Those zeros are counted by the derivative. -/
private theorem posPart_divisor_sub_truncate_le_deriv {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (a : ℂ) :
    (divisor (f · - a) univ)⁺ - ((divisor (f · - a) univ)⁺).truncate₁ ≤
      (divisor (deriv f) univ)⁺ := by
  have hfa : MeromorphicOn (f · - a) univ :=
    (meromorphic_of_differentiable hf).meromorphicOn.sub (MeromorphicOn.const a)
  have hfd : MeromorphicOn (deriv f) univ := (meromorphic_of_differentiable hf.deriv).meromorphicOn
  have he : deriv (f · - a) = deriv f := funext fun z ↦ deriv_sub_const a
  rw [locallyFinsuppWithin.le_def]
  intro z
  simp only [locallyFinsuppWithin.coe_sub, Pi.sub_apply, locallyFinsuppWithin.posPart_apply,
    locallyFinsuppWithin.truncate_apply, divisor_apply hfa (mem_univ z),
    divisor_apply hfd (mem_univ z)]
  cases hn : meromorphicOrderAt (f · - a) z with
  | top => simp
  | coe n =>
    obtain h | h := le_or_gt n 0
    · simp [posPart_eq_zero.2 h]
    · rw [← he, meromorphicOrderAt_deriv_eq_sub_one (mod_cast h.ne') hn]
      simp only [WithTop.untop₀_coe, posPart_def]
      omega

/-- The excess multiplicity over the truncated counts of different finite fibres is bounded by
the zero count of the derivative. -/
theorem sum_logCounting_sub_truncatedLogCounting_le_deriv {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (s : Finset ℂ) {r : ℝ} (hr : 1 ≤ r) :
    ∑ a ∈ s, (logCounting f a r - truncatedLogCounting f a r) ≤ logCounting (deriv f) 0 r := by
  have hb : ∑ a ∈ s, ((divisor (f · - a) univ)⁺ - ((divisor (f · - a) univ)⁺).truncate₁) ≤
      (divisor (deriv f) univ)⁺ := by
    classical
    rw [locallyFinsuppWithin.le_def]
    intro z
    simp only [locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    have hzero (a : ℂ) (ha : f z ≠ a) :
        ((divisor (f · - a) univ)⁺ - ((divisor (f · - a) univ)⁺).truncate₁) z = 0 := by
      have hh := divisor_eq_zero_of_analyticAt_of_ne_zero (f := fun x ↦ f x - a)
        ((hf.analyticAt z).sub analyticAt_const) (sub_ne_zero.2 ha)
      simp [hh]
    by_cases hz : f z ∈ s
    · rw [Finset.sum_eq_single_of_mem (f z) hz fun a _ ha ↦ hzero a ha.symm]
      exact locallyFinsuppWithin.le_def.1 (posPart_divisor_sub_truncate_le_deriv hf (f z)) z
    · rw [Finset.sum_eq_zero fun a ha ↦ hzero a fun he ↦ hz (he.symm ▸ ha)]
      exact posPart_nonneg _
  calc
    _ = (∑ a ∈ s, ((divisor (f · - a) univ)⁺ - ((divisor (f · - a) univ)⁺).truncate₁)).logCounting
        r := by simp [logCounting_coe, truncatedLogCounting_coe]
    _ ≤ _ := by
      rw [logCounting_zero]
      exact locallyFinsuppWithin.logCounting_le hb hr

/-- Each shared fibre contributes at most one to the divisor of the nonzero difference. -/
theorem sum_truncatedLogCounting_le_logCounting_sub {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hne : f ≠ g) (s : Finset ℂ)
    (hshared : ∀ a ∈ s, ∀ z, f z = a ↔ g z = a) {r : ℝ} (hr : 1 ≤ r) :
    ∑ a ∈ s, truncatedLogCounting f a r ≤ logCounting (f - g) 0 r := by
  have hd := hf.sub hg
  have hdne : f - g ≠ 0 := sub_ne_zero.2 hne
  have hb : ∑ a ∈ s, ((divisor (f · - a) univ)⁺).truncate₁ ≤ (divisor (f - g) univ)⁺ := by
    classical
    rw [locallyFinsuppWithin.le_def]
    intro z
    simp only [locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    have hzero (a : ℂ) (ha : f z ≠ a) : ((divisor (f · - a) univ)⁺).truncate₁ z = 0 := by
      have hh := divisor_eq_zero_of_analyticAt_of_ne_zero (f := fun x ↦ f x - a)
        ((hf.analyticAt z).sub analyticAt_const) (sub_ne_zero.2 ha)
      simp [hh]
    by_cases hz : f z ∈ s
    · rw [Finset.sum_eq_single_of_mem (f z) hz fun a _ ha ↦ hzero a ha.symm]
      have hzg : f z = g z := ((hshared _ hz z).1 rfl).symm
      have h₁ := one_le_divisor_of_differentiable_of_eq_zero hd hdne (sub_eq_zero.2 hzg)
      simp only [Function.locallyFinsuppWithin.truncate_apply,
        Function.locallyFinsuppWithin.posPart_apply]
      exact (min_le_right _ _).trans (h₁.trans (le_posPart _))
    · rw [Finset.sum_eq_zero fun a ha ↦ hzero a fun he ↦ hz (he.symm ▸ ha)]
      exact posPart_nonneg _
  calc
    _ = (∑ a ∈ s, ((divisor (f · - a) univ)⁺).truncate₁).logCounting r := by
      simp [truncatedLogCounting_coe]
    _ ≤ _ := by
      rw [logCounting_zero]
      exact locallyFinsuppWithin.logCounting_le hb hr

/-- The proximities to finitely many targets are controlled by the proximity at infinity of
the sum of the reciprocal differences. -/
private theorem exists_sum_proximity_le_reciprocal {f : ℂ → ℂ} (hf : Meromorphic f) (s : Finset ℂ) :
    ∃ C : ℝ, ∀ r : ℝ, ∑ a ∈ s, proximity f a r ≤
      proximity (fun z ↦ ∑ a ∈ s, (f z - a)⁻¹) ⊤ r + C := by
  obtain ⟨C, hC⟩ := Real.exists_sum_posLog_inv_norm_sub_le s
  refine ⟨C, fun r ↦ ?_⟩
  let F : ℂ → ℂ := fun z ↦ ∑ a ∈ s, (f z - a)⁻¹
  have hFm : Meromorphic F := by fun_prop
  have hint : ∀ a ∈ s, CircleIntegrable (fun z ↦ log⁺ ‖f z - a‖⁻¹) 0 r := by
    intro a _
    have h₁ : Meromorphic (fun z ↦ (f z - a)⁻¹) := by fun_prop
    simpa only [norm_inv] using h₁.meromorphicOn.circleIntegrable_posLog_norm
  have hFint : CircleIntegrable (fun z ↦ log⁺ ‖F z‖) 0 r :=
    hFm.meromorphicOn.circleIntegrable_posLog_norm
  calc
    _ = circleAverage (fun z ↦ ∑ a ∈ s, log⁺ ‖f z - a‖⁻¹) 0 r := by
      rw [circleAverage_fun_sum hint]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [proximity_coe]
    _ ≤ circleAverage (fun z ↦ log⁺ ‖F z‖ + C) 0 r := by
      apply circleAverage_mono (CircleIntegrable.fun_sum s hint)
        (hFint.add (circleIntegrable_const C 0 r))
      exact fun z _ ↦ hC (f z)
    _ = _ := by
      rw [proximity_top, circleAverage_fun_add hFint (circleIntegrable_const C 0 r),
        circleAverage_const]

/-- At points where the derivative is nonzero, the sum of reciprocal differences factors
into the reciprocal derivative times the sum of the shifted logarithmic derivatives. -/
private theorem proximity_reciprocal_sum_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hd : deriv f ≠ 0) (s : Finset ℂ) {r : ℝ} (hr : r ≠ 0) :
    proximity (fun z ↦ ∑ a ∈ s, (f z - a)⁻¹) ⊤ r ≤
      proximity (deriv f)⁻¹ ⊤ r + ∑ a ∈ s, proximity (logDeriv (f · - a)) ⊤ r +
        Real.log s.card := by
  have he : (fun z ↦ ∑ a ∈ s, (f z - a)⁻¹) =ᶠ[codiscrete ℂ]
      (deriv f)⁻¹ * ∑ a ∈ s, logDeriv (f · - a) := by
    filter_upwards [eventually_ne_zero_codiscrete_of_differentiable hf.deriv hd] with z hz
    simp only [Pi.mul_apply, Pi.inv_apply, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [logDeriv_apply, deriv_sub_const, div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel₀ hz, one_mul]
  have hm := meromorphic_of_differentiable hf
  have hld (a : ℂ) (_ : a ∈ s) : Meromorphic (logDeriv (f · - a)) :=
    fun z ↦ ((hm z).sub (.const a z)).logDeriv
  have hsum := proximity_sum_top_le s (fun a ↦ logDeriv (f · - a)) hld r
  rw [proximity_congr_codiscrete he hr]
  have hmul := proximity_mul_top_le (meromorphic_of_differentiable hf.deriv).inv
    (Meromorphic.sum hld) r
  simp only [Pi.add_apply, Finset.sum_apply] at hsum hmul
  exact hmul.trans (by linarith)

/-- The finite additive error in the first main theorem for reciprocal functions. -/
private def reciprocalCharacteristicError (f : ℂ → ℂ) : ℝ :=
  max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|

/-- The characteristic of the reciprocal is the characteristic at the value zero. -/
private theorem characteristic_inv_top (f : ℂ → ℂ) : characteristic f⁻¹ ⊤ = characteristic f 0 := by
  rw [characteristic, characteristic, proximity_inv, logCounting_inv]

/-- Shift and reciprocation give the first main estimate for a finite target. -/
private theorem characteristic_top_le_add_characteristic_coe {f : ℂ → ℂ} (hf : Meromorphic f)
    (a : ℂ) (r : ℝ) :
    characteristic f ⊤ r ≤ characteristic f a r + (
      log⁺ ‖a‖ + Real.log 2 + reciprocalCharacteristicError (f · - a)) := by
  have hS := (abs_le.1 (abs_characteristic_sub_characteristic_shift_le (a₀ := a) (r := r) hf)).2
  have hm : Meromorphic (fun z ↦ f z - a) := fun z ↦ (hf z).sub (.const a z)
  have hI := (abs_le.1 (characteristic_sub_characteristic_inv_le hm (R := r))).2
  rw [characteristic_inv_top] at hI
  have he : characteristic (f · - a) 0 = characteristic f a := by
    rw [characteristic, characteristic, proximity_coe_eq_proximity_sub_const_zero,
      logCounting_coe_eq_logCounting_sub_const_zero]
    rfl
  rw [he] at hI
  dsimp only [reciprocalCharacteristicError]
  linarith

/-- For an entire function, its characteristic at a finite target is bounded by the
characteristic at infinity with an additive constant. -/
private theorem characteristic_zero_le_add_reciprocalCharacteristicError {f : ℂ → ℂ}
    (hf : Meromorphic f) (r : ℝ) :
    characteristic f 0 r ≤ characteristic f ⊤ r + reciprocalCharacteristicError f := by
  have h := (abs_le.1 (characteristic_sub_characteristic_inv_le hf (R := r))).1
  rw [characteristic_inv_top] at h
  dsimp only [reciprocalCharacteristicError]
  linarith

/-- The zero counting function is controlled by the characteristic at infinity up to a
constant independent of the radius. -/
theorem exists_logCounting_zero_le_characteristic_top_add {f : ℂ → ℂ} (hf : Meromorphic f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, logCounting f 0 r ≤ characteristic f ⊤ r + C := by
  refine ⟨reciprocalCharacteristicError f, (abs_nonneg _).trans (le_max_left _ _), fun r ↦ ?_⟩
  have h := characteristic_zero_le_add_reciprocalCharacteristicError hf r
  rw [characteristic, Pi.add_apply] at h
  have hP : 0 ≤ proximity f 0 r := proximity_nonneg r
  linarith

/-- Summing the first main estimate before using the derivative keeps the finite target
dependent error independent of the radius. -/
private theorem exists_card_mul_characteristic_top_le {f : ℂ → ℂ} (hf : Meromorphic f)
    (s : Finset ℂ) :
    ∃ C : ℝ, ∀ r : ℝ, (s.card : ℝ) * characteristic f ⊤ r ≤
      (∑ a ∈ s, proximity f a r) + (∑ a ∈ s, logCounting f a r) + C := by
  refine ⟨∑ a ∈ s, (log⁺ ‖a‖ + Real.log 2 + reciprocalCharacteristicError (f · - a)),
    fun r ↦ ?_⟩
  have h := Finset.sum_le_sum (s := s) fun a (_ : a ∈ s) ↦
    characteristic_top_le_add_characteristic_coe hf a r
  simpa only [Finset.sum_const, nsmul_eq_mul, characteristic, Pi.add_apply, Finset.sum_add_distrib]
    using h

/-- The finite-target second main inequality on the plane, with an explicit error
consisting of the proximities of the logarithmic derivatives. -/
theorem exists_truncated_second_main_inequality_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (s : Finset ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      ((s.card : ℝ) - 1) * characteristic f ⊤ r ≤ ∑ a ∈ s, truncatedLogCounting f a r +
        proximity (logDeriv f) ⊤ r + (∑ a ∈ s, proximity (logDeriv (f · - a)) ⊤ r) + C := by
  by_cases hd : deriv f = 0
  · have hder (z : ℂ) (_ : z ∈ univ) : deriv f z = 0 := by rw [hd]; rfl
    obtain ⟨c, hc⟩ := isOpen_univ.exists_is_const_of_deriv_eq_zero
      isPreconnected_univ hf.differentiableOn hder
    have he : f = fun _ ↦ c := funext fun z ↦ hc z (mem_univ z)
    refine ⟨(s.card : ℝ) * log⁺ ‖c‖, mul_nonneg (Nat.cast_nonneg _) posLog_nonneg, fun r hr ↦ ?_⟩
    rw [he, characteristic_const]
    have h₁ : 0 ≤ ∑ a ∈ s, truncatedLogCounting (fun _ : ℂ ↦ c) a r :=
      Finset.sum_nonneg fun _ _ ↦ truncatedLogCounting_nonneg hr
    have h₂ : 0 ≤ ∑ a ∈ s, proximity (logDeriv (fun _ : ℂ ↦ c - a)) ⊤ r :=
      Finset.sum_nonneg fun _ _ ↦ proximity_nonneg r
    have h₃ : 0 ≤ proximity (logDeriv (fun _ : ℂ ↦ c)) ⊤ r := proximity_nonneg r
    dsimp only
    linarith [posLog_nonneg (x := ‖c‖)]
  have hn : f ≠ 0 := fun h ↦ hd (by simp [h])
  have hm := meromorphic_of_differentiable hf
  obtain ⟨C₁, h₁⟩ := exists_card_mul_characteristic_top_le hm s
  obtain ⟨C₂, h₂⟩ := exists_sum_proximity_le_reciprocal hm s
  refine ⟨max 0 (C₁ + C₂ + Real.log s.card + reciprocalCharacteristicError (deriv f)),
    le_max_left _ _, fun r hr ↦ ?_⟩
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have h₃ := proximity_reciprocal_sum_le hf hd s hr₀
  have h₄ := characteristic_zero_le_add_reciprocalCharacteristicError
    (meromorphic_of_differentiable hf.deriv) r
  rw [characteristic, Pi.add_apply] at h₄
  have h₅ := characteristic_deriv_le hf hn hr₀
  have h₆ := sum_logCounting_sub_truncatedLogCounting_le_deriv hf s hr
  rw [Finset.sum_sub_distrib] at h₆
  have hmax := le_max_right 0 (C₁ + C₂ + Real.log s.card + reciprocalCharacteristicError (deriv f))
  rw [proximity_inv] at h₃
  have h₇ := h₁ r
  have h₈ := h₂ r
  linarith

end CKMA
