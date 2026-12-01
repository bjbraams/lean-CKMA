/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import CKMA.Analysis.Complex.EntireGrowth.FourValues.Counting
import CKMA.Analysis.Complex.EntireGrowth.FourValues.Growth
import CKMA.Analysis.Complex.EntireGrowth.LogDerivative
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem

/-!
# Four shared finite values for entire functions

The truncated second main estimate controls the sum of the characteristics by the
count of the shared fibres and the logarithmic derivatives. When the difference
is nonzero, the shared fibres are bounded by its zero count. The logarithmic
derivative estimate then forces both functions to be polynomials, whose
logarithmic derivatives have zero proximity on large circles.

* `CKMA.eq_of_shared_four_fibres` gives uniqueness for nonconstant entire functions sharing
  four finite values.
-/

public noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Metric Real Set Topology ValueDistribution
open scoped BigOperators ENNReal Polynomial

namespace CKMA

local notation "𝓕" => (volume.cofinite ⊓ (atTop : Filter ℝ))

/-- The characteristic of a difference of entire functions is controlled by the two individual
characteristics. -/
private theorem characteristic_top_sub_le {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (r : ℝ) :
    characteristic (f - g) ⊤ r ≤ characteristic f ⊤ r + characteristic g ⊤ r + Real.log 2 := by
  have hn : proximity (-g) ⊤ = proximity g ⊤ := by
    rw [proximity_top, proximity_top]
    simp only [Pi.neg_apply, norm_neg]
  have h := proximity_add_top_le (meromorphic_of_differentiable hf)
    (meromorphic_of_differentiable hg).neg r
  simp only [Pi.add_apply, hn] at h
  rw [characteristic_top_eq_proximity_top_of_differentiable (hf.sub hg),
    characteristic_top_eq_proximity_top_of_differentiable hf,
    characteristic_top_eq_proximity_top_of_differentiable hg, sub_eq_add_neg]
  exact h

/-- The error in the truncated counting argument is a sum of first logarithmic derivative
proximities and an additive constant. -/
private def sharedFibreError (s : Finset ℂ) (f g : ℂ → ℂ) (C : ℝ) (r : ℝ) : ℝ :=
  proximity (logDeriv f) ⊤ r + proximity (logDeriv g) ⊤ r +
    (∑ a ∈ s, proximity (logDeriv (f · - a)) ⊤ r) +
    (∑ a ∈ s, proximity (logDeriv (g · - a)) ⊤ r) + C

/-- For distinct entire functions with four shared finite fibres, their sum of characteristics
is controlled by logarithmic derivatives. -/
private theorem exists_characteristic_sum_le_sharedFibreError {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hne : f ≠ g) (s : Finset ℂ)
    (hs : s.card = 4) (hshared : ∀ a ∈ s, ∀ z, f z = a ↔ g z = a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      characteristic f ⊤ r + characteristic g ⊤ r ≤ sharedFibreError s f g C r := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_truncated_second_main_inequality_entire hf s
  obtain ⟨C₂, hC₂, h₂⟩ := exists_truncated_second_main_inequality_entire hg s
  obtain ⟨D₁, hD₁, hC₁'⟩ := exists_logCounting_zero_le_characteristic_top_add
    (meromorphic_of_differentiable (hf.sub hg))
  obtain ⟨D₂, hD₂, hC₂'⟩ := exists_logCounting_zero_le_characteristic_top_add
    (meromorphic_of_differentiable (hg.sub hf))
  refine ⟨C₁ + C₂ + D₁ + D₂ + 2 * Real.log 2, by
    linarith [Real.log_nonneg one_le_two], fun r hr ↦ ?_⟩
  have hu := sum_truncatedLogCounting_le_logCounting_sub hf hg hne s hshared hr
  have hv := sum_truncatedLogCounting_le_logCounting_sub hg hf hne.symm s
    (fun a ha z ↦ (hshared a ha z).symm) hr
  have ht := characteristic_top_sub_le hf hg r
  have ht' := characteristic_top_sub_le hg hf r
  have hm := hC₁' r
  have hm' := hC₂' r
  have hfR := h₁ r hr
  have hgR := h₂ r hr
  rw [hs] at hfR hgR
  norm_num at hfR hgR
  unfold sharedFibreError
  linarith

/-- At sufficiently large radii the sum of a positive logarithm and the logarithmic radius
absorbs bounded terms. -/
private theorem one_le_posLog_add_log {x r : ℝ} (hR : Real.exp 1 ≤ r) :
    1 ≤ log⁺ x + Real.log r := by
  have hh := Real.log_le_log (Real.exp_pos 1) hR
  rw [Real.log_exp] at hh
  exact hh.trans (le_add_of_nonneg_left posLog_nonneg)

/-- Comparing the characteristic of a shift with the unshifted characteristic changes
the logarithmic comparison quantity by at most a constant multiplier. -/
private theorem isBigO_logDeriv_shift {f : ℂ → ℂ} (hf : Meromorphic f) (a : ℂ) :
    proximity (logDeriv (f · - a)) ⊤ =O[𝓕]
      fun r ↦ log⁺ (characteristic f ⊤ r) + Real.log r := by
  have hm : Meromorphic (fun z ↦ f z - a) := fun z ↦ (hf z).sub (.const a z)
  refine (isBigO_proximity_logDeriv hm).trans ?_
  let K := log⁺ ‖a‖ + Real.log 2
  refine IsBigO.of_bound (1 + Real.log 2 + log⁺ K) ?_
  filter_upwards [mem_inf_of_right (eventually_ge_atTop (Real.exp 1))] with r hr
  have hr₁ : 1 ≤ r := by linarith [Real.add_one_le_exp 1]
  have hL := one_le_posLog_add_log (x := characteristic f ⊤ r) hr
  have hL' := one_le_posLog_add_log (x := characteristic (f · - a) ⊤ r) hr
  have hb := (abs_le.1 (abs_characteristic_sub_characteristic_shift_le (a₀ := a) (r := r) hf)).1
  have hS : characteristic (f · - a) ⊤ r ≤ characteristic f ⊤ r + K := by linarith
  have hp := (posLog_le_posLog (neg_one_lt_zero.le.trans
    (characteristic_nonneg (f := fun z : ℂ ↦ f z - a) hr₁)) hS).trans posLog_add
  rw [Real.norm_of_nonneg (zero_le_one.trans hL'), Real.norm_of_nonneg (zero_le_one.trans hL)]
  nlinarith [mul_le_mul_of_nonneg_left hL
    (add_nonneg (Real.log_nonneg one_le_two) (posLog_nonneg (x := K)))]

/-- The logarithmic comparison quantity for either function is dominated by that for
the sum of characteristics. -/
private theorem isBigO_comparison_characteristic_add (f g : ℂ → ℂ) :
    (fun r ↦ log⁺ (characteristic f ⊤ r) + Real.log r) =O[𝓕]
      fun r ↦ log⁺ (characteristic f ⊤ r + characteristic g ⊤ r) + Real.log r := by
  refine IsBigO.of_bound' ?_
  filter_upwards [mem_inf_of_right (eventually_ge_atTop (Real.exp 1))] with r hr
  have hr₁ : 1 ≤ r := by linarith [Real.add_one_le_exp 1]
  rw [Real.norm_of_nonneg (zero_le_one.trans (one_le_posLog_add_log hr)),
    Real.norm_of_nonneg (zero_le_one.trans (one_le_posLog_add_log hr))]
  exact add_le_add (posLog_le_posLog (neg_one_lt_zero.le.trans (characteristic_nonneg hr₁))
    (le_add_of_nonneg_right (characteristic_nonneg hr₁))) le_rfl

/-- The error for four shared fibres grows at most logarithmically in the sum of both
characteristics and the radius. -/
private theorem isBigO_sharedFibreError {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (s : Finset ℂ) (C : ℝ) :
    sharedFibreError s f g C =O[𝓕]
      fun r ↦ log⁺ (characteristic f ⊤ r + characteristic g ⊤ r) + Real.log r := by
  let S (r : ℝ) := log⁺ (characteristic f ⊤ r + characteristic g ⊤ r) + Real.log r
  have hcf := isBigO_comparison_characteristic_add f g
  have hcg : (fun r ↦ log⁺ (characteristic g ⊤ r) + Real.log r) =O[𝓕] S := by
    simpa only [S, add_comm (characteristic g ⊤ _)] using isBigO_comparison_characteristic_add g f
  have hf' := (isBigO_proximity_logDeriv hf).trans hcf
  have hg' := (isBigO_proximity_logDeriv hg).trans hcg
  have hsf (a : ℂ) (_ : a ∈ s) :
      proximity (logDeriv (f · - a)) ⊤ =O[𝓕] S :=
    (isBigO_logDeriv_shift hf a).trans hcf
  have hsg (a : ℂ) (_ : a ∈ s) :
      proximity (logDeriv (g · - a)) ⊤ =O[𝓕] S :=
    (isBigO_logDeriv_shift hg a).trans hcg
  have hC : (fun _ : ℝ ↦ C) =O[𝓕] S := by
    refine IsBigO.of_bound ‖C‖ ?_
    filter_upwards [mem_inf_of_right (eventually_ge_atTop (Real.exp 1))] with r hr
    have h := one_le_posLog_add_log (x := characteristic f ⊤ r + characteristic g ⊤ r) hr
    rw [Real.norm_of_nonneg (zero_le_one.trans h)]
    exact le_mul_of_one_le_right (norm_nonneg C) h
  have H := (((hf'.add hg').add (IsBigO.sum hsf)).add (IsBigO.sum hsg)).add hC
  unfold sharedFibreError
  simpa only [Pi.add_apply, Finset.sum_apply] using H

/-- An inequality of the form x ≤ C(log⁺ x + log r) at large radii bounds x by a
constant times log r. -/
private theorem le_mul_log_of_le_mul_posLog_add_log {x r C : ℝ} (hx : 0 ≤ x) (hC : 1 ≤ C)
    (hr : Real.exp 1 ≤ r) (hb : x ≤ C * (log⁺ x + Real.log r)) :
    x ≤ (2 * C * (1 + Real.log (2 * C))) * Real.log r := by
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hlogr : 1 ≤ Real.log r := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hr
  have h := Real.log_le_sub_one_of_pos
    (div_pos (zero_lt_one.trans_le (le_max_left 1 x)) (by positivity : 0 < 2 * C))
  rw [Real.log_div (ne_of_gt (zero_lt_one.trans_le (le_max_left 1 x))) (by positivity),
    ← posLog_eq_log_max_one hx] at h
  have hmax : max 1 x ≤ x + 1 := max_le (by linarith) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left h hCp.le
  have hdiv : C * (max 1 x / (2 * C)) = max 1 x / 2 := by field_simp
  rw [mul_sub, mul_sub, hdiv] at h1
  have hlogC : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hlogr (mul_nonneg hCp.le hlogC)
  nlinarith

/-- A monotone radial quantity with a logarithmic bound off a set of finite measure
has a logarithmic bound on the entire tail. -/
private theorem eventually_le_log_of_cofinite_eventually_le_log {F : ℝ → ℝ}
    (hF : MonotoneOn F (Ioi 0)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ r in 𝓕, F r ≤ C * Real.log r) :
    ∀ᶠ r in atTop, F r ≤ (C * (1 + Real.log 2)) * Real.log r := by
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_inf_iff.1 h
  have hV : volume sᶜ < ∞ := Measure.mem_cofinite.1 hs
  obtain ⟨R, hR⟩ := mem_atTop_sets.1 ht
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop (Real.exp 1),
    eventually_gt_atTop (volume sᶜ).toReal] with r hrR hre hrV
  have hr₀ : 0 < r := (Real.exp_pos 1).trans_le hre
  have ht' : ∃ x ∈ Ioc r (2 * r), x ∈ s := by
    by_contra! hnone
    have hs' : Ioc r (2 * r) ⊆ sᶜ := fun x hx ↦ hnone x hx
    have hM := measure_mono (μ := volume) hs'
    rw [Real.volume_Ioc, show 2 * r - r = r by ring] at hM
    have hM' := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hV.ne).2 hM
    rw [ENNReal.toReal_ofReal hr₀.le] at hM'
    exact hrV.not_ge hM'
  obtain ⟨x, ⟨hrx, hx2⟩, hxs⟩ := ht'
  have hxt : x ∈ t := hR _ (hrR.trans hrx.le)
  have hB : x ∈ {r | F r ≤ C * Real.log r} := hst.symm ▸ (show x ∈ s ∩ t from ⟨hxs, hxt⟩)
  have hlogx : Real.log x ≤ Real.log 2 + Real.log r := by
    rw [← Real.log_mul two_ne_zero hr₀.ne']
    exact Real.log_le_log (hr₀.trans hrx) hx2
  have hlogr : 1 ≤ Real.log r := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hre
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  calc F r ≤ F x := hF hr₀ (hr₀.trans hrx) hrx.le
    _ ≤ C * Real.log x := hB
    _ ≤ C * (Real.log 2 + Real.log r) := mul_le_mul_of_nonneg_left hlogx hC
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hlogr (mul_nonneg hC hlog2)]

/-- The finite-valued second main estimate gives logarithmic growth of both characteristics
if the two functions are distinct and share four finite values. -/
private theorem exists_characteristic_log_bound_of_shared {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (s : Finset ℂ) {B : ℝ}
    (hB : ∀ r : ℝ, 1 ≤ r →
      characteristic f ⊤ r + characteristic g ⊤ r ≤ sharedFibreError s f g B r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ r in atTop, characteristic f ⊤ r + characteristic g ⊤ r ≤ C * Real.log r := by
  have hmf := meromorphic_of_differentiable hf
  have hmg := meromorphic_of_differentiable hg
  let F (r : ℝ) := characteristic f ⊤ r + characteristic g ⊤ r
  have hmono : MonotoneOn F (Ioi 0) := (characteristic_monotoneOn hmf).add
    (characteristic_monotoneOn hmg)
  obtain ⟨C, hC⟩ := (isBigO_sharedFibreError hmf hmg s B).bound
  let D := max 1 C
  have hD : 1 ≤ D := le_max_left _ _
  let M := 2 * D * (1 + Real.log (2 * D))
  have hM : 0 ≤ M := mul_nonneg (by linarith) (by
    linarith [Real.log_nonneg (by linarith : 1 ≤ 2 * D)])
  refine ⟨M * (1 + Real.log 2), mul_nonneg hM
    (by linarith [Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)]), ?_⟩
  apply eventually_le_log_of_cofinite_eventually_le_log hmono hM
  filter_upwards [hC, mem_inf_of_right (eventually_ge_atTop (Real.exp 1))] with r hr hre
  have hR : 1 ≤ r := by linarith [Real.add_one_le_exp 1]
  have hF : 0 ≤ F r := add_nonneg (characteristic_nonneg hR) (characteristic_nonneg hR)
  have hR' : 0 ≤ log⁺ (F r) + Real.log r := zero_le_one.trans (one_le_posLog_add_log hre)
  have hHR : F r ≤ D * (log⁺ (F r) + Real.log r) := by
    rw [Real.norm_of_nonneg hR'] at hr
    exact ((hB r hR).trans (le_abs_self _)).trans (hr.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hR'))
  exact le_mul_log_of_le_mul_posLog_add_log hF hD hre hHR

/-- Polynomial data makes every logarithmic derivative term in the shared-fibre estimate vanish
on all sufficiently large circles. -/
private theorem eventually_sharedFibreError_polynomial_eq (s : Finset ℂ)
    (p q : ℂ[X]) (C : ℝ) :
    ∀ᶠ r in atTop, sharedFibreError s p.eval q.eval C r = C := by
  have hs (p : ℂ[X]) (a : ℂ) : ∀ᶠ r in atTop, proximity (logDeriv (p.eval · - a)) ⊤ r = 0 := by
    simpa only [Polynomial.eval_sub, Polynomial.eval_C] using
      eventually_proximity_logDeriv_polynomial_eq_zero (p - Polynomial.C a)
  filter_upwards [eventually_proximity_logDeriv_polynomial_eq_zero p,
    eventually_proximity_logDeriv_polynomial_eq_zero q,
    (eventually_all_finset s).2 (fun a _ ↦ hs p a),
    (eventually_all_finset s).2 (fun a _ ↦ hs q a)] with r hp hq hp' hq'
  have hp₀ : ∑ a ∈ s, proximity (logDeriv (p.eval · - a)) ⊤ r = 0 :=
    Finset.sum_eq_zero hp'
  have hq₀ : ∑ a ∈ s, proximity (logDeriv (q.eval · - a)) ⊤ r = 0 :=
    Finset.sum_eq_zero hq'
  simp only [sharedFibreError, hp, hq, hp₀, hq₀, zero_add]

/-- Two entire functions sharing four finite values agree if one of them is nonconstant. -/
theorem eq_of_shared_four_fibres {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hng : ∃ z w, g z ≠ g w) (s : Finset ℂ) (hs : s.card = 4)
    (hshared : ∀ a ∈ s, ∀ z, f z = a ↔ g z = a) : f = g := by
  by_contra hne
  obtain ⟨B, -, hB⟩ := exists_characteristic_sum_le_sharedFibreError hf hg hne s hs hshared
  obtain ⟨C, hC, hc⟩ := exists_characteristic_log_bound_of_shared hf hg s hB
  have hpoly (u v : ℂ → ℂ) (hu : Differentiable ℂ u)
      (hchar : ∀ᶠ r in atTop, characteristic u ⊤ r + characteristic v ⊤ r ≤ C * Real.log r) :
      ∃ p : ℂ[X], u = p.eval := by
    apply exists_eq_polynomial_of_characteristic_top_le_log hu hC
    filter_upwards [hchar, eventually_ge_atTop (1 : ℝ)] with r hr hR
    exact (le_add_of_nonneg_right (characteristic_nonneg hR)).trans hr
  obtain ⟨p, hp⟩ := hpoly f g hf hc
  obtain ⟨q, hq⟩ := hpoly g f hg (by simpa only [add_comm (characteristic f ⊤ _)] using hc)
  have hG : ∀ᶠ r in atTop, characteristic g ⊤ r ≤ B := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_sharedFibreError_polynomial_eq s p q B] with r hr hE
    have h := hB r hr
    rw [← hp, ← hq] at hE
    rw [hE] at h
    exact (le_add_of_nonneg_left (characteristic_nonneg hr)).trans h
  have hconst := isConst_of_eventually_characteristic_top_le hg hG
  obtain ⟨z, w, hz⟩ := hng
  exact hz (hconst z w)

end CKMA
