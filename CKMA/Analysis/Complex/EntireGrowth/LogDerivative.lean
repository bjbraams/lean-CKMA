/-
Copyright (c) 2026 Stefan Kebekus and CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus, CKMA contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.MeasureTheory.Measure.Filter

import CKMA.Analysis.Complex.EntireGrowth.LogDerivative.TwoRadius
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Meromorphic.LogDeriv
import Mathlib.MeasureTheory.Function.BorelGrowth
import TauCeti.Analysis.Complex.IteratedDeriv

/-!
# Nevanlinna's logarithmic derivative estimate

Borel's growth lemma turns a two-radius estimate into a bound outside a set of finite
linear measure. Multiplication of successive logarithmic derivatives then gives the
higher-order result for entire functions.

* `CKMA.isBigO_proximity_logDeriv` is the first-order estimate for meromorphic functions.
* `CKMA.exists_logarithmic_derivative_estimate` is the entire-function estimate at every order.

The Borel argument adapts LogDerivLemma in [ProjectVD](https://github.com/kebekus/ProjectVD),
revision f79f01e5ee817e2f30145c2fd05cfc9256c11f4d.
-/

public noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Real Set Topology ValueDistribution
open scoped ENNReal

namespace CKMA

/-- The enlarged radius in Borel's lemma controls all three terms of the two-radius bound. -/
private theorem logDeriv_error_enlarged_radius_le {q : ℝ → ℝ} {r : ℝ}
    (hre : Real.exp 1 ≤ r) (hT₀r : 0 ≤ q r) (hT₀R : 0 ≤ q (r + (max 1 (q r))⁻¹))
    (hBor : max 1 (q (r + (max 1 (q r))⁻¹)) ≤ 2 * max 1 (q r)) :
    log⁺ (q (r + (max 1 (q r))⁻¹)) + Real.log (r + (max 1 (q r))⁻¹) +
      log⁺ (r + (max 1 (q r))⁻¹ - r)⁻¹ + 1 ≤
        (3 + 2 * Real.log 2) * (log⁺ (q r) + Real.log r) := by
  let S (x : ℝ) := max 1 (q x)
  have hS1 : 1 ≤ S r := le_max_left _ _
  have hSpos : 0 < S r := zero_lt_one.trans_le hS1
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have hlogr : 1 ≤ Real.log r := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hre
  have hrR : r < r + (S r)⁻¹ := lt_add_of_pos_right _ (inv_pos.2 hSpos)
  have hRle : r + (S r)⁻¹ ≤ 2 * r := by
    have h₁ : (S r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
    linarith
  -- The error term equals `log⁺` of the characteristic
  have eS : log⁺ (S r) = log⁺ (q r) := by
    calc log⁺ (S r)
        = Real.log (S r) := posLog_eq_log (by rw [abs_of_pos hSpos]; exact hS1)
      _ = log⁺ (q r) := (posLog_eq_log_max_one hT₀r).symm
  have e₁ : log⁺ (r + (S r)⁻¹ - r)⁻¹ = log⁺ (q r) := by
    rw [add_sub_cancel_left, inv_inv, eS]
  -- The radius term
  have e₂ : Real.log (r + (S r)⁻¹) ≤ Real.log 2 + Real.log r := by
    calc Real.log (r + (S r)⁻¹)
        ≤ Real.log (2 * r) := Real.log_le_log (by linarith) hRle
      _ = Real.log 2 + Real.log r := Real.log_mul two_ne_zero (by linarith)
  -- The characteristic at the enlarged radius, controlled by Borel's lemma
  have e₃ : log⁺ (q (r + (S r)⁻¹))
      ≤ Real.log 2 + log⁺ (q r) := by
    have h₂ : q (r + (S r)⁻¹) ≤ 2 * S r :=
      le_trans (le_max_right _ _) hBor
    calc log⁺ (q (r + (S r)⁻¹))
        ≤ log⁺ (2 * S r) := posLog_le_posLog (neg_one_lt_zero.le.trans hT₀R) h₂
      _ ≤ log⁺ 2 + log⁺ (S r) := posLog_mul
      _ ≤ Real.log 2 + log⁺ (q r) := by
          rw [posLog_eq_log (by norm_num), eS]
  have hlog2 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [e₁]
  nlinarith [e₂, e₃, posLog_nonneg (x := q r),
      mul_nonneg hlog2 (posLog_nonneg (x := q r)),
      mul_nonneg hlog2 (by linarith : (0:ℝ) ≤ Real.log r - 1)]

/-- **Nevanlinna's Lemma on the Logarithmic Derivative**: for a meromorphic function `f` on the
complex plane, the proximity function of `logDeriv f = f'/f` for the value `⊤` satisfies
`m(r, f'/f) = O(log⁺ T(r, f) + log r)` as `r → ∞`, outside an exceptional set of finite
Lebesgue measure. -/
theorem isBigO_proximity_logDeriv {f : ℂ → ℂ} (hf : Meromorphic f) :
    proximity (logDeriv f) ⊤ =O[volume.cofinite ⊓ atTop]
      fun r ↦ log⁺ (characteristic f ⊤ r) + Real.log r := by
  obtain ⟨c, hc₁, hc⟩ := exists_proximity_logDeriv_le hf
  -- The comparison function `S`, monotone and `≥ 1`
  let S : ℝ → ℝ := fun r ↦ max 1 (characteristic f ⊤ r)
  have hS1 : ∀ r, 1 ≤ S r := fun r ↦ le_max_left _ _
  have hSpos : ∀ r, 0 < S r := fun r ↦ lt_of_lt_of_le one_pos (hS1 r)
  have hSmono : MonotoneOn S (Ici 1) := fun x hx y hy hxy ↦
    max_le_max le_rfl (characteristic_monotoneOn hf (mem_Ioi.2 (lt_of_lt_of_le one_pos hx))
      (mem_Ioi.2 (lt_of_lt_of_le one_pos hy)) hxy)
  -- Borel's growth lemma (T2)
  have hBorel := hSmono.eventually_le_two_mul (hSpos 1).le
  rw [isBigO_iff]
  refine ⟨c * (3 + 2 * Real.log 2), ?_⟩
  filter_upwards [hBorel, mem_inf_of_right (eventually_ge_atTop (Real.exp 1))] with r hBor hre
  have hexp1 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hr1 : (1:ℝ) ≤ r := by linarith
  have hlogr : 1 ≤ Real.log r := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hre
  have hT₀r : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr1
  -- Apply the two-radius estimate (T1) with `R := r + (S r)⁻¹`
  have hrR : r < r + (S r)⁻¹ := lt_add_of_pos_right _ (inv_pos.2 (hSpos r))
  have h₁ := hc r (r + (S r)⁻¹) hr1 hrR
  have hT₀R : 0 ≤ characteristic f ⊤ (r + (S r)⁻¹) := characteristic_nonneg (by linarith)
  -- Assemble
  rw [Real.norm_eq_abs, abs_of_nonneg (proximity_nonneg r), Real.norm_eq_abs,
    abs_of_nonneg (by linarith [posLog_nonneg (x := characteristic f ⊤ r)])]
  have hbr := logDeriv_error_enlarged_radius_le hre hT₀r hT₀R hBor
  calc proximity (logDeriv f) ⊤ r
      ≤ c * (log⁺ (characteristic f ⊤ (r + (S r)⁻¹)) + Real.log (r + (S r)⁻¹)
          + log⁺ (r + (S r)⁻¹ - r)⁻¹ + 1) := h₁
    _ ≤ c * ((3 + 2 * Real.log 2) * (log⁺ (characteristic f ⊤ r) + Real.log r)) :=
        mul_le_mul_of_nonneg_left hbr hc₁
    _ = c * (3 + 2 * Real.log 2) * (log⁺ (characteristic f ⊤ r) + Real.log r) :=
        (mul_assoc _ _ _).symm

local notation "𝓕" => (volume.cofinite ⊓ (atTop : Filter ℝ))

/-- The nonnegative comparison quantity for the logarithmic derivative on radii at least one. -/
private def logDerivativeBound (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  Real.log (max 1 (characteristic f ⊤ r)) + Real.log r

/-- Beyond radius e the comparison quantity absorbs positive constants. -/
private theorem one_le_logDerivativeBound {f : ℂ → ℂ} {r : ℝ} (hr : Real.exp 1 ≤ r) :
    1 ≤ logDerivativeBound f r := by
  have h := Real.log_le_log (Real.exp_pos 1) hr
  rw [Real.log_exp] at h
  exact h.trans (le_add_of_nonneg_left (Real.log_nonneg (le_max_left _ _)))

/-- The characteristic of an entire function is its proximity at infinity. -/
theorem characteristic_top_eq_proximity_top_of_differentiable {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) : characteristic f ⊤ = proximity f ⊤ := by
  rw [characteristic]
  have hzero : Meromorphic (0 : ℂ → ℂ) := fun _ ↦ analyticAt_const.meromorphicAt
  have ha : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.analyticAt z
  have h := logCounting_add_analyticOn hzero ha.analyticOn
  simpa only [zero_add, logCounting_const_zero, add_zero] using congrArg (proximity f ⊤ + ·) h

/-- An entire function that is nonzero somewhere is nonzero away from a discrete set. -/
theorem eventually_ne_zero_codiscrete_of_differentiable {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hn : f ≠ 0) : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 := by
  have ha : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.analyticAt z
  rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_univ with hz | hnz
  · exact False.elim (hn (funext fun z ↦ hz (mem_univ z)))
  simpa only [Filter.codiscrete] using hnz

/-- The characteristic of the derivative is bounded by the characteristic of the entire
function plus the proximity of its logarithmic derivative. -/
theorem characteristic_deriv_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0)
    {r : ℝ} (hr : r ≠ 0) :
    characteristic (deriv f) ⊤ r ≤ characteristic f ⊤ r + proximity (logDeriv f) ⊤ r := by
  have he : deriv f =ᶠ[codiscrete ℂ] f * logDeriv f := by
    filter_upwards [eventually_ne_zero_codiscrete_of_differentiable hf hn] with z hz
    simp only [Pi.mul_apply, logDeriv_apply]
    field_simp
  rw [characteristic_top_eq_proximity_top_of_differentiable hf.deriv,
    characteristic_top_eq_proximity_top_of_differentiable hf, proximity_congr_codiscrete he hr]
  have hm : Meromorphic f := fun z ↦ (hf.analyticAt z).meromorphicAt
  exact proximity_mul_top_le hm hm.logDeriv r

/-- The first logarithmic derivative estimate also bounds the comparison quantity for the
derivative in terms of that for the original function, on the same filter. -/
private theorem eventually_logDerivativeBound_deriv_le {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hn : f ≠ 0) {C : ℝ} (hC : 0 < C)
    (hL : ∀ᶠ r in 𝓕, proximity (logDeriv f) ⊤ r ≤ C * logDerivativeBound f r) :
    ∀ᶠ r in 𝓕, logDerivativeBound (deriv f) r ≤
      (Real.log (1 + C) + 2) * logDerivativeBound f r := by
  filter_upwards [hL, mem_inf_of_right (eventually_ge_atTop (Real.exp 1))] with r hr hR
  have hR₁ : 1 ≤ r := by linarith [Real.add_one_le_exp 1]
  let x := max 1 (characteristic f ⊤ r)
  let y := logDerivativeBound f r
  let x' := max 1 (characteristic (deriv f) ⊤ r)
  have hx : 1 ≤ x := le_max_left _ _
  have hx' : 1 ≤ x' := le_max_left _ _
  have hy : 1 ≤ y := one_le_logDerivativeBound hR
  have hyl : y ≤ x * r := by
    have hl := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)
    have hrl := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hR₁)
    dsimp only [y, logDerivativeBound]
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hR₁)]
  have hx₀ : x ≤ x * r := le_mul_of_one_le_right (by linarith) hR₁
  have hBd : x' ≤ (1 + C) * x * r := by
    have hcomp := (characteristic_deriv_le hf hn (by linarith : r ≠ 0)).trans
      (add_le_add (le_max_right 1 (characteristic f ⊤ r)) hr)
    calc
      x' ≤ x + C * y := max_le (by nlinarith) hcomp
      _ ≤ x * r + C * (x * r) := add_le_add hx₀ (mul_le_mul_of_nonneg_left hyl hC.le)
      _ = _ := by ring
  have hlog := Real.log_le_log (zero_lt_one.trans_le hx') hBd
  rw [Real.log_mul (by positivity) (by linarith : r ≠ 0),
    Real.log_mul (by positivity) (by linarith : x ≠ 0)] at hlog
  have hlogR : Real.log r ≤ y :=
    le_add_of_nonneg_left (Real.log_nonneg hx)
  have hlogC : 0 ≤ Real.log (1 + C) := Real.log_nonneg (by linarith)
  dsimp only [logDerivativeBound]
  change Real.log x' + Real.log r ≤ (Real.log (1 + C) + 2) * y
  have he : Real.log x + Real.log r = y := rfl
  nlinarith [mul_nonneg hlogC (sub_nonneg.2 hy)]

/-- The zeroth logarithmic quotient has zero proximity even when the denominator vanishes. -/
private theorem proximity_self_div_top (f : ℂ → ℂ) (r : ℝ) :
    proximity (fun z ↦ f z / f z) ⊤ r = 0 := by
  rw [proximity_top]
  apply circleAverage_const_on_circle
  intro z _
  by_cases h : f z = 0 <;> simp [h]

/-- At the next derivative order, multiplying by the first logarithmic derivative gives the
new logarithmic quotient outside the discrete zeros of the derivative. -/
private theorem proximity_iteratedDeriv_succ_div_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hD : deriv f ≠ 0) (k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    proximity (fun z ↦ iteratedDeriv (k + 1) f z / f z) ⊤ r ≤
      proximity (fun z ↦ iteratedDeriv k (deriv f) z / deriv f z) ⊤ r +
        proximity (logDeriv f) ⊤ r := by
  let g (z : ℂ) := iteratedDeriv k (deriv f) z / deriv f z
  have he : (fun z ↦ iteratedDeriv (k + 1) f z / f z) =ᶠ[codiscrete ℂ] g * logDeriv f := by
    filter_upwards [eventually_ne_zero_codiscrete_of_differentiable hf.deriv hD] with z hz
    simp only [iteratedDeriv_succ', g, Pi.mul_apply, logDeriv_apply]
    rw [← mul_div_assoc, div_mul_cancel₀ _ hz]
  rw [proximity_congr_codiscrete he hr]
  have hg : Meromorphic g := fun z ↦
    ((hf.deriv.iteratedDeriv k).analyticAt z).meromorphicAt.div
      (hf.deriv.analyticAt z).meromorphicAt
  have hm : Meromorphic f := fun z ↦ (hf.analyticAt z).meromorphicAt
  exact proximity_mul_top_le hg hm.logDeriv r

/-- Pointwise first-order estimates outside finite-measure exceptional sets imply the
corresponding estimates at every iterated derivative order. -/
private theorem exists_eventually_proximity_iteratedDeriv_div_le
    (first : ∀ {f : ℂ → ℂ}, Differentiable ℂ f →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓕, proximity (logDeriv f) ⊤ r ≤ C * logDerivativeBound f r)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ r in 𝓕,
        proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r ≤ C * logDerivativeBound f r := by
  induction k generalizing f with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [mem_inf_of_right (eventually_ge_atTop (Real.exp 1))] with r hr
    rw [iteratedDeriv_zero, proximity_self_div_top, one_mul]
    exact zero_le_one.trans (one_le_logDerivativeBound hr)
  | succ k ih =>
    by_cases hD : deriv f = 0
    · refine ⟨1, one_pos, ?_⟩
      filter_upwards [mem_inf_of_right (eventually_ge_atTop (Real.exp 1))] with r hr
      have he : (fun z ↦ iteratedDeriv (k + 1) f z / f z) = fun _ ↦ 0 := by
        funext z
        rw [iteratedDeriv_succ', hD, Pi.zero_def, iteratedDeriv_const]
        split_ifs <;> simp
      rw [he, proximity_const, norm_zero, posLog_zero, one_mul]
      exact zero_le_one.trans (one_le_logDerivativeBound hr)
    obtain ⟨C, hC, hL⟩ := first hf
    obtain ⟨A, hA, hI⟩ := ih hf.deriv
    have hn : f ≠ 0 := fun h ↦ hD (by simp [h])
    have hB := eventually_logDerivativeBound_deriv_le hf hn hC hL
    let B := Real.log (1 + C) + 2
    have hB₀ : 0 ≤ B := add_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
    refine ⟨A * B + C, add_pos_of_nonneg_of_pos (mul_nonneg hA.le hB₀) hC, ?_⟩
    filter_upwards [hI, hL, hB, mem_inf_of_right (eventually_ge_atTop (Real.exp 1))]
      with r hI hL hB hr
    have hr₀ : r ≠ 0 := (lt_of_lt_of_le (Real.exp_pos 1) hr).ne'
    have hAB : A * logDerivativeBound (deriv f) r ≤ A * (B * logDerivativeBound f r) :=
      mul_le_mul_of_nonneg_left hB hA.le
    calc
      _ ≤ proximity (fun z ↦ iteratedDeriv k (deriv f) z / deriv f z) ⊤ r +
          proximity (logDeriv f) ⊤ r := proximity_iteratedDeriv_succ_div_le hf hD k hr₀
      _ ≤ A * logDerivativeBound (deriv f) r + C * logDerivativeBound f r :=
        add_le_add hI hL
      _ ≤ A * (B * logDerivativeBound f r) + C * logDerivativeBound f r :=
        add_le_add hAB le_rfl
      _ = _ := by rw [← mul_assoc, ← add_mul]

/-- An eventual estimate with respect to the intersection of the cofinite-measure filter
and the radius tail has a measurable exceptional set of finite measure. -/
private theorem exists_exceptional_set_of_eventually {P : ℝ → Prop} (h : ∀ᶠ r in 𝓕, P r) :
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ∞ ∧ ∃ R : ℝ, 1 < R ∧
      ∀ r : ℝ, R ≤ r → r ∉ E → P r := by
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_inf_iff.1 h
  let E := toMeasurable volume sᶜ
  have hE := measurableSet_toMeasurable volume sᶜ
  have hV : volume E < ∞ := by
    rw [measure_toMeasurable]
    exact Measure.mem_cofinite.1 hs
  obtain ⟨R, hR⟩ := mem_atTop_sets.1 ht
  refine ⟨E, hE, hV, max 2 R, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro r hr hrE
  have hrs : r ∈ s := by
    by_contra hn
    exact hrE (subset_toMeasurable _ _ hn)
  have hp : r ∈ {x | P x} := hst.symm ▸ (show r ∈ s ∩ t from
    ⟨hrs, hR r ((le_max_right _ _).trans hr)⟩)
  exact hp

/-- The first logarithmic derivative is controlled by the logarithm of the characteristic
and the logarithm of the radius outside a finite-measure exceptional set. -/
private theorem exists_eventually_proximity_logDeriv_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓕, proximity (logDeriv f) ⊤ r ≤ C * logDerivativeBound f r := by
  have hm : Meromorphic f := fun z ↦ (hf.analyticAt z).meromorphicAt
  obtain ⟨C, hC⟩ := isBigO_iff.1 (CKMA.isBigO_proximity_logDeriv hm)
  refine ⟨|C| + 1, by positivity, ?_⟩
  filter_upwards [hC, mem_inf_of_right (eventually_ge_atTop (Real.exp 1))] with r hr hR
  have h := one_le_logDerivativeBound (f := f) hR
  have hT : 0 ≤ characteristic f ⊤ r := characteristic_nonneg
    (by linarith [Real.add_one_le_exp 1] : 1 ≤ r)
  rw [posLog_eq_log_max_one hT, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (proximity_nonneg r)] at hr
  change _ ≤ C * |logDerivativeBound f r| at hr
  rw [abs_of_nonneg (zero_le_one.trans h)] at hr
  exact hr.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (zero_le_one.trans h))

/-- The logarithmic quotient of any iterated derivative of an entire function has proximity
bounded by the logarithm of the characteristic plus the logarithm of the radius, outside
a set of finite linear measure. -/
theorem exists_logarithmic_derivative_estimate {f : ℂ → ℂ} (hf : Differentiable ℂ f) {k : ℕ} :
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ∞ ∧ ∃ C R : ℝ, 0 < C ∧ 1 < R ∧
      ∀ r : ℝ, R ≤ r → r ∉ E →
        ValueDistribution.proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r ≤
          C * (Real.log (max 1 (ValueDistribution.characteristic f ⊤ r)) + Real.log r) := by
  obtain ⟨C, hC, h⟩ := exists_eventually_proximity_iteratedDeriv_div_le
    exists_eventually_proximity_logDeriv_le hf k
  obtain ⟨E, hE, hV, R, hR, hRad⟩ := exists_exceptional_set_of_eventually h
  exact ⟨E, hE, hV, C, R, hC, hR, hRad⟩

end CKMA
