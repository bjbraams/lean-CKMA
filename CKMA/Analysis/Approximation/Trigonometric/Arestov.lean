/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Approximation.Trigonometric.Bernstein
public import CKMA.Analysis.Approximation.Trigonometric.Arestov.Algebra

import CKMA.Analysis.Approximation.Trigonometric.JacksonKernel
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# Arestov's Bernstein inequality for positive finite exponents

For a polynomial of degree `2n`, the centered derivative `zP' - nP` preserves
roots in the closed unit disk. Reflecting the exterior roots gives a pointwise
comparison of the centered derivatives and a bound on Mahler measure. Angular
averaging with one extra monomial gives a positive-log inequality. Integrating this
over positive dilations gives the power-moment bound for every positive exponent.

## Main results

* `CKMA.bernstein_trigonometric_of_pos_of_ne_top`: sharp Bernstein inequalities for
  all positive finite exponents.

## References

* V. V. Arestov, *On integral inequalities for trigonometric polynomials and their
  derivatives*, Math. USSR-Izv. 18 (1982), 1–17.
* T. Erdélyi, *Arestov's theorems on Bernstein's inequality*, J. Approx. Theory 250
  (2020), 105323, DOI 10.1016/j.jat.2019.105323.
-/

public section

noncomputable section

namespace CKMA
open Polynomial MeasureTheory AddCircle
open scoped Polynomial BigOperators ComplexConjugate ENNReal Interval

/-! ### Positive logarithms of the boundary values -/

private def normalizedCenteredDerivative (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  C ((n : ℂ)⁻¹) * centeredDerivative n p

private lemma normalizedCenteredDerivative_coeff (n k : ℕ) (p : ℂ[X]) :
    (normalizedCenteredDerivative n p).coeff k =
      ((n : ℂ)⁻¹ * ((k : ℂ) - n)) * p.coeff k := by
  rw [normalizedCenteredDerivative, coeff_C_mul, centeredDerivative_coeff, mul_assoc]

private lemma normalizedCenteredDerivative_add_top {n : ℕ} (hn : 0 < n) (p : ℂ[X]) (a : ℂ) :
    normalizedCenteredDerivative n (p + C a * X ^ (2 * n)) =
      normalizedCenteredDerivative n p + C a * X ^ (2 * n) := by
  ext k
  simp only [normalizedCenteredDerivative_coeff, coeff_add, coeff_C_mul, coeff_X_pow]
  by_cases hk : k = 2 * n
  · subst k
    have hcoef : (n : ℂ)⁻¹ * (((2 * n : ℕ) : ℂ) - n) = 1 := by
      push_cast
      rw [show 2 * (n : ℂ) - n = n by ring, inv_mul_cancel₀ (by exact_mod_cast hn.ne')]
    rw [hcoef, one_mul, one_mul]
  · simp [hk]

private lemma normalizedCenteredDerivative_C_mul (n : ℕ) (b : ℂ) (p : ℂ[X]) :
    normalizedCenteredDerivative n (C b * p) = C b * normalizedCenteredDerivative n p := by
  ext k
  simp only [normalizedCenteredDerivative_coeff, coeff_C_mul]
  ring

private lemma logMahlerMeasure_normalizedCenteredDerivative_le {n : ℕ} (hn : 0 < n)
    {p : ℂ[X]} (hp : p.natDegree = 2 * n) :
    (normalizedCenteredDerivative n p).logMahlerMeasure ≤ p.logMahlerMeasure := by
  rw [logMahlerMeasure_eq_log_MahlerMeasure, logMahlerMeasure_eq_log_MahlerMeasure]
  have hD := (centeredDerivative_leadingCoeff hn hp).1
  have hD0 : centeredDerivative n p ≠ 0 := by intro hz; simp [hz] at hD; omega
  have hNp : normalizedCenteredDerivative n p ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (inv_ne_zero (by exact_mod_cast hn.ne'))) hD0
  apply Real.log_le_log (mahlerMeasure_pos_of_ne_zero hNp)
  rw [normalizedCenteredDerivative, mahlerMeasure_mul, mahlerMeasure_const, norm_inv,
    Complex.norm_natCast]
  rcases Nat.cast_pos.mpr hn with hnR : (0 : ℝ) < n
  refine (mul_le_mul_of_nonneg_left (mahlerMeasure_centeredDerivative_le hn hp) (by positivity)).trans_eq ?_
  rw [← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]

local notation "𝕋" => AddCircle (2 * Real.pi)
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private def angularPoint (t : 𝕋) : ℂ := fourier 1 t

private lemma norm_angularPoint (t : 𝕋) : ‖angularPoint t‖ = 1 := by
  rw [angularPoint, fourier_apply, Circle.norm_coe]

private lemma angularPoint_coe (t : ℝ) : angularPoint (t : 𝕋) = circleMap 0 1 t := by
  rw [angularPoint, fourier_period_coe]
  simp [circleMap, mul_comm]

private lemma continuous_angularPoint : Continuous angularPoint := (fourier 1).continuous

private lemma logMahlerMeasure_eq_integral_circle (p : ℂ[X]) :
    p.logMahlerMeasure = ∫ x : 𝕋, Real.log ‖p.eval (angularPoint x)‖ ∂haarAddCircle := by
  have h := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
    (fun x : 𝕋 ↦ Real.log ‖p.eval (angularPoint x)‖)
  rw [zero_add, volume_eq_smul_haarAddCircle, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)] at h
  simp only [angularPoint_coe, smul_eq_mul] at h
  rw [logMahlerMeasure_def, Real.circleAverage_def, smul_eq_mul, h, ← mul_assoc,
    inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]

private lemma integrable_log_norm_polynomial_circle (p : ℂ[X]) :
    Integrable (fun x : 𝕋 ↦ Real.log ‖p.eval (angularPoint x)‖) haarAddCircle := by
  have hc : Continuous (fun x : 𝕋 ↦ p.eval (angularPoint x)) :=
    p.continuous.comp continuous_angularPoint
  let f (x : 𝕋) := Real.log ‖p.eval (angularPoint x)‖
  have hf : Measurable f := Real.measurable_log.comp hc.norm.measurable
  have hm := AddCircle.measurePreserving_mk (2 * Real.pi) 0
  rw [zero_add] at hm
  have hmap : Integrable f (Measure.map ((↑) : ℝ → 𝕋)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
    apply (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mpr
    change Integrable (fun θ : ℝ ↦ f (θ : 𝕋)) _
    simp only [f, angularPoint_coe]
    exact p.intervalIntegrable_mahlerMeasure.1
  rw [hm.map_eq, volume_eq_smul_haarAddCircle, integrable_smul_measure
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top] at hmap
  exact hmap

private lemma ae_angularPoint_ne (a : ℂ) :
    ∀ᵐ z : 𝕋 ∂haarAddCircle, angularPoint z ≠ a := by
  have h_inj : Function.Injective angularPoint := by
    intro x y heq
    apply AddCircle.injective_toCircle (show 2 * Real.pi ≠ 0 by positivity)
    apply Circle.coe_injective
    simpa only [angularPoint, fourier_one] using heq
  rw [ae_iff]
  apply Set.Subsingleton.measure_zero
  intro x hx y hy
  exact h_inj ((not_ne_iff.mp hx).trans (not_ne_iff.mp hy).symm)

private def angularLogPair (d : ℕ) (p : ℂ[X]) (x y : 𝕋) : ℝ :=
  Real.log ‖p.eval (angularPoint x) + angularPoint y * angularPoint x ^ d‖

private lemma measurable_angularLogPair (d : ℕ) (p : ℂ[X]) :
    Measurable (Function.uncurry (angularLogPair d p)) := by
  apply Real.measurable_log.comp
  apply Continuous.measurable
  have hc₁ := continuous_angularPoint.comp (continuous_fst (X := 𝕋) (Y := 𝕋))
  have hc₂ := continuous_angularPoint.comp (continuous_snd (X := 𝕋) (Y := 𝕋))
  exact ((p.continuous.comp hc₁).add (hc₂.mul (hc₁.pow _))).norm

private lemma angularLogPair_eval_poly (d : ℕ) (p : ℂ[X]) (y : 𝕋) :
    (fun x ↦ angularLogPair d p x y) =
      fun x ↦ Real.log ‖(p + C (angularPoint y) * X ^ d).eval (angularPoint x)‖ := by
  funext x
  simp [angularLogPair]

private lemma angularLogPair_eval_linear (d : ℕ) (p : ℂ[X]) (x : 𝕋) :
    (fun y ↦ angularLogPair d p x y) =
      fun y ↦ Real.log ‖(C (angularPoint x ^ d) * X + C (p.eval (angularPoint x))).eval
        (angularPoint y)‖ := by
  funext y
  simp [angularLogPair, add_comm, mul_comm]

private lemma integral_angularLogPair_left (d : ℕ) (p : ℂ[X]) (y : 𝕋) :
    (∫ x, angularLogPair d p x y ∂haarAddCircle) =
      (p + C (angularPoint y) * X ^ d).logMahlerMeasure := by
  rw [angularLogPair_eval_poly, ← logMahlerMeasure_eq_integral_circle]

private lemma integral_angularLogPair_right (d : ℕ) (p : ℂ[X]) (x : 𝕋) :
    (∫ y, angularLogPair d p x y ∂haarAddCircle) = Real.posLog ‖p.eval (angularPoint x)‖ := by
  rw [angularLogPair_eval_linear, ← logMahlerMeasure_eq_integral_circle]
  have hunit : ‖angularPoint x ^ d‖ = 1 := by rw [norm_pow, norm_angularPoint, one_pow]
  have hunit_ne : angularPoint x ^ d ≠ 0 := by intro h; simp [h] at hunit
  rw [logMahlerMeasure_C_mul_X_add_C hunit_ne]
  simp [hunit]

private lemma angularLogPair_le_norm (d : ℕ) (p : ℂ[X]) (x y : 𝕋) :
    angularLogPair d p x y ≤ ‖p.eval (angularPoint x)‖ + 1 := by
  calc
    _ ≤ ‖p.eval (angularPoint x) + angularPoint y * angularPoint x ^ d‖ :=
      Real.log_le_self (norm_nonneg _)
    _ ≤ _ := by
      simpa only [norm_mul, norm_pow, norm_angularPoint, one_pow, mul_one] using
        norm_add_le (p.eval (angularPoint x)) (angularPoint y * angularPoint x ^ d)

set_option maxHeartbeats 800000 in
private lemma integral_posLog_eval_normalizedCenteredDerivative_le
    {n : ℕ} (hn : 0 < n) {p : ℂ[X]} (hp : p.natDegree ≤ 2 * n) :
    (∫ x : 𝕋, Real.posLog ‖(normalizedCenteredDerivative n p).eval (angularPoint x)‖ ∂haarAddCircle) ≤
      ∫ x : 𝕋, Real.posLog ‖p.eval (angularPoint x)‖ ∂haarAddCircle := by
  let q := normalizedCenteredDerivative n p
  let d := 2 * n
  let f (v : ℂ[X]) : C(𝕋, ℂ) := ⟨fun x ↦ v.eval (angularPoint x),
    v.continuous.comp continuous_angularPoint⟩
  let B : ℝ := ‖f p‖ + ‖f q‖ + 1
  let L (v : ℂ[X]) (x y : 𝕋) : ℝ≥0∞ := ENNReal.ofReal (B - angularLogPair d v x y)
  have hbound (v : ℂ[X]) (hv : v = p ∨ v = q) (x y : 𝕋) : 0 ≤ B - angularLogPair d v x y := by
    have H₁ : angularLogPair d v x y ≤ ‖f v‖ + 1 :=
      (angularLogPair_le_norm d v x y).trans
        (add_le_add (ContinuousMap.norm_coe_le_norm (f v) x) le_rfl)
    rcases hv with rfl | rfl
    · dsimp [B] at ⊢
      linarith [norm_nonneg (f q)]
    · dsimp [B] at ⊢
      linarith [norm_nonneg (f p)]
  have hL (v : ℂ[X]) : Measurable (Function.uncurry (L v)) :=
    (measurable_const.sub (measurable_angularLogPair d v)).ennreal_ofReal
  have hleft (v : ℂ[X]) (hv : v = p ∨ v = q) (y : 𝕋) :
      (∫⁻ x, L v x y ∂haarAddCircle) =
        ENNReal.ofReal (B - (v + C (angularPoint y) * X ^ d).logMahlerMeasure) := by
    have hi : Integrable (fun x ↦ angularLogPair d v x y) haarAddCircle := by
      rw [angularLogPair_eval_poly]
      exact integrable_log_norm_polynomial_circle _
    calc
      _ = ENNReal.ofReal (∫ x, ((fun _ : 𝕋 ↦ B) - (fun x ↦ angularLogPair d v x y)) x
          ∂haarAddCircle) :=
        (ofReal_integral_eq_lintegral_ofReal ((integrable_const B).sub hi)
          (Filter.Eventually.of_forall fun x ↦ hbound v hv x y)).symm
      _ = _ := by
        simp only [Pi.sub_apply]
        rw [integral_sub (integrable_const B) hi, integral_angularLogPair_left]
        simp
  have hright (v : ℂ[X]) (hv : v = p ∨ v = q) (x : 𝕋) :
      (∫⁻ y, L v x y ∂haarAddCircle) =
        ENNReal.ofReal (B - Real.posLog ‖v.eval (angularPoint x)‖) := by
    have hi : Integrable (fun y ↦ angularLogPair d v x y) haarAddCircle := by
      rw [angularLogPair_eval_linear]
      exact integrable_log_norm_polynomial_circle _
    calc
      _ = ENNReal.ofReal (∫ y, ((fun _ : 𝕋 ↦ B) - (fun y ↦ angularLogPair d v x y)) y
          ∂haarAddCircle) :=
        (ofReal_integral_eq_lintegral_ofReal ((integrable_const B).sub hi)
          (Filter.Eventually.of_forall (hbound v hv x))).symm
      _ = _ := by
        simp only [Pi.sub_apply]
        rw [integral_sub (integrable_const B) hi, integral_angularLogPair_right]
        simp
  have hshift : ∀ᵐ y : 𝕋 ∂haarAddCircle,
      (q + C (angularPoint y) * X ^ d).logMahlerMeasure ≤
        (p + C (angularPoint y) * X ^ d).logMahlerMeasure := by
    filter_upwards [ae_angularPoint_ne (-p.coeff d)] with y hy
    let a := angularPoint y
    have hu : (p + C a * X ^ d).natDegree ≤ d := by
      have hpd : p.natDegree ≤ d := hp
      simpa only [max_self] using
        natDegree_add_le_of_le hpd ((natDegree_C_mul_le a (X ^ d)).trans (natDegree_X_pow_le d))
    have huc : (p + C a * X ^ d).coeff d ≠ 0 := by
      rw [coeff_add, coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
      intro H
      apply hy
      change a = -p.coeff d
      linear_combination H
    have hdeg := natDegree_eq_of_le_of_coeff_ne_zero hu huc
    have H := logMahlerMeasure_normalizedCenteredDerivative_le hn hdeg
    rw [normalizedCenteredDerivative_add_top hn] at H
    exact H
  have hcomp : (∫⁻ y, ∫⁻ x, L p x y ∂haarAddCircle ∂haarAddCircle) ≤
      ∫⁻ y, ∫⁻ x, L q x y ∂haarAddCircle ∂haarAddCircle := by
    apply lintegral_mono_ae
    filter_upwards [hshift] with y hy
    rw [hleft p (Or.inl rfl), hleft q (Or.inr rfl)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left hy B)
  rw [← lintegral_lintegral_swap (hL p).aemeasurable,
    ← lintegral_lintegral_swap (hL q).aemeasurable] at hcomp
  simp_rw [hright p (Or.inl rfl), hright q (Or.inr rfl)] at hcomp
  have hlog (v : ℂ[X]) : Integrable (fun x : 𝕋 ↦ Real.posLog ‖v.eval (angularPoint x)‖)
      haarAddCircle :=
    (Real.continuous_posLog.comp (f v).continuous.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnonneg (v : ℂ[X]) (hv : v = p ∨ v = q) (x : 𝕋) :
      0 ≤ B - Real.posLog ‖v.eval (angularPoint x)‖ := by
    have H : 0 ≤ ∫ y, B - angularLogPair d v x y ∂haarAddCircle :=
      integral_nonneg (hbound v hv x)
    have hi : Integrable (fun y ↦ angularLogPair d v x y) haarAddCircle := by
      rw [angularLogPair_eval_linear]
      exact integrable_log_norm_polynomial_circle _
    rw [integral_sub (integrable_const B) hi, integral_angularLogPair_right] at H
    simpa using H
  have hi (v : ℂ[X]) : Integrable (fun x : 𝕋 ↦ B - Real.posLog ‖v.eval (angularPoint x)‖)
      haarAddCircle := (integrable_const B).sub (hlog v)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi p)
    (Filter.Eventually.of_forall (hnonneg p (Or.inl rfl))),
    ← ofReal_integral_eq_lintegral_ofReal (hi q)
      (Filter.Eventually.of_forall (hnonneg q (Or.inr rfl)))] at hcomp
  have H := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (hnonneg q (Or.inr rfl)))).mp hcomp
  rw [integral_sub (integrable_const B) (hlog p), integral_sub (integrable_const B) (hlog q)] at H
  linarith [H]


/-! ### Power moments and the trigonometric inequality -/

private lemma lintegral_rpow_mul_posLog {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (-p - 1) * Real.posLog (t * a))) =
      ENNReal.ofReal ((p ^ 2)⁻¹) * ENNReal.ofReal (a ^ p) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [Real.zero_rpow hp.ne']
  let c := a⁻¹
  have hc : 0 < c := inv_pos.mpr ha
  let f (t : ℝ) := t ^ (-p - 1) * Real.posLog (t * a)
  have heq : (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (f t)) =
      ∫⁻ t in Set.Ioi c, ENNReal.ofReal (f t) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    by_cases ht : c < t
    · simp [Set.indicator_of_mem, Set.mem_Ioi.mpr ht, Set.mem_Ioi.mpr (hc.trans ht)]
    · by_cases ht0 : 0 < t
      · have hb : Real.posLog (t * a) = 0 := by
          apply (Real.posLog_eq_zero_iff _).mpr
          rw [abs_of_nonneg (by positivity)]
          have ht' : t ≤ a⁻¹ := le_of_not_gt ht
          exact (mul_le_mul_of_nonneg_right ht' ha.le).trans_eq (inv_mul_cancel₀ ha.ne')
        simp [Set.indicator_of_mem, Set.mem_Ioi.mpr ht0, Set.indicator_of_notMem
          (show t ∉ Set.Ioi c from ht), f, hb]
      · simp [Set.indicator_of_notMem (show t ∉ Set.Ioi 0 from ht0),
          Set.indicator_of_notMem (show t ∉ Set.Ioi c from ht)]
  have heq' : f =ᵐ[volume.restrict (Set.Ioi c)]
      fun t ↦ t ^ (-p - 1) * Real.log t + Real.log a * t ^ (-p - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hc.trans ht
    have hta : 1 ≤ t * a := by
      have ht' : a⁻¹ ≤ t := le_of_lt ht
      exact (inv_mul_cancel₀ ha.ne').symm.trans_le (mul_le_mul_of_nonneg_right ht' ha.le)
    dsimp [f]
    rw [Real.posLog_eq_log (by rwa [abs_of_nonneg (by positivity)]),
      Real.log_mul ht0.ne' ha.ne']
    ring
  have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (-p - 1)) (Set.Ioi c) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hc
  have hl : IntegrableOn (fun t : ℝ ↦ t ^ (-p - 1) * Real.log t) (Set.Ioi c) :=
    TauCeti.integrableOn_Ioi_rpow_mul_log_of_lt (by linarith) hc
  have hf : IntegrableOn f (Set.Ioi c) := (hl.add (hpow.const_mul _)).congr heq'.symm
  change (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (f t)) = _
  have hfn : 0 ≤ᵐ[volume.restrict (Set.Ioi c)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (hc.trans ht).le _) Real.posLog_nonneg
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hf hfn]
  rw [integral_congr_ae heq', integral_add hl (hpow.const_mul _), integral_const_mul,
    TauCeti.integral_Ioi_rpow_mul_log_of_lt (by linarith) hc,
    integral_Ioi_rpow_of_lt (by linarith) hc]
  have hExp : -p - 1 + 1 = -p := by ring
  have hPower : c ^ (-p) = a ^ p := by
    dsimp [c]
    rw [Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
  rw [hExp, hPower, show Real.log c = -Real.log a by simp [c] ]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (p ^ 2)⁻¹)]
  congr 1
  field_simp [hp.ne']
  ring

private lemma lintegral_rpow_le_of_integral_posLog_le {f g : 𝕋 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hlog : ∀ t > (0 : ℝ),
      (∫ x, Real.posLog (t * f x) ∂haarAddCircle) ≤ ∫ x, Real.posLog (t * g x) ∂haarAddCircle)
    {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal (f x ^ p) ∂haarAddCircle) ≤
      ∫⁻ x, ENNReal.ofReal (g x ^ p) ∂haarAddCircle := by
  let w (t : ℝ) := Real.exp ((-p - 1) * Real.log t)
  have hw : Measurable w := Real.continuous_exp.measurable.comp
    (measurable_const.mul Real.measurable_log)
  have hw0 (t : ℝ) : 0 ≤ w t := Real.exp_nonneg _
  let K (u : 𝕋 → ℝ) (x : 𝕋) (t : ℝ) :=
    ENNReal.ofReal (w t * Real.posLog (t * u x))
  have hK {u : 𝕋 → ℝ} (hu : Continuous u) :
      Measurable (Function.uncurry (K u)) :=
    ((hw.comp measurable_snd).mul (Real.continuous_posLog.measurable.comp
      (measurable_snd.mul (hu.measurable.comp measurable_fst)))).ennreal_ofReal
  have hinner {u : 𝕋 → ℝ} (hu : Continuous u) (t : ℝ) :
      (∫⁻ x, K u x t ∂haarAddCircle) =
        ENNReal.ofReal (w t * ∫ x, Real.posLog (t * u x) ∂haarAddCircle) := by
    have hi : Integrable (fun x : 𝕋 ↦ Real.posLog (t * u x)) haarAddCircle :=
      (Real.continuous_posLog.comp (hu.const_mul t)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change (∫⁻ x, ENNReal.ofReal (w t * Real.posLog (t * u x)) ∂haarAddCircle) = _
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (hw0 t) Real.posLog_nonneg), integral_const_mul]
  have H : (∫⁻ t in Set.Ioi 0, ∫⁻ x, K f x t ∂haarAddCircle) ≤
      ∫⁻ t in Set.Ioi 0, ∫⁻ x, K g x t ∂haarAddCircle := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hinner hf, hinner hg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hlog t ht) (hw0 t))
  rw [← lintegral_lintegral_swap (hK hf).aemeasurable,
    ← lintegral_lintegral_swap (hK hg).aemeasurable] at H
  have hKt (u : 𝕋 → ℝ) (hu : ∀ x, 0 ≤ u x) (x : 𝕋) :
      (∫⁻ t in Set.Ioi 0, K u x t) =
        ENNReal.ofReal ((p ^ 2)⁻¹) * ENNReal.ofReal (u x ^ p) := by
    refine _root_.Eq.trans (lintegral_congr_ae ?_) (lintegral_rpow_mul_posLog (hu x) hp)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    simp [K, w, Real.rpow_def_of_pos ht0, mul_comm (-p - 1)]
  simp_rw [hKt f hf0, hKt g hg0] at H
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at H
  let c : ℝ≥0∞ := ENNReal.ofReal ((p ^ 2)⁻¹)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hmono : StrictMono (fun x : ℝ≥0∞ ↦ c * x) := fun x y hxy ↦
    lt_of_le_of_ne (mul_le_mul_right hxy.le _) (fun he ↦ hxy.ne
      ((ENNReal.mul_left_inj hc ENNReal.ofReal_ne_top).mp
        ((mul_comm x c).trans (he.trans (mul_comm c y)))))
  exact hmono.le_iff_le.mp H

private lemma lintegral_centeredDerivative_rpow_le {n : ℕ} (hn : 0 < n) {p : ℂ[X]}
    (hp : p.natDegree ≤ 2 * n) {s : ℝ} (hs : 0 < s) :
    (∫⁻ x : 𝕋, ENNReal.ofReal (‖(normalizedCenteredDerivative n p).eval (angularPoint x)‖ ^ s)
      ∂haarAddCircle) ≤ ∫⁻ x : 𝕋, ENNReal.ofReal (‖p.eval (angularPoint x)‖ ^ s) ∂haarAddCircle := by
  refine lintegral_rpow_le_of_integral_posLog_le
    (((normalizedCenteredDerivative n p).continuous.comp continuous_angularPoint).norm)
    ((p.continuous.comp continuous_angularPoint).norm)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) ?_ hs
  intro t ht
  have htdeg : (C (t : ℂ) * p).natDegree ≤ 2 * n := (natDegree_C_mul_le _ _).trans hp
  have H := integral_posLog_eval_normalizedCenteredDerivative_le hn htdeg
  simpa only [Function.comp_apply, normalizedCenteredDerivative_C_mul, eval_mul, eval_C, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ht.le] using H

private lemma eLpNorm_eval_centeredDerivative_le {n : ℕ} (hn : 0 < n) {P : ℂ[X]}
    (hP : P.natDegree ≤ 2 * n) {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ ∞) :
    eLpNorm (fun t : ℝ ↦ (normalizedCenteredDerivative n P).eval (circleMap 0 1 t))
        p trigonometricPeriodMeasure ≤
      eLpNorm (fun t : ℝ ↦ P.eval (circleMap 0 1 t)) p trigonometricPeriodMeasure := by
  let F (Q : ℂ[X]) (x : 𝕋) := Q.eval (angularPoint x)
  have hF (Q : ℂ[X]) : Continuous (F Q) := Q.continuous.comp continuous_angularPoint
  let μ : Measure 𝕋 := volume
  have hmk : MeasurePreserving ((↑) : ℝ → 𝕋) trigonometricPeriodMeasure μ :=
    measurePreserving_trigonometricPeriod_coe
  have heq (Q : ℂ[X]) : eLpNorm (fun t : ℝ ↦ Q.eval (circleMap 0 1 t))
      p trigonometricPeriodMeasure = eLpNorm (F Q) p μ := by
    simpa only [Function.comp_def, F, angularPoint_coe] using
      eLpNorm_comp_measurePreserving (hF Q).aestronglyMeasurable hmk (p := p)
  simp_rw [heq]
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hpt ((hF _).aestronglyMeasurable)]
  have he (Q : ℂ[X]) (x : 𝕋) :
      ‖F Q x‖ₑ ^ p.toReal = ENNReal.ofReal (‖F Q x‖ ^ p.toReal) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg]
  simp_rw [he]
  dsimp only [μ]
  rw [volume_eq_smul_haarAddCircle]
  simp only [lintegral_smul_measure, smul_eq_mul]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  exact mul_le_mul_right (lintegral_centeredDerivative_rpow_le hn hP (ENNReal.toReal_pos hp hpt)) _

private def algebraicTrigonometricPolynomial (n : ℕ) (a : ℤ → ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n, monomial (k + n).toNat (a k)

private lemma trigonometric_exponent (n : ℕ) {k : ℤ} (hk : k ∈ Finset.Icc (-(n : ℤ)) n) :
    ((k + n).toNat : ℤ) = k + n :=
  Int.toNat_of_nonneg (by have := (Finset.mem_Icc.mp hk).1; omega)

private lemma natDegree_algebraicTrigonometricPolynomial_le (n : ℕ) (a : ℤ → ℂ) :
    (algebraicTrigonometricPolynomial n a).natDegree ≤ 2 * n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [algebraicTrigonometricPolynomial, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k hk
  have htop : (k + n).toNat ≤ 2 * n := by
    have := (Finset.mem_Icc.mp hk).2
    have := trigonometric_exponent n hk
    omega
  rw [coeff_monomial]
  simp [show j ≠ (k + n).toNat by omega]

private lemma eval_algebraicTrigonometricPolynomial (n : ℕ) (a : ℤ → ℂ) (x : ℝ) :
    (algebraicTrigonometricPolynomial n a).eval (circleMap 0 1 x) =
      Complex.exp (Complex.I * n * x) * trigonometricPolynomial n a x := by
  simp only [algebraicTrigonometricPolynomial, eval_finsetSum, eval_monomial,
    trigonometricPolynomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hphase : circleMap 0 1 x ^ (k + n).toNat =
      Complex.exp (Complex.I * n * x) * Complex.exp (Complex.I * k * x) := by
    rw [show circleMap 0 1 x = Complex.exp (Complex.I * x) by simp [circleMap, mul_comm],
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hcast : ((k + n).toNat : ℂ) = (k : ℂ) + n := by exact_mod_cast trigonometric_exponent n hk
    rw [hcast]
    ring
  rw [hphase]
  ring

private lemma norm_eval_algebraicTrigonometricPolynomial (n : ℕ) (a : ℤ → ℂ) (x : ℝ) :
    ‖(algebraicTrigonometricPolynomial n a).eval (circleMap 0 1 x)‖ =
      ‖trigonometricPolynomial n a x‖ := by
  rw [eval_algebraicTrigonometricPolynomial, norm_mul]
  have hphase : ‖Complex.exp (Complex.I * (n : ℂ) * x)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  rw [hphase, one_mul]

private lemma normalizedCenteredDerivative_algebraicTrigonometricPolynomial {n : ℕ} (hn : 0 < n)
    (a : ℤ → ℂ) :
    C (Complex.I * (n : ℂ)) * normalizedCenteredDerivative n (algebraicTrigonometricPolynomial n a) =
      algebraicTrigonometricPolynomial n (fun k ↦ Complex.I * k * a k) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  ext j
  simp only [coeff_C_mul, normalizedCenteredDerivative_coeff, algebraicTrigonometricPolynomial,
    finsetSum_coeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coeff_monomial, coeff_monomial]
  by_cases heq : (k + n).toNat = j
  · subst j
    simp only [Finsupp.single_eq_same]
    have hcast : ((k + n).toNat : ℂ) = (k : ℂ) + n := by exact_mod_cast trigonometric_exponent n hk
    rw [hcast]
    field_simp; ring
  · simp [Ne.symm heq]

private lemma eLpNorm_deriv_trigonometricPolynomial_of_pos (n : ℕ) (a : ℤ → ℂ)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ ∞) :
    eLpNorm (deriv (trigonometricPolynomial n a)) p trigonometricPeriodMeasure ≤
      (n : ℝ≥0∞) * eLpNorm (trigonometricPolynomial n a) p trigonometricPeriodMeasure := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : trigonometricPolynomial 0 (fun k ↦ Complex.I * k * a k) = 0 := by
      funext x
      simp [trigonometricPolynomial]
    simp [deriv_trigonometricPolynomial, hzero]
  let P := algebraicTrigonometricPolynomial n a
  let f (x : ℝ) := P.eval (circleMap 0 1 x)
  let g (x : ℝ) := (normalizedCenteredDerivative n P).eval (circleMap 0 1 x)
  have hf : Continuous f := P.continuous.comp (continuous_circleMap 0 1)
  have hg : Continuous g := (normalizedCenteredDerivative n P).continuous.comp
    (continuous_circleMap 0 1)
  have htrig : eLpNorm (trigonometricPolynomial n a) p trigonometricPeriodMeasure =
      eLpNorm f p trigonometricPeriodMeasure := by
    apply eLpNorm_congr_norm_ae (continuous_trigonometricPolynomial _ _).aestronglyMeasurable
      hf.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x ↦ (norm_eval_algebraicTrigonometricPolynomial n a x).symm
  have hder : eLpNorm (deriv (trigonometricPolynomial n a)) p trigonometricPeriodMeasure =
      eLpNorm ((n : ℂ) • g) p trigonometricPeriodMeasure := by
    rw [deriv_trigonometricPolynomial]
    apply eLpNorm_congr_norm_ae (continuous_trigonometricPolynomial _ _).aestronglyMeasurable
      (hg.const_smul _).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    rw [← norm_eval_algebraicTrigonometricPolynomial,
      ← normalizedCenteredDerivative_algebraicTrigonometricPolynomial hn, eval_mul, eval_C]
    change ‖Complex.I * (n : ℂ) * g x‖ = ‖(n : ℂ) • g x‖
    simp only [norm_mul, Complex.norm_I, one_mul, norm_smul]
  rw [htrig, hder, eLpNorm_const_smul]
  have hnEq : ‖(n : ℂ)‖ₑ = (n : ℝ≥0∞) := by
    rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
  rw [hnEq]
  exact mul_le_mul_right (eLpNorm_eval_centeredDerivative_le hn
    (natDegree_algebraicTrigonometricPolynomial_le _ _) hp hpt) _

/-- Sharp Bernstein inequalities for all positive finite exponents, including the
quasi-norm range. -/
theorem bernstein_trigonometric_of_pos_of_ne_top (n r : ℕ) (a : ℤ → ℂ) {p : ℝ≥0∞}
    (hp : p ≠ 0) (hpt : p ≠ ∞) :
    eLpNorm (iteratedDeriv r (trigonometricPolynomial n a)) p trigonometricPeriodMeasure ≤
      (n : ℝ≥0∞) ^ r * eLpNorm (trigonometricPolynomial n a) p trigonometricPeriodMeasure := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ', deriv_trigonometricPolynomial]
    refine (ih _).trans ?_
    have h := eLpNorm_deriv_trigonometricPolynomial_of_pos n a hp hpt
    rw [deriv_trigonometricPolynomial] at h
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_right h _


end CKMA
