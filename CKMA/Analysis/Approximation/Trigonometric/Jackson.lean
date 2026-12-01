/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Approximation.Trigonometric.Bernstein

import CKMA.Analysis.Approximation.Trigonometric.JacksonKernel
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Jackson's direct theorem for trigonometric approximation

A normalized power of a Fejér kernel averages the signed translation differences.
The approximant is the difference between the function and this average. Its Fourier
coefficients outside the chosen degree vanish. The period `Lᵖ` norm of the average is
bounded by the weighted moment of the kernel.

## Main result

* `CKMA.jackson_trigonometric`: Jackson's direct estimate for continuous periodic functions.

## References

* D. Jackson, *On Approximation by Trigonometric Sums and Polynomials*, Trans. Amer. Math. Soc.
  13 (1912), 491–515.
-/

public section

noncomputable section

namespace CKMA
open Finset MeasureTheory AddCircle
open scoped BigOperators ENNReal Interval

local notation "𝕋" => AddCircle (2 * Real.pi)
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private def circleDifference (h : ℝ) (g : C(𝕋, ℂ)) : C(𝕋, ℂ) :=
  ⟨fun x ↦ g (x + (h : 𝕋)) - g x, by fun_prop⟩

private lemma circleDifference_apply (h : ℝ) (g : C(𝕋, ℂ)) (x : 𝕋) :
    circleDifference h g x = g (x + (h : 𝕋)) - g x := rfl

private lemma continuous_iterate_circleDifference (r : ℕ) (g : C(𝕋, ℂ)) :
    Continuous (fun h : ℝ ↦ ((circleDifference h)^[r]) g) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × 𝕋 ↦ ((circleDifference p.1)^[r]) g p.2)
  induction r with
  | zero => exact g.continuous.comp continuous_snd
  | succ r ih =>
    simp only [Function.iterate_succ_apply', circleDifference_apply]
    have hmap : Continuous (fun p : ℝ × 𝕋 ↦ (p.1, p.2 + ((p.1 : ℝ) : 𝕋))) :=
      continuous_fst.prodMk (continuous_snd.add ((AddCircle.continuous_mk' _).comp continuous_fst))
    exact (ih.comp hmap).sub ih

private lemma iterate_circleDifference_coe (r : ℕ) (h : ℝ) (g : C(𝕋, ℂ)) :
    (fun x : ℝ ↦ ((circleDifference h)^[r]) g (x : 𝕋)) =
      ((translationDifference h)^[r]) (fun x : ℝ ↦ g (x : 𝕋)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext x
    simp only [Function.iterate_succ_apply', circleDifference_apply, translationDifference_apply,
      ← QuotientAddGroup.mk_add]
    rw [← congrFun ih (x + h), ← congrFun ih x]

private lemma fourier_add_input (k : ℤ) (x y : 𝕋) :
    fourier k (x + y) = fourier k x * fourier k y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

private lemma integral_comp_haar_add_right {H : 𝕋 → ℂ} (hH : Continuous H) (q : 𝕋) :
    (∫ y, H (y + q) ∂haarAddCircle) = ∫ y, H y ∂haarAddCircle := by
  have hm := measurePreserving_add_right (haarAddCircle (T := 2 * Real.pi)) q
  exact ((hm.map_eq ▸ integral_map hm.aemeasurable :
    AEStronglyMeasurable H haarAddCircle → _ ) hH.aestronglyMeasurable).symm

private lemma fourierCoeff_circleDifference (h : ℝ) (g : C(𝕋, ℂ)) (k : ℤ) :
    fourierCoeff (circleDifference h g) k =
      (fourier k (h : 𝕋) - 1) * fourierCoeff g k := by
  let q : 𝕋 := (h : 𝕋)
  let H : 𝕋 → ℂ := fun y ↦ fourier (-k) y * g y
  have hH : Continuous H := (fourier (-k)).continuous.mul g.continuous
  have hshift (y : 𝕋) :
      fourier (-k) y * g (y + q) = fourier k q * H (y + q) := by
    have hu : fourier k q * fourier (-k) q = 1 := by rw [← fourier_add, add_neg_cancel, fourier_zero]
    simp only [H, fourier_add_input]
    linear_combination -(fourier (-k) y * g (y + q)) * hu
  rw [fourierCoeff, show (fun t ↦ fourier (-k) t • circleDifference h g t) =
      fun t ↦ fourier k q * H (t + q) - H t by
    funext t
    rw [circleDifference_apply, smul_eq_mul, mul_sub, hshift] ]
  have hShift : Continuous (fun t : 𝕋 ↦ fourier k q * H (t + q)) :=
    (hH.comp (continuous_id.add continuous_const)).const_mul _
  rw [integral_sub (hShift.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_const_mul, integral_comp_haar_add_right hH]
  change _ = (fourier k q - 1) * (∫ y, H y ∂haarAddCircle)
  ring

private lemma fourierCoeff_iterate_circleDifference (r : ℕ) (h : ℝ) (g : C(𝕋, ℂ)) (k : ℤ) :
    fourierCoeff (((circleDifference h)^[r]) g) k =
      (fourier k (h : 𝕋) - 1) ^ r * fourierCoeff g k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', fourierCoeff_circleDifference, ih, pow_succ', mul_assoc]

private def circleFourierCoefficient (k : ℤ) : C(𝕋, ℂ) →L[ℂ] ℂ := by
  refine (show C(𝕋, ℂ) →ₗ[ℂ] ℂ from
    { toFun := fun g ↦ fourierCoeff g k
      map_add' := fun g h ↦ congrFun (fourierCoeff.add
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))) k
      map_smul' := fun c g ↦ fourierCoeff.const_smul g c k }).mkContinuous 1 ?_
  intro g
  simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, fourierCoeff]
  have hnorm (t : 𝕋) : ‖fourier (-k) t • g t‖ = ‖g t‖ := by
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
  have hg := g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := (haarAddCircle : Measure 𝕋))
  calc
    _ ≤ ∫ t : 𝕋, ‖fourier (-k) t • g t‖ ∂haarAddCircle := norm_integral_le_integral_norm _
    _ = ∫ t : 𝕋, ‖g t‖ ∂haarAddCircle := integral_congr_ae (Filter.Eventually.of_forall hnorm)
    _ ≤ ∫ _ : 𝕋, ‖g‖ ∂haarAddCircle :=
      integral_mono_ae hg.norm (integrable_const _) (Filter.Eventually.of_forall
        fun t ↦ ContinuousMap.norm_coe_le_norm g t)
    _ = _ := by simp

private lemma circleFourierCoefficient_apply (k : ℤ) (g : C(𝕋, ℂ)) :
    circleFourierCoefficient k g = fourierCoeff g k := rfl

private lemma exists_fourier_expansion_of_support (g : C(𝕋, ℂ)) (n : ℕ)
    (hg : ∀ k ∉ Icc (-(n : ℤ)) n, fourierCoeff g k = 0) :
    ∃ a : ℤ → ℂ, ∀ x : 𝕋, g x = ∑ k ∈ Icc (-(n : ℤ)) n, a k * fourier k x := by
  let a : ℤ → ℂ := fourierCoeff g
  let V : C(𝕋, ℂ) := ∑ k ∈ Icc (-(n : ℤ)) n, a k • fourier k
  have hV (x : 𝕋) : V x = ∑ k ∈ Icc (-(n : ℤ)) n, a k * fourier k x := by
    simp [V, ContinuousMap.sum_apply]
  have heq : ∀ k : ℤ, fourierCoeff g k = fourierCoeff V k := by
    intro k
    have hcoe : (⇑V : 𝕋 → ℂ) = ∑ l ∈ Icc (-(n : ℤ)) n, a l • (fourier l : 𝕋 → ℂ) := by
      funext x
      rw [hV, Finset.sum_apply]
      rfl
    rw [hcoe, fourierCoeff.sum _ _ (by
      intro l hl
      exact ((fourier l).continuous.const_smul (a l)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    rw [Finset.sum_apply]
    simp_rw [fourierCoeff.const_smul, fourierCoeff_fourier, Pi.single_apply, smul_eq_mul]
    by_cases hk : k ∈ Icc (-(n : ℤ)) n
    · rw [sum_eq_single_of_mem k hk _]
      · simp [a]
      · intro l hl hlk
        simp [Ne.symm hlk]
    · rw [hg k hk, sum_eq_zero]
      intro l hl
      have hlk : l ≠ k := fun he ↦ hk (he ▸ hl)
      simp [Ne.symm hlk]
  have hgi := g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := (haarAddCircle : Measure 𝕋))
  have hVi := V.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := (haarAddCircle : Measure 𝕋))
  have hae := hgi.ae_eq_of_forall_fourierCoeff_eq hVi heq
  have hh : (⇑g : 𝕋 → ℂ) = V :=
    (Continuous.ae_eq_iff_eq (haarAddCircle (T := 2 * Real.pi)) g.continuous V.continuous).mp hae
  exact ⟨a, fun x ↦ (congrFun hh x).trans (hV x)⟩

private lemma translationDifference_comm (h t : ℝ) :
    Function.Commute (translationDifference h) (translationDifference t) := by
  intro f
  funext x
  simp only [translationDifference_apply]
  rw [show x + h + t = x + t + h by ring]
  abel

private lemma translationDifference_mul_nat (h : ℝ) (f : ℝ → ℂ) (m : ℕ) :
    translationDifference ((m : ℝ) * h) f =
      ∑ j ∈ range m, (fun x ↦ translationDifference h f (x + (j : ℝ) * h)) := by
  have H (x : ℝ) :
      translationDifference ((m : ℝ) * h) f x =
        ∑ j ∈ range m, translationDifference h f (x + (j : ℝ) * h) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ← ih]
      simp only [translationDifference_apply, Nat.cast_succ]
      rw [show x + ((m : ℝ) + 1) * h = x + (m : ℝ) * h + h by ring]
      abel
  funext x
  exact (H x).trans (Finset.sum_apply x (range m)
    (fun j t ↦ translationDifference h f (t + (j : ℝ) * h))).symm

private lemma eLpNorm_iterate_translationDifference_mul_nat_le (m r : ℕ) (h : ℝ)
    {f : ℝ → ℂ} (hf : Continuous f) (hfper : Function.Periodic f (2 * Real.pi))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (((translationDifference ((m : ℝ) * h))^[r]) f) p trigonometricPeriodMeasure ≤
      (m : ℝ≥0∞) ^ r * eLpNorm (((translationDifference h)^[r]) f) p trigonometricPeriodMeasure := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    let g := ((translationDifference ((m : ℝ) * h))^[r]) f
    have hg : Continuous g := continuous_iterate_translationDifference hf _ _
    have hgper : Function.Periodic g (2 * Real.pi) :=
      periodic_iterate_translationDifference hfper _ _
    have hg' : Continuous (translationDifference h g) :=
      (hg.comp (continuous_id.add continuous_const)).sub hg
    have hg'per : Function.Periodic (translationDifference h g) (2 * Real.pi) := by
      simpa only [Function.iterate_one] using periodic_iterate_translationDifference hgper h 1
    have hf' : Continuous (translationDifference h f) :=
      (hf.comp (continuous_id.add continuous_const)).sub hf
    have hf'per : Function.Periodic (translationDifference h f) (2 * Real.pi) := by
      simpa only [Function.iterate_one] using periodic_iterate_translationDifference hfper h 1
    calc
      _ = eLpNorm (translationDifference ((m : ℝ) * h) g) p trigonometricPeriodMeasure := by
        rw [Function.iterate_succ_apply']
      _ ≤ (m : ℝ≥0∞) * eLpNorm (translationDifference h g) p trigonometricPeriodMeasure := by
        rw [translationDifference_mul_nat h g m]
        refine (eLpNorm_sum_le hp).trans_eq ?_
        simp only [eLpNorm_periodic_add (translationDifference h g) hg' hg'per,
          sum_const, card_range, nsmul_eq_mul]
      _ = (m : ℝ≥0∞) *
          eLpNorm (((translationDifference ((m : ℝ) * h))^[r]) (translationDifference h f))
            p trigonometricPeriodMeasure := by
        rw [show translationDifference h g =
          ((translationDifference ((m : ℝ) * h))^[r]) (translationDifference h f) from
            ((translationDifference_comm h _).iterate_right r) f]
      _ ≤ (m : ℝ≥0∞) * ((m : ℝ≥0∞) ^ r *
          eLpNorm (((translationDifference h)^[r]) (translationDifference h f))
            p trigonometricPeriodMeasure) := mul_le_mul_right (ih hf' hf'per) _
      _ = _ := by rw [← mul_assoc, ← pow_succ', ← Function.iterate_succ_apply]

private lemma smoothnessModulus_scaling (r n : ℕ) (hn : 0 < n) (h : ℝ)
    {f : ℝ → ℂ} (hf : Continuous f) (hfper : Function.Periodic f (2 * Real.pi))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (((translationDifference h)^[r]) f) p trigonometricPeriodMeasure ≤
      ENNReal.ofReal ((2 * (1 + (n : ℝ) * |h|)) ^ r) *
        periodicSmoothnessModulus r f (n : ℝ)⁻¹ p := by
  have hn0 : (0 : ℝ) < n := by positivity
  let m : ℕ := ⌈(n : ℝ) * |h|⌉₊ + 1
  have hm : 0 < m := Nat.succ_pos _
  have hm0 : (0 : ℝ) < m := by positivity
  let t : ℝ := h / m
  have ht : (m : ℝ) * t = h := by dsimp [t]; field_simp
  have hmt : (n : ℝ) * |h| ≤ (m : ℝ) := by
    simpa only [m, Nat.cast_add, Nat.cast_one] using
      (Nat.le_ceil ((n : ℝ) * |h|)).trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
  have htab : |t| ≤ (n : ℝ)⁻¹ := by
    rw [show |t| = |h| / m by simp [t, abs_div, abs_of_nonneg hm0.le] ]
    exact (div_le_iff₀ hm0).mpr (by
      calc
        |h| = (n : ℝ)⁻¹ * ((n : ℝ) * |h|) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hmt (by positivity))
  have hmle : (m : ℝ) ≤ 2 * (1 + (n : ℝ) * |h|) := by
    have H := Nat.ceil_lt_add_one (a := (n : ℝ) * |h|) (by positivity)
    dsimp [m]
    push_cast
    linarith [show 0 ≤ (n : ℝ) * |h| by positivity]
  have hmpow : (m : ℝ≥0∞) ^ r ≤ ENNReal.ofReal ((2 * (1 + (n : ℝ) * |h|)) ^ r) := by
    rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_pow (show (0 : ℝ) ≤ m by positivity)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hmle _)
  have hinorm :=  eLpNorm_iterate_translationDifference_mul_nat_le m r t hf hfper hp
  rw [ht] at hinorm
  refine hinorm.trans (mul_le_mul' hmpow ?_)
  rw [periodicSmoothnessModulus_def]
  let w (u : ℝ) : ℝ≥0∞ := ⨆ _hh : |u| ≤ (n : ℝ)⁻¹,
    eLpNorm (((translationDifference u)^[r]) f) p trigonometricPeriodMeasure
  exact (le_iSup (fun _hh : |t| ≤ (n : ℝ)⁻¹ ↦
    eLpNorm (((translationDifference t)^[r]) f) p trigonometricPeriodMeasure) htab).trans
      (le_iSup w t)


private lemma integral_period_fourier_eq_zero {k : ℤ} (hk : k ≠ 0) :
    (∫ h : ℝ, fourier k (h : 𝕋) ∂trigonometricPeriodMeasure) = 0 := by
  have H := (fourierCoeff_eq_intervalIntegral (⇑(fourier (T := 2 * Real.pi) k)) 0
    (-Real.pi)).symm.trans (congrFun (fourierCoeff_fourier (T := 2 * Real.pi) k) 0)
  have h0 (x : ℝ) : fourier 0 (x : 𝕋) = 1 := fourier_zero
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  simp only [Pi.single_apply, ite_eq_right hk.symm, neg_zero, h0, one_smul, hend] at H
  have hI : (∫ h in -Real.pi..Real.pi, fourier k (h : 𝕋)) = 0 :=
    (smul_eq_zero.mp H).resolve_left (by positivity)
  rw [trigonometricPeriodMeasure_def, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  exact hI

private lemma integral_kernel_mul_fourier_zero {K : ℝ → ℝ} {d : ℕ} {a : ℤ → ℂ}
    (hK : ∀ h : ℝ, (K h : ℂ) = ∑ l ∈ Icc (-(d : ℤ)) d, a l * fourier l (h : 𝕋))
    {k : ℤ} (hk : k ∉ Icc (-(d : ℤ)) d) :
    (∫ h : ℝ, (K h : ℂ) * fourier k (h : 𝕋) ∂trigonometricPeriodMeasure) = 0 := by
  have H (h : ℝ) :
      (K h : ℂ) * fourier k (h : 𝕋) =
        ∑ l ∈ Icc (-(d : ℤ)) d, a l * fourier (l + k) (h : 𝕋) := by
    rw [hK h, sum_mul]
    apply sum_congr rfl
    intro l hl
    rw [fourier_add, mul_assoc]
  simp_rw [H]
  rw [integral_finsetSum]
  · apply sum_eq_zero
    intro l hl
    have hne : l + k ≠ 0 := by
      intro hzero
      have ⟨hl1, hl2⟩ := mem_Icc.mp hl
      exact hk (mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [integral_const_mul, integral_period_fourier_eq_zero hne, mul_zero]
  · intro l hl
    have hc : Continuous (fun h : ℝ ↦ a l * fourier (l + k) (h : 𝕋)) :=
      ((fourier (l + k)).continuous.comp (AddCircle.continuous_mk' _)).const_mul _
    exact hc.continuousOn.integrableOn_compact isCompact_Icc

private lemma fourier_pow_nat (k : ℤ) (x : 𝕋) (j : ℕ) :
    (fourier k x) ^ j = fourier ((j : ℤ) * k) x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, fourier_add]

private lemma integral_kernel_mul_difference_power {K : ℝ → ℝ} {d : ℕ} {a : ℤ → ℂ}
    (hKc : Continuous K)
    (hK : ∀ h : ℝ, (K h : ℂ) = ∑ l ∈ Icc (-(d : ℤ)) d, a l * fourier l (h : 𝕋))
    {k : ℤ} (hk : k ∉ Icc (-(d : ℤ)) d) (r : ℕ) :
    (∫ h : ℝ, (K h : ℂ) * (fourier k (h : 𝕋) - 1) ^ r ∂trigonometricPeriodMeasure) =
      (-1 : ℂ) ^ r * Complex.ofReal (∫ h, K h ∂trigonometricPeriodMeasure) := by
  let M := ∫ h, K h ∂trigonometricPeriodMeasure
  let z : ℝ → ℂ := fun h ↦ fourier k (h : 𝕋)
  have hz : Continuous z := (fourier k).continuous.comp (AddCircle.continuous_mk' _)
  have hKi : Integrable (fun h : ℝ ↦ (K h : ℂ)) trigonometricPeriodMeasure :=
    (Complex.continuous_ofReal.comp hKc).continuousOn.integrableOn_compact isCompact_Icc
  have hcoeff (j : ℕ) (hj : j ≠ 0) :
      (∫ h, (K h : ℂ) * (z h) ^ j ∂trigonometricPeriodMeasure) = 0 := by
    have hj₁ : (1 : ℤ) ≤ (j : ℤ) := by omega
    have hkj : (j : ℤ) * k ∉ Icc (-(d : ℤ)) d := by
      intro hmem
      obtain ⟨hl, hu⟩ := mem_Icc.mp hmem
      apply hk
      apply mem_Icc.mpr
      by_cases h : 0 ≤ k
      · exact ⟨by omega, (le_mul_of_one_le_left h hj₁).trans hu⟩
      · have hk0 : k ≤ 0 := by omega
        have H := mul_le_mul_of_nonpos_right hj₁ hk0
        rw [one_mul] at H
        exact ⟨hl.trans H, by omega⟩
    simp_rw [z, fourier_pow_nat]
    exact integral_kernel_mul_fourier_zero hK hkj
  have H (r j : ℕ) :
      (∫ h, (K h : ℂ) * (z h) ^ j * (z h - 1) ^ r ∂trigonometricPeriodMeasure) =
        if j = 0 then (-1 : ℂ) ^ r * (M : ℂ) else 0 := by
    induction r generalizing j with
    | zero =>
      by_cases hj : j = 0
      · subst j
        simp [M, integral_complex_ofReal]
      · simp [hj, hcoeff j hj]
    | succ r ih =>
      have hint (l : ℕ) : Integrable (fun h : ℝ ↦ (K h : ℂ) * (z h) ^ l * (z h - 1) ^ r)
          trigonometricPeriodMeasure :=
        (((Complex.continuous_ofReal.comp hKc).mul (hz.pow l)).mul
          ((hz.sub continuous_const).pow r)).continuousOn.integrableOn_compact isCompact_Icc
      have hs (h : ℝ) : (K h : ℂ) * (z h) ^ j * (z h - 1) ^ (r + 1) =
          (K h : ℂ) * (z h) ^ (j + 1) * (z h - 1) ^ r -
            (K h : ℂ) * (z h) ^ j * (z h - 1) ^ r := by
        rw [pow_succ (z h), pow_succ (z h - 1)]
        ring
      rw [show (fun h ↦ (K h : ℂ) * (z h) ^ j * (z h - 1) ^ (r + 1)) = _ from funext hs,
        integral_sub (hint (j + 1)) (hint j), ih (j + 1), ih j]
      by_cases hj : j = 0
      · simp [hj, pow_succ]
      · simp [hj]
  change (∫ h, (K h : ℂ) * (z h - 1) ^ r ∂trigonometricPeriodMeasure) =
    (-1 : ℂ) ^ r * (M : ℂ)
  have h := H r 0
  rw [ite_eq_left rfl] at h
  simpa only [pow_zero, mul_one] using h

private lemma circleLp_norm_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : C(𝕋, ℂ)) :
    ‖ContinuousMap.toLp p (volume : Measure 𝕋) ℂ g‖ =
      (eLpNorm (fun x : ℝ ↦ g (x : 𝕋)) p trigonometricPeriodMeasure).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (volume : Measure 𝕋) g)]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
    g.continuous.aestronglyMeasurable measurePreserving_trigonometricPeriod_coe).symm


set_option maxHeartbeats 800000 in
private lemma jackson_kernel_estimate (r n : ℕ) (hn : 0 < n) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (f : ℝ → ℂ) (hf : Continuous f) (hfper : Function.Periodic f (2 * Real.pi))
    (K : ℝ → ℝ) (hK : Continuous K) (hK0 : ∀ h, 0 ≤ K h)
    (hM0 : 0 < ∫ h, K h ∂trigonometricPeriodMeasure)
    {a : ℤ → ℂ}
    (hKpoly : ∀ h : ℝ, (K h : ℂ) = ∑ l ∈ Icc (-(n : ℤ)) n, a l * fourier l (h : 𝕋))
    {B : ℝ} (hB : 0 < B)
    (hM : (∫ h, (1 + (n : ℝ) * |h|) ^ r * K h ∂trigonometricPeriodMeasure) ≤
      B * ∫ h, K h ∂trigonometricPeriodMeasure) :
    bestTrigonometricError f n p ≤
      ENNReal.ofReal ((2 : ℝ) ^ r * B) * periodicSmoothnessModulus r f (n : ℝ)⁻¹ p := by
  let μ := trigonometricPeriodMeasure
  let ω := periodicSmoothnessModulus r f (n : ℝ)⁻¹ p
  let C : ℝ := (2 : ℝ) ^ r * B
  have hC : 0 < C := by dsimp [C]; positivity
  change _ ≤ ENNReal.ofReal C * ω
  by_cases hω : ω = ∞
  · rw [hω, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top
  let hpFact : Fact (1 ≤ p) := ⟨hp⟩
  let g : C(𝕋, ℂ) := ⟨hfper.lift, by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    change Continuous (fun x : ℝ ↦ hfper.lift (x : 𝕋))
    simpa only [Function.Periodic.lift_coe] using hf⟩
  have hfEq : (fun x : ℝ ↦ g (x : 𝕋)) = f := by
    funext x
    exact Function.Periodic.lift_coe hfper x
  let F (h : ℝ) : C(𝕋, ℂ) := (K h : ℂ) • ((circleDifference h)^[r]) g
  have hF : Continuous F :=
    (Complex.continuous_ofReal.comp hK).smul (continuous_iterate_circleDifference r g)
  have hFi : Integrable F μ := hF.continuousOn.integrableOn_compact isCompact_Icc
  let J : C(𝕋, ℂ) := ∫ h, F h ∂μ
  let M : ℝ := ∫ h, K h ∂μ
  have hMp : 0 < M := hM0
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMp.ne'
  let c : ℂ := (-1 : ℂ) ^ r * (M : ℂ)⁻¹
  have hcM : c * ((-1 : ℂ) ^ r * (M : ℂ)) = 1 := by
    calc
      _ = ((-1 : ℂ) * (-1)) ^ r * ((M : ℂ)⁻¹ * (M : ℂ)) := by
        dsimp [c]
        rw [mul_pow]
        ring
      _ = _ := by simp [hMc]
  let V : C(𝕋, ℂ) := g - c • J
  have hV (k : ℤ) (hk : k ∉ Icc (-(n : ℤ)) n) : fourierCoeff V k = 0 := by
    let L := circleFourierCoefficient k
    have hJ : L J = ((-1 : ℂ) ^ r * (M : ℂ)) * L g := by
      calc
        _ = ∫ h, L (F h) ∂μ := (L.integral_comp_comm hFi).symm
        _ = ∫ h, ((K h : ℂ) * (fourier k (h : 𝕋) - 1) ^ r) * L g ∂μ := by
          apply integral_congr_ae
          apply Filter.Eventually.of_forall
          intro h
          change L ((K h : ℂ) • ((circleDifference h)^[r]) g) = _
          rw [map_smul, smul_eq_mul, show L (((circleDifference h)^[r]) g) =
            fourierCoeff (((circleDifference h)^[r]) g) k from rfl,
            fourierCoeff_iterate_circleDifference, ← mul_assoc]
          rfl
        _ = _ := by
          rw [integral_mul_const, integral_kernel_mul_difference_power hK hKpoly hk r]
    change L (g - c • J) = 0
    rw [map_sub, map_smul, smul_eq_mul, hJ, ← mul_assoc c, hcM, one_mul, sub_self]
  obtain ⟨b, hb⟩ := exists_fourier_expansion_of_support V n hV
  have hpull : (fun x ↦ f x - trigonometricPolynomial n b x) =
      fun x : ℝ ↦ (c • J) (x : 𝕋) := by
    funext x
    have htrig : V (x : 𝕋) = trigonometricPolynomial n b x := by
      simpa only [fourier_period_coe, trigonometricPolynomial_apply] using hb (x : 𝕋)
    rw [← htrig, ← congrFun hfEq x]
    change g (x : 𝕋) - (g - c • J) (x : 𝕋) = _
    rw [ContinuousMap.sub_apply, sub_sub_cancel]
  let L : C(𝕋, ℂ) →L[ℂ] Lp ℂ p (volume : Measure 𝕋) := ContinuousMap.toLp p volume ℂ
  let W : ℝ → ℝ := fun h ↦ (1 + (n : ℝ) * |h|) ^ r
  have hW : Continuous W := by unfold W; fun_prop
  have hLFeq (h : ℝ) : ‖L (F h)‖ =
      K h * (eLpNorm (((translationDifference h)^[r]) f) p μ).toReal := by
    change ‖L ((K h : ℂ) • ((circleDifference h)^[r]) g)‖ = _
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hK0 h)]
    rw [show ‖L (((circleDifference h)^[r]) g)‖ = (eLpNorm
      (fun x : ℝ ↦ ((circleDifference h)^[r]) g (x : 𝕋)) p μ).toReal from circleLp_norm_toLp p _,
      iterate_circleDifference_coe, hfEq]
  have hLF (h : ℝ) : ‖L (F h)‖ ≤ ((2 : ℝ) ^ r * ω.toReal) * (W h * K h) := by
    rw [hLFeq]
    have hfin : ENNReal.ofReal ((2 * (1 + (n : ℝ) * |h|)) ^ r) * ω ≠ ∞ := by finiteness [hω]
    have H := ENNReal.toReal_mono hfin (smoothnessModulus_scaling r n hn h hf hfper hp)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_pow] at H
    calc
      _ ≤ K h * (((2 : ℝ) ^ r * W h) * ω.toReal) :=
        mul_le_mul_of_nonneg_left H (hK0 h)
      _ = _ := by ring
  have hJnorm : ‖L J‖ ≤ ((2 : ℝ) ^ r * ω.toReal) *
      ∫ h, W h * K h ∂μ := by
    change ‖L (∫ h, F h ∂μ)‖ ≤ _
    rw [← L.integral_comp_comm hFi, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact integral_mono_ae (((L.continuous.comp hF).norm).continuousOn.integrableOn_compact
        isCompact_Icc) (((hW.mul hK).const_mul _).continuousOn.integrableOn_compact
          isCompact_Icc) (Filter.Eventually.of_forall hLF)
  have hc : ‖c‖ = M⁻¹ := by
    simp [c, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hMp.le]
  have hErr : ‖L (c • J)‖ ≤ C * ω.toReal := by
    rw [map_smul, norm_smul, hc]
    calc
      _ ≤ M⁻¹ * (((2 : ℝ) ^ r * ω.toReal) * ∫ h, W h * K h ∂μ) :=
        mul_le_mul_of_nonneg_left hJnorm (by positivity)
      _ ≤ M⁻¹ * (((2 : ℝ) ^ r * ω.toReal) * (B * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM (by positivity)) (by positivity)
      _ = _ := by dsimp [C]; field_simp
  refine (bestTrigonometricError_le f n p b).trans ?_
  rw [hpull]
  have hfinite : eLpNorm (fun x : ℝ ↦ (c • J) (x : 𝕋)) p μ ≠ ∞ :=
    (memLp_trigonometricPeriod ((c • J).continuous.comp
      (AddCircle.continuous_mk' (2 * Real.pi))) p).eLpNorm_ne_top
  have hCω : ENNReal.ofReal C * ω ≠ ∞ := by finiteness [hω]
  apply (ENNReal.toReal_le_toReal hfinite hCω).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, ← circleLp_norm_toLp p (c • J)]
  exact hErr

/-- **47.20**: Jackson's direct theorem, with constants uniform over `1 ≤ p ≤ ∞`.
Stated for continuous `2π`-periodic `f`. -/
theorem jackson_trigonometric (r : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (p : ℝ≥0∞), 1 ≤ p →
      ∀ (f : ℝ → ℂ), Continuous f → Function.Periodic f (2 * Real.pi) →
      ∀ n : ℕ, 0 < n → bestTrigonometricError f n p ≤
        C * periodicSmoothnessModulus r f (n : ℝ)⁻¹ p := by
  let s := r + 1
  let B : ℝ := (2 * (s : ℝ)) ^ r * (2 * Real.pi ^ 2) ^ s * Real.pi * (Real.pi ^ 2) ^ s
  have hB : 0 < B := by dsimp [B, s]; positivity
  refine ⟨ENNReal.ofReal ((2 : ℝ) ^ r * B), ENNReal.ofReal_ne_top, ?_⟩
  intro p hp f hf hfper n hn
  let m := n / s + 1
  have hm : 0 < m := Nat.succ_pos _
  let d := s * (m - 1)
  have hd : d ≤ n := by
    dsimp [d, m]
    exact Nat.mul_div_le n s
  have hnm : n ≤ s * m := by
    dsimp [m]
    rw [mul_add, mul_one]
    have H := Nat.mod_add_div n s
    have H' := Nat.mod_lt n (show 0 < s from Nat.succ_pos _)
    omega
  let K (h : ℝ) : ℝ := TauCeti.fejerKernel m (h : 𝕋) ^ s
  have hK : Continuous K :=
    ((TauCeti.continuous_fejerKernel m).comp (AddCircle.continuous_mk' _)).pow _
  have hK0 (h : ℝ) : 0 ≤ K h := pow_nonneg (TauCeti.fejerKernel_nonneg _ _) _
  have hM0 : 0 < ∫ h, K h ∂trigonometricPeriodMeasure :=
    (by positivity : 0 < 2 * (m : ℝ) ^ r / (Real.pi ^ 2) ^ (r + 1)).trans_le
      (fejer_power_mass_lower hm r)
  obtain ⟨a, ha⟩ := exists_fourier_expansion_fejer_power m s
  let a' : ℤ → ℂ := fun k ↦ if k ∈ Icc (-(d : ℤ)) d then a k else 0
  have hKpoly (h : ℝ) :
      (K h : ℂ) = ∑ k ∈ Icc (-(n : ℤ)) n, a' k * fourier k (h : 𝕋) := by
    have hsubset : Icc (-(d : ℤ)) d ⊆ Icc (-(n : ℤ)) n := by
      intro k hk
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    dsimp only [K]
    rw [Complex.ofReal_pow, ha]
    change (∑ k ∈ Icc (-(d : ℤ)) d, a k * fourier k (h : 𝕋)) = _
    rw [← sum_subset hsubset (fun j _ hj ↦ by simp only [a', ite_eq_right hj, zero_mul])]
    apply sum_congr rfl
    intro k hk
    simp only [a', ite_eq_left hk]
  exact jackson_kernel_estimate r n hn p hp f hf hfper K hK hK0 hM0 hKpoly hB
    (weighted_fejer_power_integral_le r n hm hnm)


end CKMA
