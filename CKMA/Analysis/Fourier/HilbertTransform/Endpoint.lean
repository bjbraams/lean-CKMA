/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Fourier.HilbertTransform.Poisson
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert
import TauCeti.MeasureTheory.Integral.MaximalFunction
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The integrable endpoint of the principal-value Hilbert transform

A local and far decomposition controls the maximal truncation by weak estimates
for the Hardy–Littlewood maximal function and the one-dimensional Riesz transform.
Approximation by compactly supported square-integrable functions gives convergence
of the truncations and the weak `(1, 1)` estimate on all integrable data.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Filter Set Metric Complex Topology FourierTransform
open scoped ENNReal NNReal FourierTransform ComplexConjugate

private theorem norm_rieszKernel_sub_le_poisson {r : ℝ} (hr : 0 < r)
    {x y z : ℝ} (hxy : |y - x| < r / 4) (hxz : r < |x - z|) :
    |TauCeti.rieszKernel (1 : ℝ) (x - z) - TauCeti.rieszKernel (1 : ℝ) (y - z)| ≤
      2 * poissonKernelLine r (x - z) := by
  have hp := Real.pi_pos
  have hDist : |x - z| ≤ |x - y| + |y - z| := by
    simpa [Real.dist_eq] using dist_triangle x y z
  rw [abs_sub_comm x y] at hDist
  have hy : |x - z| / 2 ≤ |y - z| := by linarith
  have hxz0 : 0 < |x - z| := hr.trans hxz
  have hyz0 : 0 < |y - z| := (half_pos hxz0).trans_le hy
  have hxz' : x - z ≠ 0 := abs_pos.mp hxz0
  have hyz' : y - z ≠ 0 := abs_pos.mp hyz0
  rw [TauCeti.rieszKernel_real, TauCeti.rieszKernel_real]
  have hE : 1 / (Real.pi * (x - z)) - 1 / (Real.pi * (y - z)) =
      (y - x) / (Real.pi * ((x - z) * (y - z))) := by
    field_simp [hxz', hyz', hp.ne']
    ring
  rw [hE, abs_div, abs_mul, abs_mul, abs_of_pos hp]
  calc
    _ ≤ r / (Real.pi * (|x - z| ^ 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hxy.le (by positivity : 0 ≤ Real.pi * |x - z| ^ 2)
      have h2 := mul_le_mul_of_nonneg_left hy
        (by positivity : 0 ≤ r * Real.pi * |x - z|)
      nlinarith
    _ ≤ _ := by
      rw [poissonKernelLine, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
        sq_abs]
      have hSq : r ^ 2 ≤ (x - z) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ hr.le hxz.le 2
      have hh := mul_le_mul_of_nonneg_left hSq (by positivity : 0 ≤ r * Real.pi)
      nlinarith

private theorem norm_rieszKernel_le_of_far {r : ℝ} (hr : 0 < r) {x y z : ℝ}
    (hxy : |y - x| < r / 4) (hxz : r < |x - z|) :
    |TauCeti.rieszKernel (1 : ℝ) (y - z)| ≤ 2 / (Real.pi * r) := by
  have hp := Real.pi_pos
  have hDist : |x - z| ≤ |x - y| + |y - z| := by
    simpa [Real.dist_eq] using dist_triangle x y z
  rw [abs_sub_comm x y] at hDist
  have hy : r / 2 ≤ |y - z| := by linarith
  have hy0 : 0 < |y - z| := (half_pos hr).trans_le hy
  rw [TauCeti.rieszKernel_real, abs_div, abs_one, abs_mul, abs_of_pos hp,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hy hp.le]

private theorem truncatedHilbertTransform_eq_rieszKernel (r x : ℝ) (f : ℝ → ℂ) :
    truncatedHilbertTransform r f x =
      ∫ z in {z : ℝ | r < |x - z|}, TauCeti.rieszKernel (1 : ℝ) (x - z) • f z := by
  rw [truncatedHilbertTransform_def, ← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  rw [TauCeti.rieszKernel_real, Complex.real_smul, ofReal_div, ofReal_mul, ofReal_sub, ofReal_one]
  simp only [div_eq_mul_inv, mul_inv, one_mul]
  ring

private theorem ae_norm_sub_truncated_le_poisson {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : Integrable f volume) {K : Set ℝ} (hK : IsCompact K)
    (hfs : ∀ᵐ z ∂volume, z ∉ K → f z = 0) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∃ near : Lp ℂ 2 (volume : Measure ℝ),
      (near : ℝ → ℂ) =ᵐ[volume] (closedBall x r).indicator f ∧
      ∀ᵐ y ∂volume.restrict (ball x (r / 4)),
        ‖truncatedHilbertTransform r f x - (TauCeti.rieszTransform ℂ (1 : ℝ) f y -
          TauCeti.rieszTransform ℂ (1 : ℝ) near y)‖ ≤
          2 * ∫ z, poissonKernelLine r (x - z) * ‖f z‖ := by
  let T := TauCeti.rieszTransform ℂ (1 : ℝ)
  let A : Set ℝ := {z : ℝ | r < |x - z|}
  have hA : A = (closedBall x r)ᶜ := by
    ext z
    simp [A, mem_closedBall, Real.dist_eq, abs_sub_comm]
  have hAm : MeasurableSet A := hA ▸ measurableSet_closedBall.compl
  let farFn := A.indicator f
  let nearFn := (closedBall x r).indicator f
  have hfn : MemLp farFn 2 volume := (Lp.memLp f).indicator hAm.nullMeasurableSet
  have hnn : MemLp nearFn 2 volume :=
    (Lp.memLp f).indicator measurableSet_closedBall.nullMeasurableSet
  let far := hfn.toLp farFn
  let near := hnn.toLp nearFn
  refine ⟨near, hnn.coeFn_toLp, ?_⟩
  have hsplit : f = far + near := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add far near, hfn.coeFn_toLp, hnn.coeFn_toLp] with y h h₁ h₂
    simp only [h, Pi.add_apply, show far y = farFn y from h₁, show near y = nearFn y from h₂]
    by_cases hy : y ∈ closedBall x r <;> simp [farFn, nearFn, hA, hy]
  have hT : T f = T far + T near := hsplit ▸ (map_add T far near)
  let K' := K \ ball x r
  have hK' : IsCompact K' := hK.diff isOpen_ball
  have hfFar : ∀ᵐ z, z ∉ K' → far z = 0 := by
    filter_upwards [hfn.coeFn_toLp, hfs] with z hz hfsz hz'
    rw [show far z = farFn z from hz]
    by_cases h : z ∈ K
    · have hball : z ∈ ball x r := by
        by_contra hb
        exact hz' ⟨h, hb⟩
      exact indicator_of_notMem (by rw [hA]; simpa using ball_subset_closedBall hball) _
    · simp [farFn, hfsz h]
  have hFar := TauCeti.ae_rieszTransform_eq_integral (1 : ℝ) far hK' hfFar
  have hAe : ∀ᵐ y ∂volume, T f y - T near y = T far y := by
    filter_upwards [Lp.coeFn_add (T far) (T near)] with y hy
    rw [hT, hy, Pi.add_apply, add_sub_cancel_right]
  filter_upwards [ae_restrict_of_ae hFar, ae_restrict_of_ae hAe,
    ae_restrict_mem (measurableSet_ball : MeasurableSet (ball x (r / 4)))] with y hy hty hB
  have hyK : y ∉ K' := fun hy' ↦ hy'.2 (ball_subset_ball (by linarith) hB)
  have hxy : |y - x| < r / 4 := by simpa [mem_ball, Real.dist_eq] using hB
  have hRp : Integrable fun z ↦ poissonKernelLine r (x - z) * ‖f z‖ :=
    (poissonKernelLine_memLp hr x).integrable_mul (Lp.memLp f).norm
  have hI (w : ℝ) (hw : |w - x| < r / 4) :
      IntegrableOn (fun z ↦ TauCeti.rieszKernel (1 : ℝ) (w - z) • f z) A := by
    have hi : IntegrableOn (fun z ↦ 2 / (Real.pi * r) * ‖f z‖) A :=
      (hf.norm.const_mul _).integrableOn
    apply hi.mono' (((TauCeti.measurable_rieszKernel (1 : ℝ)).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f).restrict)
    filter_upwards [ae_restrict_mem hAm] with z hz
    change ‖TauCeti.rieszKernel (1 : ℝ) (w - z) • f z‖ ≤ 2 / (Real.pi * r) * ‖f z‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (norm_rieszKernel_le_of_far hr hw hz) (norm_nonneg _)
  have hEq : T far y = ∫ z in A, TauCeti.rieszKernel (1 : ℝ) (y - z) • f z := by
    rw [show T far y = _ from hy hyK, ← integral_indicator hAm]
    apply integral_congr_ae
    filter_upwards [hfn.coeFn_toLp] with z hz
    rw [hz]
    by_cases hz' : z ∈ A <;> simp [farFn, hz']
  have hIX := hI x (by simpa using div_pos hr (by norm_num : (0 : ℝ) < 4))
  change ‖truncatedHilbertTransform r f x - (T f y - T near y)‖ ≤ _
  rw [hty, hEq, truncatedHilbertTransform_eq_rieszKernel, ← integral_sub hIX (hI y hxy)]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ (∫ z in A, 2 * (poissonKernelLine r (x - z) * ‖f z‖)) := by
      apply setIntegral_mono_on (hIX.sub (hI y hxy)).norm (hRp.const_mul _).integrableOn hAm
      intro z hz
      simp only [Pi.sub_apply, ← sub_smul, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (norm_rieszKernel_sub_le_poisson hr hxy hz)
        (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
    _ ≤ _ := by
      rw [← integral_const_mul]
      exact setIntegral_le_integral (hRp.const_mul 2)
        (ae_of_all _ fun z ↦ mul_nonneg (by norm_num)
          (mul_nonneg (poissonKernelLine_nonneg hr.le _) (norm_nonneg _)))

private theorem lintegral_enorm_indicator_one {S : Set ℝ} (hS : MeasurableSet S) (B : Set ℝ) :
    (∫⁻ y in B, ‖S.indicator (fun _ ↦ (1 : ℝ)) y‖ₑ ∂volume) = volume (B ∩ S) := by
  have he : (fun y ↦ ‖S.indicator (fun _ ↦ (1 : ℝ)) y‖ₑ) =
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext y
    by_cases hy : y ∈ S <;> simp [hy]
  rw [he, lintegral_indicator hS, lintegral_const, one_mul, Measure.restrict_apply_univ,
    Measure.restrict_apply hS, Set.inter_comm]

private theorem weakSet_truncatedHilbertTransform_compact :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : Lp ℂ 2 (volume : Measure ℝ)),
      Integrable (f : ℝ → ℂ) → ∀ K : Set ℝ, IsCompact K →
      (∀ᵐ y ∂volume, y ∉ K → f y = 0) →
      ∀ a : ℝ, 0 < a → ∃ E : Set ℝ, MeasurableSet E ∧
        ENNReal.ofReal a * volume E ≤ C * ∫⁻ y, ‖f y‖ₑ ∧
        ∀ x ∉ E, ∀ r > 0, ‖truncatedHilbertTransform r f x‖ ≤ a := by
  obtain ⟨A, hA⟩ :=
    TauCeti.exists_mul_volume_lt_enorm_rieszTransform_le (F := ℂ) (1 : ℝ)
  let D : ℝ := 256 * ((A : ℝ) + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hA0 : 0 ≤ (A : ℝ) := A.2
  have hDlarge : 128 ≤ D := by dsimp [D]; linarith
  have hAD : 64 * (A : ℝ) ≤ D := by dsimp [D]; linarith
  let C := ENNReal.ofReal (4 * D + 64 * (A : ℝ))
  have hC : C ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨C, hC, fun f hf K hK hfs a ha ↦ ?_⟩
  let T := TauCeti.rieszTransform ℂ (1 : ℝ)
  let t := ENNReal.ofReal a
  let b := ENNReal.ofReal (a / D)
  let u := ENNReal.ofReal (a / 4)
  have htD : t = ENNReal.ofReal D * b := by
    dsimp [t, b]
    rw [← ENNReal.ofReal_mul hD.le, mul_div_cancel₀ _ hD.ne']
  have htu : t = 4 * u := by
    dsimp [t, u]
    rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num),
      mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  let S := {y : ℝ | u < ‖T f y‖ₑ}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable.eNorm
  let J := S.indicator (fun _ ↦ (1 : ℝ))
  let E₁ := {x : ℝ | b < TauCeti.maximalFunction volume f x}
  let E₂ := {x : ℝ | (1 / 4 : ℝ≥0∞) < TauCeti.maximalFunction volume J x}
  have hEm (u : ℝ≥0∞) {g : ℝ → ℝ} :
      MeasurableSet {x : ℝ | u < TauCeti.maximalFunction volume g x} :=
    measurableSet_lt measurable_const (TauCeti.measurable_maximalFunction volume g)
  have hE₁m : MeasurableSet E₁ :=
    measurableSet_lt measurable_const (TauCeti.measurable_maximalFunction volume f)
  refine ⟨E₁ ∪ E₂, hE₁m.union (hEm _), ?_, ?_⟩
  · have hJ : (∫⁻ y, ‖J y‖ₑ) = volume S := by
      simpa only [univ_inter, Measure.restrict_univ] using lintegral_enorm_indicator_one hS univ
    have h₁ := TauCeti.mul_measure_lt_maximalFunction_le volume f b
    have h₂ := TauCeti.mul_measure_lt_maximalFunction_le volume J (1 / 4)
    rw [Module.finrank_self, pow_one] at h₁ h₂
    change b * volume E₁ ≤ _ at h₁
    change (1 / 4 : ℝ≥0∞) * volume E₂ ≤ _ at h₂
    rw [hJ] at h₂
    have h₂' : volume E₂ ≤ 16 * volume S := by
      have hh := mul_le_mul_right h₂ (4 : ℝ≥0∞)
      have hm : (4 : ℝ≥0∞) * (1 / 4) = 1 := by
        rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      rw [← mul_assoc, hm, one_mul, ← mul_assoc, show (4 : ℝ≥0∞) * 4 = 16 by norm_num] at hh
      exact hh
    have hS' : u * volume S ≤ (A : ℝ≥0∞) * ∫⁻ y, ‖f y‖ₑ := hA f u
    calc
      _ ≤ t * (volume E₁ + volume E₂) := by gcongr; exact measure_union_le _ _
      _ = t * volume E₁ + t * volume E₂ := mul_add _ _ _
      _ ≤ (ENNReal.ofReal D * 4 + 64 * (A : ℝ≥0∞)) * ∫⁻ y, ‖f y‖ₑ := by
        rw [add_mul]
        apply add_le_add
        · rw [htD, mul_assoc, mul_assoc]
          exact mul_le_mul_right h₁ _
        · calc
            _ ≤ t * (16 * volume S) := mul_le_mul_right h₂' _
            _ = 64 * (u * volume S) := by rw [htu]; ring
            _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right hS' _
      _ = _ := by
        congr 1
        dsimp only [C]
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64), ENNReal.ofReal_coe_nnreal]
        norm_num
        rw [mul_comm (ENNReal.ofReal D)]
  · intro x hx r hr
    have hx₁ : TauCeti.maximalFunction volume f x ≤ b := by
      exact le_of_not_gt fun h ↦ hx (Or.inl h)
    have hx₂ : TauCeti.maximalFunction volume J x ≤ 1 / 4 := by
      exact le_of_not_gt fun h ↦ hx (Or.inr h)
    have hx₁' : (TauCeti.maximalFunction volume f x).toReal ≤ a / D := by
      simpa [b, ENNReal.toReal_ofReal (div_nonneg ha.le hD.le)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hx₁
    have hP := integral_poissonKernelLine_mul_norm_le_maximalFunction x
      (hx₁.trans_lt ENNReal.ofReal_lt_top) hr
    have hP' : 2 * (∫ y, poissonKernelLine r (x - y) * ‖f y‖) ≤ a / 4 := by
      have h : 32 * (a / D) ≤ a / 4 := by
        rw [← mul_div_assoc, div_le_iff₀ hD]
        nlinarith [mul_le_mul_of_nonneg_right hDlarge ha.le]
      calc
        _ ≤ 32 * (TauCeti.maximalFunction volume f x).toReal := by linarith
        _ ≤ 32 * (a / D) := mul_le_mul_of_nonneg_left hx₁' (by norm_num)
        _ ≤ a / 4 := h
    obtain ⟨near, hNear, hFar⟩ := ae_norm_sub_truncated_le_poisson hf hK hfs hr x
    let B := ball x (r / 4)
    have hBm : MeasurableSet B := measurableSet_ball
    have hB0 : volume B ≠ 0 := (measure_ball_pos volume x (by positivity)).ne'
    have hBt : volume B ≠ ∞ := measure_ball_lt_top.ne
    let S' := {y : ℝ | u < ‖T near y‖ₑ}
    have hIS : volume (B ∩ S) ≤ (1 / 4 : ℝ≥0∞) * volume B := by
      have hh := (TauCeti.setLAverage_le_maximalFunction volume J x
        (div_pos hr (by norm_num : (0 : ℝ) < 4))).trans hx₂
      rw [setLAverage_eq, lintegral_enorm_indicator_one hS B] at hh
      exact (ENNReal.div_le_iff_le_mul (.inl hB0) (.inl hBt)).mp hh
    have hNearBound : (∫⁻ y, ‖near y‖ₑ) ≤ 4 * volume B * b := by
      have haeq : (fun y ↦ ‖near y‖ₑ) =ᵐ[volume]
          (closedBall x r).indicator (fun y ↦ ‖f y‖ₑ) := by
        filter_upwards [hNear] with y hy
        rw [hy]
        by_cases h : y ∈ closedBall x r <;> simp [h]
      rw [lintegral_congr_ae haeq, lintegral_indicator measurableSet_closedBall,
        volume.restrict_closedBall_eq_restrict_ball x r]
      have hb := TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction (f := (f : ℝ → ℂ))
        (x := x) hr (measure_ball_lt_top.ne : volume (ball x r) ≠ ∞)
      have hVol : volume (ball x r) = 4 * volume B := by
        dsimp only [B]
        rw [Real.volume_ball, Real.volume_ball, ← ENNReal.ofReal_ofNat (n := 4),
          ← ENNReal.ofReal_mul (by norm_num)]
        ring_nf
      exact hb.trans (by rw [hVol]; exact mul_le_mul_right hx₁ _)
    have hIS' : volume S' ≤ (1 / 4 : ℝ≥0∞) * volume B := by
      have hWeak : u * volume S' ≤ (A : ℝ≥0∞) * ∫⁻ y, ‖near y‖ₑ := hA near u
      have hu0 : u ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos ha (by norm_num))).ne'
      apply (ENNReal.mul_le_mul_iff_right hu0 ENNReal.ofReal_ne_top).mp
      refine hWeak.trans ((mul_le_mul_right hNearBound _).trans ?_)
      have hCoeff : (A : ℝ≥0∞) * 4 * b ≤ u * (1 / 4 : ℝ≥0∞) := by
        have hfour : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]
          norm_num
        have hMul : (A : ℝ≥0∞) * 4 = ENNReal.ofReal ((A : ℝ) * 4) := by
          rw [ENNReal.ofReal_mul hA0, ENNReal.ofReal_coe_nnreal]
          norm_num
        change (A : ℝ≥0∞) * 4 * ENNReal.ofReal (a / D) ≤
          ENNReal.ofReal (a / 4) * (1 / 4 : ℝ≥0∞)
        rw [hMul, hfour, ← ENNReal.ofReal_mul (show 0 ≤ (A : ℝ) * 4 by positivity),
          ← ENNReal.ofReal_mul (div_nonneg ha.le (by norm_num))]
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_div_assoc, div_le_iff₀ hD]
        nlinarith [mul_le_mul_of_nonneg_right hAD (div_nonneg ha.le (by norm_num : (0 : ℝ) ≤ 16))]
      calc
        _ = ((A : ℝ≥0∞) * 4 * b) * volume B := by ring
        _ ≤ _ := by rw [← mul_assoc u]; exact mul_le_mul_left hCoeff _
    by_contra! hContra
    have hCover : B ≤ᵐ[volume] (B ∩ S) ∪ S' := by
      change ∀ᵐ y ∂volume, y ∈ B → y ∈ (B ∩ S) ∪ S'
      rw [← ae_restrict_iff' hBm]
      filter_upwards [hFar, ae_restrict_mem hBm] with y hy hyB
      by_contra hNo
      have hNotS : y ∉ S := fun h ↦ hNo (Or.inl ⟨hyB, h⟩)
      have hNotS' : y ∉ S' := fun h ↦ hNo (Or.inr h)
      have h1 : ‖T f y‖ ≤ a / 4 := by
        have h : ‖T f y‖ₑ ≤ u := le_of_not_gt hNotS
        simpa [u, ENNReal.toReal_ofReal (div_nonneg ha.le (by norm_num : (0 : ℝ) ≤ 4))] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h
      have h2 : ‖T near y‖ ≤ a / 4 := by
        have h : ‖T near y‖ₑ ≤ u := le_of_not_gt hNotS'
        simpa [u, ENNReal.toReal_ofReal (div_nonneg ha.le (by norm_num : (0 : ℝ) ≤ 4))] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h
      have h := norm_sub_le (T f y) (T near y)
      have hh := norm_le_norm_sub_add (truncatedHilbertTransform r f x) (T f y - T near y)
      change ‖truncatedHilbertTransform r f x - (T f y - T near y)‖ ≤ _ at hy
      linarith
    have hμ : volume B ≤ (1 / 2 : ℝ≥0∞) * volume B := by
      refine (measure_mono_ae hCover).trans ((measure_union_le _ _).trans ?_)
      calc
        _ ≤ (1 / 4 : ℝ≥0∞) * volume B + (1 / 4 : ℝ≥0∞) * volume B := add_le_add hIS hIS'
        _ = _ := by
          rw [← add_mul]
          congr 1
          have h₄ : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]
            norm_num
          have h₂ : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]
            norm_num
          rw [h₄, h₂, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hBt) hμ
    rw [ENNReal.toReal_mul, ENNReal.toReal_div] at hh
    norm_num at hh
    have hvol : 0 < (volume B).toReal := ENNReal.toReal_pos hB0 hBt
    linarith

private theorem integrableOn_rieszKernel_smul {f : ℝ → ℂ} (hf : Integrable f)
    {r : ℝ} (hr : 0 < r) (x : ℝ) :
    IntegrableOn (fun z ↦ TauCeti.rieszKernel (1 : ℝ) (x - z) • f z) {z | r < |x - z|} := by
  let B : Set ℝ := {z | r < |x - z|}
  have hBm : MeasurableSet B := measurableSet_lt measurable_const (by fun_prop)
  refine (hf.norm.const_mul (2 / (Real.pi * r))).integrableOn.mono'
    (((TauCeti.measurable_rieszKernel (1 : ℝ)).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.smul
      hf.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem hBm] with z hz
  change ‖TauCeti.rieszKernel (1 : ℝ) (x - z) • f z‖ ≤ 2 / (Real.pi * r) * ‖f z‖
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (norm_rieszKernel_le_of_far hr (by simpa using div_pos hr (by norm_num : (0 : ℝ) < 4)) hz)
    (norm_nonneg _)

private theorem truncatedHilbertTransform_sub {f g : ℝ → ℂ} (hf : Integrable f)
    (hg : Integrable g) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    truncatedHilbertTransform r f x - truncatedHilbertTransform r g x =
      truncatedHilbertTransform r (f - g) x := by
  simp only [truncatedHilbertTransform_eq_rieszKernel, Pi.sub_apply, smul_sub]
  exact (integral_sub (integrableOn_rieszKernel_smul hf hr x)
    (integrableOn_rieszKernel_smul hg hr x)).symm

private theorem norm_truncatedHilbertTransform_le {f : ℝ → ℂ} (hf : Integrable f)
    {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ‖truncatedHilbertTransform r f x‖ ≤ 2 / (Real.pi * r) * ∫ z, ‖f z‖ := by
  let B : Set ℝ := {z | r < |x - z|}
  have hBm : MeasurableSet B := measurableSet_lt measurable_const (by fun_prop)
  have hc : 0 ≤ 2 / (Real.pi * r) := by positivity
  have hi := integrableOn_rieszKernel_smul hf hr x
  rw [truncatedHilbertTransform_eq_rieszKernel, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ (∫ z in B, (2 / (Real.pi * r)) * ‖f z‖) := by
      apply setIntegral_mono_on hi.norm (hf.norm.const_mul _).integrableOn hBm
      intro z hz
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (norm_rieszKernel_le_of_far hr (by simpa using div_pos hr (by norm_num : (0 : ℝ) < 4)) hz)
        (norm_nonneg _)
    _ ≤ _ := setIntegral_le_integral (hf.norm.const_mul _)
      (ae_of_all _ fun _ ↦ mul_nonneg hc (norm_nonneg _))

private theorem exists_hilbert_compactApproximants {f : ℝ → ℂ} (hf : Integrable f) :
    ∃ g : ℕ → Lp ℂ 2 (volume : Measure ℝ),
      (∀ n, Integrable (g n : ℝ → ℂ)) ∧
      (∀ n : ℕ, ∀ᵐ y ∂volume, y ∉ closedBall (0 : ℝ) n → g n y = 0) ∧
      (∀ n, (∫⁻ y, ‖g n y‖ₑ) ≤ ∫⁻ y, ‖f y‖ₑ) ∧
      Tendsto (fun n ↦ ∫ y, ‖f y - g n y‖) atTop (𝓝 0) := by
  let u := hf.aestronglyMeasurable.mk f
  have hu : f =ᵐ[volume] u := hf.aestronglyMeasurable.ae_eq_mk
  have hui : Integrable u := hf.congr hu
  have hum : StronglyMeasurable u := hf.aestronglyMeasurable.stronglyMeasurable_mk
  let S (n : ℕ) := closedBall (0 : ℝ) n ∩ {y : ℝ | ‖u y‖ ≤ n}
  have hS (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_closedBall.inter (measurableSet_le hum.measurable.norm measurable_const)
  let v (n : ℕ) := (S n).indicator u
  have hvi (n : ℕ) : Integrable (v n) := hui.indicator (hS n)
  have hvm (n : ℕ) : MemLp (v n) 2 := by
    apply (memLp_indicator_iff_restrict (hS n).nullMeasurableSet).mpr
    have hfin : volume (S n) ≠ ∞ :=
      (measure_mono (inter_subset_left : S n ⊆ closedBall (0 : ℝ) n)).trans_lt
        measure_closedBall_lt_top |>.ne
    have := isFiniteMeasure_restrict.mpr hfin
    refine MemLp.of_bound hum.aestronglyMeasurable n ?_
    filter_upwards [ae_restrict_mem (hS n)] with y hy
    exact hy.2
  let g (n : ℕ) := (hvm n).toLp (v n)
  have hg (n : ℕ) : (g n : ℝ → ℂ) =ᵐ[volume] v n := (hvm n).coeFn_toLp
  refine ⟨g, fun n ↦ (hvi n).congr (hg n).symm, ?_, ?_, ?_⟩
  · intro n
    filter_upwards [hg n] with y hy hy'
    have hyS : y ∉ S n := fun h ↦ hy' h.1
    rw [hy, show v n y = (S n).indicator u y from rfl, indicator_of_notMem hyS]
  · intro n
    apply lintegral_mono_ae
    filter_upwards [hg n, hu] with y hy hy'
    rw [hy, hy']
    by_cases h : y ∈ S n <;> simp [v, h]
  · have hlim : Tendsto (fun n ↦ ∫ y, ‖u y - v n y‖) atTop (𝓝 0) := by
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun y ↦ ‖u y‖)
        (F := fun n y ↦ ‖u y - v n y‖) (f := fun _ ↦ (0 : ℝ))
        (fun n ↦ (hui.sub (hvi n)).norm.aestronglyMeasurable) hui.norm
        (fun n ↦ ae_of_all _ fun y ↦ by
          by_cases h : y ∈ S n <;> simp [v, h])
        (ae_of_all _ fun y ↦ by
          obtain ⟨N, hN⟩ := exists_nat_ge (max ‖y‖ ‖u y‖)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          have hd : max ‖y‖ ‖u y‖ ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
          have h : y ∈ S n := ⟨by simpa using (le_max_left _ _).trans hd,
            (le_max_right _ _).trans hd⟩
          simp [v, h])
    refine hlim.congr fun n ↦ integral_congr_ae ?_
    filter_upwards [hu, hg n] with y hy hy'
    rw [hy, hy']

private theorem maximal_truncatedHilbertTransform_weakType :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {f : ℝ → ℂ}, Integrable f → ∀ {a : ℝ}, 0 < a →
      ENNReal.ofReal a * volume {x | ∃ r > 0, a < ‖truncatedHilbertTransform r f x‖} ≤
        C * ∫⁻ y, ‖f y‖ₑ := by
  obtain ⟨C, hC, hWeak⟩ := weakSet_truncatedHilbertTransform_compact
  refine ⟨C, hC, fun {f} hf {a} ha ↦ ?_⟩
  obtain ⟨g, hgi, hgS, hgN, hg⟩ := exists_hilbert_compactApproximants hf
  choose E hEm hEB hE using fun n ↦ hWeak (g n) (hgi n)
    (closedBall (0 : ℝ) n) (isCompact_closedBall _ _) (hgS n) a ha
  have hTr (r : ℝ) (hr : 0 < r) (x : ℝ) :
      Tendsto (fun n ↦ truncatedHilbertTransform r (g n) x) atTop
        (𝓝 (truncatedHilbertTransform r f x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hC := hg.const_mul (2 / (Real.pi * r))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hC) (.of_forall fun _ ↦ norm_nonneg _) ?_
    apply Eventually.of_forall
    intro n
    rw [norm_sub_rev, truncatedHilbertTransform_sub hf (hgi n) hr x]
    exact norm_truncatedHilbertTransform_le (hf.sub (hgi n)) hr x
  let D (n : ℕ) := ⋂ k ≥ n, E k
  have hD : Monotone D := fun n m hnm x hx ↦ by
    simp only [D, mem_iInter] at hx ⊢
    exact fun k hk ↦ hx k (hnm.trans hk)
  have hCov : {x | ∃ r > 0, a < ‖truncatedHilbertTransform r f x‖} ⊆ ⋃ n, D n := by
    rintro x ⟨r, hr, hx⟩
    have ht := (tendsto_norm.comp (hTr r hr x)).eventually (Ioi_mem_nhds hx)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ht
    refine mem_iUnion.mpr ⟨N, ?_⟩
    simp only [D, mem_iInter]
    exact fun k hk ↦ by
      by_contra hn
      exact (not_lt_of_ge (hE k x hn r hr)) (hN k hk)
  have hDSub (n : ℕ) : D n ⊆ E n := fun x hx ↦ by
    simp only [D, mem_iInter] at hx
    exact hx n le_rfl
  calc
    _ ≤ ENNReal.ofReal a * volume (⋃ n, D n) := mul_le_mul_right (measure_mono hCov) _
    _ = ⨆ n, ENNReal.ofReal a * volume (D n) := by rw [hD.measure_iUnion, ENNReal.mul_iSup]
    _ ≤ _ := iSup_le fun n ↦
      ((mul_le_mul_right (measure_mono (hDSub n)) _).trans (hEB n)).trans
        (mul_le_mul_right (hgN n) _)

/-- For integrable data, the symmetric Hilbert truncations converge almost everywhere. -/
theorem ae_tendsto_truncatedHilbertTransform_of_integrable {f : ℝ → ℂ}
    (hf : Integrable f) :
    ∀ᵐ x ∂volume, Tendsto (fun r ↦ truncatedHilbertTransform r f x) (𝓝[>] 0)
      (𝓝 (hilbertPrincipalValue f x)) := by
  obtain ⟨C, hC, hweak⟩ := maximal_truncatedHilbertTransform_weakType
  obtain ⟨g, hgi, _, _, hlim⟩ := exists_hilbert_compactApproximants hf
  let a (n : ℕ) := (1 / 2 : ℝ) ^ n
  have ha (n : ℕ) : 0 < a n := pow_pos (by norm_num) _
  let M := C.toReal + 1
  have hM : 0 < M := by dsimp [M]; exact add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hCM : C ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hC]
    exact ENNReal.ofReal_le_ofReal (by dsimp [M]; linarith)
  have hsmall (n : ℕ) : ∃ k : ℕ, (∫ y, ‖f y - g k y‖) < (a n) ^ 2 / M :=
    (hlim.eventually (gt_mem_nhds (div_pos (pow_pos (ha n) _) hM))).exists
  choose k hk using hsmall
  let E (n : ℕ) := {x : ℝ | ∃ r > 0, a n <
    ‖truncatedHilbertTransform r (f - (g (k n) : ℝ → ℂ)) x‖}
  have hvol (n : ℕ) : volume (E n) ≤ ENNReal.ofReal (a n) := by
    have hg := hf.sub (hgi (k n))
    have hline : (∫⁻ y, ‖f y - g (k n) y‖ₑ) = ENNReal.ofReal (∫ y, ‖f y - g (k n) y‖) := by
      have h := ofReal_integral_eq_lintegral_ofReal hg.norm
        (ae_of_all _ fun _ ↦ norm_nonneg _)
      simpa only [Pi.sub_apply, ofReal_norm] using h.symm
    have hB := hweak hg (ha n)
    change ENNReal.ofReal (a n) * volume (E n) ≤ C * ∫⁻ y, ‖f y - g (k n) y‖ₑ at hB
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (ha n)).ne'
      ENNReal.ofReal_ne_top).mp
    rw [hline] at hB
    refine hB.trans ?_
    calc
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal ((a n) ^ 2 / M) :=
        mul_le_mul' hCM (ENNReal.ofReal_le_ofReal (hk n).le)
      _ = ENNReal.ofReal (a n) * ENNReal.ofReal (a n) := by
        rw [← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_mul (ha n).le, ← pow_two]
        congr 1
        field_simp
  have hsum : (∑' n, volume (E n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum hvol)
    simp only [a, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), ENNReal.tsum_geometric]
    rw [ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt (by norm_num [ENNReal.ofReal_lt_one])).ne'
  have hg (n : ℕ) := ae_tendsto_truncatedHilbertTransform_of_memLp_two (Lp.memLp (g (k n)))
  filter_upwards [ae_eventually_notMem hsum, ae_all_iff.mpr hg] with x hx hgx
  let T (f : ℝ → ℂ) (r : ℝ) := truncatedHilbertTransform r f x
  have hT : Cauchy (map (T f) (𝓝[>] (0 : ℝ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    have ha0 : Tendsto a atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨n, hn, hnE⟩ := ((ha0.eventually (gt_mem_nhds (div_pos hε
      (by norm_num : (0 : ℝ) < 4)))).and hx).exists
    let u : ℝ → ℂ := g (k n)
    have hgu : Cauchy (map (T u) (𝓝[>] (0 : ℝ))) := (hgx n).cauchy_map
    obtain ⟨V, hV, hdist⟩ := (Metric.cauchy_iff.mp hgu).2 (ε / 2) (half_pos hε)
    let W := (T u) ⁻¹' V ∩ Ioi 0
    have hW : W ∈ 𝓝[>] (0 : ℝ) := inter_mem hV self_mem_nhdsWithin
    have hclose (r : ℝ) (hr : 0 < r) : dist (T f r) (T u r) ≤ a n := by
      rw [dist_eq_norm]
      change ‖truncatedHilbertTransform r f x - truncatedHilbertTransform r u x‖ ≤ a n
      rw [truncatedHilbertTransform_sub hf (hgi (k n)) hr x]
      exact le_of_not_gt fun h ↦ hnE ⟨r, hr, h⟩
    refine ⟨T f '' W, ?_, ?_⟩
    · change (T f) ⁻¹' (T f '' W) ∈ 𝓝[>] (0 : ℝ)
      exact mem_of_superset hW fun r hr ↦ mem_image_of_mem (T f) hr
    · rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩
      have hh := dist_triangle (T f r) (T u r) (T f s)
      have hh' := dist_triangle (T u r) (T u s) (T f s)
      have hR := hclose r hr.2
      have hS := hclose s hs.2
      rw [dist_comm (T f s)] at hS
      linarith [hdist (T u r) hr.1 (T u s) hs.1]
  obtain ⟨v, hv⟩ := cauchy_iff_exists_le_nhds.mp hT
  have hv' : Tendsto (T f) (𝓝[>] 0) (𝓝 v) := hv
  rwa [hilbertPrincipalValue_eq_of_tendsto hv']

/-- Weak `(1, 1)` estimate for the principal value: `a · |{|Hf| > a}| ≤ C ‖f‖₁`. -/
theorem hilbertPrincipalValue_weakType : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ f : ℝ → ℂ, Integrable f volume → ∀ a : ℝ, 0 < a →
      ENNReal.ofReal a * volume {x | ENNReal.ofReal a < ‖hilbertPrincipalValue f x‖ₑ} ≤
        C * ∫⁻ x, ‖f x‖ₑ := by
  obtain ⟨C, hC, hweak⟩ := maximal_truncatedHilbertTransform_weakType
  refine ⟨C, hC, fun f hf a ha ↦ ?_⟩
  apply le_trans ?_ (hweak hf ha)
  apply mul_le_mul_right
  apply measure_mono_ae
  filter_upwards [ae_tendsto_truncatedHilbertTransform_of_integrable hf] with x hx
  intro hn
  have hLt : a < ‖hilbertPrincipalValue f x‖ := by
    change ENNReal.ofReal a < ‖hilbertPrincipalValue f x‖ₑ at hn
    rw [← ofReal_norm] at hn
    exact lt_of_not_ge fun h ↦ (not_le_of_gt hn) (ENNReal.ofReal_le_ofReal h)
  exact (((tendsto_norm.comp hx).eventually (Ioi_mem_nhds hLt)).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists.imp <| fun r hr ↦ ⟨hr.2, hr.1⟩

end CKMA
