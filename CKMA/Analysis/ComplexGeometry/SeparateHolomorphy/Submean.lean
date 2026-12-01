/-
Copyright (c) 2026 Bastiaan J Braams and CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, CKMA contributors
-/
module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Submean inequalities and Hartogs's lemma

Jensen's formula and the tangent inequality for the exponential give submean bounds for
positive powers of holomorphic norms, including powers below one. Averaging the circle
inequality over rotated balls gives the finite-dimensional volume submean inequality.
Dominated convergence then promotes pointwise eventual bounds to uniform bounds near
the center of a ball.

## Main results

* `CKMA.norm_rpow_le_circleAverage`: the circle submean inequality.
* `CKMA.volume_mul_norm_rpow_le_integral_closedBall`: the volume submean inequality.
* `CKMA.eventually_norm_rpow_lt_on_ball`: Hartogs's lemma for a sequence of positive powers
  of holomorphic norms, with a common upper bound.

Adapted from lean-CA's `ComplexAnalysis.Subharmonic.Submean` and lean-SCV's
`SeveralComplexVariables.SeparateAnalytic.MeanValue` and
`SeveralComplexVariables.SeparateAnalytic.HartogsLemma` (Bastiaan J. Braams).
-/

public noncomputable section

open Complex Filter Function MeasureTheory MeromorphicOn Metric Set
open scoped Real Topology NNReal ENNReal

namespace CKMA

/-- Circle averages preserve inequalities outside a discrete exceptional set. -/
theorem circleAverage_le_of_eventually_le {u v : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : R ≠ 0) (hu : CircleIntegrable u c R) (hv : CircleIntegrable v c R)
    (h : ∀ᶠ z in codiscreteWithin (sphere c |R|), u z ≤ v z) :
    Real.circleAverage u c R ≤ Real.circleAverage v c R := by
  simp only [Real.circleAverage, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_ae_restrict Real.two_pi_pos.le hu hv
  apply ae_restrict_le_codiscreteWithin measurableSet_Icc
  exact codiscreteWithin_mono (by simp) (circleMap_preimage_codiscrete hR h)

/-- For an analytic scalar function nonzero at the center, Jensen's zero terms are nonnegative, so
the mean of its logarithmic norm bounds the center value. -/
theorem log_norm_le_circleAverage {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) :
    Real.log ‖f c‖ ≤ Real.circleAverage (fun z ↦ Real.log ‖f z‖) c R := by
  have hf' : AnalyticOnNhd ℂ f (closedBall c |R|) := by simpa [abs_of_pos hR] using hf
  rw [hf'.circleAverage_log_norm hc]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro z
  by_cases hz : MeromorphicOn.divisor f (closedBall c |R|) z = 0
  · simp [hz]
  have hzmem : z ∈ closedBall c |R| :=
    (MeromorphicOn.divisor f (closedBall c |R|)).supportWithinDomain hz
  have hzc : c ≠ z := by
    rintro rfl
    apply hz
    rw [hf'.divisor_apply hzmem, (hf' c hzmem).analyticOrderAt_eq_zero.mpr hc]
    simp
  apply mul_nonneg (by exact_mod_cast hf'.divisor_nonneg z)
  apply Real.log_nonneg
  rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr hzc))]
  simpa [mem_closedBall, dist_eq_norm, norm_sub_rev, abs_of_pos hR] using hzmem

/-- A positive power lies above the affine tangent expressed in logarithmic coordinates. This form
can be integrated even when the exponent is below one. -/
private theorem rpow_log_tangent_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ) :
    a ^ p * (1 + p * (Real.log b - Real.log a)) ≤ b ^ p := by
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb]
  calc
    Real.exp (Real.log a * p) * (1 + p * (Real.log b - Real.log a)) ≤
        Real.exp (Real.log a * p) * Real.exp (p * (Real.log b - Real.log a)) :=
      mul_le_mul_of_nonneg_left
        (by simpa [add_comm] using Real.add_one_le_exp (p * (Real.log b - Real.log a)))
        (Real.exp_pos _).le
    _ = Real.exp (Real.log b * p) := by rw [← Real.exp_add]; congr 1; ring

/-- Every positive real power of the norm of a scalar holomorphic function satisfies the circle
submean inequality, including powers less than one. -/
theorem norm_rpow_le_circleAverage_scalar {f : ℂ → ℂ} {c : ℂ} {R p : ℝ}
    (hR : 0 < R) (hp : 0 < p) (hf : AnalyticOnNhd ℂ f (closedBall c R)) :
    ‖f c‖ ^ p ≤ Real.circleAverage (fun z ↦ ‖f z‖ ^ p) c R := by
  by_cases hc : f c = 0
  · simpa [hc, Real.zero_rpow hp.ne'] using
      Real.circleAverage_nonneg_of_nonneg (c := c) (R := R)
        (fun z _ ↦ Real.rpow_nonneg (norm_nonneg (f z)) p)
  have hn : 0 < ‖f c‖ := norm_pos_iff.mpr hc
  have hlog : CircleIntegrable (fun z ↦ Real.log ‖f z‖) c R := by
    apply MeromorphicOn.circleIntegrable_log_norm
    simpa [abs_of_pos hR] using (hf.mono sphere_subset_closedBall).meromorphicOn
  have hpow : CircleIntegrable (fun z ↦ ‖f z‖ ^ p) c R := by
    apply ContinuousOn.circleIntegrable hR.le
    exact (hf.continuousOn.mono sphere_subset_closedBall).norm.rpow_const
      (fun z _ ↦ Or.inr hp.le)
  have hne : ∀ᶠ z in codiscreteWithin (sphere c |R|), f z ≠ 0 := by
    apply codiscreteWithin_mono (by simpa [abs_of_pos hR] using
      (sphere_subset_closedBall : sphere c R ⊆ closedBall c R))
    exact (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_closedBall c R).isPreconnected).resolve_left
      (fun h ↦ hc (h (mem_closedBall_self hR.le)))
  have htan : CircleIntegrable
      (fun z ↦ ‖f c‖ ^ p * (1 + p * (Real.log ‖f z‖ - Real.log ‖f c‖))) c R := by
    exact ((circleIntegrable_const 1 c R).add
      ((hlog.sub (circleIntegrable_const _ c R)).const_fun_smul (a := p))).const_fun_smul
        (a := ‖f c‖ ^ p)
  have hbound := circleAverage_le_of_eventually_le hR.ne' htan hpow
    (hne.mono fun z hz ↦ rpow_log_tangent_le hn (norm_pos_iff.mpr hz) p)
  have hsub : CircleIntegrable (fun z ↦ Real.log ‖f z‖ - Real.log ‖f c‖) c R :=
    hlog.sub (circleIntegrable_const _ c R)
  have hmul : CircleIntegrable (fun z ↦ p • (Real.log ‖f z‖ - Real.log ‖f c‖)) c R :=
    hsub.const_fun_smul
  have hmean : Real.circleAverage
      (fun z ↦ ‖f c‖ ^ p * (1 + p * (Real.log ‖f z‖ - Real.log ‖f c‖))) c R =
      ‖f c‖ ^ p * (1 + p *
        (Real.circleAverage (fun z ↦ Real.log ‖f z‖) c R - Real.log ‖f c‖)) := by
    simp only [← smul_eq_mul, Real.circleAverage_fun_smul]
    rw [Real.circleAverage_fun_add (circleIntegrable_const 1 c R) hmul, Real.circleAverage_const,
      Real.circleAverage_fun_smul,
      Real.circleAverage_fun_sub hlog (circleIntegrable_const _ c R), Real.circleAverage_const]
  rw [hmean] at hbound
  have hlogbound := log_norm_le_circleAverage hR hf hc
  refine le_trans ?_ hbound
  calc
    ‖f c‖ ^ p = ‖f c‖ ^ p * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by nlinarith) (Real.rpow_nonneg (norm_nonneg _) _)

/-- The submean inequality for positive powers of a holomorphic norm also holds for complex normed
targets, by applying a norming linear functional at the center. -/
theorem norm_rpow_le_circleAverage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} {c : ℂ} {R p : ℝ} (hR : 0 < R) (hp : 0 < p)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) :
    ‖f c‖ ^ p ≤ Real.circleAverage (fun z ↦ ‖f z‖ ^ p) c R := by
  obtain ⟨L, hL, hLc⟩ := exists_dual_vector'' ℂ (f c)
  have hLf : AnalyticOnNhd ℂ (fun z ↦ L (f z)) (closedBall c R) :=
    fun z hz ↦ (L.analyticAt (f z)).comp_of_eq (hf z hz) rfl
  have hcenter : ‖L (f c)‖ = ‖f c‖ := by simp [hLc]
  rw [← hcenter]
  refine (norm_rpow_le_circleAverage_scalar hR hp hLf).trans ?_
  apply Real.circleAverage_mono
  · exact (hLf.continuousOn.mono sphere_subset_closedBall).norm.rpow_const
      (fun z _ ↦ Or.inr hp.le) |>.circleIntegrable hR.le
  · exact (hf.continuousOn.mono sphere_subset_closedBall).norm.rpow_const
      (fun z _ ↦ Or.inr hp.le) |>.circleIntegrable hR.le
  · intro z _
    exact Real.rpow_le_rpow (norm_nonneg _) ((L.le_opNorm (f z)).trans
      (by simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg (f z)))) hp.le

end CKMA

namespace CKMA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Unit complex rotations preserve the integral of any real function on a closed ball. Rotation
preserves the unit ball, so it has unit determinant and preserves Haar volume. -/
private theorem integral_closedBall_smul_rotation (u : E → ℝ) (R : ℝ)
    {w : ℂ} (hw : ‖w‖ = 1) :
    ∫ z in closedBall (0 : E) R, u (w • z) = ∫ z in closedBall (0 : E) R, u z := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  let e : E ≃L[ℝ] E :=
    ((LinearEquiv.smulOfNeZero ℂ E w hw0).restrictScalars ℝ).toContinuousLinearEquiv
  have he (z : E) : e z = w • z := rfl
  have hpre (s : ℝ) : e ⁻¹' closedBall 0 s = closedBall 0 s := by
    ext z
    simp only [mem_preimage, mem_closedBall, dist_zero_right, he, norm_smul, hw, one_mul]
  have hdet : ENNReal.ofReal |LinearMap.det (e.symm : E →ₗ[ℝ] E)| = 1 := by
    have h := Measure.addHaar_preimage_continuousLinearEquiv volume e (closedBall (0 : E) 1)
    rw [hpre] at h
    exact (ENNReal.mul_left_inj (measure_closedBall_pos volume (0 : E) one_pos).ne'
      measure_closedBall_lt_top.ne).mp (by rw [one_mul]; exact h.symm)
  have hmp : MeasurePreserving e volume volume := by
    refine ⟨e.continuous.measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply e.continuous.measurable hs,
      Measure.addHaar_preimage_continuousLinearEquiv, hdet, one_mul]
  simpa only [hpre, he] using hmp.setIntegral_preimage_emb
    e.toHomeomorph.isClosedEmbedding.measurableEmbedding u (closedBall 0 R)

/-- Averaging rotations turns circle submean inequalities into a ball inequality. Only continuity on
the ball is required of the real-valued function. -/
theorem volume_mul_le_integral_closedBall_of_circle_submean {u : E → ℝ} {R A : ℝ}
    (hu : ContinuousOn u (closedBall 0 R))
    (hmean : ∀ z ∈ closedBall (0 : E) R,
      A ≤ Real.circleAverage (fun w => u (w • z)) 0 1) :
    volume.real (closedBall (0 : E) R) * A ≤ ∫ z in closedBall (0 : E) R, u z := by
  let B := closedBall (0 : E) R
  let T := Icc (0 : ℝ) (2 * π)
  let H := fun (z : E) (θ : ℝ) => u (circleMap 0 1 θ • z)
  have hrot (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp
  have hmap : MapsTo (fun p : E × ℝ => circleMap 0 1 p.2 • p.1) (B ×ˢ T) B := by
    intro z hz
    simpa only [B, mem_closedBall, dist_zero_right, norm_smul, hrot, one_mul] using hz.1
  have hcont : ContinuousOn (uncurry H) (B ×ˢ T) := hu.comp (by fun_prop) hmap
  have hint : Integrable (uncurry H) ((volume.restrict B).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hcont.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hpoint (z : E) (hz : z ∈ B) : (2 * π) * A ≤ ∫ θ in T, H z θ := by
    have h := hmean z hz
    rw [Real.circleAverage, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ← integral_Icc_eq_integral_Ioc, smul_eq_mul] at h
    exact (le_inv_mul_iff₀ Real.two_pi_pos).mp h
  have hbound := setIntegral_mono_on
    (integrableOn_const (isCompact_closedBall (0 : E) R).measure_lt_top.ne)
    hint.integral_prod_left measurableSet_closedBall hpoint
  have hswap := integral_integral_swap hint
  have hright : (∫ θ in T, ∫ z in B, H z θ) = (2 * π) * ∫ z in B, u z := by
    simp_rw [H, B, integral_closedBall_smul_rotation u R (hrot _)]
    simp [T, integral_const, Real.volume_Icc, Measure.real, ENNReal.toReal_ofReal Real.pi_pos.le]
  simp only [uncurry_apply_pair] at hbound
  rw [integral_const, hswap, hright] at hbound
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at hbound
  change volume.real B * (2 * π * A) ≤ 2 * π * ∫ z in B, u z at hbound
  change volume.real B * A ≤ ∫ z in B, u z
  apply (mul_le_mul_iff_right₀ Real.two_pi_pos).mp
  nlinarith only [hbound]

/-- Every positive power of a holomorphic norm satisfies the volume submean inequality on a closed
ball. No completeness of the target is needed. -/
theorem volume_mul_norm_rpow_le_integral_closedBall
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {c : E} {R p : ℝ} (hp : 0 < p)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) :
    volume.real (closedBall c R) * ‖f c‖ ^ p ≤ ∫ z in closedBall c R, ‖f z‖ ^ p := by
  have hpre : (fun z : E => c + z) ⁻¹' closedBall c R = closedBall 0 R := by
    ext z
    simp [mem_closedBall, dist_eq_norm]
  have hvol : volume (closedBall (0 : E) R) = volume (closedBall c R) := by
    rw [← hpre]
    exact measure_preimage_add volume c _
  have htrans : AnalyticOnNhd ℂ (fun z => f (c + z)) (closedBall 0 R) := by
    intro z hz
    exact (hf _ (by simpa [mem_closedBall, dist_eq_norm] using hz)).comp_of_eq
      (analyticAt_const.add analyticAt_id) rfl
  have hb := volume_mul_le_integral_closedBall_of_circle_submean
    (htrans.continuousOn.norm.rpow_const (fun _ _ => Or.inr hp.le)) (A := ‖f c‖ ^ p) ?_
  · have hm := (measurePreserving_add_left (volume : Measure E) c).setIntegral_preimage_emb
      (Homeomorph.addLeft c).isClosedEmbedding.measurableEmbedding
      (fun z => ‖f z‖ ^ p) (closedBall c R)
    rw [hpre] at hm
    simpa only [Measure.real, hvol, hm] using hb
  · intro z hz
    have hline : AnalyticOnNhd ℂ (fun w : ℂ => f (c + w • z)) (closedBall 0 1) := by
      intro w hw
      apply (hf (c + w • z) ?_).comp_of_eq
        (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
      exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hw)
        (norm_nonneg z)).trans (by simpa using hz)
    simpa only [zero_smul, add_zero] using norm_rpow_le_circleAverage zero_lt_one hp hline

end CKMA

namespace CKMA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
/-- On a compact set, a uniformly bounded-above sequence of continuous functions with pointwise
eventual upper bound `A` has the corresponding integral upper bound. -/
theorem eventually_integral_lt_of_pointwise_eventually_le
    {K : Set E} {u : ℕ → E → ℝ} {A B ε : ℝ} (hK : IsCompact K)
    (hu : ∀ n, ContinuousOn (u n) K) (hB : ∀ n, ∀ z ∈ K, u n z ≤ B)
    (hlim : ∀ z ∈ K, ∀ δ > 0, ∀ᶠ n in atTop, u n z ≤ A + δ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∫ z in K, u n z < volume.real K * A + ε := by
  let v := fun n z => max (u n z - A) 0
  have hv (n : ℕ) : ContinuousOn (v n) K := ((hu n).sub continuousOn_const).sup continuousOn_const
  have ht (z : E) (hz : z ∈ K) : Tendsto (fun n => v n z) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact .of_forall fun n => ha.trans_le (le_max_right _ _)
    · intro b hb
      filter_upwards [hlim z hz (b / 2) (by positivity)] with n hn
      exact max_lt (by linarith) hb
  have hdom := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict K) (fun _ => max (B - A) 0)
    (fun n => ((hv n).integrableOn_compact hK).aestronglyMeasurable)
    (integrableOn_const hK.measure_lt_top.ne)
    (fun n => (ae_restrict_mem hK.measurableSet).mono fun z hz => by
      change |max (u n z - A) 0| ≤ max (B - A) 0
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le_max (sub_le_sub_right (hB n z hz) A) le_rfl)
    ((ae_restrict_mem hK.measurableSet).mono fun z hz => ht z hz)
  simp only [integral_zero] at hdom
  filter_upwards [hdom.eventually (gt_mem_nhds hε)] with n hn
  have hi : (∫ z in K, u n z - A) ≤ ∫ z in K, v n z :=
    setIntegral_mono_on (((hu n).sub continuousOn_const).integrableOn_compact hK)
      ((hv n).integrableOn_compact hK) hK.measurableSet (fun z _ => le_max_left _ _)
  rw [integral_sub ((hu n).integrableOn_compact hK) (integrableOn_const hK.measure_lt_top.ne),
    integral_const] at hi
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at hi
  change (∫ z in K, u n z) - volume.real K * A ≤ ∫ z in K, v n z at hi
  linarith

/-- The Haar volume of a closed ball scales with the real dimension. -/
private theorem real_volume_closedBall (c : E) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (closedBall c R) =
      R ^ Module.finrank ℝ E * volume.real (ball (0 : E) 1) :=
  Measure.addHaar_real_closedBall volume c hR

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- A slightly smaller ball retains enough volume to absorb an arbitrarily small increase in an
average bound. -/
private theorem exists_radius_area_bound {R A ε v : ℝ} (d : ℕ) (hR : 0 < R)
    (hv : 0 < v) (hε : 0 < ε) :
    ∃ r ∈ Ioo 0 R, R ^ d * v * (A + ε / 2) < r ^ d * v * (A + ε) := by
  have hcont : Continuous (fun r : ℝ => r ^ d * v * (A + ε)) := by fun_prop
  have hstrict : R ^ d * v * (A + ε / 2) < R ^ d * v * (A + ε) := by
    have hp : 0 < R ^ d * v := mul_pos (pow_pos hR d) hv
    nlinarith
  have hnhds := (isOpen_lt continuous_const hcont).mem_nhds hstrict
  exact nonempty_of_mem (inter_mem (Ioo_mem_nhdsLT hR) (nhdsWithin_le_nhds hnhds))

/-- **Hartogs' lemma for holomorphic norms.** A pointwise eventual bound on
positive powers of holomorphic norms, under a common upper bound on a closed
ball, becomes uniform on a neighborhood of its center. The powers may vary. -/
theorem eventually_norm_rpow_lt_on_ball
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℕ → E → F} {p : ℕ → ℝ} {c : E} {R A B ε : ℝ}
    (hR : 0 < R) (hp : ∀ n, 0 < p n)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) (closedBall c R))
    (hB : ∀ n, ∀ z ∈ closedBall c R, ‖f n z‖ ^ p n ≤ B)
    (hlim : ∀ z ∈ closedBall c R, ∀ δ > 0,
      ∀ᶠ n in atTop, ‖f n z‖ ^ p n ≤ A + δ) (hε : 0 < ε) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ z ∈ ball c r, ‖f n z‖ ^ p n < A + ε := by
  have hunit : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨s, ⟨hs, hsR⟩, harea⟩ :=
    exists_radius_area_bound (A := A) (Module.finrank ℝ E) hR hunit hε
  have hvol : 0 < volume.real (closedBall c R) := by
    rw [real_volume_closedBall c hR.le]
    positivity
  have hint := eventually_integral_lt_of_pointwise_eventually_le (isCompact_closedBall c R)
    (fun n => (hf n).continuousOn.norm.rpow_const (fun _ _ => Or.inr (hp n).le)) hB hlim
    (mul_pos hvol (half_pos hε))
  refine ⟨R - s, sub_pos.mpr hsR, ?_⟩
  filter_upwards [hint] with n hn z hz
  have hsub : closedBall z s ⊆ closedBall c R :=
    closedBall_subset_closedBall' (by have := mem_ball.mp hz; linarith)
  have hmean := volume_mul_norm_rpow_le_integral_closedBall (E := E) (hp n) ((hf n).mono hsub)
  have hmono : (∫ w in closedBall z s, ‖f n w‖ ^ p n) ≤
      ∫ w in closedBall c R, ‖f n w‖ ^ p n :=
    setIntegral_mono_set
      (((hf n).continuousOn.norm.rpow_const (fun _ _ => Or.inr (hp n).le)).integrableOn_compact
        (isCompact_closedBall c R))
      (.of_forall fun w => Real.rpow_nonneg (norm_nonneg _) _) hsub.eventuallySubset
  rw [real_volume_closedBall z hs.le] at hmean
  rw [real_volume_closedBall c hR.le] at hn
  have hbound : s ^ Module.finrank ℝ E * volume.real (ball (0 : E) 1) * (‖f n z‖ ^ p n) <
      s ^ Module.finrank ℝ E * volume.real (ball (0 : E) 1) * (A + ε) :=
    (hmean.trans hmono).trans_lt (hn.trans_le (by nlinarith only [harea]))
  exact (mul_lt_mul_iff_right₀
    (mul_pos (pow_pos hs _) hunit)).mp hbound

end CKMA
