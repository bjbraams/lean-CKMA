/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import CKMA.Analysis.Complex.Univalent.CirclePairing
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Pompeiu.Disc.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Grönwall's area identity on the punctured disk

For an injective function of the form `z ↦ z⁻¹ + h z` on the punctured unit disk,
with `h` holomorphic on the disk, the omitted area is pi times one minus the
weighted sum of squared Taylor coefficients of `h`. On each smaller disk,
integration of the winding number gives the exact area formula. Continuity of
measure and convergence of the coefficient sum yield the unit-disk identity.

Adapted from Bastiaan J. Braams's `lean-CA/ComplexAnalysis/AreaTheorem.lean`
and `Injective.lean`, using TauCeti's disk Cauchy transform and local degree.
-/

public noncomputable section

open Complex Function Set Metric Filter MeasureTheory intervalIntegral
open scoped Topology ComplexConjugate ENNReal Real

namespace CKMA

section LogDeriv

variable {U : Set ℂ} {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}

/-- If `f` omits `w` on a closed disc, the logarithmic derivative of `f - w` has vanishing circle
integral. -/
theorem circleIntegral_deriv_div_sub_eq_zero (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hR : 0 ≤ R) (hRU : closedBall c R ⊆ U) (hne : ∀ z ∈ closedBall c R, f z ≠ w) :
    ∮ z in C(c, R), deriv f z / (f z - w) = 0 := by
  have hd := (hf.analyticOnNhd hU).deriv
  have h0 : ∀ z ∈ closedBall c R, f z - w ≠ 0 := fun z hz ↦ sub_ne_zero.mpr (hne z hz)
  have hcont : ContinuousOn (fun z ↦ deriv f z / (f z - w)) (closedBall c R) :=
    (hd.continuousOn.mono hRU).div ((hf.continuousOn.mono hRU).sub continuousOn_const) h0
  refine circleIntegral_eq_zero_of_differentiable_on_off_countable hR countable_empty hcont
    fun z hz ↦ ?_
  have hzU : z ∈ U := hRU (ball_subset_closedBall hz.1)
  exact (hd z hzU).differentiableAt.div
    (((hf z hzU).differentiableAt (hU.mem_nhds hzU)).sub_const w)
    (h0 z (ball_subset_closedBall hz.1))

/-- If `f w` is attained only at `w`, with nonzero derivative there, the logarithmic derivative
of `f - f w` has circle integral `2πi` around any disc containing `w`. -/
theorem circleIntegral_deriv_div_sub_eq_two_pi_I (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hw : w ∈ ball c R) (hRU : closedBall c R ⊆ U) (hw' : deriv f w ≠ 0)
    (huniq : ∀ z ∈ U, f z = f w → z = w) :
    ∮ z in C(c, R), deriv f z / (f z - f w) = 2 * Real.pi * I := by
  have hR : 0 < R := lt_of_le_of_lt dist_nonneg hw
  have hwU := hRU (ball_subset_closedBall hw)
  let g := dslope f w
  have hg : DifferentiableOn ℂ g U := (differentiableOn_dslope (hU.mem_nhds hwU)).mpr hf
  have hg0 : ∀ z ∈ U, g z ≠ 0 := by
    intro z hz
    by_cases hzw : z = w
    · subst hzw
      change dslope f z z ≠ 0
      rw [dslope_same]
      exact hw'
    · change dslope f w z ≠ 0
      rw [dslope_of_ne _ hzw, slope_def_field]
      exact div_ne_zero (sub_ne_zero.mpr fun he ↦ hzw (huniq z hz he)) (sub_ne_zero.mpr hzw)
  have hlog : DifferentiableOn ℂ (fun z ↦ deriv g z / g z) U :=
    (hg.analyticOnNhd hU).deriv.differentiableOn.div hg hg0
  have hzero := circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le countable_empty
    (hlog.continuousOn.mono hRU) (fun z hz ↦
      (hlog z (hRU (ball_subset_closedBall hz.1))).differentiableAt
        (hU.mem_nhds (hRU (ball_subset_closedBall hz.1))))
  have he : EqOn (fun z ↦ deriv f z / (f z - f w))
      (fun z ↦ (z - w)⁻¹ + deriv g z / g z) (sphere c R) := by
    intro z hz
    change deriv f z / (f z - f w) = (z - w)⁻¹ + deriv g z / g z
    have hzU := hRU (sphere_subset_closedBall hz)
    have hzw : z ≠ w := sphere_disjoint_ball.ne_of_mem hz hw
    have hfact : ∀ t, (t - w) * g t = f t - f w := fun t ↦ sub_smul_dslope f w t
    have hd := (((hasDerivAt_id z).sub_const w).mul
      ((hg z hzU).differentiableAt (hU.mem_nhds hzU)).hasDerivAt).deriv
    change deriv (fun t ↦ (t - w) * g t) z = 1 * g z + (z - w) * deriv g z at hd
    have hefun : (fun t ↦ (t - w) * g t) = (fun t ↦ f t - f w) := funext hfact
    rw [hefun, deriv_sub_const] at hd
    rw [hd, ← hfact z]
    field_simp [sub_ne_zero.mpr hzw, hg0 z hzU]
  rw [circleIntegral.integral_congr hR.le he, circleIntegral.integral_add, hzero, add_zero,
    circleIntegral.integral_sub_inv_of_mem_ball hw]
  · exact ((continuousOn_id.sub continuousOn_const).inv₀
      (fun z hz ↦ sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hz hw))).circleIntegrable hR.le
  · exact (hlog.continuousOn.mono (sphere_subset_closedBall.trans hRU)).circleIntegrable hR.le

end LogDeriv


section IndexArea

variable {r ρ : ℝ} {a K : ℝ → ℂ}

/-- A continuous contour with image in the integration disk gives a jointly integrable
reciprocal kernel after multiplication by any continuous contour density. -/
private theorem integrable_prod_mul_sub_inv (ha : Continuous a) (hK : Continuous K)
    (hρ : ∀ θ, a θ ∈ ball (0 : ℂ) ρ) :
    Integrable (fun p : ℝ × ℂ ↦ K p.1 * (a p.1 - p.2)⁻¹)
      ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict (ball 0 ρ))) := by
  let μ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  let ν := (volume : Measure ℂ).restrict (ball 0 ρ)
  have hmeas : Measurable (fun p : ℝ × ℂ ↦ K p.1 * (a p.1 - p.2)⁻¹) :=
    (hK.measurable.comp measurable_fst).mul
      (((ha.measurable.comp measurable_fst).sub measurable_snd).inv)
  have hint (t : ℝ) : Integrable (fun w ↦ (a t - w)⁻¹) ν :=
    ((Complex.locallyIntegrable_sub_inv (a t)).integrableOn_isCompact
      (isCompact_closedBall 0 ρ)).mono_set ball_subset_closedBall
  have hbound (t : ℝ) : ∫ w, ‖(a t - w)⁻¹‖ ∂ν ≤ 4 * π * ρ := by
    simp only [ν, ← volume.restrict_closedBall_eq_restrict_ball, norm_inv, norm_sub_rev]
    exact TauCeti.integral_norm_sub_inv_closedBall_le (ball_subset_closedBall (hρ t))
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hK.continuousOn (s := uIcc (0 : ℝ) (2 * π)))
  refine (integrable_prod_iff (μ := μ) (ν := ν) hmeas.aestronglyMeasurable).mpr
    ⟨.of_forall fun t ↦ (hint t).const_mul (K t), ?_⟩
  refine Integrable.mono' (integrable_const (M * (4 * π * ρ)))
    hmeas.aestronglyMeasurable.norm.integral_prod_right' ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
  simp only [norm_mul, MeasureTheory.integral_const_mul, Real.norm_eq_abs]
  rw [abs_norm, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  rw [← uIoc_of_le Real.two_pi_pos.le] at ht
  have hKt := hM t (uIoc_subset_uIcc ht)
  exact mul_le_mul hKt (hbound t) (integral_nonneg fun _ ↦ norm_nonneg _)
    ((norm_nonneg _).trans hKt)

/-- The reciprocal integral over the disk equals π times the conjugate at interior points. -/
theorem integral_sub_inv_ball_eq_pi_mul_conj {w : ℂ} (hw : ‖w‖ < ρ) :
    (∫ z in ball (0 : ℂ) ρ, (w - z)⁻¹) = (π : ℂ) * conj w := by
  have h := TauCeti.pi_inv_mul_integral_sub_inv_ball_zero (norm_nonneg w |>.trans hw.le) w
  rw [ite_eq_left hw.le] at h
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact (inv_mul_eq_iff_eq_mul₀ hpi).mp h

/-- **Index-area identity.** Integrating the winding integrand of the image circle over a disk
containing it gives π times the contour integral of the conjugated value times the derivative. -/
theorem integral_ball_circleIntegral_deriv_div_sub {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hr : 0 < r) (hsub : sphere (0 : ℂ) r ⊆ U)
    (hρ : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ < ρ) :
    (∫ w in ball (0 : ℂ) ρ, ∮ z in C(0, r), deriv f z / (f z - w)) =
      π * ∮ z in C(0, r), conj (f z) * deriv f z := by
  let a : ℝ → ℂ := fun θ ↦ f (circleMap 0 r θ)
  let K : ℝ → ℂ := fun θ ↦ deriv (circleMap 0 r) θ * deriv f (circleMap 0 r θ)
  let μ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  let ν := (volume : Measure ℂ).restrict (ball 0 ρ)
  have hsph (θ : ℝ) := circleMap_mem_sphere (0 : ℂ) hr.le θ
  have ha := hf.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ ↦ hsub (hsph θ)
  have hK : Continuous K := by
    simp only [K, deriv_circleMap]
    exact ((continuous_circleMap 0 r).mul continuous_const).mul
      ((hf.analyticOnNhd hU).deriv.continuousOn.comp_continuous
        (continuous_circleMap 0 r) fun θ ↦ hsub (hsph θ))
  let Φ : ℝ × ℂ → ℂ := fun p ↦ K p.1 * (a p.1 - p.2)⁻¹
  have hΦ : Integrable Φ (μ.prod ν) :=
    integrable_prod_mul_sub_inv ha hK (fun θ ↦ mem_ball_zero_iff.mpr (hρ _ (hsph θ)))
  have hleft : (∫ w in ball (0 : ℂ) ρ, ∮ z in C(0, r), deriv f z / (f z - w)) =
      ∫ w, ∫ θ, Φ (θ, w) ∂μ ∂ν := by
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact integral_congr_ae (.of_forall fun θ ↦ by simp only [Φ, K, a, smul_eq_mul,
      div_eq_mul_inv, mul_assoc])
  have hright : (π : ℂ) * ∮ z in C(0, r), conj (f z) * deriv f z =
      ∫ θ, ∫ w, Φ (θ, w) ∂ν ∂μ := by
    rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    simp only [Φ, K, a, smul_eq_mul, MeasureTheory.integral_const_mul, ν,
      integral_sub_inv_ball_eq_pi_mul_conj (hρ _ (hsph θ))]
    ring
  rw [hleft, hright, ← integral_integral_swap hΦ]

end IndexArea

section Sigma

variable {h : ℂ → ℂ} {r : ℝ}

/-- The maps of class `Σ` are holomorphic on the punctured disc. -/
theorem differentiableOn_inv_add (hh : DifferentiableOn ℂ h (ball 0 1)) :
    DifferentiableOn ℂ (fun z ↦ z⁻¹ + h z) (ball 0 1 \ {0}) := fun z hz ↦
  ((hasDerivAt_inv hz.2).add
    ((hh z hz.1).differentiableAt
      (isOpen_ball.mem_nhds hz.1)).hasDerivAt).differentiableAt.differentiableWithinAt

/-- The derivative of a map of class `Σ`. -/
theorem deriv_inv_add (hh : DifferentiableOn ℂ h (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) : deriv (fun z ↦ z⁻¹ + h z) z = -(z ^ 2)⁻¹ + deriv h z :=
  ((hasDerivAt_inv hz0).add ((hh z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv

/-- Cancel the simple pole of the difference between the map and a proposed value. -/
private def poleDifference (h : ℂ → ℂ) (w z : ℂ) : ℂ := 1 + z * (h z - w)

/-- Away from the pole, multiplying the difference by the argument gives its regularization. -/
private theorem poleDifference_eq (h : ℂ → ℂ) (w : ℂ) {z : ℂ} (hz : z ≠ 0) :
    poleDifference h w z = z * (z⁻¹ + h z - w) := by
  simp only [poleDifference, mul_sub, mul_add, mul_inv_cancel₀ hz]
  ring

/-- Zeros of the regularization are preimages off the pole. -/
private theorem poleDifference_eq_zero_iff (h : ℂ → ℂ) (w z : ℂ) :
    poleDifference h w z = 0 ↔ z ≠ 0 ∧ z⁻¹ + h z = w := by
  by_cases hz : z = 0
  · simp [hz, poleDifference]
  · rw [poleDifference_eq h w hz, mul_eq_zero, sub_eq_zero]
    exact ⟨fun h ↦ ⟨hz, h.resolve_left hz⟩, fun h ↦ Or.inr h.2⟩

/-- The regularized difference is holomorphic on the whole disc. -/
private theorem differentiableOn_poleDifference (hh : DifferentiableOn ℂ h (ball 0 1)) (w : ℂ) :
    DifferentiableOn ℂ (poleDifference h w) (ball 0 1) :=
  (differentiableOn_const _).add (differentiableOn_id.mul (hh.sub (differentiableOn_const _)))

/-- A preimage of an injective simple-pole map is a simple zero of the regularized difference. -/
private theorem deriv_poleDifference_ne_zero (hh : DifferentiableOn ℂ h (ball 0 1))
    (hinj : InjOn (fun z ↦ z⁻¹ + h z) (ball 0 1 \ {0})) {z : ℂ}
    (hz : z ∈ ball 0 1 \ {0}) :
    deriv (poleDifference h (z⁻¹ + h z)) z ≠ 0 := by
  have hU : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  let g : ℂ → ℂ := fun z ↦ z⁻¹ + h z
  have hd : DifferentiableAt ℂ g z :=
    (differentiableOn_inv_add hh).differentiableAt (hU.mem_nhds hz)
  have he : poleDifference h (g z) =ᶠ[𝓝 z] fun y ↦ y * (g y - g z) :=
    eventually_of_mem (hU.mem_nhds hz) fun y hy ↦ poleDifference_eq h (g z) hy.2
  rw [he.deriv_eq, ((hasDerivAt_id' z).fun_mul (hd.hasDerivAt.sub_const (g z))).deriv,
    sub_self, mul_zero, zero_add]
  exact mul_ne_zero hz.2 (TauCeti.deriv_ne_zero_of_injOn (differentiableOn_inv_add hh) hU hinj hz)

/-- The logarithmic derivatives of the meromorphic and regularized differences differ by the
contribution of the pole, whose contour integral is two pi i. -/
private theorem circleIntegral_deriv_div_sub_eq_poleDifference
    (hh : DifferentiableOn ℂ h (ball 0 1))
    (hr : 0 < r) (hr1 : r < 1) {w : ℂ}
    (hw : ∀ z ∈ sphere (0 : ℂ) r, z⁻¹ + h z ≠ w) :
    (∮ z in C(0, r), deriv (fun z ↦ z⁻¹ + h z) z / (z⁻¹ + h z - w)) =
      (∮ z in C(0, r), deriv (poleDifference h w) z / poleDifference h w z) - 2 * π * I := by
  let U := ball (0 : ℂ) 1 \ {0}
  let g : ℂ → ℂ := fun z ↦ z⁻¹ + h z
  let ψ := poleDifference h w
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hsub : sphere (0 : ℂ) r ⊆ U := fun z hz ↦
    ⟨mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).trans_lt hr1),
      ne_of_mem_sphere hz hr.ne'⟩
  have hψne (z : ℂ) (hz : z ∈ sphere 0 r) : ψ z ≠ 0 :=
    fun hzero ↦ hw z hz ((poleDifference_eq_zero_iff h w z).mp hzero).2
  have hψc := (differentiableOn_poleDifference hh w).analyticOnNhd isOpen_ball
  have hψint : CircleIntegrable (fun z ↦ deriv ψ z / ψ z) 0 r := by
    have hsub' : sphere (0 : ℂ) r ⊆ ball 0 1 := fun z hz ↦ (hsub hz).1
    have hc := (hψc.deriv.continuousOn.mono hsub').div (hψc.continuousOn.mono hsub') hψne
    exact hc.circleIntegrable hr.le
  have hinvint : CircleIntegrable (fun z : ℂ ↦ (z - 0)⁻¹) 0 r := by
    rw [circleIntegrable_sub_inv_iff]
    right
    rw [mem_sphere_zero_iff_norm, norm_zero, abs_of_pos hr]
    exact hr.ne
  have heq : EqOn (fun z ↦ deriv g z / (g z - w))
      (fun z ↦ deriv ψ z / ψ z - (z - 0)⁻¹) (sphere 0 r) := by
    intro z hz
    have hne : g z - w ≠ 0 := sub_ne_zero.mpr (hw z hz)
    have hz0 : z ≠ 0 := (hsub hz).2
    have hψeq : ψ =ᶠ[𝓝 z] fun y ↦ y * (g y - w) :=
      eventually_of_mem (hU.mem_nhds (hsub hz)) fun y hy ↦ poleDifference_eq h w hy.2
    have hd : DifferentiableAt ℂ g z :=
      (differentiableOn_inv_add hh).differentiableAt (hU.mem_nhds (hsub hz))
    have hpoint : ψ z = z * (g z - w) := poleDifference_eq h w hz0
    simp only [hψeq.deriv_eq, ((hasDerivAt_id' z).fun_mul (hd.hasDerivAt.sub_const w)).deriv,
      hpoint, sub_zero]
    field_simp [hne, hz0]
    ring
  rw [circleIntegral.integral_congr hr.le heq, circleIntegral.integral_sub hψint hinvint,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hr)]

open Classical in
/-- The image circle has index zero at an attained value and negative one at an omitted value,
away from the image of the integration circle. -/
theorem circleIntegral_deriv_div_sub_sigma (hh : DifferentiableOn ℂ h (ball 0 1))
    (hinj : InjOn (fun z ↦ z⁻¹ + h z) (ball 0 1 \ {0})) (hr : 0 < r) (hr1 : r < 1) {w : ℂ}
    (hw : ∀ z ∈ sphere (0 : ℂ) r, z⁻¹ + h z ≠ w) :
    ∮ z in C(0, r), deriv (fun z ↦ z⁻¹ + h z) z / (z⁻¹ + h z - w) =
      if w ∈ (fun z ↦ z⁻¹ + h z) '' (ball 0 r \ {0}) then 0 else -(2 * π * I) := by
  rw [circleIntegral_deriv_div_sub_eq_poleDifference hh hr hr1 hw]
  split_ifs with hmem
  · obtain ⟨z, hz, rfl⟩ := hmem
    have hz' : z ∈ ball 0 1 \ {0} := ⟨ball_subset_ball hr1.le hz.1, hz.2⟩
    have hψ0 := (poleDifference_eq_zero_iff h _ z).mpr ⟨hz.2, rfl⟩
    have huniq (y : ℂ) (hy : y ∈ ball 0 1)
        (heq : poleDifference h (z⁻¹ + h z) y = poleDifference h (z⁻¹ + h z) z) : y = z := by
      rw [hψ0] at heq
      have hy' := (poleDifference_eq_zero_iff h _ y).mp heq
      exact hinj ⟨hy, hy'.1⟩ hz' hy'.2
    have h := circleIntegral_deriv_div_sub_eq_two_pi_I isOpen_ball
      (differentiableOn_poleDifference hh _) hz.1 (closedBall_subset_ball hr1)
      (deriv_poleDifference_ne_zero hh hinj hz') huniq
    simp only [hψ0, sub_zero] at h
    simp only [h, sub_self]
  · have hne (z : ℂ) (hz : z ∈ closedBall 0 r) : poleDifference h w z ≠ 0 := by
      intro hzero
      obtain ⟨hz0, hzw⟩ := (poleDifference_eq_zero_iff h w z).mp hzero
      rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with hzlt | hzeq
      · exact hmem ⟨z, ⟨mem_ball_zero_iff.mpr hzlt, hz0⟩, hzw⟩
      · exact hw z (mem_sphere_zero_iff_norm.mpr hzeq) hzw
    have h := circleIntegral_deriv_div_sub_eq_zero isOpen_ball
      (differentiableOn_poleDifference hh w) hr.le (closedBall_subset_ball hr1) hne
    simp only [sub_zero] at h
    rw [h]
    ring

/-- Pairing the positive holomorphic modes with the conjugate of the reciprocal mode gives zero. -/
private theorem integral_conj_mul_inv_circleMap_eq_zero (hh : DifferentiableOn ℂ h (ball 0 1))
    (hr : 0 < r) (hr1 : r < 1) :
    ∫ θ in (0 : ℝ)..2 * π, conj (h (circleMap 0 r θ)) * (-(circleMap 0 r θ)⁻¹) = 0 := by
  have hcm : ∀ θ : ℝ, circleMap 0 r θ ≠ 0 := fun θ ↦ circleMap_ne_center hr.ne'
  have hG : Continuous fun θ : ℝ ↦ -(circleMap 0 r θ)⁻¹ :=
    ((continuous_circleMap 0 r).inv₀ hcm).neg
  have hsum := hasSum_conj_taylorCoefficient_mul_integral hh hr.le hr1 hG
  have hzero : ∀ n : ℕ,
      ∫ θ in (0 : ℝ)..2 * π, Complex.exp (-(n * (θ * I))) * (-(circleMap 0 r θ)⁻¹) = 0 := by
    intro n
    have hpt (θ : ℝ) : Complex.exp (-(n * (θ * I))) * (-(circleMap 0 r θ)⁻¹) =
        -(r : ℂ)⁻¹ * Complex.exp (-((n + 1 : ℕ) * (θ * I))) := by
      rw [circleMap_zero_eq, mul_inv, ← exp_neg]
      have hsum : -(((n + 1 : ℕ) : ℂ) * (θ * I)) = -(n * (θ * I)) + -(θ * I) := by
        push_cast
        ring
      rw [hsum, exp_add]
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul _ n.succ_ne_zero, mul_zero]
  simp_rw [hzero, mul_zero] at hsum
  exact (hsum.unique hasSum_zero).symm ▸ rfl

/-- The integrand for a simple pole separates into the inverse-square term, one negative
Fourier term, and the pairing of the regular part with its radial derivative. -/
private theorem conj_mul_deriv_inv_add_circleMap (hh : DifferentiableOn ℂ h (ball 0 1))
    (hr : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    let z := circleMap 0 r θ
    deriv (circleMap 0 r) θ • (conj (z⁻¹ + h z) * deriv (fun z ↦ z⁻¹ + h z) z) =
      I * ((r : ℂ)⁻¹ ^ 2 * (-1 + z ^ 2 * deriv h z) + conj (h z) * (-z⁻¹) +
        conj (h z) * (z * deriv h z)) := by
  intro z
  have hcm : ∀ θ : ℝ, circleMap 0 r θ ≠ 0 := fun θ ↦ circleMap_ne_center hr.ne'
  have hconj : ∀ θ : ℝ, (starRingEnd ℂ) (circleMap 0 r θ)⁻¹ = circleMap 0 r θ / r ^ 2 := by
    intro θ
    have h1 : circleMap 0 r θ * (starRingEnd ℂ) (circleMap 0 r θ) = (r : ℂ) ^ 2 := by
      rw [mul_conj', norm_circleMap_zero, abs_of_pos hr]
    rw [map_inv₀, ← h1]
    have : (starRingEnd ℂ) (circleMap 0 r θ) ≠ 0 := (map_ne_zero _).mpr (hcm θ)
    have hc := hcm θ
    field_simp
  have hmem := circleMap_zero_mem_ball hr.le hr1 θ
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  dsimp only [z]
  rw [deriv_circleMap, smul_eq_mul, deriv_inv_add hh hmem (hcm θ), map_add, hconj]
  field_simp [hcm θ, hr']
  ring

/-- The contour integral `∮ conj (g z) g' z dz` for a map `g` of class `Σ`, evaluated by
Parseval's identity. -/
theorem circleIntegral_conj_mul_deriv_sigma (hh : DifferentiableOn ℂ h (ball 0 1)) (hr : 0 < r)
    (hr1 : r < 1) :
    ∮ z in C(0, r), (starRingEnd ℂ) (z⁻¹ + h z) * deriv (fun z ↦ z⁻¹ + h z) z =
      I * ((-(2 * π) / r ^ 2 +
        2 * π * ∑' n : ℕ, n * (‖taylorCoefficient h n‖ ^ 2 * r ^ (2 * n)) : ℝ) :
        ℂ) := by
  have hmem := circleMap_zero_mem_ball hr.le hr1
  have hcm : ∀ θ : ℝ, circleMap 0 r θ ≠ 0 := fun θ ↦ circleMap_ne_center hr.ne'
  have hderiv : DifferentiableOn ℂ (deriv h) (ball 0 1) :=
    (hh.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have hcl : DifferentiableOn ℂ h (closedBall 0 r) := hh.mono (closedBall_subset_ball hr1)
  let A : ℝ → ℂ := fun θ ↦ (r : ℂ)⁻¹ ^ 2 *
    (-1 + circleMap 0 r θ ^ 2 * deriv h (circleMap 0 r θ))
  let B : ℝ → ℂ := fun θ ↦ conj (h (circleMap 0 r θ)) * (-(circleMap 0 r θ)⁻¹)
  let C : ℝ → ℂ := fun θ ↦ conj (h (circleMap 0 r θ)) *
    (circleMap 0 r θ * deriv h (circleMap 0 r θ))
  have hpt (θ : ℝ) : deriv (circleMap 0 r) θ •
      (conj ((circleMap 0 r θ)⁻¹ + h (circleMap 0 r θ)) *
        deriv (fun z ↦ z⁻¹ + h z) (circleMap 0 r θ)) = I * (A θ + B θ + C θ) :=
    conj_mul_deriv_inv_add_circleMap hh hr hr1 θ
  have hcont_h : Continuous fun θ : ℝ ↦ h (circleMap 0 r θ) :=
    hh.continuousOn.comp_continuous (continuous_circleMap 0 r) hmem
  have hcont_dh : Continuous fun θ : ℝ ↦ deriv h (circleMap 0 r θ) :=
    hderiv.continuousOn.comp_continuous (continuous_circleMap 0 r) hmem
  have hAc : Continuous A := by
    simp only [A]
    fun_prop
  have hBc : Continuous B := by
    simp only [B]
    exact (continuous_conj.comp hcont_h).mul ((continuous_circleMap 0 r).inv₀ hcm).neg
  have hCc : Continuous C := by
    simp only [C]
    exact (continuous_conj.comp hcont_h).mul ((continuous_circleMap 0 r).mul hcont_dh)
  -- `∫ A`
  have hA : ∫ θ in (0 : ℝ)..2 * π, A θ = (r : ℂ)⁻¹ ^ 2 * (2 * π * (-1)) := by
    simp only [A]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hF : DifferentiableOn ℂ (fun z ↦ -1 + z ^ 2 * deriv h z) (closedBall 0 r) :=
      (differentiableOn_const _).add ((differentiableOn_pow 2).mul
        (hderiv.mono (closedBall_subset_ball hr1)))
    have := integral_circleMap_eq_two_pi_mul hF hr
    simpa using this
  -- `∫ B`
  have hB : ∫ θ in (0 : ℝ)..2 * π, B θ = 0 :=
    integral_conj_mul_inv_circleMap_eq_zero hh hr hr1
  -- `∫ C`
  have hC : ∫ θ in (0 : ℝ)..2 * π, C θ =
      ((2 * π * ∑' n : ℕ, n * (‖taylorCoefficient h n‖ ^ 2 * r ^ (2 * n)) : ℝ) : ℂ) := by
    have hsum := hasSum_mul_norm_taylorCoefficient_sq hh hr hr1
    rw [hsum.tsum_eq.symm, ← ofReal_tsum, tsum_mul_left]
  rw [circleIntegral]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun θ : ℝ ↦ A θ + B θ).intervalIntegrable _ _)
    (hCc.intervalIntegrable _ _),
    intervalIntegral.integral_add (hAc.intervalIntegrable _ _) (hBc.intervalIntegrable _ _),
    hA, hB, hC]
  push_cast
  congr 1
  field_simp
  ring

/-- The complement of the image of the punctured disc of radius `r` under a map of class `Σ`
lies in the disc of radius `M + r⁻¹`, where `M` bounds the map on the circle `‖z‖ = r`. -/
theorem compl_image_subset_closedBall (hh : DifferentiableOn ℂ h (ball 0 1)) (hr : 0 < r)
    (hr1 : r < 1) {M : ℝ} (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖z⁻¹ + h z‖ ≤ M) :
    ((fun z ↦ z⁻¹ + h z) '' (ball 0 r \ {0}))ᶜ ⊆ closedBall 0 (M + r⁻¹) := by
  intro w hw
  rw [mem_compl_iff] at hw
  by_contra hout
  rw [mem_closedBall_zero_iff, not_le] at hout
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (circleMap_mem_sphere 0 hr.le 0))
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
  let ψ := poleDifference h w
  have hψd := differentiableOn_poleDifference hh w
  have hne : ∀ z ∈ closedBall (0 : ℂ) r, ψ z ≠ 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0]
      simp [ψ, poleDifference]
    · dsimp only [ψ]
      rw [poleDifference_eq h w hz0]
      refine mul_ne_zero hz0 (sub_ne_zero.mpr fun hgz ↦ ?_)
      rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with hlt | heq
      · exact hw ⟨z, ⟨mem_ball_zero_iff.mpr hlt, hz0⟩, hgz⟩
      · have := hM z (mem_sphere_zero_iff_norm.mpr heq)
        rw [hgz] at this
        linarith
  have hφ : DiffContOnCl ℂ (fun z ↦ (ψ z)⁻¹) (ball 0 r) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball 0 hr.ne']
    exact ((hψd.mono (closedBall_subset_ball hr1)).inv hne)
  have hbound : ∀ z ∈ frontier (ball (0 : ℂ) r), ‖(ψ z)⁻¹‖ ≤ (r * (‖w‖ - M))⁻¹ := by
    intro z hz
    rw [frontier_ball 0 hr.ne'] at hz
    have hz0 : z ≠ 0 := ne_of_mem_sphere hz hr.ne'
    have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    have hM' := hM z hz
    have h1 : ‖w‖ - M ≤ ‖z⁻¹ + h z - w‖ := by
      rw [norm_sub_rev]
      linarith [norm_sub_norm_le w (z⁻¹ + h z)]
    have hpos : 0 < r * (‖w‖ - M) := mul_pos hr (by linarith)
    simp only [norm_inv, ψ, poleDifference_eq h w hz0, norm_mul, hzr]
    exact inv_anti₀ hpos (by gcongr)
  have hmax := norm_le_of_forall_mem_frontier_norm_le isBounded_ball hφ hbound
    (subset_closure (mem_ball_self hr) : (0 : ℂ) ∈ closure (ball 0 r))
  simp only [ψ, poleDifference, zero_mul, add_zero, inv_one, norm_one] at hmax
  have hpos : 0 < r * (‖w‖ - M) := mul_pos hr (by linarith)
  have := (one_le_inv₀ hpos).mp hmax
  have h2 : ‖w‖ - M ≤ r⁻¹ := by
    rw [← one_div, le_div_iff₀ hr]
    linarith
  linarith


/-- The omitted area for a univalent simple pole on a punctured disk is expressed by the index
integral on its boundary. -/
private theorem index_area_sigma {h : ℂ → ℂ} {r : ℝ}
    (hh : DifferentiableOn ℂ h (ball 0 1))
    (hinj : InjOn (fun z ↦ z⁻¹ + h z) (ball 0 1 \ {0})) (hr : 0 < r) (hr1 : r < 1) :
    let S := (fun z ↦ z⁻¹ + h z) '' (ball 0 r \ {0})
    volume Sᶜ < ∞ ∧
      volume.real Sᶜ • (-(2 * π * I) : ℂ) =
        π * ∮ z in C(0, r), conj (z⁻¹ + h z) * deriv (fun w ↦ w⁻¹ + h w) z := by
  classical
  let g : ℂ → ℂ := fun z ↦ z⁻¹ + h z
  let S := g '' (ball 0 r \ {0})
  have hU : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hgd := differentiableOn_inv_add hh
  have hsub : sphere (0 : ℂ) r ⊆ ball 0 1 \ {0} := fun z hz ↦
    mem_sdiff_of_mem (by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr1)
      (ne_of_mem_sphere hz hr.ne')
  have hsub' : ball (0 : ℂ) r \ {0} ⊆ ball 0 1 \ {0} :=
    sdiff_subset_sdiff_left (ball_subset_ball hr1.le)
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (hgd.continuousOn.mono hsub)
  let ρ : ℝ := M + r⁻¹ + 1
  have hρ : ∀ z ∈ sphere (0 : ℂ) r, ‖g z‖ < ρ := fun z hz ↦
    (hM z hz).trans_lt (by dsimp only [ρ]; linarith [inv_pos.mpr hr])
  have hSo : IsOpen S := TauCeti.isOpen_image_of_differentiableOn_of_injOn
    (isOpen_ball.sdiff isClosed_singleton) (hgd.mono hsub') (hinj.mono hsub')
  have hEB : Sᶜ ⊆ ball (0 : ℂ) ρ :=
    (compl_image_subset_closedBall hh hr hr1 hM).trans
      (closedBall_subset_ball (by dsimp only [ρ]; linarith))
  refine ⟨(measure_mono hEB).trans_lt measure_ball_lt_top, ?_⟩
  have hnull : volume (g '' sphere (0 : ℂ) r) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume)
      ((hgd.mono hsub).restrictScalars ℝ) (Measure.addHaar_sphere volume 0 r)
  have hn : ∀ᵐ w ∂(volume : Measure ℂ), w ∉ g '' sphere (0 : ℂ) r := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hnull
  have hae : ∀ᵐ w ∂(volume : Measure ℂ), w ∈ ball (0 : ℂ) ρ →
      (∮ z in C(0, r), deriv g z / (g z - w)) =
        (Sᶜ).indicator (fun _ ↦ -(2 * π * I)) w := by
    filter_upwards [hn] with w hw _
    have hw' : ∀ z ∈ sphere (0 : ℂ) r, g z ≠ w := fun z hz he ↦ hw ⟨z, hz, he⟩
    have h : (∮ z in C(0, r), deriv g z / (g z - w)) =
        if w ∈ S then 0 else -(2 * π * I) := circleIntegral_deriv_div_sub_sigma hh hinj hr hr1 hw'
    rw [h]
    by_cases hwS : w ∈ S <;> simp [hwS]
  have hidx := integral_ball_circleIntegral_deriv_div_sub hU hgd hr hsub hρ
  rw [setIntegral_congr_ae measurableSet_ball hae,
    MeasureTheory.integral_indicator hSo.isClosed_compl.measurableSet,
    Measure.restrict_restrict hSo.isClosed_compl.measurableSet, inter_eq_left.mpr hEB,
    setIntegral_const] at hidx
  exact hidx

/-- Grönwall's identity before taking the boundary radius limit. -/
theorem measureReal_compl_image_inv_add_puncturedDisc (hh : DifferentiableOn ℂ h (ball 0 1))
    (hinj : InjOn (fun z ↦ z⁻¹ + h z) (ball 0 1 \ {0})) (hr : 0 < r) (hr1 : r < 1) :
    let S := (fun z ↦ z⁻¹ + h z) '' (ball 0 r \ {0})
    volume Sᶜ < ∞ ∧ volume.real Sᶜ =
      π * ((r ^ 2)⁻¹ - ∑' n : ℕ, n * (‖taylorCoefficient h n‖ ^ 2 * r ^ (2 * n))) := by
  obtain ⟨hfin, hidx⟩ := index_area_sigma hh hinj hr hr1
  refine ⟨hfin, ?_⟩
  rw [circleIntegral_conj_mul_deriv_sigma hh hr hr1] at hidx
  have him := congrArg Complex.im hidx
  have h2re : (2 : ℂ).re = 2 := by norm_num
  have h2im : (2 : ℂ).im = 0 := by norm_num
  simp only [real_smul, mul_im, ofReal_re, ofReal_im, neg_re, neg_im, mul_re, I_re, I_im,
    h2re, h2im] at him
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  linear_combination -him

/-- The radial sum of weighted squares is bounded by the inverse squared radius. -/
theorem tsum_mul_norm_taylorCoefficient_sq_mul_pow_le (hh : DifferentiableOn ℂ h (ball 0 1))
    (hinj : InjOn (fun z ↦ z⁻¹ + h z) (ball 0 1 \ {0})) (hr : 0 < r) (hr1 : r < 1) :
    ∑' n : ℕ, n * (‖taylorCoefficient h n‖ ^ 2 * r ^ (2 * n)) ≤ (r ^ 2)⁻¹ := by
  have h := (measureReal_compl_image_inv_add_puncturedDisc hh hinj hr hr1).2
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left Real.pi_pos).mp (h ▸ measureReal_nonneg))

/-- The partial sums of `n ‖b n‖²` are bounded by one. -/
theorem sum_range_mul_norm_taylorCoefficient_sq_le (hh : DifferentiableOn ℂ h (ball 0 1))
    (hinj : InjOn (fun z ↦ z⁻¹ + h z) (ball 0 1 \ {0})) (N : ℕ) :
    ∑ n ∈ Finset.range N, (n : ℝ) * ‖taylorCoefficient h n‖ ^ 2 ≤ 1 := by
  set S := ∑ n ∈ Finset.range N, (n : ℝ) * ‖taylorCoefficient h n‖ ^ 2 with hS
  have hbound : ∀ r : ℝ, r ∈ Ioo (0 : ℝ) 1 → S ≤ (r ^ 2)⁻¹ / r ^ (2 * N) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hsum := summable_mul_norm_taylorCoefficient_sq_mul_pow hh hr.1 hr.2
    have h1 : S * r ^ (2 * N) ≤
        ∑ n ∈ Finset.range N, (n : ℝ) * (‖taylorCoefficient h n‖ ^ 2 * r ^ (2 * n)) := by
      rw [hS, Finset.sum_mul]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn' : 2 * n ≤ 2 * N := by
        have := Finset.mem_range.mp hn
        omega
      have hpow := pow_le_pow_of_le_one hr.1.le hr.2.le hn'
      have h0 : 0 ≤ (n : ℝ) * ‖taylorCoefficient h n‖ ^ 2 := by positivity
      calc (n : ℝ) * ‖taylorCoefficient h n‖ ^ 2 * r ^ (2 * N)
          ≤ (n : ℝ) * ‖taylorCoefficient h n‖ ^ 2 * r ^ (2 * n) :=
            mul_le_mul_of_nonneg_left hpow h0
        _ = (n : ℝ) * (‖taylorCoefficient h n‖ ^ 2 * r ^ (2 * n)) := by ring
    have h2 := sum_le_hasSum (Finset.range N) (fun n _ ↦ by positivity) hsum.hasSum
    have h3 := tsum_mul_norm_taylorCoefficient_sq_mul_pow_le hh hinj hr.1 hr.2
    rw [le_div_iff₀ (pow_pos hr.1 _)]
    linarith
  have hlim : Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹ / r ^ (2 * N)) (𝓝[<] 1) (𝓝 1) := by
    have : Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹ / r ^ (2 * N)) (𝓝 1)
        (𝓝 (((1 : ℝ) ^ 2)⁻¹ / 1 ^ (2 * N))) :=
      (((continuous_pow 2).tendsto 1).inv₀ (by norm_num)).div
        ((continuous_pow (2 * N)).tendsto 1) (by norm_num)
    simp only [one_pow, inv_one, div_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hbound)

/-- **The area theorem** (Gronwall). If `z⁻¹ + h z` with `h` holomorphic on the unit disc is
injective on the punctured unit disc, then the Taylor coefficients `b n` of `h` satisfy
`∑ n ‖b n‖² ≤ 1`. -/
theorem tsum_mul_norm_taylorCoefficient_sq_le (hh : DifferentiableOn ℂ h (ball 0 1))
    (hinj : InjOn (fun z ↦ z⁻¹ + h z) (ball 0 1 \ {0})) :
    ∑' n : ℕ, (n : ℝ) * ‖taylorCoefficient h n‖ ^ 2 ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun n ↦ by positivity)
    (sum_range_mul_norm_taylorCoefficient_sq_le hh hinj)

/-- The weighted squares `n ‖b n‖²` of the Taylor coefficients of a map of class `Σ` are
summable. -/
theorem summable_mul_norm_taylorCoefficient_sq (hh : DifferentiableOn ℂ h (ball 0 1))
    (hinj : InjOn (fun z ↦ z⁻¹ + h z) (ball 0 1 \ {0})) :
    Summable fun n : ℕ ↦ (n : ℝ) * ‖taylorCoefficient h n‖ ^ 2 :=
  summable_of_sum_range_le (fun n ↦ by positivity)
    (sum_range_mul_norm_taylorCoefficient_sq_le hh hinj)

/-- The first Taylor coefficient of a map of class `Σ` has norm at most one. -/
theorem norm_taylorCoefficient_one_le (hh : DifferentiableOn ℂ h (ball 0 1))
    (hinj : InjOn (fun z ↦ z⁻¹ + h z) (ball 0 1 \ {0})) : ‖taylorCoefficient h 1‖ ≤ 1 := by
  have := ((summable_mul_norm_taylorCoefficient_sq hh hinj).le_tsum 1 fun j _ ↦ by positivity).trans
    (tsum_mul_norm_taylorCoefficient_sq_le hh hinj)
  rw [Nat.cast_one, one_mul] at this
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp this


/-- The measure of the omitted set approaches the omitted measure at radius one. -/
private theorem tendsto_measureReal_compl_image_sigma {u : ℕ → ℝ} (hu : Monotone u)
    (hu_mem : ∀ i, u i ∈ Ioo (0 : ℝ) 1) (hu_lim : Tendsto u atTop (𝓝 1))
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hinj : InjOn (fun z ↦ z⁻¹ + h z) (ball 0 1 \ {0})) :
    let g := fun z : ℂ ↦ z⁻¹ + h z
    let E := fun R : ℝ ↦ (g '' (ball 0 R \ {0}))ᶜ
    volume (E 1) < ∞ ∧ Tendsto (fun i ↦ volume.real (E (u i))) atTop (𝓝 (volume.real (E 1))) := by
  intro g E
  have hanti : Antitone E := fun i j hij ↦ compl_subset_compl.mpr
    (image_mono (sdiff_subset_sdiff_left (ball_subset_ball hij)))
  have hfinite : volume (E (u 0)) < ∞ :=
    (measureReal_compl_image_inv_add_puncturedDisc hh hinj (hu_mem 0).1 (hu_mem 0).2).1
  have hfinite₁ : volume (E 1) < ∞ := (measure_mono (hanti (hu_mem 0).2.le)).trans_lt hfinite
  refine ⟨hfinite₁, ?_⟩
  have hmeas (i : ℕ) : NullMeasurableSet (E (u i)) (volume : Measure ℂ) := by
    have hsub : ball (0 : ℂ) (u i) \ {0} ⊆ ball 0 1 \ {0} :=
      sdiff_subset_sdiff_left (ball_subset_ball (hu_mem i).2.le)
    exact (TauCeti.isOpen_image_of_differentiableOn_of_injOn (isOpen_ball.sdiff isClosed_singleton)
      ((differentiableOn_inv_add hh).mono hsub) (hinj.mono hsub)).isClosed_compl.nullMeasurableSet
  have hInter : (⋂ i, E (u i)) = E 1 := by
    have hUnion : (⋃ i, ball (0 : ℂ) (u i) \ {0}) = ball 0 1 \ {0} := by
      apply Subset.antisymm (iUnion_subset fun i ↦
        sdiff_subset_sdiff_left (ball_subset_ball (hu_mem i).2.le))
      intro z hz
      have hz₁ : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
      obtain ⟨i, hi⟩ := (hu_lim.eventually (lt_mem_nhds hz₁)).exists
      exact mem_iUnion.mpr ⟨i, mem_ball_zero_iff.mpr hi, hz.2⟩
    simp only [E, ← compl_iUnion, ← image_iUnion, hUnion]
  have hlim := tendsto_measure_iInter_atTop hmeas (hanti.comp_monotone hu) ⟨0, hfinite.ne⟩
  rw [hInter] at hlim
  exact (ENNReal.continuousAt_toReal hfinite₁.ne).tendsto.comp hlim

/-- The full omitted area for a simple pole with a regular holomorphic part on the unit disk. -/
theorem measureReal_compl_image_inv_add_unitDisc (hh : DifferentiableOn ℂ h (ball 0 1))
    (hinj : InjOn (fun z ↦ z⁻¹ + h z) (ball 0 1 \ {0})) :
    let E := ((fun z : ℂ ↦ z⁻¹ + h z) '' (ball 0 1 \ {0}))ᶜ
    volume E < ∞ ∧ volume.real E = π * (1 - ∑' n : ℕ, n * ‖taylorCoefficient h n‖ ^ 2) := by
  intro E
  obtain ⟨u, hu, hu_mem, hu_lim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨hfin, hlim⟩ := tendsto_measureReal_compl_image_sigma hu.monotone hu_mem hu_lim hh hinj
  refine ⟨hfin, tendsto_nhds_unique hlim ?_⟩
  have hinv : Tendsto (fun i ↦ ((u i) ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa only [one_pow, inv_one] using (hu_lim.pow 2).inv₀ (by simp)
  have hcoeff : Tendsto (fun i ↦ ∑' n : ℕ,
      n * (‖taylorCoefficient h n‖ ^ 2 * u i ^ (2 * n)))
      atTop (𝓝 (∑' n : ℕ, n * ‖taylorCoefficient h n‖ ^ 2)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_mul_norm_taylorCoefficient_sq hh hinj)
      (fun n ↦ ?_) (.of_forall fun i n ↦ ?_)
    · have H := (hu_lim.pow (2 * n)).const_mul ((n : ℝ) * ‖taylorCoefficient h n‖ ^ 2)
      apply (by simpa only [one_pow, mul_one] using H :
        Tendsto (fun i ↦ (n : ℝ) * ‖taylorCoefficient h n‖ ^ 2 * u i ^ (2 * n))
          atTop (𝓝 ((n : ℝ) * ‖taylorCoefficient h n‖ ^ 2))).congr
      exact fun i ↦ mul_assoc _ _ _
    · have hpos := (hu_mem i).1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (hu_mem i).1.le (hu_mem i).2.le)
  refine (tendsto_const_nhds.mul (hinv.sub hcoeff)).congr fun i ↦ ?_
  exact ((measureReal_compl_image_inv_add_puncturedDisc hh hinj (hu_mem i).1 (hu_mem i).2).2).symm

end Sigma

end CKMA
