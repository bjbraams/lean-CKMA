/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Univalent.Loewner.Transition
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.Vitali
import TauCeti.Analysis.Normed.Group.LocallyBounded

/-!
# Time differentiation of radial Loewner chains

Pointwise time differentiation on a countable spatial test sequence and Vitali’s theorem
give a holomorphic derivative at almost every time. The normalized transition maps
give the nonnegative real part of the resulting Herglotz field.

Source: GAPS 43.21.
-/

public noncomputable section

namespace CKMA
open Complex Filter Function MeasureTheory Metric Set Topology
open scoped NNReal

local notation "D" => complexUnitDisk

/-- A fixed positive sequence of increments tending to zero. -/
private def loewnerIncrement (n : ℕ) : ℝ := (1 / 2) * (1 / ((n : ℝ) + 1))

private theorem loewnerIncrement_pos (n : ℕ) : 0 < loewnerIncrement n := by
  unfold loewnerIncrement
  positivity

private theorem loewnerIncrement_le_half (n : ℕ) : loewnerIncrement n ≤ 1 / 2 := by
  have h : 1 / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg _))
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (mul_one _)

private theorem tendsto_loewnerIncrement : Tendsto loewnerIncrement atTop (𝓝 0) := by
  unfold loewnerIncrement
  simpa only [mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)

private theorem tendsto_add_loewnerIncrement (t : ℝ) :
    Tendsto (fun n ↦ t + loewnerIncrement n) atTop (𝓝[≠] t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
  · simpa only [add_zero] using tendsto_loewnerIncrement.const_add t
  · exact mem_compl_singleton_iff.2 (ne_of_gt (lt_add_of_pos_right _ (loewnerIncrement_pos n)))

private theorem loewnerAccumulationPoint :
    AccPt (0 : ℂ) (𝓟 (range fun n ↦ (loewnerIncrement n : ℂ))) := by
  apply accPt_iff_frequently_nhdsNE.2
  have ht : Tendsto (fun n ↦ (loewnerIncrement n : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · exact tendsto_loewnerIncrement.ofReal
    · exact mem_compl_singleton_iff.2 (Complex.ofReal_ne_zero.2 (loewnerIncrement_pos n).ne')
  intro hn
  obtain ⟨n, hn⟩ := (ht.eventually hn).exists
  exact hn (mem_range_self n)

private theorem loewnerIncrement_mem_disk (n : ℕ) : (loewnerIncrement n : ℂ) ∈ D := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (loewnerIncrement_pos n).le]
  exact (loewnerIncrement_le_half n).trans_lt (by norm_num)

/-- A time difference quotient, set to zero outside a fixed compact time interval. -/
private def loewnerTimeSlope (f : ℝ → ℂ → ℂ) (t s : ℝ) (z : ℂ) : ℂ :=
  if s ∈ Icc 0 (t + 1) then slope (fun u ↦ f u z) t s else 0

private theorem differentiableOn_loewnerTimeSlope {f : ℝ → ℂ → ℂ}
    (hf : IsRadialLoewnerChain f) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    DifferentiableOn ℂ (loewnerTimeSlope f t s) D := by
  by_cases hs : s ∈ Icc 0 (t + 1)
  · have hEq : loewnerTimeSlope f t s =
        fun z ↦ (((s - t)⁻¹ : ℝ) : ℂ) * (f s z - f t z) := by
      ext z
      simp only [loewnerTimeSlope, hs, ite_true, slope_def_module, Complex.real_smul]
    rw [hEq]
    exact (differentiableOn_const (c := (((s - t)⁻¹ : ℝ) : ℂ)) (s := D)).mul
      ((hf.1 s hs.1).1.sub (hf.1 t ht.le).1)
  · have hEq : loewnerTimeSlope f t s = fun _ ↦ 0 := by
      ext z
      simp [loewnerTimeSlope, hs]
    simpa only [hEq] using (differentiableOn_const (c := (0 : ℂ)) (s := D))

private theorem isLocallyBoundedOn_loewnerTimeSlope {f : ℝ → ℂ → ℂ}
    (hf : IsRadialLoewnerChain f) {t : ℝ} (ht : 0 < t) :
    TauCeti.IsLocallyBoundedOn (loewnerTimeSlope f t) D := by
  apply TauCeti.isLocallyBoundedOn_def.2
  intro K hK hcompact
  rcases K.eq_empty_or_nonempty with hE | hne
  · exact ⟨0, fun _ _ hz ↦ (notMem_empty _ (hE ▸ hz)).elim⟩
  obtain ⟨w, hw, hmax⟩ := hcompact.exists_isMaxOn hne continuous_norm.continuousOn
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_radialLoewnerChain hf (t + 1)
    (mem_ball_zero_iff.1 (hK hw))
  refine ⟨C, fun s z hz ↦ ?_⟩
  have hL := lipschitzOnWith_iff_dist_le_mul.1 (hC z (mem_closedBall_zero_iff.2 (hmax hz)))
  by_cases hs : s ∈ Icc 0 (t + 1)
  · rw [loewnerTimeSlope, ite_eq_left hs]
    by_cases hst : s = t
    · simp [hst]
    rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, ← Real.dist_eq, ← dist_eq_norm,
      inv_mul_le_iff₀ (dist_pos.mpr hst), mul_comm]
    exact hL s hs t ⟨ht.le, by linarith⟩
  · simp [loewnerTimeSlope, hs]

private theorem eventually_mem_time_interval {t : ℝ} (ht : 0 < t) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝[≠] t)) : ∀ᶠ n in atTop, s n ∈ Icc 0 (t + 1) :=
  ((hs.mono_right nhdsWithin_le_nhds).eventually
    (isOpen_Ioo.mem_nhds (show t ∈ Ioo (0 : ℝ) (t + 1) from ⟨ht, by linarith⟩))).mono
      fun _ h ↦ Ioo_subset_Icc_self h

/-- A difference quotient along any sequence approaching the time has a holomorphic
locally uniform limit, provided the derivative exists on the fixed spatial test sequence. -/
private theorem exists_locallyUniform_loewnerTimeSlope {f : ℝ → ℂ → ℂ}
    (hf : IsRadialLoewnerChain f) {t : ℝ} (ht : 0 < t)
    (htd : ∀ n, DifferentiableAt ℝ (fun s ↦ f s (loewnerIncrement n : ℂ)) t)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[≠] t)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧
      TendstoLocallyUniformlyOn (fun n ↦ loewnerTimeSlope f t (s n)) g atTop D := by
  refine TauCeti.vitali (A := range fun n ↦ (loewnerIncrement n : ℂ)) isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected
    (fun n ↦ differentiableOn_loewnerTimeSlope hf ht (s n))
    ((isLocallyBoundedOn_loewnerTimeSlope hf ht).comp s)
    (range_subset_iff.2 loewnerIncrement_mem_disk)
    (mem_ball_self zero_lt_one) loewnerAccumulationPoint ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨_, ((htd k).hasDerivAt.tendsto_slope.comp hs).congr' ?_⟩
  filter_upwards [eventually_mem_time_interval ht hs] with n hn
  simp only [loewnerTimeSlope, hn, ite_true, Function.comp_apply]

/-- At every time of differentiability along the spatial test sequence, the time derivative
exists throughout the disk and is holomorphic there. -/
private theorem exists_loewnerTimeDerivative {f : ℝ → ℂ → ℂ}
    (hf : IsRadialLoewnerChain f) {t : ℝ} (ht : 0 < t)
    (htd : ∀ n, DifferentiableAt ℝ (fun s ↦ f s (loewnerIncrement n : ℂ)) t) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧ (∀ z ∈ D, HasDerivAt (fun s ↦ f s z) (g z) t) ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ loewnerTimeSlope f t (t + loewnerIncrement n)) g atTop D := by
  obtain ⟨g, hgd, hg⟩ := exists_locallyUniform_loewnerTimeSlope hf ht htd
    (tendsto_add_loewnerIncrement t)
  refine ⟨g, hgd, fun z hz ↦ ?_, hg⟩
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_seq_tendsto]
  intro s hs
  obtain ⟨q, hqd, hq⟩ := exists_locallyUniform_loewnerTimeSlope hf ht htd hs
  have he (k : ℕ) : q (loewnerIncrement k : ℂ) = g (loewnerIncrement k : ℂ) := by
    have H {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝[≠] t)) {Q : ℂ → ℂ}
        (hQ : TendstoLocallyUniformlyOn (fun n ↦ loewnerTimeSlope f t (v n)) Q atTop D) :
        Q (loewnerIncrement k : ℂ) = deriv (fun s ↦ f s (loewnerIncrement k : ℂ)) t := by
      apply tendsto_nhds_unique (hQ.tendsto_at (loewnerIncrement_mem_disk k))
      refine ((htd k).hasDerivAt.tendsto_slope.comp hv).congr' ?_
      filter_upwards [eventually_mem_time_interval ht hv] with n hn
      simp only [loewnerTimeSlope, hn, ite_true, Function.comp_apply]
    exact (H hs hq).trans (H (tendsto_add_loewnerIncrement t) hg).symm
  have hqg : EqOn q g D :=
    (hqd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (hgd.analyticOnNhd isOpen_ball) (convex_ball (0 : ℂ) 1).isPreconnected
      (mem_ball_self zero_lt_one)
      ((accPt_iff_frequently_nhdsNE.1 loewnerAccumulationPoint).mono (by
        rintro _ ⟨k, rfl⟩
        exact he k))
  rw [← hqg hz]
  refine (hq.tendsto_at hz).congr' ?_
  filter_upwards [eventually_mem_time_interval ht hs] with n hn
  simp only [loewnerTimeSlope, hn, ite_true, Function.comp_apply]

end CKMA

namespace CKMA
open Complex Filter Function MeasureTheory Metric Set Topology

local notation "D" => complexUnitDisk

private theorem loewner_time_mem {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    t + loewnerIncrement n ∈ Icc 0 (t + 1) :=
  ⟨add_nonneg ht (loewnerIncrement_pos n).le,
    add_le_add_right ((loewnerIncrement_le_half n).trans (by norm_num)) t⟩

private theorem loewnerTimeSlope_add_increment_eq {f : ℝ → ℂ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) (z : ℂ) :
    loewnerTimeSlope f t (t + loewnerIncrement n) z =
      ((loewnerIncrement n : ℂ)⁻¹) * (f (t + loewnerIncrement n) z - f t z) := by
  rw [loewnerTimeSlope, ite_eq_left (loewner_time_mem ht n), slope_def_module, add_sub_cancel_left,
    Complex.real_smul, Complex.ofReal_inv]

/-- The locally uniform time derivative inherits the normalization of the chain. -/
private theorem loewnerTimeDerivative_zeros_and_deriv {f : ℝ → ℂ → ℂ} (hf : IsRadialLoewnerChain f)
    {t : ℝ} (ht : 0 < t) {g : ℂ → ℂ}
    (hg : TendstoLocallyUniformlyOn
      (fun n ↦ loewnerTimeSlope f t (t + loewnerIncrement n)) g atTop D) :
    g 0 = 0 ∧ deriv g 0 = (Real.exp t : ℂ) := by
  have h0 : (0 : ℂ) ∈ D := mem_ball_self zero_lt_one
  have hQ (n : ℕ) : loewnerTimeSlope f t (t + loewnerIncrement n) 0 = 0 := by
    rw [loewnerTimeSlope_add_increment_eq ht.le, (hf.1 t ht.le).2.2.1,
      (hf.1 _ (loewner_time_mem ht.le n).1).2.2.1, sub_self, mul_zero]
  have hQd (n : ℕ) : deriv (loewnerTimeSlope f t (t + loewnerIncrement n)) 0 =
      slope (fun s : ℝ ↦ (Real.exp s : ℂ)) t (t + loewnerIncrement n) := by
    have H := (funext (loewnerTimeSlope_add_increment_eq (f := f) ht.le n))
    have h₁ := ((hf.1 _ (loewner_time_mem ht.le n).1).1.differentiableAt
      (isOpen_ball.mem_nhds h0)).hasDerivAt
    have h₂ := ((hf.1 t ht.le).1.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have h := (h₁.sub h₂).const_mul ((loewnerIncrement n : ℂ)⁻¹)
    rw [H]
    change deriv (fun w ↦ ((loewnerIncrement n : ℂ)⁻¹) * (f (t + loewnerIncrement n) - f t) w) 0 = _
    rw [h.deriv, (hf.1 _ (loewner_time_mem ht.le n).1).2.2.2, (hf.1 t ht.le).2.2.2,
      slope_def_module, add_sub_cancel_left, Complex.real_smul, Complex.ofReal_inv]
  refine ⟨tendsto_nhds_unique (hg.tendsto_at h0)
    (tendsto_const_nhds.congr (fun n ↦ (hQ n).symm)), ?_⟩
  have hd := (hg.deriv (Eventually.of_forall fun n ↦
    differentiableOn_loewnerTimeSlope hf ht (t + loewnerIncrement n)) isOpen_ball).tendsto_at h0
  have he := (Real.hasDerivAt_exp t).ofReal_comp.tendsto_slope.comp (tendsto_add_loewnerIncrement t)
  exact tendsto_nhds_unique hd (he.congr (fun n ↦ (hQd n).symm))

private theorem tendsto_loewnerTransition_add_increment {f : ℝ → ℂ → ℂ}
    (hf : IsRadialLoewnerChain f) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ D) :
    Tendsto (fun n ↦ loewnerTransition f t (t + loewnerIncrement n) z) atTop (𝓝 z) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let r := ‖z‖
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using tendsto_loewnerIncrement.const_mul ((1 + r) / (1 - r)))
  simpa only [add_sub_cancel_left] using norm_loewnerTransition_sub_le hf ht
    (lt_add_of_pos_right _ (loewnerIncrement_pos n)) (mem_ball_zero_iff.1 hz) (le_rfl : ‖z‖ ≤ r)

/-- Locally uniform convergence to a continuous function supports evaluation along any
convergent sequence of arguments. -/
private theorem tendsto_apply_of_tendstoLocallyUniformlyOn {Q : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hQ : TendstoLocallyUniformlyOn Q g atTop D) {u : ℕ → ℂ} {z : ℂ} (hz : z ∈ D)
    (hg : ContinuousAt g z) (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun n ↦ Q n (u n)) atTop (𝓝 (g z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK, h⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hQ (ε / 2) (half_pos hε) z hz
  rw [isOpen_ball.nhdsWithin_eq hz] at hK
  filter_upwards [h, hu.eventually hK, Metric.tendsto_nhds.1 (hg.tendsto.comp hu)
    (ε / 2) (half_pos hε)] with n h hn hng
  have ht := dist_triangle (Q n (u n)) (g (u n)) (g z)
  have he := h (u n) hn
  rw [dist_comm] at he
  dsimp only [Function.comp_apply] at hng
  linarith

/-- The difference between the identity and the forward transition, divided by the time
increment and the spatial argument, has nonnegative real part and tends to the candidate
Loewner field at every nonzero spatial argument. -/
private theorem re_nonneg_loewnerTimeDerivative_div {f : ℝ → ℂ → ℂ} (hf : IsRadialLoewnerChain f)
    {t : ℝ} (ht : 0 < t) {g : ℂ → ℂ} (hgd : DifferentiableOn ℂ g D)
    (hg : TendstoLocallyUniformlyOn
      (fun n ↦ loewnerTimeSlope f t (t + loewnerIncrement n)) g atTop D)
    {z : ℂ} (hz : z ∈ D) (hz₀ : z ≠ 0) : 0 ≤ (g z / (z * deriv (f t) z)).re := by
  let T (n : ℕ) := t + loewnerIncrement n
  let u (n : ℕ) := loewnerTransition f t (T n) z
  let Q (n : ℕ) := loewnerTimeSlope f t (T n)
  let d (n : ℕ) := dslope (f t) z (u n)
  let P (n : ℕ) := ((loewnerIncrement n : ℂ)⁻¹) * (1 - u n / z)
  have hu : Tendsto u atTop (𝓝 z) := tendsto_loewnerTransition_add_increment hf ht.le hz
  have hq : Tendsto (fun n ↦ Q n (u n)) atTop (𝓝 (g z)) :=
    tendsto_apply_of_tendstoLocallyUniformlyOn hg hz
      (hgd.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt hu
  have hd' := (hf.1 t ht.le).1.differentiableAt (isOpen_ball.mem_nhds hz)
  have hd : Tendsto d atTop (𝓝 (deriv (f t) z)) := by
    change Tendsto (dslope (f t) z ∘ u) atTop (𝓝 (deriv (f t) z))
    simpa only [dslope_same] using (continuousAt_dslope_same.2 hd').tendsto.comp hu
  have hdz : deriv (f t) z ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn (hf.1 t ht.le).1 isOpen_ball (hf.1 t ht.le).2.1 hz
  have hzd := hd.const_mul z
  have hp := hq.div hzd (mul_ne_zero hz₀ hdz)
  have hP : Tendsto P atTop (𝓝 (g z / (z * deriv (f t) z))) := by
    refine hp.congr' ?_
    filter_upwards [hzd.eventually_ne (mul_ne_zero hz₀ hdz)] with n hn
    symm
    apply (eq_div_iff hn).2
    have htT : t ≤ T n := le_add_of_nonneg_right (loewnerIncrement_pos n).le
    obtain ⟨_, _, he, _, _⟩ := loewnerTransition_properties hf ht.le htT
    have hds := sub_smul_dslope (f t) z (u n)
    rw [smul_eq_mul] at hds
    change P n * (z * d n) = Q n (u n)
    have he' : f (t + loewnerIncrement n) (u n) = f t z := he z hz
    rw [show Q n (u n) = _ from loewnerTimeSlope_add_increment_eq ht.le n (u n),
      he', ← neg_sub (f t (u n)) (f t z), ← hds]
    dsimp only [P, d]
    field_simp [hz₀]
    ring
  apply ge_of_tendsto (continuous_re.continuousAt.tendsto.comp hP)
  filter_upwards with n
  have htT : t ≤ T n := le_add_of_nonneg_right (loewnerIncrement_pos n).le
  have hn := norm_loewnerTransition_le hf ht.le htT hz
  have hmod : ‖u n / z‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.2 hz₀)]
    exact hn
  have hRe := (re_le_norm (u n / z)).trans hmod
  change 0 ≤ (P n).re
  simp only [P, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, Complex.one_re]
  exact mul_nonneg (inv_nonneg.mpr (loewnerIncrement_pos n).le) (sub_nonneg.mpr hRe)

/-- At a good time, the holomorphic Herglotz field is the holomorphic division of the time
derivative by the spatial derivative times the coordinate. -/
private theorem exists_normalized_loewnerField {f : ℝ → ℂ → ℂ} (hf : IsRadialLoewnerChain f)
    {t : ℝ} (ht : 0 < t)
    (htd : ∀ n, DifferentiableAt ℝ (fun s ↦ f s (loewnerIncrement n : ℂ)) t) :
    ∃ p : ℂ → ℂ, DifferentiableOn ℂ p D ∧ p 0 = 1 ∧ (∀ z ∈ D, 0 ≤ (p z).re) ∧
      ∀ z ∈ D, HasDerivAt (fun s ↦ f s z) (z * deriv (f t) z * p z) t := by
  obtain ⟨g, hgd, hgt, hg⟩ := exists_loewnerTimeDerivative hf ht htd
  have h0 : (0 : ℂ) ∈ D := mem_ball_self zero_lt_one
  obtain ⟨hg0, hg1⟩ := loewnerTimeDerivative_zeros_and_deriv hf ht hg
  have hderiv : ∀ z ∈ D, deriv (f t) z ≠ 0 := fun z hz ↦
    TauCeti.deriv_ne_zero_of_injOn (hf.1 t ht.le).1 isOpen_ball (hf.1 t ht.le).2.1 hz
  let p : ℂ → ℂ := fun z ↦ dslope g 0 z / deriv (f t) z
  have hp0 : p 0 = 1 := by
    dsimp only [p]
    rw [dslope_same, hg1, (hf.1 t ht.le).2.2.2,
      div_self (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero t))]
  refine ⟨p, ((differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 hgd).div
    (((hf.1 t ht.le).1.analyticOnNhd isOpen_ball).deriv.differentiableOn) hderiv,
    hp0, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rcases eq_or_ne z 0 with rfl | hz₀
    · simp [hp0]
    · have hEq : p z = g z / (z * deriv (f t) z) := by
        dsimp only [p]
        rw [dslope_of_ne _ hz₀, slope_def_module, hg0, sub_zero, sub_zero, smul_eq_mul]
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
        ring
      rw [hEq]
      exact re_nonneg_loewnerTimeDerivative_div hf ht hgd hg hz hz₀
  · have h := sub_smul_dslope_of_zero hg0 z
    rw [sub_zero, smul_eq_mul] at h
    convert hgt z hz using 1
    dsimp only [p]
    calc
      _ = z * dslope g 0 z := by field_simp [hderiv z hz]
      _ = _ := h

end CKMA

namespace CKMA
open Complex Filter Function MeasureTheory Metric Set Topology

local notation "D" => complexUnitDisk
local notation "μ" => volume.restrict (Ioi (0 : ℝ))

/-- Clamping the time to the nonnegative axis gives continuous functions of time. -/
private theorem continuous_radialLoewnerChain_max_zero {f : ℝ → ℂ → ℂ}
    (hf : IsRadialLoewnerChain f) {z : ℂ} (hz : z ∈ D) :
    Continuous (fun t : ℝ ↦ f (max t 0) z) := by
  apply continuous_iff_continuousAt.2
  intro t
  let T := max t 0
  have hT : 0 ≤ T := le_max_right _ _
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_radialLoewnerChain hf (T + 1) (mem_ball_zero_iff.1 hz)
  have hc : ContinuousWithinAt (fun t ↦ f t z) (Icc 0 (T + 1)) T :=
    (hC z (mem_closedBall_zero_iff.2 le_rfl)).continuousOn T ⟨hT, by linarith⟩
  have hm : Continuous (fun t : ℝ ↦ max t 0) := continuous_id.max continuous_const
  have ht : Tendsto (fun t : ℝ ↦ max t 0) (𝓝 t) (𝓝[Icc 0 (T + 1)] T) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hm.continuousAt, ?_⟩
    filter_upwards [hm.continuousAt.tendsto.eventually (gt_mem_nhds (show T < T + 1 by linarith))]
      with s hs
    exact ⟨le_max_right _ _, hs.le⟩
  exact hc.tendsto.comp ht

/-- At each disk point the spatial derivative is a measurable function of nonnegative time. -/
private theorem measurable_deriv_radialLoewnerChain_max_zero {f : ℝ → ℂ → ℂ}
    (hf : IsRadialLoewnerChain f) {z : ℂ} (hz : z ∈ D) :
    Measurable (fun t : ℝ ↦ deriv (f (max t 0)) z) := by
  let r := 1 - ‖z‖
  have hr : 0 < r := sub_pos.2 (mem_ball_zero_iff.1 hz)
  let w (n : ℕ) := z + (r * loewnerIncrement n : ℝ)
  have hw (n : ℕ) : w n ∈ D := by
    rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hr.le (loewnerIncrement_pos n).le)]
    have hb := mul_le_mul_of_nonneg_left (loewnerIncrement_le_half n) hr.le
    dsimp only [r] at hb
    linarith [mem_ball_zero_iff.1 hz]
  have hwt : Tendsto w atTop (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h := (tendsto_loewnerIncrement.const_mul r).ofReal.const_add z
      simpa only [mul_zero, Complex.ofReal_zero, add_zero] using h
    · apply mem_compl_singleton_iff.2
      exact add_ne_left.2 (Complex.ofReal_ne_zero.2 (mul_pos hr (loewnerIncrement_pos n)).ne')
  let F (n : ℕ) (t : ℝ) := slope (f (max t 0)) z (w n)
  refine measurable_of_tendsto_metrizable (f := F) (fun n ↦ ?_) (tendsto_pi_nhds.2 fun t ↦ ?_)
  · simp only [F, slope_def_module, smul_eq_mul]
    exact measurable_const.mul
      ((continuous_radialLoewnerChain_max_zero hf (hw n)).measurable.sub
        (continuous_radialLoewnerChain_max_zero hf hz).measurable)
  · exact (((hf.1 (max t 0) (le_max_right _ _)).1.differentiableAt
      (isOpen_ball.mem_nhds hz)).hasDerivAt.tendsto_slope).comp hwt

/-- The good times for a radial chain are positive times of differentiability at the
specified sequence of interior disk points. -/
private def loewnerGoodTimes (f : ℝ → ℂ → ℂ) : Set ℝ :=
  Ioi 0 ∩ ⋂ n : ℕ, {t : ℝ | DifferentiableAt ℝ (fun s ↦ f s (loewnerIncrement n : ℂ)) t}

private theorem measurableSet_loewnerGoodTimes (f : ℝ → ℂ → ℂ) :
    MeasurableSet (loewnerGoodTimes f) :=
  measurableSet_Ioi.inter (MeasurableSet.iInter fun n ↦ measurableSet_of_differentiableAt ℝ
    (fun s ↦ f s (loewnerIncrement n : ℂ)))

private theorem ae_loewnerGoodTimes {f : ℝ → ℂ → ℂ} (hf : IsRadialLoewnerChain f) :
    ∀ᵐ t ∂μ, t ∈ loewnerGoodTimes f := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_all_iff.2 fun n ↦ ae_differentiableAt_radialLoewnerChain hf (loewnerIncrement_mem_disk n)]
    with t ht htd
  exact ⟨ht, mem_iInter.2 htd⟩

/-- The field is defined by the derivative quotient at good times and equals one at the
origin and on the exceptional set. -/
private def loewnerField (f : ℝ → ℂ → ℂ) (z : ℂ) (t : ℝ) : ℂ := by
  classical
  exact if z = 0 then 1 else
    if t ∈ loewnerGoodTimes f then
      deriv (fun s ↦ f s z) t / (z * deriv (f (max t 0)) z)
    else 1

private theorem measurable_loewnerField {f : ℝ → ℂ → ℂ} (hf : IsRadialLoewnerChain f)
    {z : ℂ} (hz : z ∈ D) : Measurable (loewnerField f z) := by
  classical
  by_cases he : z = 0
  · have H : loewnerField f z = fun _ ↦ 1 := funext fun _ ↦ by simp [loewnerField, he]
    rw [H]
    exact measurable_const
  have H : loewnerField f z = fun t ↦ if t ∈ loewnerGoodTimes f then
      deriv (fun s ↦ f s z) t / (z * deriv (f (max t 0)) z) else 1 :=
    funext fun _ ↦ by simp only [loewnerField, ite_eq_right he]
  rw [H]
  exact ((measurable_deriv _).div (measurable_const.mul
    (measurable_deriv_radialLoewnerChain_max_zero hf hz))).ite
    (measurableSet_loewnerGoodTimes f) measurable_const

/-- At good times the measurable quotient agrees on the disk with the normalized
holomorphic Herglotz field. -/
private theorem eqOn_loewnerField_of_hasDerivAt {f : ℝ → ℂ → ℂ} (hf : IsRadialLoewnerChain f)
    {t : ℝ} (ht : t ∈ loewnerGoodTimes f) {p : ℂ → ℂ} (hp0 : p 0 = 1)
    (hp : ∀ z ∈ D, HasDerivAt (fun s ↦ f s z) (z * deriv (f t) z * p z) t) :
    EqOn (fun z ↦ loewnerField f z t) p D := by
  have ht₀ : 0 < t := ht.1
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz₀
  · simp [loewnerField, hp0]
  have hn := TauCeti.deriv_ne_zero_of_injOn (hf.1 t ht₀.le).1 isOpen_ball (hf.1 t ht₀.le).2.1 hz
  simp only [loewnerField, ite_eq_right hz₀, ht, ite_true, max_eq_left ht₀.le, (hp z hz).deriv]
  exact (div_eq_iff (mul_ne_zero hz₀ hn)).2 (mul_comm _ _)

/-- The Loewner equation holds simultaneously at every spatial point outside a single
null set of times. -/
theorem exists_measurable_loewnerField {f : ℝ → ℂ → ℂ} (hf : IsRadialLoewnerChain f) :
    ∃ p : ℂ → ℝ → ℂ,
      (∀ z ∈ D, Measurable (p z)) ∧
      (∀ t : ℝ, 0 ≤ t → DifferentiableOn ℂ (fun z ↦ p z t) D ∧
        p 0 t = 1 ∧ ∀ z ∈ D, 0 ≤ (p z t).re) ∧
      ∀ᵐ t ∂μ, ∀ z ∈ D, HasDerivAt (fun s ↦ f s z) (z * deriv (f t) z * p z t) t := by
  have hgood (t : ℝ) (ht : t ∈ loewnerGoodTimes f) :
      ∃ q : ℂ → ℂ, DifferentiableOn ℂ q D ∧ q 0 = 1 ∧ (∀ z ∈ D, 0 ≤ (q z).re) ∧
        (∀ z ∈ D, HasDerivAt (fun s ↦ f s z) (z * deriv (f t) z * q z) t) ∧
        EqOn (fun z ↦ loewnerField f z t) q D := by
    obtain ⟨q, hq, hq0, hqr, hqd⟩ :=
      exists_normalized_loewnerField hf ht.1 (mem_iInter.1 ht.2)
    exact ⟨q, hq, hq0, hqr, hqd, eqOn_loewnerField_of_hasDerivAt hf ht hq0 hqd⟩
  refine ⟨loewnerField f, fun z hz ↦ measurable_loewnerField hf hz, fun t _ ↦ ?_, ?_⟩
  · have h0 : loewnerField f 0 t = 1 := by simp [loewnerField]
    by_cases ht : t ∈ loewnerGoodTimes f
    · obtain ⟨q, hq, _, hqr, _, hEq⟩ := hgood t ht
      refine ⟨hq.congr hEq, h0, fun z hz ↦ ?_⟩
      have h := hEq hz
      change loewnerField f z t = q z at h
      rw [h]
      exact hqr z hz
    · have hEq : (fun z ↦ loewnerField f z t) = fun _ ↦ 1 := by
        ext z
        simp [loewnerField, ht]
      refine ⟨hEq ▸ differentiableOn_const (1 : ℂ), h0, fun z _ ↦ ?_⟩
      have h : loewnerField f z t = 1 := congrFun hEq z
      simp [h]
  · filter_upwards [ae_loewnerGoodTimes hf] with t ht z hz
    obtain ⟨q, _, _, _, hqd, hEq⟩ := hgood t ht
    simpa only [hEq hz] using hqd z hz

end CKMA
