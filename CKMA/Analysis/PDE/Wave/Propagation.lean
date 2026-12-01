/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.Wave.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# Finite propagation for finite-energy waves

The energy of the time-integrated position difference is localized with a smooth cutoff
moving at the wave speed. Its interior-time derivative is nonpositive when the source
vanishes within the backward cone. The Sobolev Leibniz rule supplies the spatial flux
term, and taking a countable sequence of cutoff regularizations recovers the open balls.

## Main result

* `CKMA.wave_finitePropagation` (**32.52**): finite speed of propagation on backward light cones.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Metric Set Filter ContinuousLinearMap InnerProductSpace Function TauCeti
open scoped ENNReal Interval NNReal Topology Gradient InnerProductSpace RealInnerProductSpace
  ContDiff

section FinitePropagation

variable {d : ℕ}
local notation "Space" => EuclideanSpace ℝ (Fin d)
local notation "vol" => (volume.restrict (univ : Set Space))
local notation "φ" => Real.smoothTransition

/-- The distance with a positive regularization at the center. -/
private def waveRegularDistance (x₀ : Space) (ε : ℝ) (x : Space) : ℝ :=
  ‖WithLp.toLp 2 (ε, x - x₀)‖

private lemma waveRegularDistance_le (x₀ : Space) (ε : ℝ) (x : Space) :
    waveRegularDistance x₀ ε x ≤ |ε| + dist x x₀ := by
  have h : WithLp.toLp (2 : ℝ≥0∞) (ε, x - x₀) =
      WithLp.toLp 2 (ε, (0 : Space)) + WithLp.toLp 2 ((0 : ℝ), x - x₀) := by
    change WithLp.toLp 2 (ε, x - x₀) = WithLp.toLp 2 (ε + 0, 0 + (x - x₀))
    simp
  rw [waveRegularDistance, h, dist_eq_norm]
  exact (norm_add_le _ _).trans_eq (by simp [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd])

private lemma dist_le_waveRegularDistance (x₀ : Space) (ε : ℝ) (x : Space) :
    dist x x₀ ≤ waveRegularDistance x₀ ε x := by
  rw [dist_eq_norm, waveRegularDistance, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    WithLp.prod_norm_sq_eq_of_L2]
  change ‖x - x₀‖ ^ 2 ≤ ‖ε‖ ^ 2 + ‖x - x₀‖ ^ 2
  exact le_add_of_nonneg_left (sq_nonneg _)

private lemma lipschitz_waveRegularDistance (x₀ : Space) (ε : ℝ) :
    LipschitzWith 1 (waveRegularDistance x₀ ε) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  have h : (WithLp.toLp (2 : ℝ≥0∞) (ε, x - x₀)) - WithLp.toLp 2 (ε, y - x₀) =
      WithLp.toLp 2 ((0 : ℝ), x - y) := by
    change WithLp.toLp 2 (ε - ε, (x - x₀) - (y - x₀)) = _
    simp [sub_sub_sub_cancel_right]
  simpa only [waveRegularDistance, Real.norm_eq_abs, one_mul, NNReal.coe_one, h,
    WithLp.norm_toLp_snd] using
    abs_norm_sub_norm_le (WithLp.toLp (2 : ℝ≥0∞) (ε, x - x₀)) (WithLp.toLp 2 (ε, y - x₀))

private lemma contDiff_waveRegularDistance (x₀ : Space) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (waveRegularDistance x₀ ε) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hg : ContDiffAt ℝ ∞ (fun y : Space ↦ (ε, y - x₀)) x :=
    contDiffAt_const.prodMk (contDiffAt_id.sub contDiffAt_const)
  have h : ContDiffAt ℝ ∞ (fun y : Space ↦ WithLp.toLp 2 (ε, y - x₀)) x :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.contDiff.contDiffAt.comp x hg
  have hne : WithLp.toLp 2 (ε, x - x₀) ≠ 0 := by
    intro he
    have he' := congrArg (fun q : WithLp 2 (ℝ × Space) ↦ q.fst) he
    exact hε.ne' he'
  exact h.norm ℝ hne

/-- A nonnegative cutoff supported inside the open ball of radius `R - c * t`. -/
private def waveMovingCutoff (x₀ : Space) (ε c R t : ℝ) (x : Space) : ℝ :=
  φ (R - c * t - waveRegularDistance x₀ ε x)

/-- The derivative of the scalar cutoff profile at the current distance. -/
private def waveMovingProfileDeriv (x₀ : Space) (ε c R t : ℝ) (x : Space) : ℝ :=
  deriv φ (R - c * t - waveRegularDistance x₀ ε x)

private lemma waveMovingCutoff_nonneg (x₀ : Space) (ε c R t : ℝ) (x : Space) :
    0 ≤ waveMovingCutoff x₀ ε c R t x := Real.smoothTransition.nonneg _

private lemma waveMovingCutoff_le_one (x₀ : Space) (ε c R t : ℝ) (x : Space) :
    waveMovingCutoff x₀ ε c R t x ≤ 1 := Real.smoothTransition.le_one _

private lemma waveMovingCutoff_eq_zero_of_notMem {x₀ x : Space} {ε c R t : ℝ}
    (hx : x ∉ ball x₀ (R - c * t)) : waveMovingCutoff x₀ ε c R t x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact sub_nonpos.mpr ((not_lt.mp hx).trans (dist_le_waveRegularDistance x₀ ε x))

private lemma waveMovingCutoff_pos {x₀ x : Space} {ε c R t : ℝ}
    (hx : |ε| + dist x x₀ < R - c * t) : 0 < waveMovingCutoff x₀ ε c R t x :=
  Real.smoothTransition.pos_of_pos (sub_pos.mpr ((waveRegularDistance_le x₀ ε x).trans_lt hx))

private lemma contDiff_waveMovingCutoff (x₀ : Space) {ε : ℝ} (hε : 0 < ε) (c R t : ℝ) :
    ContDiff ℝ ∞ (waveMovingCutoff x₀ ε c R t) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_waveRegularDistance x₀ hε))

private lemma continuous_waveMovingProfileDeriv (x₀ : Space) (ε c R t : ℝ) :
    Continuous (waveMovingProfileDeriv x₀ ε c R t) :=
  ((Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)).comp
    (continuous_const.sub (lipschitz_waveRegularDistance x₀ ε).continuous)

private lemma waveMovingProfileDeriv_nonneg (x₀ : Space) (ε c R t : ℝ) (x : Space) :
    0 ≤ waveMovingProfileDeriv x₀ ε c R t x := Real.smoothTransition.monotone.deriv_nonneg

private lemma waveMovingCutoff_grad_le (x₀ : Space) {ε : ℝ} (hε : 0 < ε) (c R t : ℝ)
    (x : Space) : ‖∇ (waveMovingCutoff x₀ ε c R t) x‖ ≤ waveMovingProfileDeriv x₀ ε c R t x := by
  let r := waveRegularDistance x₀ ε
  have hd := ((contDiff_waveRegularDistance x₀ hε).differentiable (by simp) x).hasFDerivAt
  have hs : HasFDerivAt (fun y ↦ R - c * t - r y) (-fderiv ℝ r x) x :=
    (hasFDerivAt_const (R - c * t) x).sub hd |>.congr_fderiv (zero_sub _)
  have h := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) (R - c * t - r x))
    |>.hasDerivAt |>.comp_hasFDerivAt x hs
  have h' : HasFDerivAt (waveMovingCutoff x₀ ε c R t)
      (waveMovingProfileDeriv x₀ ε c R t x • -fderiv ℝ r x) x := h
  rw [← (toDual ℝ Space).norm_map, toDual_gradient, h'.fderiv, norm_smul, norm_neg]
  change |waveMovingProfileDeriv x₀ ε c R t x| * ‖fderiv ℝ r x‖ ≤ _
  rw [abs_of_nonneg (waveMovingProfileDeriv_nonneg x₀ ε c R t x)]
  exact mul_le_of_le_one_right (waveMovingProfileDeriv_nonneg x₀ ε c R t x)
    (by simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitz_waveRegularDistance x₀ ε))

private lemma hasCompactSupport_deriv_smoothTransition : HasCompactSupport (deriv φ) := by
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset isClosed_closure <|
    closure_minimal ?_ isClosed_Icc
  intro x hx
  by_contra h
  have hz : deriv φ x = 0 := by
    rcases not_and_or.mp (show ¬ (0 ≤ x ∧ x ≤ 1) from h) with h₀ | h₁
    · have hEq : φ =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds (lt_of_not_ge h₀)] with y hy
        exact Real.smoothTransition.zero_of_nonpos (mem_Iio.mp hy).le
      rw [hEq.deriv_eq, deriv_const]
    · have hEq : φ =ᶠ[𝓝 x] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds (lt_of_not_ge h₁)] with y hy
        exact Real.smoothTransition.one_of_one_le (mem_Ioi.mp hy).le
      rw [hEq.deriv_eq, deriv_const]
  exact hx hz

private lemma exists_bound_deriv_smoothTransition : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖deriv φ x‖ ≤ M := by
  have h := (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  have h' := hasCompactSupport_deriv_smoothTransition.norm
  obtain ⟨M, hM⟩ := h.norm.bddAbove_range_of_hasCompactSupport h'
  exact ⟨M, (norm_nonneg _).trans (hM (mem_range_self 0)), fun x ↦ hM (mem_range_self x)⟩

private lemma exists_bound_second_smoothTransition :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖deriv (deriv φ) x‖ ≤ M := by
  have h : ContDiff ℝ ∞ (deriv φ) :=
    contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff |>.2
  have h' := hasCompactSupport_deriv_smoothTransition.deriv.norm
  obtain ⟨M, hM⟩ := (h.continuous_deriv (by simp)).norm.bddAbove_range_of_hasCompactSupport h'
  exact ⟨M, (norm_nonneg _).trans (hM (mem_range_self 0)), fun x ↦ hM (mem_range_self x)⟩

/-- The uniform first-order remainder for the shifted scalar cutoff. -/
private lemma waveCutoff_taylor_le {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x, ‖deriv (deriv φ) x‖ ≤ M) (a c h : ℝ) :
    ‖φ (a - c * h) - φ a - h * (-c * deriv φ a)‖ ≤ (M * ‖c‖ ^ 2) * ‖h‖ ^ 2 := by
  have hC : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff
  have hD : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hC).2
  have hLip : LipschitzWith ⟨M, hM⟩ (deriv φ) :=
    lipschitzWith_of_nnNorm_deriv_le (hD.differentiable (by simp))
      (fun x ↦ NNReal.coe_le_coe.mp (hb x))
  let F : ℝ → ℝ := fun s ↦ φ (a - c * s) - φ a - s * (-c * deriv φ a)
  let K := uIcc (0 : ℝ) h
  have hd (s : ℝ) : HasDerivAt F (-c * (deriv φ (a - c * s) - deriv φ a)) s := by
    have hl := (hasDerivAt_const s a).sub ((hasDerivAt_id s).const_mul c)
    have he := ((hC.differentiable (by simp) _).hasDerivAt.scomp s hl)
    have he' := (he.sub (hasDerivAt_const s (φ a))).sub
      ((hasDerivAt_id s).mul_const (-c * deriv φ a))
    exact he'.congr_deriv (by simp only [Pi.sub_apply, id_eq,
      zero_sub, mul_one, sub_zero, one_mul, smul_eq_mul]; ring)
  have hBound (s : ℝ) (hs : s ∈ K) :
      ‖-c * (deriv φ (a - c * s) - deriv φ a)‖ ≤ M * ‖c‖ ^ 2 * ‖h‖ := by
    have h₁ := (lipschitzWith_iff_norm_sub_le.mp hLip) (a - c * s) a
    rw [sub_sub_cancel_left, norm_neg, norm_mul] at h₁
    have h₂ : ‖s‖ ≤ ‖h‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_total (0 : ℝ) h with hh | hh
      · have hs' : s ∈ Icc 0 h := by simpa only [K, uIcc_of_le hh] using hs
        simpa [abs_of_nonneg hh, abs_of_nonneg hs'.1] using hs'.2
      · have hs' : s ∈ Icc h 0 := by simpa only [K, uIcc_of_ge hh] using hs
        simpa [abs_of_nonpos hh, abs_of_nonpos hs'.2] using neg_le_neg hs'.1
    rw [norm_mul, norm_neg]
    calc
      _ ≤ ‖c‖ * (M * (‖c‖ * ‖s‖)) := mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
      _ ≤ ‖c‖ * (M * (‖c‖ * ‖h‖)) := by gcongr
      _ = _ := by ring
  have he := (convex_uIcc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hd s).hasDerivWithinAt) hBound (left_mem_uIcc (a := 0) (b := h))
    (right_mem_uIcc (a := 0) (b := h))
  simpa only [F, mul_zero, zero_mul, sub_zero, sub_self, pow_two, mul_assoc] using he

local notation "LInf" => Lp ℝ ∞ vol

/-- The cutoff as an essentially bounded multiplier. -/
private def waveCutoffLp (x₀ : Space) (ε c R t : ℝ) : LInf :=
  (memLp_top_of_bound ((Real.smoothTransition.continuous.comp
    (continuous_const.sub (lipschitz_waveRegularDistance x₀ ε).continuous)).aestronglyMeasurable)
      1 (.of_forall fun x ↦ by
        exact (Real.norm_of_nonneg (waveMovingCutoff_nonneg x₀ ε c R t x)).trans_le
          (waveMovingCutoff_le_one x₀ ε c R t x))).toLp (waveMovingCutoff x₀ ε c R t)

private lemma memLp_waveCutoffDerivative (x₀ : Space) (ε c R t : ℝ) :
    MemLp (fun x ↦ -c * waveMovingProfileDeriv x₀ ε c R t x) ∞ vol := by
  obtain ⟨M, _, hM⟩ := exists_bound_deriv_smoothTransition
  refine memLp_top_of_bound ((continuous_const.mul
    (continuous_waveMovingProfileDeriv x₀ ε c R t)).aestronglyMeasurable) (‖-c‖ * M) ?_
  exact .of_forall fun x ↦ (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))

private def waveCutoffDerivativeLp (x₀ : Space) (ε c R t : ℝ) : LInf :=
  (memLp_waveCutoffDerivative x₀ ε c R t).toLp _

private lemma coe_waveCutoffLp (x₀ : Space) (ε c R t : ℝ) :
    waveCutoffLp x₀ ε c R t =ᵐ[vol] waveMovingCutoff x₀ ε c R t :=
  MemLp.coeFn_toLp _

private lemma coe_waveCutoffDerivativeLp (x₀ : Space) (ε c R t : ℝ) :
    waveCutoffDerivativeLp x₀ ε c R t =ᵐ[vol] fun x ↦ -c * waveMovingProfileDeriv x₀ ε c R t x :=
  MemLp.coeFn_toLp _

private lemma wave_LInf_norm_le_of_ae {f : LInf} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂vol, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound h)

/-- As an `L∞` multiplier the moving cutoff is differentiable in Banach-space norm. -/
private lemma hasDerivAt_waveCutoffLp (x₀ : Space) (ε c R t : ℝ) :
    HasDerivAt (waveCutoffLp x₀ ε c R) (waveCutoffDerivativeLp x₀ ε c R t) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  obtain ⟨M, hM, hb⟩ := exists_bound_second_smoothTransition
  have hB (h : ℝ) :
      ‖waveCutoffLp x₀ ε c R (t + h) - waveCutoffLp x₀ ε c R t -
        h • waveCutoffDerivativeLp x₀ ε c R t‖ ≤ (M * ‖c‖ ^ 2) * ‖h ^ 2‖ := by
    apply wave_LInf_norm_le_of_ae (by positivity)
    filter_upwards [coe_waveCutoffLp x₀ ε c R (t + h), coe_waveCutoffLp x₀ ε c R t,
      coe_waveCutoffDerivativeLp x₀ ε c R t,
      Lp.coeFn_smul h (waveCutoffDerivativeLp x₀ ε c R t),
      Lp.coeFn_sub (waveCutoffLp x₀ ε c R (t + h)) (waveCutoffLp x₀ ε c R t),
      Lp.coeFn_sub (waveCutoffLp x₀ ε c R (t + h) - waveCutoffLp x₀ ε c R t)
        (h • waveCutoffDerivativeLp x₀ ε c R t)] with x he₁ he₂ he₃ he₄ he₅ he₆
    simp only [he₆, Pi.sub_apply, he₅, he₄, Pi.smul_apply, smul_eq_mul, he₁, he₂, he₃]
    have ha : R - c * (t + h) - waveRegularDistance x₀ ε x =
        R - c * t - waveRegularDistance x₀ ε x - c * h := by ring
    simpa only [waveMovingCutoff, waveMovingProfileDeriv, ha, norm_pow] using
      waveCutoff_taylor_le hM hb (R - c * t - waveRegularDistance x₀ ε x) c h
  exact ((Asymptotics.IsBigO.of_bound (M * ‖c‖ ^ 2) (.of_forall hB)).trans_isLittleO
    (Asymptotics.isLittleO_pow_id (by decide : 1 < 2)))

/-! A moving bounded multiplier acts bilinearly on the energy space. -/

section WeightedInner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "L₂" => Lp F 2 vol

private def waveLpMul : LInf →L[ℝ] L₂ →L[ℝ] L₂ := (lsmul ℝ ℝ).holderL vol ∞ 2 2

private lemma coe_waveLpMul (a : LInf) (f : L₂) :
    waveLpMul a f =ᵐ[vol] fun x ↦ a x • f x :=
  (lsmul ℝ ℝ).coeFn_holder (r := 2) a f

private def waveWeightedInner (a : LInf) (f g : L₂) : ℝ :=
  ⟪waveLpMul a f, g⟫_ℝ

private lemma waveWeightedInner_eq_integral (a : LInf) (f g : L₂) :
    waveWeightedInner a f g = ∫ x, a x * ⟪f x, g x⟫_ℝ ∂vol := by
  rw [waveWeightedInner, L2.inner_def]
  exact integral_congr_ae ((coe_waveLpMul a f).mono fun x hx ↦ by
    change ⟪waveLpMul a f x, g x⟫_ℝ = _
    rw [hx, real_inner_smul_left])

private lemma integrable_waveWeightedInner (a : LInf) (f g : L₂) :
    Integrable (fun x ↦ a x * ⟪f x, g x⟫_ℝ) vol :=
  (L2.integrable_inner (waveLpMul a f) g).congr
    ((coe_waveLpMul a f).mono fun x hx ↦ by
      change ⟪waveLpMul a f x, g x⟫_ℝ = _
      rw [hx, real_inner_smul_left])

private lemma waveWeightedInner_symm (a : LInf) (f g : L₂) :
    waveWeightedInner a f g = waveWeightedInner a g f := by
  rw [waveWeightedInner_eq_integral, waveWeightedInner_eq_integral]
  exact integral_congr_ae (.of_forall fun x ↦ congrArg (a x * ·) (real_inner_comm _ _))

private lemma hasDerivAt_waveWeightedSq {a : ℝ → LInf} {u : ℝ → L₂} {t : ℝ}
    {a' : LInf} {u' : L₂} (ha : HasDerivAt a a' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ waveWeightedInner (a s) (u s) (u s))
      (waveWeightedInner a' (u t) (u t) + 2 * waveWeightedInner (a t) u' (u t)) t := by
  have h := (waveLpMul (F := F)).hasDerivAt_of_bilinear (fun _ ↦ ha) (fun _ ↦ hu)
  refine (HasDerivAt.inner ℝ h hu).congr_deriv ?_
  rw [inner_add_left]
  change waveWeightedInner (a t) (u t) u' +
    (waveWeightedInner (a t) u' (u t) + waveWeightedInner a' (u t) (u t)) = _
  rw [waveWeightedInner_symm (a t) (u t) u']
  ring

end WeightedInner

private lemma waveCutoff_test_eq {x₀ : Space} {ε : ℝ} (hε : 0 < ε) (c R t : ℝ)
    (u : WavePositionSpace d) :
    ∃ w : WavePositionSpace d,
      (W1p.value w : Space → ℝ) =ᵐ[vol] (fun x ↦ waveMovingCutoff x₀ ε c R t x • W1p.value u x) ∧
      (W1p.gradient w : Space → Space) =ᵐ[vol] fun x ↦
        waveMovingCutoff x₀ ε c R t x • W1p.gradient u x +
          W1p.value u x • ∇ (waveMovingCutoff x₀ ε c R t) x := by
  obtain ⟨M, hM, hB⟩ := exists_bound_deriv_smoothTransition
  let a := waveMovingCutoff x₀ ε c R t
  have ha := contDiff_waveMovingCutoff x₀ hε c R t
  have ha₁ (x : Space) (_hx : x ∈ (⊤ : TopologicalSpace.Opens Space)) : |a x| ≤ max 1 M := by
    dsimp only [a]
    rw [abs_of_nonneg (waveMovingCutoff_nonneg x₀ ε c R t x)]
    exact (waveMovingCutoff_le_one x₀ ε c R t x).trans (le_max_left _ _)
  have ha₂ (x : Space) (_hx : x ∈ (⊤ : TopologicalSpace.Opens Space)) :
      ‖∇ a x‖ ≤ max 1 M := by
    have hb (x : Space) : waveMovingProfileDeriv x₀ ε c R t x ≤ M :=
      (le_abs_self _).trans (hB _)
    exact (waveMovingCutoff_grad_le x₀ hε c R t x).trans ((hb x).trans (le_max_right _ _))
  have hn : 0 ≤ max 1 M := hM.trans (le_max_right _ _)
  let w := W1p.contDiffSMul a ha hn ha₁ ha₂ u
  exact ⟨w, W1p.value_contDiffSMul_ae ha hn ha₁ ha₂ u, W1p.gradient_contDiffSMul_ae ha hn ha₁ ha₂ u⟩

/-- The flux produced when a spatial derivative falls on the moving cutoff. -/
private def waveCutoffFlux (a : Space → ℝ) (u : WavePositionSpace d) (G : Lp Space 2 vol)
    (x : Space) : ℝ := W1p.value u x * ⟪G x, ∇ a x⟫_ℝ

/-- The source pairs to zero with every test supported by the moving cutoff. -/
private lemma waveCutoff_source_pair_eq_zero {x₀ : Space} {ε c R t : ℝ}
    {f : WaveVelocitySpace d} {u : WavePositionSpace d}
    (hf : (f : Space → ℝ) =ᵐ[volume.restrict (ball x₀ (R - c * t))] 0) :
    waveWeightedInner (waveCutoffLp x₀ ε c R t) f (W1p.value u) = 0 := by
  rw [waveWeightedInner_eq_integral]
  apply integral_eq_zero_of_ae
  have hμ : (vol).restrict (ball x₀ (R - c * t)) = volume.restrict (ball x₀ (R - c * t)) := by
    rw [Measure.restrict_univ]
  have hf' : (f : Space → ℝ) =ᵐ[(vol).restrict (ball x₀ (R - c * t))] 0 := by
    rw [hμ]
    exact hf
  have he := (ae_restrict_iff' measurableSet_ball).mp hf'
  have ha := coe_waveCutoffLp x₀ ε c R t
  filter_upwards [he, ha] with x hx hax
  change waveCutoffLp x₀ ε c R t x * ⟪f x, W1p.value u x⟫_ℝ = 0
  rw [hax]
  by_cases hx' : x ∈ ball x₀ (R - c * t)
  · rw [hx hx', Pi.zero_apply, inner_zero_left, mul_zero]
  · rw [waveMovingCutoff_eq_zero_of_notMem hx', zero_mul]

set_option maxHeartbeats 600000 in
-- The Sobolev value and gradient pairings require unfolding several bundled `Lp` maps.
/-- Testing the integrated wave equation by the cutoff times the position leaves only the flux. -/
private lemma waveCutoff_weak_flux {x₀ : Space} {ε c R t : ℝ} (hε : 0 < ε)
    (u : WavePositionSpace d) (v f : WaveVelocitySpace d) (G : Lp Space 2 vol)
    (hweak : ∀ w : WavePositionSpace d,
      ⟪v, W1p.value w⟫_ℝ + c ^ 2 * ⟪G, W1p.gradient w⟫_ℝ = ⟪f, W1p.value w⟫_ℝ)
    (hf : (f : Space → ℝ) =ᵐ[volume.restrict (ball x₀ (R - c * t))] 0) :
    let χ := waveMovingCutoff x₀ ε c R t
    let a := waveCutoffLp x₀ ε c R t
    Integrable (waveCutoffFlux χ u G) vol ∧
      waveWeightedInner a v (W1p.value u) + c ^ 2 * waveWeightedInner a G (W1p.gradient u) =
        -(c ^ 2) * ∫ x, waveCutoffFlux χ u G x ∂vol := by
  dsimp only
  obtain ⟨w, hv, hg⟩ := waveCutoff_test_eq (x₀ := x₀) hε c R t u
  let a := waveCutoffLp x₀ ε c R t
  have ha := coe_waveCutoffLp x₀ ε c R t
  have hval : W1p.value w = waveLpMul a (W1p.value u) := by
    apply Lp.ext
    filter_upwards [hv, ha, coe_waveLpMul a (W1p.value u)] with x hw ha hmul
    exact hw.trans (hmul.trans (by rw [ha])).symm
  let q := W1p.gradient w - waveLpMul a (W1p.gradient u)
  have hq : (q : Space → Space) =ᵐ[vol] fun x ↦
      W1p.value u x • ∇ (waveMovingCutoff x₀ ε c R t) x := by
    filter_upwards [hg, ha, coe_waveLpMul a (W1p.gradient u),
      Lp.coeFn_sub (W1p.gradient w) (waveLpMul a (W1p.gradient u))] with x hx hax hm hsub
    dsimp only [q] at ⊢ hsub
    rw [hsub, Pi.sub_apply, hx, hm, hax]
    abel
  have hflux : (fun x ↦ ⟪G x, q x⟫_ℝ) =ᵐ[vol] waveCutoffFlux (waveMovingCutoff x₀ ε c R t) u G :=
    hq.mono fun x hx ↦ by simp only [waveCutoffFlux, hx, real_inner_smul_right]
  refine ⟨(L2.integrable_inner G q).congr hflux, ?_⟩
  have hdiv : W1p.gradient w = waveLpMul a (W1p.gradient u) + q := by
    dsimp only [q]
    abel
  have hresult := hweak w
  rw [hval, hdiv, inner_add_right, L2.inner_def G q, integral_congr_ae hflux] at hresult
  rw [← real_inner_comm v (waveLpMul a (W1p.value u)),
    ← real_inner_comm G (waveLpMul a (W1p.gradient u)),
    ← real_inner_comm f (waveLpMul a (W1p.value u))] at hresult
  change waveWeightedInner a (W1p.value u) v + c ^ 2 *
    (waveWeightedInner a (W1p.gradient u) G +
      ∫ x, waveCutoffFlux (waveMovingCutoff x₀ ε c R t) u G x ∂vol) =
    waveWeightedInner a (W1p.value u) f at hresult
  rw [waveWeightedInner_symm _ _ v, waveWeightedInner_symm _ _ G, waveWeightedInner_symm _ _ f,
    waveCutoff_source_pair_eq_zero (u := u) (ε := ε) hf] at hresult
  linarith

/-- The local energy inequality at a point follows from the speed bound for the cutoff. -/
private lemma waveCutoff_flux_le {c D U : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D)
    (G H : Space) (hH : ‖H‖ ≤ D) :
    (-c * D) * (‖U‖ ^ 2 + c ^ 2 * ‖G‖ ^ 2) - 2 * c ^ 2 * U * ⟪G, H⟫_ℝ ≤ 0 := by
  have h₁ : -(U * ⟪G, H⟫_ℝ) ≤ ‖U‖ * ‖G‖ * D := calc
    _ ≤ |U * ⟪G, H⟫_ℝ| := neg_le_abs _
    _ ≤ ‖U‖ * (‖G‖ * ‖H‖) := by
      rw [abs_mul, ← Real.norm_eq_abs U]
      gcongr
      exact abs_real_inner_le_norm G H
    _ ≤ ‖U‖ * (‖G‖ * D) := by gcongr
    _ = _ := by ring
  have h₂ : c * D * (‖U‖ - c * ‖G‖) ^ 2 ≥ 0 := by positivity
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * c ^ 2 by positivity)
  nlinarith only [h₂, h₃]

/-- The localized energy of the time-integrated position. -/
private def waveMovingEnergy (x₀ : Space) (ε c R : ℝ) (u U : ℝ → WavePositionSpace d)
    (t : ℝ) : ℝ :=
  waveWeightedInner (waveCutoffLp x₀ ε c R t) (W1p.value (u t)) (W1p.value (u t)) +
    c ^ 2 * waveWeightedInner (waveCutoffLp x₀ ε c R t)
      (W1p.gradient (U t)) (W1p.gradient (U t))

private lemma waveMovingEnergy_eq_integral (x₀ : Space) (ε c R : ℝ)
    (u U : ℝ → WavePositionSpace d) (t : ℝ) :
    waveMovingEnergy x₀ ε c R u U t =
      (∫ x, waveMovingCutoff x₀ ε c R t x * ‖W1p.value (u t) x‖ ^ 2 ∂vol) +
        c ^ 2 * ∫ x, waveMovingCutoff x₀ ε c R t x * ‖W1p.gradient (U t) x‖ ^ 2 ∂vol := by
  simp only [waveMovingEnergy, waveWeightedInner_eq_integral, real_inner_self_eq_norm_sq]
  congr 1
  · exact integral_congr_ae ((coe_waveCutoffLp x₀ ε c R t).mono fun _ hx ↦
      congrArg (· * _) hx)
  · congr 1
    exact integral_congr_ae ((coe_waveCutoffLp x₀ ε c R t).mono fun _ hx ↦
      congrArg (· * _) hx)

private lemma continuous_waveWeightedInner {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {a : ℝ → LInf} {u v : ℝ → Lp F 2 vol}
    (ha : Continuous a) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t ↦ waveWeightedInner (a t) (u t) (v t)) := by
  have hM : Continuous (fun t ↦ waveLpMul (F := F) (a t)) :=
    (waveLpMul (d := d) (F := F)).continuous.comp ha
  exact (hM.clm_apply hu).inner hv

private lemma continuous_waveMovingEnergy (x₀ : Space) (ε c R : ℝ)
    {u U : ℝ → WavePositionSpace d} (hu : Continuous u) (hU : Continuous U) :
    Continuous (waveMovingEnergy x₀ ε c R u U) := by
  have ha : Continuous (waveCutoffLp x₀ ε c R) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_waveCutoffLp x₀ ε c R t).continuousAt
  have hv : Continuous (fun t ↦ W1p.value (u t)) := by
    simpa only [Function.comp_def, W1p.valueL_apply] using W1p.valueL.continuous.comp hu
  have hg : Continuous (fun t ↦ W1p.gradient (U t)) := by
    simpa only [Function.comp_def, W1p.gradientL_apply] using W1p.gradientL.continuous.comp hU
  exact (continuous_waveWeightedInner ha hv hv).add
    (continuous_const.mul (continuous_waveWeightedInner ha hg hg))

/-- The derivative of the moving energy is the integrated pointwise flux inequality. -/
private lemma deriv_waveMovingEnergy_nonpos {x₀ : Space} {ε c R t : ℝ}
    (hε : 0 < ε) (hc : 0 ≤ c) {u U : ℝ → WavePositionSpace d}
    {v f : WaveVelocitySpace d}
    (hv : HasDerivAt (fun s ↦ W1p.value (u s)) v t)
    (hG : HasDerivAt (fun s ↦ W1p.gradient (U s)) (W1p.gradient (u t)) t)
    (hweak : ∀ w : WavePositionSpace d, ⟪v, W1p.value w⟫_ℝ +
      c ^ 2 * ⟪W1p.gradient (U t), W1p.gradient w⟫_ℝ = ⟪f, W1p.value w⟫_ℝ)
    (hf : (f : Space → ℝ) =ᵐ[volume.restrict (ball x₀ (R - c * t))] 0) :
    ∃ D ≤ 0, HasDerivAt (waveMovingEnergy x₀ ε c R u U) D t := by
  let a := waveCutoffLp x₀ ε c R t
  let a' := waveCutoffDerivativeLp x₀ ε c R t
  let χ := waveMovingCutoff x₀ ε c R t
  let D := waveMovingProfileDeriv x₀ ε c R t
  let V := W1p.value (u t)
  let G := W1p.gradient (U t)
  let F := waveCutoffFlux χ (u t) G
  have ha := hasDerivAt_waveCutoffLp x₀ ε c R t
  have hD₁ := hasDerivAt_waveWeightedSq ha hv
  have hD₂ := hasDerivAt_waveWeightedSq ha hG
  have hAt := hD₁.add (hD₂.const_mul (c ^ 2))
  obtain ⟨hInt, he⟩ := waveCutoff_weak_flux (x₀ := x₀) hε (u t) v f G hweak hf
  let ℒ := waveWeightedInner a' V V + c ^ 2 * waveWeightedInner a' G G -
    (2 * c ^ 2) * ∫ x, F x ∂vol
  have hderiv : HasDerivAt (waveMovingEnergy x₀ ε c R u U) ℒ t := by
    refine hAt.congr_deriv ?_
    change waveWeightedInner a' V V + 2 * waveWeightedInner a v V +
      c ^ 2 * (waveWeightedInner a' G G + 2 * waveWeightedInner a (W1p.gradient (u t)) G) = ℒ
    rw [waveWeightedInner_symm a (W1p.gradient (u t)) G]
    change waveWeightedInner a v V + c ^ 2 * waveWeightedInner a G (W1p.gradient (u t)) =
      -(c ^ 2) * ∫ x, F x ∂vol at he
    dsimp only [ℒ]
    linarith only [he]
  refine ⟨ℒ, ?_, hderiv⟩
  have i₁ := integrable_waveWeightedInner a' V V
  have i₂ := (integrable_waveWeightedInner a' G G).const_mul (c ^ 2)
  have i₃ : Integrable (fun x ↦ 2 * c ^ 2 * F x) vol := hInt.const_mul (2 * c ^ 2)
  dsimp only [ℒ]
  rw [waveWeightedInner_eq_integral, waveWeightedInner_eq_integral, ← integral_const_mul,
    ← integral_add i₁ i₂, ← integral_const_mul]
  change (∫ x, ((fun x ↦ a' x * ⟪V x, V x⟫_ℝ) + fun x ↦ c ^ 2 * (a' x * ⟪G x, G x⟫_ℝ)) x ∂vol) -
    ∫ x, (2 * c ^ 2) * F x ∂vol ≤ 0
  rw [← integral_sub (i₁.add i₂) i₃]
  apply integral_nonpos_of_ae
  filter_upwards [coe_waveCutoffDerivativeLp x₀ ε c R t] with x hx
  change a' x * ⟪V x, V x⟫_ℝ + c ^ 2 * (a' x * ⟪G x, G x⟫_ℝ) - (2 * c ^ 2) * F x ≤ 0
  change a' x = -c * D x at hx
  rw [hx, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h := waveCutoff_flux_le hc (waveMovingProfileDeriv_nonneg x₀ ε c R t x)
    (G x) (∇ χ x) (waveMovingCutoff_grad_le x₀ hε c R t x) (U := V x)
  dsimp only [F, waveCutoffFlux]
  change (-c * D x) * ‖V x‖ ^ 2 + c ^ 2 * ((-c * D x) * ‖G x‖ ^ 2) -
    (2 * c ^ 2) * (V x * ⟪G x, ∇ χ x⟫_ℝ) ≤ 0
  change (-c * D x) * (‖V x‖ ^ 2 + c ^ 2 * ‖G x‖ ^ 2) -
    2 * c ^ 2 * V x * ⟪G x, ∇ χ x⟫_ℝ ≤ 0 at h
  nlinarith only [h]

private lemma integrable_waveCutoff_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x₀ : Space) (ε c R t : ℝ) (u : Lp F 2 vol) :
    Integrable (fun x ↦ waveMovingCutoff x₀ ε c R t x * ‖u x‖ ^ 2) vol :=
  (integrable_waveWeightedInner (waveCutoffLp x₀ ε c R t) u u).congr
    ((coe_waveCutoffLp x₀ ε c R t).mono fun x hx ↦ by
      change waveCutoffLp x₀ ε c R t x * ⟪u x, u x⟫_ℝ = _
      rw [hx, real_inner_self_eq_norm_sq])

private lemma waveMovingEnergy_zero_initial {x₀ : Space} {ε c R : ℝ}
    {u U : ℝ → WavePositionSpace d} (hU : U 0 = 0)
    (hu : (W1p.value (u 0) : Space → ℝ) =ᵐ[volume.restrict (ball x₀ R)] 0) :
    waveMovingEnergy x₀ ε c R u U 0 = 0 := by
  rw [waveMovingEnergy_eq_integral, hU, ← W1p.gradientL_apply, map_zero]
  have hG := (Lp.coeFn_zero Space 2 vol)
  rw [show (∫ x, waveMovingCutoff x₀ ε c R 0 x * ‖(0 : Lp Space 2 vol) x‖ ^ 2 ∂vol) = 0 from
    integral_eq_zero_of_ae (hG.mono fun x hx ↦ by
      change waveMovingCutoff x₀ ε c R 0 x * ‖(0 : Lp Space 2 vol) x‖ ^ 2 = 0
      rw [hx, Pi.zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]),
    mul_zero, add_zero]
  apply integral_eq_zero_of_ae
  have hμ : (vol).restrict (ball x₀ R) = volume.restrict (ball x₀ R) := by
    rw [Measure.restrict_univ]
  have hu' : (W1p.value (u 0) : Space → ℝ) =ᵐ[(vol).restrict (ball x₀ R)] 0 := by
    rw [hμ]
    exact hu
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hu'] with x hx
  change waveMovingCutoff x₀ ε c R 0 x * ‖W1p.value (u 0) x‖ ^ 2 = 0
  by_cases hb : x ∈ ball x₀ R
  · rw [hx hb, Pi.zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
  · have hb' : x ∉ ball x₀ (R - c * 0) := by simpa only [mul_zero, sub_zero] using hb
    rw [waveMovingCutoff_eq_zero_of_notMem hb', zero_mul]

private lemma waveMovingEnergy_ae_value_eq_zero {x₀ : Space} {ε c R : ℝ}
    {u U : ℝ → WavePositionSpace d} {t : ℝ} (hE : waveMovingEnergy x₀ ε c R u U t ≤ 0) :
    ∀ᵐ x ∂vol, |ε| + dist x x₀ < R - c * t → W1p.value (u t) x = 0 := by
  rw [waveMovingEnergy_eq_integral] at hE
  have h₀ : 0 ≤ ∫ x, waveMovingCutoff x₀ ε c R t x * ‖W1p.value (u t) x‖ ^ 2 ∂vol :=
    integral_nonneg fun x ↦ mul_nonneg (waveMovingCutoff_nonneg x₀ ε c R t x) (sq_nonneg _)
  have h₁ : 0 ≤ c ^ 2 * ∫ x, waveMovingCutoff x₀ ε c R t x * ‖W1p.gradient (U t) x‖ ^ 2 ∂vol :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun x ↦
      mul_nonneg (waveMovingCutoff_nonneg x₀ ε c R t x) (sq_nonneg _))
  have he : (∫ x, waveMovingCutoff x₀ ε c R t x * ‖W1p.value (u t) x‖ ^ 2 ∂vol) = 0 := by
    linarith only [hE, h₀, h₁]
  have h := (integral_eq_zero_iff_of_nonneg
    (fun x ↦ mul_nonneg (waveMovingCutoff_nonneg x₀ ε c R t x) (sq_nonneg _))
    (integrable_waveCutoff_sq x₀ ε c R t (W1p.value (u t)))).mp he
  filter_upwards [h] with x hx hb
  change waveMovingCutoff x₀ ε c R t x * ‖W1p.value (u t) x‖ ^ 2 = 0 at hx
  have hc := waveMovingCutoff_pos hb
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero (eq_zero_of_ne_zero_of_mul_left_eq_zero hc.ne' hx))

/-! The integrated weak equation and its data restricted to a shrinking ball. -/

local notation "P" => WavePositionSpace d
local notation "V" => WaveVelocitySpace d
local notation "TSpan(" T ")" => Set.Icc (0 : ℝ) T
local notation "Positions(" T ")" => C(TSpan(T), P)
local notation "Velocities(" T ")" => C(TSpan(T), V)

/-- Read the difference of the position curves at the clamped time. -/
private def waveClampedDiff {T : ℝ} (hT : 0 ≤ T) (u w : Positions(T)) (s : ℝ) : P :=
  u (Set.projIcc 0 T hT s) - w (Set.projIcc 0 T hT s)

private lemma continuous_waveClampedDiff {T : ℝ} (hT : 0 ≤ T) (u w : Positions(T)) :
    Continuous (waveClampedDiff hT u w) :=
  (u.continuous.comp continuous_projIcc).sub (w.continuous.comp continuous_projIcc)

private lemma waveClampedDiff_of_mem {T : ℝ} (hT : 0 ≤ T) (u w : Positions(T)) (t : TSpan(T)) :
    waveClampedDiff hT u w t.1 = u t - w t := by
  simp only [waveClampedDiff, Set.projIcc_of_mem hT t.2, Subtype.coe_eta]

private lemma hasDerivAt_waveClampedDiff {c T : ℝ} (hT : 0 ≤ T)
    {u₀ u₁ : P} {v₀ v₁ : V} {f g : ℝ → V}
    {uv wv : Positions(T) × Velocities(T)}
    (huv : IsWaveEnergySolution c T u₀ v₀ f uv) (hwv : IsWaveEnergySolution c T u₁ v₁ g wv)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun s ↦ W1p.value (waveClampedDiff hT uv.1 wv.1 s))
      (uv.2 ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ - wv.2 ⟨t, ⟨ht.1.le, ht.2.le⟩⟩) t := by
  have h := (huv.2.1 t ht).sub (hwv.2.1 t ht)
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  have hs' : s ∈ TSpan(T) := ⟨hs.1.le, hs.2.le⟩
  change W1p.value (waveClampedDiff hT uv.1 wv.1 s) =
    intervalCurveExtend T (fun τ ↦ W1p.value (uv.1 τ)) s -
      intervalCurveExtend T (fun τ ↦ W1p.value (wv.1 τ)) s
  rw [waveClampedDiff_of_mem hT uv.1 wv.1 ⟨s, hs'⟩,
    W1p.value_sub, intervalCurveExtend_of_mem _ hs', intervalCurveExtend_of_mem _ hs']

private lemma hasDerivAt_integral_waveClampedDiff_gradient {T : ℝ} (hT : 0 ≤ T)
    (u w : Positions(T)) (t : ℝ) :
    HasDerivAt (fun s ↦ W1p.gradient (∫ τ in (0 : ℝ)..s, waveClampedDiff hT u w τ))
      (W1p.gradient (waveClampedDiff hT u w t)) t := by
  have hi := ((continuous_waveClampedDiff hT u w).integral_hasStrictDerivAt 0 t).hasDerivAt
  simpa only [W1p.gradientL_apply, Function.comp_def] using
    W1p.gradientL.hasFDerivAt.comp_hasDerivAt t hi

private lemma intervalIntegrable_waveSource {T : ℝ} {f : ℝ → V}
    (hf : IntegrableOn f (TSpan(T))) (t : TSpan(T)) : IntervalIntegrable f volume 0 t.1 :=
  intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.1 |>.mpr
    (hf.mono_set fun _ hs ↦ ⟨hs.1.le, hs.2.trans t.2.2⟩)

/-- Initial velocity plus the time integral of the force difference. -/
private def waveAccumulatedSource (v₀ v₁ : V) (f g : ℝ → V) (t : ℝ) : V :=
  v₀ - v₁ + ((∫ s in (0 : ℝ)..t, f s) - ∫ s in (0 : ℝ)..t, g s)

/-- Two energy solutions satisfy the weak equation for the time-integrated difference. -/
private lemma waveClampedDiff_weak {c T : ℝ} (hT : 0 ≤ T)
    {u₀ u₁ : P} {v₀ v₁ : V} {f g : ℝ → V}
    {uv wv : Positions(T) × Velocities(T)}
    (huv : IsWaveEnergySolution c T u₀ v₀ f uv) (hwv : IsWaveEnergySolution c T u₁ v₁ g wv)
    (hf : IntegrableOn f (TSpan(T))) (hg : IntegrableOn g (TSpan(T)))
    (t : TSpan(T)) (w : P) :
    ⟪uv.2 t - wv.2 t, W1p.value w⟫_ℝ +
      c ^ 2 * ⟪W1p.gradient (∫ s in (0 : ℝ)..t.1, waveClampedDiff hT uv.1 wv.1 s),
        W1p.gradient w⟫_ℝ = ⟪waveAccumulatedSource v₀ v₁ f g t.1, W1p.value w⟫_ℝ := by
  have he := huv.integrated_weak_eq hT hf t w
  have he' := hwv.integrated_weak_eq hT hg t w
  have hi : (∫ s in (0 : ℝ)..t.1, waveClampedDiff hT uv.1 wv.1 s) =
      (∫ s in (0 : ℝ)..t.1, uv.1 (Set.projIcc 0 T hT s)) -
        ∫ s in (0 : ℝ)..t.1, wv.1 (Set.projIcc 0 T hT s) :=
    intervalIntegral.integral_sub
      ((uv.1.continuous.comp continuous_projIcc).intervalIntegrable 0 t.1)
      ((wv.1.continuous.comp continuous_projIcc).intervalIntegrable 0 t.1)
  rw [hi, W1p.gradient_sub, inner_sub_left, inner_sub_left, waveAccumulatedSource, inner_add_left,
    inner_sub_left, inner_sub_left]
  simp only [inner_add_left] at he he'
  linarith only [he, he']

/-- Time integration over the past preserves the vanishing of the forcing in each later ball. -/
private lemma waveAccumulatedSource_eq_zero {c T R : ℝ} (hc : 0 ≤ c) (x₀ : Space)
    {v₀ v₁ : V} {f g : ℝ → V} (hf : IntegrableOn f (TSpan(T))) (hg : IntegrableOn g (TSpan(T)))
    (hv : v₀ =ᵐ[volume.restrict (ball x₀ R)] v₁)
    (hforce : ∀ᵐ s ∂volume.restrict (TSpan(T)),
      f s =ᵐ[volume.restrict (ball x₀ (R - c * s))] g s) (t : TSpan(T)) :
    (waveAccumulatedSource v₀ v₁ f g t.1 : Space → ℝ) =ᵐ[volume.restrict (ball x₀ (R - c * t.1))]
      0 := by
  let B := ball x₀ (R - c * t.1)
  let L := LpToLpRestrictCLM Space ℝ ℝ vol 2 B
  have hμ : (vol).restrict B = volume.restrict B := by rw [Measure.restrict_univ]
  have he (v w : V) (h : v =ᵐ[volume.restrict B] w) : L (v - w) = 0 := by
    apply Lp.ext
    have hb : (v : Space → ℝ) =ᵐ[(vol).restrict B] w := by rw [hμ]; exact h
    have hd : (L (v - w) : Space → ℝ) =ᵐ[(vol).restrict B] (⇑(v - w) : Space → ℝ) :=
      LpToLpRestrictCLM_coeFn ℝ B (v - w)
    have hsub : (⇑(v - w) : Space → ℝ) =ᵐ[(vol).restrict B] ⇑v - ⇑w :=
      (Lp.coeFn_sub v w).filter_mono ae_restrict_le
    filter_upwards [hd, Lp.coeFn_zero ℝ 2 ((vol).restrict B), hb, hsub] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₄, Pi.sub_apply, h₃, sub_self, Pi.zero_apply]
  have hB : B ⊆ ball x₀ R := ball_subset_ball (sub_le_self _ (mul_nonneg hc t.2.1))
  have hv' := he v₀ v₁ (hv.filter_mono (ae_mono (Measure.restrict_mono hB le_rfl)))
  have hD := (intervalIntegrable_waveSource hf t).sub (intervalIntegrable_waveSource hg t)
  have hF : L (∫ s in (0 : ℝ)..t.1, (f s - g s)) = 0 := by
    rw [← L.intervalIntegral_comp_comm hD, intervalIntegral.integral_of_le t.2.1]
    apply integral_eq_zero_of_ae
    have hsub : Ioc (0 : ℝ) t.1 ⊆ TSpan(T) := fun s hs ↦ ⟨hs.1.le, hs.2.trans t.2.2⟩
    have hforce' := hforce.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    filter_upwards [hforce', ae_restrict_mem measurableSet_Ioc] with s hs hs'
    apply he
    exact hs.filter_mono (ae_mono (Measure.restrict_mono
      (ball_subset_ball (by gcongr; exact hs'.2)) le_rfl))
  have hz : L (waveAccumulatedSource v₀ v₁ f g t.1) = 0 := by
    rw [waveAccumulatedSource, ← intervalIntegral.integral_sub (intervalIntegrable_waveSource hf t)
      (intervalIntegrable_waveSource hg t), map_add, hF, hv', add_zero]
  have heq : (waveAccumulatedSource v₀ v₁ f g t.1 : Space → ℝ) =ᵐ[(vol).restrict B] 0 := by
    have H := LpToLpRestrictCLM_coeFn ℝ B (waveAccumulatedSource v₀ v₁ f g t.1)
    change (L (waveAccumulatedSource v₀ v₁ f g t.1) : Space → ℝ) =ᵐ[(vol).restrict B] _ at H
    rw [hz] at H
    exact H.symm.trans (Lp.coeFn_zero ℝ 2 ((vol).restrict B))
  rw [hμ] at heq
  exact heq

/-- The nonpositive derivative and zero initial energy force the localized energy to vanish. -/
private lemma waveMovingEnergy_le_zero {x₀ : Space} {ε c R T : ℝ} (hε : 0 < ε) (hc : 0 ≤ c)
    (hT : 0 ≤ T) {u U : ℝ → P} (hu : Continuous u) (hU : Continuous U)
    (hU₀ : U 0 = 0) (hu₀ : (W1p.value (u 0) : Space → ℝ) =ᵐ[volume.restrict (ball x₀ R)] 0)
    (v : TSpan(T) → V) (f : ℝ → V)
    (hv : ∀ s (hs : s ∈ Ioo (0 : ℝ) T),
      HasDerivAt (fun τ ↦ W1p.value (u τ)) (v ⟨s, ⟨hs.1.le, hs.2.le⟩⟩) s)
    (hG : ∀ s, HasDerivAt (fun τ ↦ W1p.gradient (U τ)) (W1p.gradient (u s)) s)
    (hweak : ∀ (s : TSpan(T)) (w : P),
      ⟪v s, W1p.value w⟫_ℝ + c ^ 2 * ⟪W1p.gradient (U s.1), W1p.gradient w⟫_ℝ =
        ⟪f s.1, W1p.value w⟫_ℝ)
    (hf : ∀ s : TSpan(T),
      (f s.1 : Space → ℝ) =ᵐ[volume.restrict (ball x₀ (R - c * s.1))] 0)
    (t : TSpan(T)) : waveMovingEnergy x₀ ε c R u U t.1 ≤ 0 := by
  let E := waveMovingEnergy x₀ ε c R u U
  have hCon : ContinuousOn E (TSpan(T)) := (continuous_waveMovingEnergy x₀ ε c R hu hU).continuousOn
  have hInterior (s : ℝ) (hs : s ∈ interior (TSpan(T))) :
      HasDerivWithinAt E (deriv E s) (interior (TSpan(T))) s ∧ deriv E s ≤ 0 := by
    rw [interior_Icc] at hs
    let s' : TSpan(T) := ⟨s, ⟨hs.1.le, hs.2.le⟩⟩
    obtain ⟨D, hD, hDer⟩ := deriv_waveMovingEnergy_nonpos hε hc (hv s hs) (hG s) (hweak s') (hf s')
    rw [hDer.deriv]
    exact ⟨hDer.hasDerivWithinAt, hD⟩
  have hAnti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hCon
    (fun s hs ↦ (hInterior s hs).1) (fun s hs ↦ (hInterior s hs).2)
  exact (hAnti (show 0 ∈ TSpan(T) from ⟨le_rfl, hT⟩) t.2 t.2.1).trans_eq
    (waveMovingEnergy_zero_initial hU₀ hu₀)

/-- The clamped position difference has zero initial value almost everywhere on the initial ball. -/
private lemma waveClampedDiff_initial {c T R : ℝ} (hT : 0 ≤ T) (x₀ : Space)
    {u₀ u₁ : P} {v₀ v₁ : V} {f g : ℝ → V}
    {uv wv : Positions(T) × Velocities(T)}
    (huv : IsWaveEnergySolution c T u₀ v₀ f uv) (hwv : IsWaveEnergySolution c T u₁ v₁ g wv)
    (hpos : W1p.value u₀ =ᵐ[volume.restrict (ball x₀ R)] W1p.value u₁) :
    (W1p.value (waveClampedDiff hT uv.1 wv.1 0) : Space → ℝ) =ᵐ[volume.restrict (ball x₀ R)] 0 := by
  let t₀ : TSpan(T) := ⟨0, ⟨le_rfl, hT⟩⟩
  change (W1p.value (waveClampedDiff hT uv.1 wv.1 t₀.1) : Space → ℝ) =ᵐ[_] 0
  rw [waveClampedDiff_of_mem, (huv.1 t₀ rfl).1, (hwv.1 t₀ rfl).1, W1p.value_sub]
  have hsub := Lp.coeFn_sub (W1p.value u₀) (W1p.value u₁)
  have hμ : volume.restrict (ball x₀ R) ≤ vol := by
    rw [Measure.restrict_univ]
    exact Measure.restrict_le_self
  filter_upwards [hpos, hsub.filter_mono (ae_mono hμ)] with x he hd
  rw [hd, Pi.sub_apply, he, sub_self, Pi.zero_apply]

/-- Letting the spatial regularization decrease to zero gives vanishing on the full open ball. -/
private lemma waveMovingEnergy_limit {c R : ℝ} (hR : 0 < R) {x₀ : Space} {u U : ℝ → P} {t : ℝ}
    (hE : ∀ ε ∈ Ioo 0 R, waveMovingEnergy x₀ ε c R u U t ≤ 0) :
    (W1p.value (u t) : Space → ℝ) =ᵐ[volume.restrict (ball x₀ (R - c * t))] 0 := by
  let ε (n : ℕ) : ℝ := min (R / 2) (1 / (n + 1))
  have hε (n : ℕ) : ε n ∈ Ioo 0 R :=
    ⟨lt_min (half_pos hR) (by positivity), (min_le_left _ _).trans_lt (half_lt_self hR)⟩
  have h (n : ℕ) := waveMovingEnergy_ae_value_eq_zero (hE (ε n) (hε n))
  have hAll : ∀ᵐ x ∂vol, ∀ n : ℕ,
      |ε n| + dist x x₀ < R - c * t → W1p.value (u t) x = 0 := ae_all_iff.mpr h
  have hμ : volume.restrict (ball x₀ (R - c * t)) ≤ vol := by
    rw [Measure.restrict_univ]
    exact Measure.restrict_le_self
  filter_upwards [hAll.filter_mono (ae_mono hμ), ae_restrict_mem measurableSet_ball] with x hx hb
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (mem_ball.mp hb))
  change W1p.value (u t) x = 0
  apply hx n
  rw [abs_of_pos (hε n).1]
  have he : ε n ≤ 1 / (n + 1) := min_le_right _ _
  linarith

/-- **32.52**: data agreeing on an initial ball and forcing agreeing in its shrinking
backward cone give position representatives agreeing in every later shrinking ball.
The identified quantity is `TauCeti.W1p.value` of the position component. All spatial
identities are almost everywhere, as required for energy-space data. -/
theorem wave_finitePropagation {c T R : ℝ} (hc : 0 < c) (hT : 0 < T) (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u₀ u₁ : WavePositionSpace d)
    (v₀ v₁ : WaveVelocitySpace d) (f g : ℝ → WaveVelocitySpace d)
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) T)) (hg : IntegrableOn g (Set.Icc (0 : ℝ) T))
    (uv wv : C(Set.Icc (0 : ℝ) T, WavePositionSpace d) ×
      C(Set.Icc (0 : ℝ) T, WaveVelocitySpace d))
    (huv : IsWaveEnergySolution c T u₀ v₀ f uv) (hwv : IsWaveEnergySolution c T u₁ v₁ g wv)
    (hpos : TauCeti.W1p.value u₀ =ᵐ[volume.restrict (Metric.ball x₀ R)] TauCeti.W1p.value u₁)
    (hvel : v₀ =ᵐ[volume.restrict (Metric.ball x₀ R)] v₁)
    (hforce : ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) T),
      f s =ᵐ[volume.restrict (Metric.ball x₀ (R - c * s))] g s) :
    ∀ t : Set.Icc (0 : ℝ) T, c * t.1 < R →
      TauCeti.W1p.value (uv.1 t) =ᵐ[volume.restrict (Metric.ball x₀ (R - c * t.1))]
        TauCeti.W1p.value (wv.1 t) := by
  intro t _
  let u := waveClampedDiff hT.le uv.1 wv.1
  let U : ℝ → P := fun τ ↦ ∫ s in (0 : ℝ)..τ, u s
  let v : TSpan(T) → V := fun τ ↦ uv.2 τ - wv.2 τ
  let F := waveAccumulatedSource v₀ v₁ f g
  have hu : Continuous u := continuous_waveClampedDiff hT.le uv.1 wv.1
  have hU : Continuous U := continuous_iff_continuousAt.mpr fun τ ↦
    (hu.integral_hasStrictDerivAt 0 τ).hasDerivAt.continuousAt
  have hU₀ : U 0 = 0 := intervalIntegral.integral_same
  have hu₀ := waveClampedDiff_initial hT.le x₀ huv hwv hpos
  have hE (ε : ℝ) (hε : 0 < ε) : waveMovingEnergy x₀ ε c R u U t.1 ≤ 0 :=
    waveMovingEnergy_le_zero hε hc.le hT.le hu hU hU₀ hu₀ v F
      (fun s hs ↦ hasDerivAt_waveClampedDiff hT.le huv hwv hs)
      (hasDerivAt_integral_waveClampedDiff_gradient hT.le uv.1 wv.1)
      (fun s w ↦ waveClampedDiff_weak hT.le huv hwv hf hg s w)
      (waveAccumulatedSource_eq_zero hc.le x₀ hf hg hvel hforce) t
  have he := waveMovingEnergy_limit hR (fun ε hε ↦ hE ε hε.1)
  change (W1p.value (waveClampedDiff hT.le uv.1 wv.1 t.1) : Space → ℝ) =ᵐ[_] 0 at he
  rw [waveClampedDiff_of_mem, W1p.value_sub] at he
  have hsub := Lp.coeFn_sub (W1p.value (uv.1 t)) (W1p.value (wv.1 t))
  have hμ : volume.restrict (ball x₀ (R - c * t.1)) ≤ vol := by
    rw [Measure.restrict_univ]
    exact Measure.restrict_le_self
  filter_upwards [he, hsub.filter_mono (ae_mono hμ)] with x hx hx'
  exact sub_eq_zero.mp (by simpa only [hx', Pi.sub_apply, Pi.zero_apply] using hx)

end FinitePropagation

end CKMA
