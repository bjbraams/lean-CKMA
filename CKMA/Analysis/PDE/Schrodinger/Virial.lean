/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.Euclidean
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The focusing nonlinear Schrödinger virial identity

For a classical Schwartz-valued solution, differentiation under the integral gives the
first variation of spatial variance in terms of momentum. Weighted integration by parts
then expresses the derivative of momentum through the kinetic and nonlinear energies.

## Main definitions

* `CKMA.focusingNLSEnergy`, `CKMA.nlsVariance`: energy and spatial variance for focusing NLS.
* `CKMA.IsClassicalFocusingNLS`: classical solutions of the focusing NLS equation.

## Main result

* `CKMA.focusing_nls_virial` (**34.32**): the classical Glassey virial identity for focusing NLS.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Metric Set ContinuousLinearMap Filter
open scoped InnerProductSpace RealInnerProductSpace NNReal Topology ComplexConjugate

/-- Focusing NLS energy with the usual `1/2` and `1/(p+1)` normalization. -/
@[expose]
def focusingNLSEnergy {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x, ∑ j : Fin d, ‖fderiv ℝ u x (euclideanUnitVector j)‖ ^ 2) -
    (p + 1)⁻¹ * ∫ x, ‖u x‖ ^ (p + 1)

/-- Spatial variance of a complex wave. -/
@[expose]
def nlsVariance {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  ∫ x, ‖x‖ ^ 2 * ‖u x‖ ^ 2

/-- The classical focusing NLS equation `i u_t + Δu = -|u|^{p-1}u`. -/
@[expose]
def IsClassicalFocusingNLS {d : ℕ} (p : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ x, Complex.I * deriv (fun s ↦ u s x) t + Laplacian.laplacian (u t) x =
    -(‖u t x‖ ^ (p - 1) : ℝ) • u t x

/-- Unfolding the focusing NLS energy. -/
theorem focusingNLSEnergy_def {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    focusingNLSEnergy p u =
      (1 / 2 : ℝ) * (∫ x, ∑ j : Fin d, ‖fderiv ℝ u x (euclideanUnitVector j)‖ ^ 2) -
        (p + 1)⁻¹ * ∫ x, ‖u x‖ ^ (p + 1) := rfl

/-- Unfolding the spatial variance. -/
theorem nlsVariance_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    nlsVariance u = ∫ x, ‖x‖ ^ 2 * ‖u x‖ ^ 2 := rfl

/-- The spatial variance is nonnegative. -/
theorem nlsVariance_nonneg {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ) : 0 ≤ nlsVariance u :=
  integral_nonneg fun _ ↦ by positivity

/-- Unfolding the classical focusing NLS equation. -/
theorem isClassicalFocusingNLS_iff {d : ℕ} {p : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {I : Set ℝ} :
    IsClassicalFocusingNLS p u I ↔
      ∀ t ∈ I, ∀ x, Complex.I * deriv (fun s ↦ u s x) t + Laplacian.laplacian (u t) x =
        -(‖u t x‖ ^ (p - 1) : ℝ) • u t x := Iff.rfl

section Virial

variable {d : ℕ}

local notation "Space" => EuclideanSpace ℝ (Fin d)
local notation "vol" => (volume : Measure Space)

/-- Spatial decay uniform over a prescribed set of time parameters. -/
private def UniformSpatialDecay {F : Type*} [Norm F] (K : Set ℝ) (f : ℝ → Space → F) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ x,
    ‖f t x‖ ≤ C * (1 + ‖x‖) ^ (-(N : ℝ))

private lemma UniformSpatialDecay.add {F : Type*} [NormedAddCommGroup F] {K : Set ℝ}
    {f g : ℝ → Space → F} (hf : UniformSpatialDecay K f) (hg : UniformSpatialDecay K g) :
    UniformSpatialDecay K (fun t x ↦ f t x + g t x) := by
  intro N
  obtain ⟨A, hA, hf⟩ := hf N
  obtain ⟨B, hB, hg⟩ := hg N
  refine ⟨A + B, add_nonneg hA hB, fun t ht x ↦ ?_⟩
  exact (norm_add_le _ _).trans ((add_le_add (hf t ht x) (hg t ht x)).trans_eq (add_mul _ _ _).symm)

private lemma UniformSpatialDecay.smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set ℝ} {f : ℝ → Space → F} (hf : UniformSpatialDecay K f) (a : ℝ) :
    UniformSpatialDecay K (fun t x ↦ a • f t x) := by
  intro N
  obtain ⟨C, hC, hf⟩ := hf N
  refine ⟨‖a‖ * C, by positivity, fun t ht x ↦ ?_⟩
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf t ht x) (norm_nonneg _)

private lemma UniformSpatialDecay.clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set ℝ} {f : ℝ → Space → F}
    (hf : UniformSpatialDecay K f) (T : F →L[ℝ] G) :
    UniformSpatialDecay K (fun t x ↦ T (f t x)) := by
  intro N
  obtain ⟨C, hC, hf⟩ := hf N
  refine ⟨‖T‖ * C, by positivity, fun t ht x ↦ ?_⟩
  rw [mul_assoc]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf t ht x) (norm_nonneg _))

private lemma UniformSpatialDecay.inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K : Set ℝ} {f g : ℝ → Space → F} (hf : UniformSpatialDecay K f)
    (hg : UniformSpatialDecay K g) : UniformSpatialDecay K (fun t x ↦ ⟪f t x, g t x⟫_ℝ) := by
  intro N
  obtain ⟨A, hA, hf⟩ := hf N
  obtain ⟨B, hB, hg⟩ := hg 0
  simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at hg
  refine ⟨A * B, mul_nonneg hA hB, fun t ht x ↦ ?_⟩
  calc
    _ ≤ ‖f t x‖ * ‖g t x‖ := norm_inner_le_norm _ _
    _ ≤ (A * (1 + ‖x‖) ^ (-(N : ℝ))) * B :=
      mul_le_mul (hf t ht x) (hg t ht x) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma UniformSpatialDecay.weight {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set ℝ} {f : ℝ → Space → F} (hf : UniformSpatialDecay K f) {w : Space → ℝ}
    (k : ℕ) (hw : ∀ x, |w x| ≤ (1 + ‖x‖) ^ k) :
    UniformSpatialDecay K (fun t x ↦ w x • f t x) := by
  intro N
  obtain ⟨C, hC, hf⟩ := hf (N + k)
  refine ⟨C, hC, fun t ht x ↦ ?_⟩
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ (1 + ‖x‖) ^ k * (C * (1 + ‖x‖) ^ (-((N + k : ℕ) : ℝ))) :=
      mul_le_mul (hw x) (hf t ht x) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, mul_comm _ (C * _), mul_assoc, ← Real.rpow_add (by positivity)]
      push_cast
      ring_nf

private lemma UniformSpatialDecay.norm_rpow {F : Type*} [NormedAddCommGroup F] {K : Set ℝ}
    {f : ℝ → Space → F} (hf : UniformSpatialDecay K f) {r : ℝ} (hr : 1 ≤ r) :
    UniformSpatialDecay K (fun t x ↦ ‖f t x‖ ^ r) := by
  intro N
  obtain ⟨A, hA, hu⟩ := hf N
  obtain ⟨B, hB, hv⟩ := hf 0
  simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at hv
  refine ⟨A * B ^ (r - 1), by positivity, fun t ht x ↦ ?_⟩
  have hnonneg := norm_nonneg (f t x)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnonneg _)]
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · rw [← hzero, Real.zero_rpow (by linarith : r ≠ 0)]
    positivity
  have he : ‖f t x‖ ^ r = ‖f t x‖ * ‖f t x‖ ^ (r - 1) := by
    conv_rhs =>
      lhs
      rw [← Real.rpow_one ‖f t x‖]
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  rw [he]
  calc
    _ ≤ (A * (1 + ‖x‖) ^ (-(N : ℝ))) * B ^ (r - 1) :=
      mul_le_mul (hu t ht x) (Real.rpow_le_rpow hnonneg (hv t ht x) (sub_nonneg.mpr hr))
        (by positivity) (by positivity)
    _ = _ := by ring

private lemma integrable_virial_majorant (C : ℝ) :
    Integrable (fun x : Space ↦ C * (1 + ‖x‖) ^ (-((vol).integrablePower : ℝ))) vol :=
  (Measure.integrable_pow_neg_integrablePower vol).const_mul C

private lemma UniformSpatialDecay.integrable {F : Type*} [NormedAddCommGroup F] {K : Set ℝ}
    {f : ℝ → Space → F} (hf : UniformSpatialDecay K f) {t : ℝ} (ht : t ∈ K)
    (hfm : AEStronglyMeasurable (f t) vol) : Integrable (f t) vol := by
  obtain ⟨C, _, h⟩ := hf (vol).integrablePower
  exact (integrable_virial_majorant C).mono' hfm (.of_forall (h t ht))

/-- Differentiate integrals of rapidly decaying families using one compact time interval. -/
private lemma hasDerivAt_integral_of_uniformSpatialDecay {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    {f g : ℝ → Space → F}
    (hf : ∀ s ∈ I, Continuous (f s)) (hg : Continuous (g t))
    (hAt : ∀ s ∈ I, ∀ x, HasDerivAt (fun τ ↦ f τ x) (g s x) s)
    (hdecay : ∀ K ⊆ I, IsCompact K → UniformSpatialDecay K f ∧ UniformSpatialDecay K g) :
    HasDerivAt (fun s ↦ ∫ x, f s x) (∫ x, g t x) t := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds ht)
  let K := closedBall t (δ / 2)
  have hKsub : K ⊆ I := (closedBall_subset_ball (half_lt_self hδ)).trans hsub
  obtain ⟨hdf, hdg⟩ := hdecay K hKsub (isCompact_closedBall _ _)
  obtain ⟨C, _, hC⟩ := hdg (vol).integrablePower
  let U := ball t (δ / 2)
  have hU : U ⊆ K := ball_subset_closedBall
  have hUn : U ∈ 𝓝 t := ball_mem_nhds _ (half_pos hδ)
  have hTK : t ∈ K := mem_closedBall_self (by positivity)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hUn
    (Filter.Eventually.mono hUn fun s hs ↦ (hf s (hKsub (hU hs))).aestronglyMeasurable)
    (hdf.integrable hTK (hf t ht).aestronglyMeasurable)
    hg.aestronglyMeasurable (.of_forall fun x s hs ↦ hC s (hU hs) x)
    (integrable_virial_majorant C) (.of_forall fun x s hs ↦ hAt s (hKsub (hU hs)) x)).2

local notation "Spacetime" => ℝ × Space
local notation "e" => euclideanUnitVector

/-- A space-time derivative restricted to one fixed direction. -/
private def virialDirection (u : ℝ → Space → ℂ) (v : Spacetime) (t : ℝ) (x : Space) : ℂ :=
  fderiv ℝ (fun z : Spacetime ↦ u z.1 z.2) (t, x) v

/-- The second space-time derivative in two fixed directions. -/
private def virialSecond (u : ℝ → Space → ℂ) (v w : Spacetime) (t : ℝ) (x : Space) : ℂ :=
  fderiv ℝ (fderiv ℝ (fun z : Spacetime ↦ u z.1 z.2)) (t, x) v w

private lemma hasDerivAt_virialTime {u : ℝ → Space → ℂ} {t : ℝ} {x : Space}
    (h : DifferentiableAt ℝ (fun z : Spacetime ↦ u z.1 z.2) (t, x)) :
    HasDerivAt (fun s ↦ u s x) (virialDirection u (1, 0) t x) t := by
  have hprod : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1, 0) : Spacetime) t :=
    HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
  exact h.hasFDerivAt.comp_hasDerivAt t hprod

private lemma virialDirection_spatial {u : ℝ → Space → ℂ} {t : ℝ} {x : Space}
    (h : DifferentiableAt ℝ (fun z : Spacetime ↦ u z.1 z.2) (t, x)) (v : Space) :
    fderiv ℝ (u t) x v = virialDirection u (0, v) t x := by
  have hprod := (hasFDerivAt_const (𝕜 := ℝ) (x := x) t).prodMk (hasFDerivAt_id x)
  have hh := h.hasFDerivAt.comp x hprod
  exact congrArg (fun L : Space →L[ℝ] ℂ ↦ L v) hh.fderiv

private lemma hasFDerivAt_virialDirection {u : ℝ → Space → ℂ} (v : Spacetime) {t : ℝ} {x : Space}
    (h : ContDiffAt ℝ 2 (fun z : Spacetime ↦ u z.1 z.2) (t, x)) :
    HasFDerivAt (fun z : Spacetime ↦ virialDirection u v z.1 z.2)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp
        (fderiv ℝ (fderiv ℝ (fun z : Spacetime ↦ u z.1 z.2)) (t, x))) (t, x) := by
  exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp (t, x)
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt

private lemma hasDerivAt_virialDirection {u : ℝ → Space → ℂ} (v : Spacetime) {t : ℝ} {x : Space}
    (h : ContDiffAt ℝ 2 (fun z : Spacetime ↦ u z.1 z.2) (t, x)) :
    HasDerivAt (fun s ↦ virialDirection u v s x) (virialSecond u (1, 0) v t x) t := by
  have hprod : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1, 0) : Spacetime) t :=
    HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
  exact (hasFDerivAt_virialDirection v h).comp_hasDerivAt t hprod

private lemma hasFDerivAt_virialDirection_spatial {u : ℝ → Space → ℂ} (v : Spacetime)
    {t : ℝ} {x : Space} (h : ContDiffAt ℝ 2 (fun z : Spacetime ↦ u z.1 z.2) (t, x)) :
    HasFDerivAt (virialDirection u v t)
      (((ContinuousLinearMap.apply ℝ ℂ v).comp
        (fderiv ℝ (fderiv ℝ (fun z : Spacetime ↦ u z.1 z.2)) (t, x))).comp (inr ℝ ℝ Space)) x := by
  have hprod := (hasFDerivAt_const (𝕜 := ℝ) (x := x) t).prodMk (hasFDerivAt_id x)
  exact (hasFDerivAt_virialDirection v h).comp x hprod

private lemma fderiv_virialDirection_spatial {u : ℝ → Space → ℂ} (v : Spacetime)
    {t : ℝ} {x : Space} (h : ContDiffAt ℝ 2 (fun z : Spacetime ↦ u z.1 z.2) (t, x)) (w : Space) :
    fderiv ℝ (virialDirection u v t) x w = virialSecond u (0, w) v t x :=
  congrArg (fun L : Space →L[ℝ] ℂ ↦ L w) (hasFDerivAt_virialDirection_spatial v h).fderiv

private lemma virialSecond_comm {u : ℝ → Space → ℂ} {t : ℝ} {x : Space}
    (h : ContDiffAt ℝ 2 (fun z : Spacetime ↦ u z.1 z.2) (t, x)) (v w : Spacetime) :
    virialSecond u v w t x = virialSecond u w v t x :=
  (h.isSymmSndFDerivAt (by simp)) v w

/-- A uniform norm decay estimate for the first derivative controls each fixed direction. -/
private lemma uniformSpatialDecay_virialDirection {K : Set ℝ} {u : ℝ → Space → ℂ} (v : Spacetime)
    (h : UniformSpatialDecay K (fun (t : ℝ) (x : Space) ↦
      fderiv ℝ (fun z : Spacetime ↦ u z.1 z.2) (t, x))) :
    UniformSpatialDecay K (virialDirection u v) := by
  intro N
  obtain ⟨C, hC, h⟩ := h N
  refine ⟨C * ‖v‖, by positivity, fun t ht x ↦ ?_⟩
  rw [virialDirection]
  exact ((fderiv ℝ (fun z : Spacetime ↦ u z.1 z.2) (t, x)).le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right (h t ht x) (norm_nonneg v)).trans_eq (by ring))

/-- A uniform norm decay estimate for the second derivative controls the mixed derivatives. -/
private lemma uniformSpatialDecay_virialSecond {K : Set ℝ} {u : ℝ → Space → ℂ} (v w : Spacetime)
    (h : UniformSpatialDecay K
      (fun (t : ℝ) (x : Space) ↦ fderiv ℝ (fderiv ℝ (fun z : Spacetime ↦ u z.1 z.2)) (t, x))) :
    UniformSpatialDecay K (virialSecond u v w) := by
  intro N
  obtain ⟨C, hC, h⟩ := h N
  refine ⟨C * ‖v‖ * ‖w‖, by positivity, fun t ht x ↦ ?_⟩
  let D := fderiv ℝ (fderiv ℝ (fun z : Spacetime ↦ u z.1 z.2)) (t, x)
  change ‖D v w‖ ≤ _
  calc
    _ ≤ ‖D v‖ * ‖w‖ := (D v).le_opNorm w
    _ ≤ (‖D‖ * ‖v‖) * ‖w‖ := mul_le_mul_of_nonneg_right (D.le_opNorm v) (norm_nonneg _)
    _ ≤ (C * (1 + ‖x‖) ^ (-(N : ℝ)) * ‖v‖) * ‖w‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h t ht x) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

local notation "joint" u => (fun z : Spacetime ↦ u (Prod.fst z) (Prod.snd z))

private lemma virial_contDiffAt {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : ContDiffOn ℝ 3 (joint u) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) (x : Space) :
    ContDiffAt ℝ 3 (joint u) (t, x) :=
  hu.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)

private lemma virial_continuous_direction {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : ContDiffOn ℝ 3 (joint u) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) (v : Spacetime) :
    Continuous (virialDirection u v t) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  exact (hasFDerivAt_virialDirection_spatial v
    ((virial_contDiffAt hI hu ht x).of_le (by norm_num))).continuousAt

private lemma virial_continuous_second {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : ContDiffOn ℝ 3 (joint u) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) (v w : Spacetime) :
    Continuous (virialSecond u v w t) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have h := virial_contDiffAt hI hu ht x
  have h₁ : ContDiffAt ℝ 2 (fderiv ℝ (joint u)) (t, x) := h.fderiv_right (by norm_num)
  have h₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ (joint u))) (t, x) :=
    h₁.fderiv_right (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ ℂ w).continuous.continuousAt.comp
    ((ContinuousLinearMap.apply ℝ (Spacetime →L[ℝ] ℂ) v).continuous.continuousAt.comp
      h₂.continuousAt))
    |>.comp (continuous_const.prodMk continuous_id).continuousAt

/-- The given estimates on the joint jet imply rapid decay in any prescribed directions. -/
private lemma virial_decay_of_jet {u : ℝ → Space → ℂ} {K : Set ℝ}
    (hdecay : ∀ N k : ℕ, k ≤ 3 → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ x : Space,
      ‖iteratedFDeriv ℝ k (joint u) (t, x)‖ ≤ C * (1 + ‖x‖) ^ (-(N : ℝ))) :
    UniformSpatialDecay K u ∧ (∀ v : Spacetime, UniformSpatialDecay K (virialDirection u v)) ∧
      ∀ v w : Spacetime, UniformSpatialDecay K (virialSecond u v w) := by
  refine ⟨?_, fun v ↦ uniformSpatialDecay_virialDirection v ?_,
    fun v w ↦ uniformSpatialDecay_virialSecond v w ?_⟩
  · intro N
    simpa only [norm_iteratedFDeriv_zero] using (hdecay N 0 (by norm_num))
  · intro N
    simpa only [norm_iteratedFDeriv_one] using (hdecay N 1 (by norm_num))
  · intro N
    simpa only [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] using
      (hdecay N 2 (by norm_num))

/-- The Euclidean Laplacian is the sum of the pure spatial derivatives of the joint Hessian. -/
private lemma virial_laplacian_eq {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : ContDiffOn ℝ 3 (joint u) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) (x : Space) :
    Laplacian.laplacian (u t) x = ∑ j : Fin d, virialSecond u (0, e j) (0, e j) t x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    EuclideanSpace.basisFun_apply]
  have heq : (fun y : Space ↦ fderiv ℝ (u t) y (e j)) = virialDirection u (0, e j) t :=
    funext fun y ↦ virialDirection_spatial
      ((virial_contDiffAt hI hu ht y).differentiableAt (by norm_num)) _
  have hd := (virial_contDiffAt hI hu ht x).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hd' : DifferentiableAt ℝ (fderiv ℝ (u t)) x := by
    have hs : ContDiffAt ℝ 2 (u t) x := by
      exact hd.comp x (contDiffAt_const.prodMk contDiffAt_id)
    exact (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  change fderiv ℝ (fderiv ℝ (u t)) x (e j) (e j) = _
  have he : fderiv ℝ (fun y : Space ↦ fderiv ℝ (u t) y (e j)) x (e j) =
      fderiv ℝ (fderiv ℝ (u t)) x (e j) (e j) := by
    have h := congrArg (fun L : Space →L[ℝ] ℂ ↦ L (e j))
      ((ContinuousLinearMap.apply ℝ ℂ (e j)).hasFDerivAt.comp x hd'.hasFDerivAt).fderiv
    simpa only [Function.comp_def, comp_apply, apply_apply] using h
  rw [← he, heq]
  exact fderiv_virialDirection_spatial _ hd _

private lemma virial_abs_coord_le (x : Space) (j : Fin d) : |x j| ≤ (1 + ‖x‖) ^ (1 : ℕ) := by
  rw [pow_one, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x j).trans (le_add_of_nonneg_left zero_le_one)

private lemma virial_abs_norm_sq_le (x : Space) : |‖x‖ ^ 2| ≤ (1 + ‖x‖) ^ (2 : ℕ) := by
  rw [abs_of_nonneg (sq_nonneg _)]
  gcongr
  exact le_add_of_nonneg_left zero_le_one

private lemma virial_hasLineDerivAt_coord (x : Space) (j k : Fin d) :
    HasLineDerivAt ℝ (fun y : Space ↦ y j) (if k = j then 1 else 0) x (e k) := by
  have heq : (fun y : Space ↦ y j) = (innerSL ℝ (e j) : Space → ℝ) := by
    funext y
    simp [euclideanUnitVector, EuclideanSpace.inner_single_left]
  rw [heq]
  simpa [euclideanUnitVector, EuclideanSpace.inner_single_left, eq_comm]
    using (innerSL ℝ (e j)).hasFDerivAt.hasLineDerivAt (v := e k) (x := x)

private lemma virial_hasLineDerivAt_norm_sq (x : Space) (j : Fin d) :
    HasLineDerivAt ℝ (fun y : Space ↦ ‖y‖ ^ 2) (2 * x j) x (e j) := by
  simpa [euclideanUnitVector, EuclideanSpace.inner_single_right] using
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.hasLineDerivAt (v := e j)

/-- Integrate a weighted inner product by parts in one spatial direction. -/
private lemma virial_integral_weighted_inner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {K : Set ℝ} {t : ℝ} (ht : t ∈ K)
    {f df g dg : ℝ → Space → F}
    (hf : UniformSpatialDecay K f) (hdf : UniformSpatialDecay K df)
    (hg : UniformSpatialDecay K g) (hdg : UniformSpatialDecay K dg)
    (cf : Continuous (f t)) (cdf : Continuous (df t))
    (cg : Continuous (g t)) (cdg : Continuous (dg t))
    (v : Space) (hfd : ∀ x, HasLineDerivAt ℝ (f t) (df t x) x v)
    (hgd : ∀ x, HasLineDerivAt ℝ (g t) (dg t x) x v)
    {w w' : Space → ℝ} (cw : Continuous w) (cw' : Continuous w')
    {k j : ℕ} (bw : ∀ x, |w x| ≤ (1 + ‖x‖) ^ k)
    (bw' : ∀ x, |w' x| ≤ (1 + ‖x‖) ^ j) (a : ℝ)
    (hwd : ∀ x, HasLineDerivAt ℝ w (a * w' x) x v) :
    (∫ x, w x * ⟪f t x, dg t x⟫_ℝ) =
      -(a * (∫ x, w' x * ⟪f t x, g t x⟫_ℝ) + ∫ x, w x * ⟪df t x, g t x⟫_ℝ) := by
  let B := innerSL ℝ (E := F)
  let F₀ := fun x ↦ w x • f t x
  let F₁ := fun x ↦ (a * w' x) • f t x + w x • df t x
  have h₀ : Integrable (fun x ↦ B (F₀ x) (g t x)) vol := by
    simpa only [F₀, B, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul] using
      ((hf.inner hg).weight k bw).integrable ht (cw.mul (cf.inner cg)).aestronglyMeasurable
  have h₁ : Integrable (fun x ↦ w' x * ⟪f t x, g t x⟫_ℝ) vol :=
    ((hf.inner hg).weight j bw').integrable ht (cw'.mul (cf.inner cg)).aestronglyMeasurable
  have h₂ : Integrable (fun x ↦ w x * ⟪df t x, g t x⟫_ℝ) vol :=
    ((hdf.inner hg).weight k bw).integrable ht (cw.mul (cdf.inner cg)).aestronglyMeasurable
  have h₃ : Integrable (fun x ↦ B (F₀ x) (dg t x)) vol := by
    simpa only [F₀, B, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul] using
      ((hf.inner hdg).weight k bw).integrable ht (cw.mul (cf.inner cdg)).aestronglyMeasurable
  have h₄ : Integrable (fun x ↦ B (F₁ x) (g t x)) vol := by
    refine ((h₁.const_mul a).add h₂).congr (.of_forall fun x ↦ ?_)
    change a * (w' x * ⟪f t x, g t x⟫_ℝ) + w x * ⟪df t x, g t x⟫_ℝ =
      ⟪F₁ x, g t x⟫_ℝ
    simp only [F₁, inner_add_left, real_inner_smul_left, mul_assoc]
  have hd (x : Space) : HasLineDerivAt ℝ F₀ (F₁ x) x v := by
    change HasDerivAt (fun s : ℝ ↦ w (x + s • v) • f t (x + s • v)) (F₁ x) 0
    have hwx : HasDerivAt (fun s : ℝ ↦ w (x + s • v)) (a * w' x) 0 := hwd x
    have hfx : HasDerivAt (fun s : ℝ ↦ f t (x + s • v)) (df t x) 0 := hfd x
    have h := hwx.smul hfx
    change HasDerivAt (fun s : ℝ ↦ w (x + s • v) • f t (x + s • v))
      (w (x + (0 : ℝ) • v) • df t x + (a * w' x) • f t (x + (0 : ℝ) • v)) 0 at h
    simpa only [F₁, zero_smul, add_zero, add_comm] using h
  have he := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable h₄ h₃ h₀
    (fun x _ ↦ hd x) (fun x _ ↦ hgd x)
  change (∫ x, ⟪F₀ x, dg t x⟫_ℝ) = -∫ x, ⟪F₁ x, g t x⟫_ℝ at he
  simp only [F₀, F₁, inner_add_left, real_inner_smul_left, mul_assoc] at he
  rw [integral_add (h₁.const_mul a) h₂, integral_const_mul] at he
  exact he

/-- The integral of a directional derivative weighted by its coordinate is minus the original
integral. -/
private lemma virial_integral_coordinate_deriv {K : Set ℝ} {t : ℝ} (ht : t ∈ K)
    {f df : ℝ → Space → ℝ} (hf : UniformSpatialDecay K f) (hdf : UniformSpatialDecay K df)
    (cf : Continuous (f t)) (cdf : Continuous (df t)) (j : Fin d)
    (hderiv : ∀ x, HasLineDerivAt ℝ (f t) (df t x) x (e j)) :
    (∫ x, x j * df t x) = -∫ x, f t x := by
  have ccoord : Continuous (fun x : Space ↦ x j) := PiLp.continuous_apply 2 _ j
  have h₀ : Integrable (fun x ↦ x j * f t x) vol :=
    (hf.weight 1 (fun x ↦ virial_abs_coord_le x j)).integrable ht
      (ccoord.mul cf).aestronglyMeasurable
  have h₁ : Integrable (fun x ↦ x j * df t x) vol :=
    (hdf.weight 1 (fun x ↦ virial_abs_coord_le x j)).integrable ht
      (ccoord.mul cdf).aestronglyMeasurable
  have h₂ : Integrable (fun x ↦ (1 : ℝ) * f t x) vol := by
    simpa only [one_mul] using hf.integrable ht cf.aestronglyMeasurable
  have he := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (B := mul ℝ ℝ)
    h₂ h₁ h₀ (fun x _ ↦ by simpa using virial_hasLineDerivAt_coord x j j) (fun x _ ↦ hderiv x)
  change (∫ x : Space, x j * df t x) = -∫ x, (1 : ℝ) * f t x at he
  simpa only [one_mul] using he

private abbrev spacetimeSmooth (I : Set ℝ) (u : ℝ → Space → ℂ) : Prop :=
  ContDiffOn ℝ 3 (joint u) (I ×ˢ univ)

/-- Spatial decay of the joint derivatives, locally uniform in time. -/
private def VirialJetDecay (I : Set ℝ) (u : ℝ → Space → ℂ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → K ⊆ I → ∀ N k : ℕ, k ≤ 3 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ x : Space,
      ‖iteratedFDeriv ℝ k (joint u) (t, x)‖ ≤ C * (1 + ‖x‖) ^ (-(N : ℝ))

private lemma virial_decay_at_time {I : Set ℝ} {u : ℝ → Space → ℂ}
    (hdecay : VirialJetDecay I u) {t : ℝ} (ht : t ∈ I) :
    UniformSpatialDecay {t} u ∧
      (∀ v, UniformSpatialDecay {t} (virialDirection u v)) ∧
      (∀ v w, UniformSpatialDecay {t} (virialSecond u v w)) :=
  virial_decay_of_jet (hdecay {t} isCompact_singleton (singleton_subset_iff.mpr ht))

private lemma virial_contDiffAt_slice {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : spacetimeSmooth I u) {t : ℝ} (ht : t ∈ I) (x : Space) :
    ContDiffAt ℝ 3 (u t) x :=
  (virial_contDiffAt hI hu ht x).comp x (contDiffAt_const.prodMk contDiffAt_id)

private lemma virial_continuous_slice {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : spacetimeSmooth I u) {t : ℝ} (ht : t ∈ I) : Continuous (u t) :=
  continuous_iff_continuousAt.mpr fun x ↦ (virial_contDiffAt_slice hI hu ht x).continuousAt

private lemma virial_hasLineDerivAt_slice {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : spacetimeSmooth I u) {t : ℝ} (ht : t ∈ I) (x v : Space) :
    HasLineDerivAt ℝ (u t) (virialDirection u (0, v) t x) x v := by
  rw [← virialDirection_spatial
    ((virial_contDiffAt hI hu ht x).differentiableAt (by norm_num))]
  exact ((virial_contDiffAt_slice hI hu ht x).differentiableAt (by norm_num)).hasFDerivAt
    |>.hasLineDerivAt v

private lemma virial_hasLineDerivAt_direction {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : spacetimeSmooth I u) {t : ℝ} (ht : t ∈ I) (a : Spacetime) (x v : Space) :
    HasLineDerivAt ℝ (virialDirection u a t) (virialSecond u (0, v) a t x) x v :=
  (hasFDerivAt_virialDirection_spatial a
    ((virial_contDiffAt hI hu ht x).of_le (by norm_num))).hasLineDerivAt v

/-- Multiplication by the imaginary unit as a real-linear map. -/
private def virialImaginaryUnit : ℂ →L[ℝ] ℂ := lsmul ℝ ℂ Complex.I

private lemma virialImaginaryUnit_apply (z : ℂ) : virialImaginaryUnit z = Complex.I * z := rfl

private lemma virialImaginaryUnit_inner (z w : ℂ) :
    ⟪virialImaginaryUnit z, w⟫_ℝ = -⟪z, virialImaginaryUnit w⟫_ℝ := by
  change Complex.re (w * conj (Complex.I * z)) = -Complex.re (Complex.I * w * conj z)
  have he : w * conj (Complex.I * z) = -(Complex.I * w * conj z) := by
    rw [map_mul, Complex.conj_I]
    ring
  rw [he, Complex.neg_re]

private lemma virialImaginaryUnit_sq (z : ℂ) :
    virialImaginaryUnit (virialImaginaryUnit z) = -z := by
  rw [virialImaginaryUnit_apply, virialImaginaryUnit_apply, ← mul_assoc, Complex.I_mul_I,
    neg_one_mul]

private lemma virialImaginaryUnit_inner_self (z : ℂ) : ⟪z, virialImaginaryUnit z⟫_ℝ = 0 := by
  exact real_inner_I_smul_self ℂ z

private lemma virialImaginaryUnit_inner_self_left (z : ℂ) :
    ⟪virialImaginaryUnit z, z⟫_ℝ = 0 := by
  rw [virialImaginaryUnit_inner, virialImaginaryUnit_inner_self, neg_zero]

/-- Differentiate the variance under the integral. -/
private lemma hasDerivAt_virialVariance {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : spacetimeSmooth I u) (hdecay : VirialJetDecay I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∫ x : Space, ‖x‖ ^ 2 * ‖u s x‖ ^ 2)
      (∫ x : Space, ‖x‖ ^ 2 * (2 * ⟪u t x, virialDirection u (1, 0) t x⟫_ℝ)) t := by
  refine hasDerivAt_integral_of_uniformSpatialDecay (F := ℝ) (d := d) hI ht
    (f := fun s x ↦ ‖x‖ ^ 2 * ‖u s x‖ ^ 2)
    (g := fun s x ↦ ‖x‖ ^ 2 * (2 * ⟪u s x, virialDirection u (1, 0) s x⟫_ℝ)) ?_ ?_ ?_ ?_
  · intro s hs
    have h := virial_continuous_slice hI hu hs
    fun_prop
  · have hs := virial_continuous_slice hI hu ht
    have hd := virial_continuous_direction hI hu ht (1, 0)
    exact (continuous_norm.pow 2).mul (continuous_const.mul (hs.inner hd))
  · intro s hs x
    have hd := hasDerivAt_virialTime ((virial_contDiffAt hI hu hs x).differentiableAt (by norm_num))
    exact hd.norm_sq.const_mul _
  · intro K hKI hK
    obtain ⟨h₀, h₁, _⟩ := virial_decay_of_jet (hdecay K hK hKI)
    constructor
    · simpa only [smul_eq_mul, Real.rpow_two] using
        (h₀.norm_rpow (r := 2) (by norm_num)).weight 2 virial_abs_norm_sq_le
    · exact (((h₀.inner (h₁ (1, 0))).smul 2).weight 2 virial_abs_norm_sq_le)

/-- The contribution of one coordinate to the virial momentum. -/
private def virialMomentum (u : ℝ → Space → ℂ) (j : Fin d) (t : ℝ) : ℝ :=
  ∫ x : Space, x j * ⟪virialImaginaryUnit (u t x), virialDirection u (0, e j) t x⟫_ℝ

/-- Differentiate one coordinate of the virial momentum. -/
private lemma hasDerivAt_virialMomentum {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : spacetimeSmooth I u) (hdecay : VirialJetDecay I u) {t : ℝ} (ht : t ∈ I) (j : Fin d) :
    HasDerivAt (virialMomentum u j)
      (∫ x : Space, x j * (⟪virialImaginaryUnit (u t x),
        virialSecond u (1, 0) (0, e j) t x⟫_ℝ +
        ⟪virialImaginaryUnit (virialDirection u (1, 0) t x),
          virialDirection u (0, e j) t x⟫_ℝ)) t := by
  have hcoord : Continuous (fun x : Space ↦ x j) := PiLp.continuous_apply 2 _ j
  refine hasDerivAt_integral_of_uniformSpatialDecay (F := ℝ) (d := d) hI ht
    (f := fun s x ↦ x j * ⟪virialImaginaryUnit (u s x), virialDirection u (0, e j) s x⟫_ℝ)
    (g := fun s x ↦ x j * (⟪virialImaginaryUnit (u s x), virialSecond u (1, 0) (0, e j) s x⟫_ℝ +
      ⟪virialImaginaryUnit (virialDirection u (1, 0) s x),
        virialDirection u (0, e j) s x⟫_ℝ)) ?_ ?_ ?_ ?_
  · intro s hs
    exact hcoord.mul ((virialImaginaryUnit.continuous.comp (virial_continuous_slice hI hu hs)).inner
      (virial_continuous_direction hI hu hs (0, e j)))
  · have hc := virial_continuous_slice hI hu ht
    have h₁ := virial_continuous_direction hI hu ht (1, 0)
    have hj := virial_continuous_direction hI hu ht (0, e j)
    have h₂ := virial_continuous_second hI hu ht (1, 0) (0, e j)
    exact hcoord.mul (((virialImaginaryUnit.continuous.comp hc).inner h₂).add
      ((virialImaginaryUnit.continuous.comp h₁).inner hj))
  · intro s hs x
    have hC := virial_contDiffAt hI hu hs x
    have h₁ := hasDerivAt_virialTime (hC.differentiableAt (by norm_num))
    have h₂ := hasDerivAt_virialDirection (0, e j) (hC.of_le (by norm_num))
    have hI₁ := virialImaginaryUnit.hasFDerivAt.comp_hasDerivAt s h₁
    exact (HasDerivAt.inner ℝ hI₁ h₂).const_mul _
  · intro K hKI hK
    obtain ⟨h₀, h₁, h₂⟩ := virial_decay_of_jet (hdecay K hK hKI)
    have hc := h₀.clm virialImaginaryUnit
    have hDt := (h₁ (1, 0)).clm virialImaginaryUnit
    refine ⟨(hc.inner (h₁ _)).weight 1 (fun x ↦ virial_abs_coord_le x j), ?_⟩
    exact ((hc.inner (h₂ _ _)).add (hDt.inner (h₁ _))).weight 1
      (fun x ↦ virial_abs_coord_le x j)

/-- The spatial Laplacian expressed through the joint Hessian. -/
private def virialLaplacian (u : ℝ → Space → ℂ) (t : ℝ) (x : Space) : ℂ :=
  ∑ j : Fin d, virialSecond u (0, e j) (0, e j) t x

/-- The focusing nonlinearity. -/
private def virialNonlinearity (p : ℝ) (u : ℝ → Space → ℂ) (t : ℝ) (x : Space) : ℂ :=
  ‖u t x‖ ^ (p - 1) • u t x

private lemma virial_timeEq {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : spacetimeSmooth I u) {p : ℝ} (hNLS : IsClassicalFocusingNLS p u I)
    {t : ℝ} (ht : t ∈ I) (x : Space) :
    virialDirection u (1, 0) t x =
      virialImaginaryUnit (virialLaplacian u t x + virialNonlinearity p u t x) := by
  have hd := (hasDerivAt_virialTime
    ((virial_contDiffAt hI hu ht x).differentiableAt (by norm_num))).deriv
  have h := hNLS t ht x
  rw [hd, virial_laplacian_eq hI hu ht] at h
  have he : Complex.I * virialDirection u (1, 0) t x =
      -(virialLaplacian u t x + virialNonlinearity p u t x) := by
    rw [eq_neg_iff_add_eq_zero]
    rw [← add_assoc, show Complex.I * virialDirection u (1, 0) t x + virialLaplacian u t x =
      -(virialNonlinearity p u t x) by simpa only [virialLaplacian, virialNonlinearity,
        neg_smul] using h, neg_add_cancel]
  rw [virialImaginaryUnit_apply, ← neg_neg (virialLaplacian u t x + virialNonlinearity p u t x),
    ← he, mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]

private lemma virial_norm_sq_kinetic_integrable {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : spacetimeSmooth I u) (hdecay : VirialJetDecay I u) {t : ℝ} (ht : t ∈ I) (j : Fin d) :
    Integrable (fun x ↦ ‖virialDirection u (0, e j) t x‖ ^ 2) vol := by
  obtain ⟨_, h₁, _⟩ := virial_decay_at_time hdecay ht
  have hc : Continuous (fun x ↦ ‖virialDirection u (0, e j) t x‖ ^ (2 : ℝ)) :=
    (virial_continuous_direction hI hu ht (0, e j)).norm.rpow_const (fun _ ↦ Or.inr (by norm_num))
  simpa only [Real.rpow_two] using
    ((h₁ (0, e j)).norm_rpow (r := 2) (by norm_num)).integrable (mem_singleton t)
      hc.aestronglyMeasurable

/-- The weighted inner product of `iu` with a pure second derivative is minus twice
the corresponding momentum. -/
private lemma virial_kinetic_variance {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : spacetimeSmooth I u) (hdecay : VirialJetDecay I u) {t : ℝ} (ht : t ∈ I) (j : Fin d) :
    (∫ x, ‖x‖ ^ 2 * ⟪virialImaginaryUnit (u t x),
      virialSecond u (0, e j) (0, e j) t x⟫_ℝ) = -2 * virialMomentum u j t := by
  obtain ⟨h₀, h₁, h₂⟩ := virial_decay_at_time hdecay ht
  have hc := virial_continuous_slice hI hu ht
  have cj := virial_continuous_direction hI hu ht (0, e j)
  have cd := virial_continuous_second hI hu ht (0, e j) (0, e j)
  have hf (x : Space) : HasLineDerivAt ℝ (fun y ↦ virialImaginaryUnit (u t y))
      (virialImaginaryUnit (virialDirection u (0, e j) t x)) x (e j) := by
    change HasDerivAt (fun s : ℝ ↦ virialImaginaryUnit (u t (x + s • e j))) _ 0
    exact virialImaginaryUnit.hasFDerivAt.comp_hasDerivAt 0
      (virial_hasLineDerivAt_slice hI hu ht x (e j))
  have h := virial_integral_weighted_inner (mem_singleton t)
    (h₀.clm virialImaginaryUnit) ((h₁ (0, e j)).clm virialImaginaryUnit) (h₁ _) (h₂ _ _)
    (virialImaginaryUnit.continuous.comp hc) (virialImaginaryUnit.continuous.comp cj) cj cd
    (e j) hf (fun x ↦ virial_hasLineDerivAt_direction hI hu ht (0, e j) x (e j))
    (w := fun x ↦ ‖x‖ ^ 2) (show Continuous (fun x : Space ↦ ‖x‖ ^ 2) from continuous_norm.pow 2)
    (PiLp.continuous_apply 2 _ j)
    virial_abs_norm_sq_le (fun x ↦ virial_abs_coord_le x j) 2
    (fun x ↦ virial_hasLineDerivAt_norm_sq x j)
  simpa only [virialMomentum, virialImaginaryUnit_inner_self_left, mul_zero, integral_zero,
    add_zero, neg_mul] using h

/-- The variance derivative equals four times the virial momentum. -/
private lemma deriv_virialVariance {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : spacetimeSmooth I u) (hdecay : VirialJetDecay I u)
    {p : ℝ} (hNLS : IsClassicalFocusingNLS p u I) {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ ∫ x : Space, ‖x‖ ^ 2 * ‖u s x‖ ^ 2) t =
      4 * ∑ j : Fin d, virialMomentum u j t := by
  rw [(hasDerivAt_virialVariance hI hu hdecay ht).deriv]
  have hpoint (x : Space) :
      ‖x‖ ^ 2 * (2 * ⟪u t x, virialDirection u (1, 0) t x⟫_ℝ) =
        -(2 : ℝ) * ∑ j : Fin d, ‖x‖ ^ 2 *
          ⟪virialImaginaryUnit (u t x), virialSecond u (0, e j) (0, e j) t x⟫_ℝ := by
    rw [virial_timeEq hI hu hNLS ht, ← neg_eq_iff_eq_neg.mpr (virialImaginaryUnit_inner _ _),
      inner_add_right, virialNonlinearity, real_inner_smul_right,
      virialImaginaryUnit_inner_self_left, mul_zero, add_zero, virialLaplacian,
      inner_sum, ← Finset.mul_sum]
    ring
  obtain ⟨h₀, _, h₂⟩ := virial_decay_at_time hdecay ht
  have hInt (j : Fin d) : Integrable (fun x ↦ ‖x‖ ^ 2 * ⟪virialImaginaryUnit (u t x),
      virialSecond u (0, e j) (0, e j) t x⟫_ℝ) vol :=
    (((h₀.clm virialImaginaryUnit).inner (h₂ _ _)).weight 2 virial_abs_norm_sq_le).integrable
      (mem_singleton t) ((continuous_norm.pow 2).mul
        ((virialImaginaryUnit.continuous.comp (virial_continuous_slice hI hu ht)).inner
          (virial_continuous_second hI hu ht _ _))).aestronglyMeasurable
  simp_rw [hpoint]
  rw [integral_const_mul, integral_finsetSum _ (fun j _ ↦ hInt j)]
  simp_rw [virial_kinetic_variance hI hu hdecay ht, ← Finset.mul_sum]
  ring

private def virialKinetic (u : ℝ → Space → ℂ) (j : Fin d) (t : ℝ) : ℝ :=
  ∫ x, ‖virialDirection u (0, e j) t x‖ ^ 2

/-- Integration by parts with unit weight identifies the pure second derivative pairing. -/
private lemma virial_integral_inner_pureSecond {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : spacetimeSmooth I u) (hdecay : VirialJetDecay I u) {t : ℝ} (ht : t ∈ I) (k : Fin d) :
    (∫ x, ⟪u t x, virialSecond u (0, e k) (0, e k) t x⟫_ℝ) = -virialKinetic u k t := by
  obtain ⟨h₀, h₁, h₂⟩ := virial_decay_at_time hdecay ht
  have h := virial_integral_weighted_inner (mem_singleton t) h₀ (h₁ _) (h₁ _) (h₂ _ _)
    (virial_continuous_slice hI hu ht)
    (virial_continuous_direction hI hu ht (0, e k))
    (virial_continuous_direction hI hu ht (0, e k))
    (virial_continuous_second hI hu ht (0, e k) (0, e k))
    (e k) (fun x ↦ virial_hasLineDerivAt_slice hI hu ht x (e k))
    (fun x ↦ virial_hasLineDerivAt_direction hI hu ht (0, e k) x (e k))
    (w := fun _ ↦ 1) (w' := fun _ ↦ 0) continuous_const continuous_const
    (k := 0) (j := 0) (fun _ ↦ by simp) (fun _ ↦ by simp) 0 (fun x ↦ by
      change HasDerivAt (fun _ : ℝ ↦ 1) (0 * 0 : ℝ) 0
      simpa only [zero_mul] using hasDerivAt_const (0 : ℝ) (1 : ℝ))
  simpa only [one_mul, zero_mul, zero_add, real_inner_self_eq_norm_sq, virialKinetic] using h

/-- A derivative of the kinetic density, weighted by its coordinate, integrates to minus half
the total kinetic energy. -/
private lemma virial_integral_mixedSecond {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : spacetimeSmooth I u) (hdecay : VirialJetDecay I u) {t : ℝ} (ht : t ∈ I) (j k : Fin d) :
    (∫ x : Space, x j * ⟪virialSecond u (0, e j) (0, e k) t x,
      virialDirection u (0, e k) t x⟫_ℝ) = -(1 / 2) * virialKinetic u k t := by
  obtain ⟨_, h₁, h₂⟩ := virial_decay_at_time hdecay ht
  let f := fun t' x ↦ ‖virialDirection u (0, e k) t' x‖ ^ 2
  let df := fun t' x ↦
    2 * ⟪virialSecond u (0, e j) (0, e k) t' x, virialDirection u (0, e k) t' x⟫_ℝ
  have hf : UniformSpatialDecay ({t} : Set ℝ) f := by
    simpa only [f, Real.rpow_two] using (h₁ (0, e k)).norm_rpow (r := 2) (by norm_num)
  have hc := virial_continuous_direction hI hu ht (0, e k)
  have hc' := virial_continuous_second hI hu ht (0, e j) (0, e k)
  have hd (x : Space) : HasLineDerivAt ℝ (f t) (df t x) x (e j) := by
    have h : HasDerivAt _ _ (0 : ℝ) := virial_hasLineDerivAt_direction hI hu ht (0, e k) x (e j)
    change HasDerivAt (fun s : ℝ ↦ f t (x + s • e j)) (df t x) 0
    simpa only [f, df, zero_smul, add_zero,
      real_inner_comm (virialDirection u (0, e k) t x)] using h.norm_sq
  have h := virial_integral_coordinate_deriv (mem_singleton t) hf
    (((h₂ (0, e j) (0, e k)).inner (h₁ _)).smul 2)
    (hc.norm.pow 2) (continuous_const.mul (hc'.inner hc)) j hd
  change (∫ x : Space, x j * df t x) = -∫ x, f t x at h
  dsimp only [df, f] at h
  simp_rw [show ∀ x a : ℝ, x * (2 * a) = 2 * (x * a) from fun x a ↦ by ring] at h
  rw [integral_const_mul] at h
  unfold virialKinetic
  linarith

/-- The diagonal term of weighted integration by parts is present only for the chosen coordinate. -/
private lemma virial_integral_coord_pureSecond {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : spacetimeSmooth I u) (hdecay : VirialJetDecay I u) {t : ℝ} (ht : t ∈ I) (j k : Fin d) :
    (∫ x : Space, x j * ⟪virialSecond u (0, e k) (0, e k) t x,
      virialDirection u (0, e j) t x⟫_ℝ) =
      (1 / 2) * virialKinetic u k t - (if k = j then virialKinetic u k t else 0) := by
  classical
  obtain ⟨_, h₁, h₂⟩ := virial_decay_at_time hdecay ht
  have h := virial_integral_weighted_inner (mem_singleton t) (h₁ (0, e j)) (h₂ (0, e k) (0, e j))
    (h₁ (0, e k)) (h₂ (0, e k) (0, e k)) (virial_continuous_direction hI hu ht (0, e j))
    (virial_continuous_second hI hu ht (0, e k) (0, e j))
    (virial_continuous_direction hI hu ht (0, e k))
    (virial_continuous_second hI hu ht (0, e k) (0, e k))
    (e k) (fun x ↦ virial_hasLineDerivAt_direction hI hu ht (0, e j) x (e k))
    (fun x ↦ virial_hasLineDerivAt_direction hI hu ht (0, e k) x (e k))
    (w := fun x ↦ x j) (w' := fun _ ↦ if k = j then 1 else 0) (PiLp.continuous_apply 2 _ j)
    continuous_const (fun x ↦ virial_abs_coord_le x j) (j := 0)
    (fun _ ↦ by split <;> simp) 1 (fun x ↦ by simpa using virial_hasLineDerivAt_coord x j k)
  have hswap (x : Space) := virialSecond_comm
    ((virial_contDiffAt hI hu ht x).of_le (by norm_num)) (0, e k) (0, e j)
  simp_rw [hswap] at h
  rw [one_mul, virial_integral_mixedSecond hI hu hdecay ht j k] at h
  simp_rw [show ∀ x : Space, ⟪virialSecond u (0, e k) (0, e k) t x,
      virialDirection u (0, e j) t x⟫_ℝ = ⟪virialDirection u (0, e j) t x,
        virialSecond u (0, e k) (0, e k) t x⟫_ℝ from fun _ ↦ real_inner_comm _ _]
  rw [h]
  split_ifs with hj
  · subst j
    simp [virialKinetic]
    ring
  · simp

private lemma UniformSpatialDecay.norm_rpow_smul {F G : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set ℝ}
    {f : ℝ → Space → F} {g : ℝ → Space → G}
    (hf : UniformSpatialDecay K f) (hg : UniformSpatialDecay K g) {a : ℝ} (ha : 0 ≤ a) :
    UniformSpatialDecay K (fun t x ↦ ‖f t x‖ ^ a • g t x) := by
  intro N
  obtain ⟨A, hA, hf⟩ := hf 0
  simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at hf
  obtain ⟨C, hC, hg⟩ := hg N
  refine ⟨A ^ a * C, by positivity, fun t ht x ↦ ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_assoc]
  exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hf t ht x) ha) (hg t ht x)
    (norm_nonneg _) (Real.rpow_nonneg hA _)

private lemma virial_nonlinearity_continuous {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : spacetimeSmooth I u) {p : ℝ} (hp : 1 < p) {t : ℝ} (ht : t ∈ I) :
    Continuous (virialNonlinearity p u t) := by
  have hc := virial_continuous_slice hI hu ht
  exact (hc.norm.rpow_const (fun _ ↦ Or.inr (sub_nonneg.mpr hp.le))).smul hc

private lemma virial_inner_nonlinearity {p : ℝ} (hp : 1 < p) (z : ℂ) :
    ⟪z, ‖z‖ ^ (p - 1) • z⟫_ℝ = ‖z‖ ^ (p + 1) := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  rcases eq_or_ne z 0 with rfl | hz
  · rw [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero,
      Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hz)]
  congr 1
  norm_num
  ring

/-- The nonlinearity contributes a radial derivative of the potential energy density. -/
private lemma virial_integral_coord_nonlinearity {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : spacetimeSmooth I u) (hdecay : VirialJetDecay I u) {p : ℝ} (hp : 1 < p)
    {t : ℝ} (ht : t ∈ I) (j : Fin d) :
    (∫ x : Space, x j * ⟪virialNonlinearity p u t x, virialDirection u (0, e j) t x⟫_ℝ) =
      -(p + 1)⁻¹ * ∫ x, ‖u t x‖ ^ (p + 1) := by
  obtain ⟨h₀, h₁, _⟩ := virial_decay_at_time hdecay ht
  have hc := virial_continuous_slice hI hu ht
  have hpower : 1 < p + 1 := by linarith
  have hD (x : Space) : HasLineDerivAt ℝ (fun y ↦ ‖u t y‖ ^ (p + 1))
      ((p + 1) * ⟪virialNonlinearity p u t x, virialDirection u (0, e j) t x⟫_ℝ) x (e j) := by
    have hu' : HasDerivAt _ _ (0 : ℝ) := virial_hasLineDerivAt_slice hI hu ht x (e j)
    have h := (hasFDerivAt_norm_rpow (u t x) hpower).comp_hasDerivAt_of_eq 0 hu'
      (by simp only [zero_smul, add_zero])
    change HasDerivAt (fun s : ℝ ↦ ‖u t (x + s • e j)‖ ^ (p + 1)) _ 0
    simpa only [Function.comp_def, virialNonlinearity, smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_smul_left, mul_assoc, show p + 1 - 2 = p - 1 by ring] using h
  have hg := (h₀.norm_rpow_smul h₀ (sub_nonneg.mpr hp.le)).inner (h₁ (0, e j))
  have hg' : Continuous (fun x : Space ↦
      ⟪virialNonlinearity p u t x, virialDirection u (0, e j) t x⟫_ℝ) :=
    (virial_nonlinearity_continuous hI hu hp ht).inner
    (virial_continuous_direction hI hu ht (0, e j))
  have h := virial_integral_coordinate_deriv (mem_singleton t) (h₀.norm_rpow hpower.le)
    (hg.smul (p + 1)) (hc.norm.rpow_const (fun _ ↦ Or.inr (by positivity)))
    (continuous_const.mul hg') j hD
  change (∫ x : Space, x j * ((p + 1) *
    ⟪virialNonlinearity p u t x, virialDirection u (0, e j) t x⟫_ℝ)) =
    -∫ x, ‖u t x‖ ^ (p + 1) at h
  simp_rw [show ∀ x a : ℝ, x * ((p + 1) * a) = (p + 1) * (x * a) from fun x a ↦ by ring] at h
  rw [integral_const_mul] at h
  calc
    _ = -(∫ x, ‖u t x‖ ^ (p + 1)) / (p + 1) :=
      (eq_div_iff (by positivity : p + 1 ≠ 0)).mpr (by rw [mul_comm]; exact h)
    _ = _ := by ring

private lemma UniformSpatialDecay.finsetSum {F : Type*} [NormedAddCommGroup F] {ι : Type*}
    (s : Finset ι) {K : Set ℝ} {f : ι → ℝ → Space → F}
    (hf : ∀ i ∈ s, UniformSpatialDecay K (f i)) :
    UniformSpatialDecay K (fun t x ↦ ∑ i ∈ s, f i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro N
      exact ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩
  | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma virialImaginaryUnit_antisymmetric (z w : ℂ) :
    ⟪virialImaginaryUnit z, w⟫_ℝ = -⟪virialImaginaryUnit w, z⟫_ℝ := by
  rw [virialImaginaryUnit_inner, real_inner_comm z (virialImaginaryUnit w)]

private lemma virialImaginaryUnit_inner_map_map (z w : ℂ) :
    ⟪virialImaginaryUnit z, virialImaginaryUnit w⟫_ℝ = ⟪z, w⟫_ℝ := by
  rw [virialImaginaryUnit_inner, virialImaginaryUnit_sq, inner_neg_right, neg_neg]

/-- Move a spatial derivative off the mixed time-space derivative in the momentum. -/
private lemma virial_integral_mixedTime {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : spacetimeSmooth I u) (hdecay : VirialJetDecay I u) {t : ℝ} (ht : t ∈ I) (j : Fin d) :
    (∫ x : Space, x j * ⟪virialImaginaryUnit (u t x), virialSecond u (1, 0) (0, e j) t x⟫_ℝ) =
      -(∫ x, ⟪virialImaginaryUnit (u t x), virialDirection u (1, 0) t x⟫_ℝ) +
        ∫ x : Space, x j * ⟪virialImaginaryUnit (virialDirection u (1, 0) t x),
          virialDirection u (0, e j) t x⟫_ℝ := by
  obtain ⟨h₀, h₁, h₂⟩ := virial_decay_at_time hdecay ht
  have hc := virial_continuous_slice hI hu ht
  have ct := virial_continuous_direction hI hu ht (1, 0)
  have cj := virial_continuous_direction hI hu ht (0, e j)
  have cd := virial_continuous_second hI hu ht (0, e j) (1, 0)
  have hf (x : Space) : HasLineDerivAt ℝ (fun y ↦ virialImaginaryUnit (u t y))
      (virialImaginaryUnit (virialDirection u (0, e j) t x)) x (e j) := by
    change HasDerivAt (fun s : ℝ ↦ virialImaginaryUnit (u t (x + s • e j))) _ 0
    exact virialImaginaryUnit.hasFDerivAt.comp_hasDerivAt 0
      (virial_hasLineDerivAt_slice hI hu ht x (e j))
  have h := virial_integral_weighted_inner (mem_singleton t) (h₀.clm virialImaginaryUnit)
    ((h₁ (0, e j)).clm virialImaginaryUnit) (h₁ _) (h₂ _ _)
    (virialImaginaryUnit.continuous.comp hc) (virialImaginaryUnit.continuous.comp cj) ct cd
    (e j) hf (fun x ↦ virial_hasLineDerivAt_direction hI hu ht (1, 0) x (e j))
    (PiLp.continuous_apply 2 _ j) (w' := fun _ ↦ 1) continuous_const
    (fun x ↦ virial_abs_coord_le x j) (j := 0) (fun _ ↦ by simp) 1
    (fun x ↦ by simpa using virial_hasLineDerivAt_coord x j j)
  have hswap (x : Space) :
      virialSecond u (0, e j) (1, 0) t x = virialSecond u (1, 0) (0, e j) t x :=
    virialSecond_comm ((virial_contDiffAt hI hu ht x).of_le (by norm_num)) _ _
  simp_rw [hswap, one_mul] at h
  rw [neg_add] at h
  have hskew (x : Space) := virialImaginaryUnit_antisymmetric
    (virialDirection u (0, e j) t x) (virialDirection u (1, 0) t x)
  simpa only [hskew, mul_neg, integral_neg, neg_neg] using h

/-- The derivative of one momentum coordinate after moving the mixed spatial derivative
and substituting the evolution equation. -/
private lemma deriv_virialMomentum_eq {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : spacetimeSmooth I u) (hdecay : VirialJetDecay I u)
    {p : ℝ} (hNLS : IsClassicalFocusingNLS p u I) {t : ℝ} (ht : t ∈ I) (j : Fin d) :
    deriv (virialMomentum u j) t =
      -(∫ x : Space, ⟪u t x, virialLaplacian u t x + virialNonlinearity p u t x⟫_ℝ) -
        2 * ∫ x : Space, x j * ⟪virialLaplacian u t x + virialNonlinearity p u t x,
          virialDirection u (0, e j) t x⟫_ℝ := by
  rw [(hasDerivAt_virialMomentum hI hu hdecay ht j).deriv]
  obtain ⟨h₀, h₁, h₂⟩ := virial_decay_at_time hdecay ht
  have hc := virial_continuous_slice hI hu ht
  have ct := virial_continuous_direction hI hu ht (1, 0)
  have cj := virial_continuous_direction hI hu ht (0, e j)
  have cd := virial_continuous_second hI hu ht (1, 0) (0, e j)
  have cj' : Continuous (fun x : Space ↦ x j) := PiLp.continuous_apply 2 _ j
  have hₐ : Integrable (fun x : Space ↦ x j * ⟪virialImaginaryUnit (u t x),
      virialSecond u (1, 0) (0, e j) t x⟫_ℝ) vol :=
    (((h₀.clm virialImaginaryUnit).inner (h₂ _ _)).weight 1
      (fun x ↦ virial_abs_coord_le x j)).integrable (mem_singleton t)
      (cj'.mul ((virialImaginaryUnit.continuous.comp hc).inner cd)).aestronglyMeasurable
  have hᵦ : Integrable (fun x : Space ↦ x j * ⟪virialImaginaryUnit (virialDirection u (1, 0) t x),
      virialDirection u (0, e j) t x⟫_ℝ) vol :=
    ((((h₁ (1, 0)).clm virialImaginaryUnit).inner (h₁ _)).weight 1
      (fun x ↦ virial_abs_coord_le x j)).integrable (mem_singleton t)
      (cj'.mul ((virialImaginaryUnit.continuous.comp ct).inner cj)).aestronglyMeasurable
  simp_rw [mul_add]
  rw [integral_add hₐ hᵦ, virial_integral_mixedTime hI hu hdecay ht j]
  have htime := virial_timeEq hI hu hNLS ht
  simp_rw [htime, virialImaginaryUnit_inner_map_map, virialImaginaryUnit_sq, inner_neg_left,
    mul_neg, integral_neg]
  ring

/-- Pairing the Laplacian with a polynomially weighted decaying field splits into its
coordinate second derivative pairings. -/
private lemma virial_integral_weighted_laplacian_eq_sum {I : Set ℝ} (hI : IsOpen I)
    {u : ℝ → Space → ℂ} (hu : spacetimeSmooth I u) (hdecay : VirialJetDecay I u)
    {t : ℝ} (ht : t ∈ I) {f : ℝ → Space → ℂ} (hf : UniformSpatialDecay {t} f)
    (cf : Continuous (f t)) {w : Space → ℝ} (cw : Continuous w)
    (m : ℕ) (hw : ∀ x, |w x| ≤ (1 + ‖x‖) ^ m) :
    (∫ x, w x * ⟪virialLaplacian u t x, f t x⟫_ℝ) =
      ∑ k : Fin d, ∫ x, w x * ⟪virialSecond u (0, e k) (0, e k) t x, f t x⟫_ℝ := by
  obtain ⟨_, _, h₂⟩ := virial_decay_at_time hdecay ht
  simp_rw [virialLaplacian, sum_inner, Finset.mul_sum]
  exact integral_finsetSum _ (fun k _ ↦ (((h₂ _ _).inner hf).weight m hw).integrable
      (mem_singleton t)
      ((cw.mul ((virial_continuous_second hI hu ht (0, e k) (0, e k)).inner cf))
        |>.aestronglyMeasurable))

/-- For one coordinate, the kinetic contribution is twice the kinetic energy in that direction
and the nonlinear contribution is independent of the direction. -/
private lemma deriv_virialMomentum_eq_kinetic {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ}
    (hu : spacetimeSmooth I u) (hdecay : VirialJetDecay I u) {p : ℝ} (hp : 1 < p)
    (hNLS : IsClassicalFocusingNLS p u I) {t : ℝ} (ht : t ∈ I) (j : Fin d) :
    deriv (virialMomentum u j) t =
      2 * virialKinetic u j t - ((p - 1) / (p + 1)) * ∫ x, ‖u t x‖ ^ (p + 1) := by
  classical
  rw [deriv_virialMomentum_eq hI hu hdecay hNLS ht]
  obtain ⟨h₀, h₁, h₂⟩ := virial_decay_at_time hdecay ht
  have hc := virial_continuous_slice hI hu ht
  have hjc := virial_continuous_direction hI hu ht (0, e j)
  have hlap : UniformSpatialDecay ({t} : Set ℝ) (virialLaplacian u) :=
    UniformSpatialDecay.finsetSum Finset.univ fun k _ ↦ h₂ _ _
  have hn := h₀.norm_rpow_smul h₀ (sub_nonneg.mpr hp.le)
  have hnc := virial_nonlinearity_continuous hI hu hp ht
  have hlc : Continuous (virialLaplacian u t) := by
    unfold virialLaplacian
    exact continuous_finsetSum _ fun k _ ↦ virial_continuous_second hI hu ht _ _
  have hInt₁ := (h₀.inner hlap).integrable (mem_singleton t) (hc.inner hlc).aestronglyMeasurable
  have hInt₂ : Integrable (fun x ↦ ⟪u t x, virialNonlinearity p u t x⟫_ℝ) vol :=
    (h₀.inner hn).integrable (mem_singleton t) (hc.inner hnc).aestronglyMeasurable
  have hj : Continuous (fun x : Space ↦ x j) := PiLp.continuous_apply 2 _ j
  have hInt₃ : Integrable (fun x : Space ↦ x j * ⟪virialLaplacian u t x,
      virialDirection u (0, e j) t x⟫_ℝ) vol :=
    ((hlap.inner (h₁ (0, e j))).weight 1 (fun x ↦ virial_abs_coord_le x j)).integrable
    (mem_singleton t) (hj.mul (hlc.inner hjc)).aestronglyMeasurable
  have hInt₄ : Integrable (fun x : Space ↦ x j * ⟪virialNonlinearity p u t x,
      virialDirection u (0, e j) t x⟫_ℝ) vol :=
    ((hn.inner (h₁ (0, e j))).weight 1 (fun x ↦ virial_abs_coord_le x j)).integrable
    (mem_singleton t) (hj.mul (hnc.inner hjc)).aestronglyMeasurable
  have hL₁ := virial_integral_weighted_laplacian_eq_sum hI hu hdecay ht h₀ hc
    (w := fun _ ↦ 1) continuous_const 0 (fun _ ↦ by simp)
  have hL₂ := virial_integral_weighted_laplacian_eq_sum hI hu hdecay ht (h₁ _) hjc hj 1
    (fun x ↦ virial_abs_coord_le x j)
  have hL₁' : (∫ x, ⟪u t x, virialLaplacian u t x⟫_ℝ) = -∑ k : Fin d, virialKinetic u k t := by
    have hLap (x : Space) : ⟪virialLaplacian u t x, u t x⟫_ℝ =
        ⟪u t x, virialLaplacian u t x⟫_ℝ := real_inner_comm _ _
    have hSec (k : Fin d) (x : Space) : ⟪virialSecond u (0, e k) (0, e k) t x, u t x⟫_ℝ =
        ⟪u t x, virialSecond u (0, e k) (0, e k) t x⟫_ℝ := real_inner_comm _ _
    simpa only [one_mul, hLap, hSec, virial_integral_inner_pureSecond hI hu hdecay ht,
      Finset.sum_neg_distrib] using hL₁
  have hL₂' : (∫ x : Space, x j * ⟪virialLaplacian u t x, virialDirection u (0, e j) t x⟫_ℝ) =
      (1 / 2) * (∑ k : Fin d, virialKinetic u k t) - virialKinetic u j t := by
    rw [hL₂]
    simp_rw [virial_integral_coord_pureSecond hI hu hdecay ht j, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    simp
  simp_rw [inner_add_right, inner_add_left, mul_add]
  rw [integral_add hInt₁ hInt₂, integral_add hInt₃ hInt₄, hL₁', hL₂',
    virial_integral_coord_nonlinearity hI hu hdecay hp ht]
  simp_rw [virialNonlinearity, virial_inner_nonlinearity hp]
  field_simp [show p + 1 ≠ 0 by linarith]
  ring

/-- **34.32**, the virial identity for a three times continuously differentiable Schwartz-valued
solution of the focusing NLS, with local uniform bounds on its spacetime derivatives:
`V''(t) = 16 E(u(t)) - 4 (d (p - 1) - 4) / (p + 1) ∫ |u(t)|^{p+1}`. In dimension `0` both
sides vanish. -/
theorem focusing_nls_virial {p : ℝ} (hp : 1 < p)
    (u : ℝ → SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {I : Set ℝ} (hI : IsOpen I)
    (hu : ContDiffOn ℝ 3 (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ u z.1 z.2) (I ×ˢ Set.univ))
    (hdecay : ∀ K : Set ℝ, IsCompact K → K ⊆ I → ∀ N k : ℕ, k ≤ 3 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ x : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ k (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ u z.1 z.2) (t, x)‖ ≤
          C * (1 + ‖x‖) ^ (-(N : ℝ)))
    (hNLS : IsClassicalFocusingNLS p (fun t x ↦ u t x) I)
    {t : ℝ} (ht : t ∈ I) :
    deriv (deriv (fun s ↦ nlsVariance (u s))) t =
      16 * focusingNLSEnergy p (u t) -
        (4 * ((d : ℝ) * (p - 1) - 4) / (p + 1)) * ∫ x, ‖u t x‖ ^ (p + 1) := by
  let ψ : ℝ → Space → ℂ := fun s x ↦ u s x
  have hSmooth : spacetimeSmooth I ψ := hu
  have hDecay : VirialJetDecay I ψ := hdecay
  have hEq : IsClassicalFocusingNLS p ψ I := hNLS
  have he : deriv (fun s ↦ nlsVariance (u s)) =ᶠ[𝓝 t]
      fun s ↦ 4 * ∑ j : Fin d, virialMomentum ψ j s := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact deriv_virialVariance hI hSmooth hDecay hEq hs
  have hDiff (j : Fin d) : HasDerivAt (virialMomentum ψ j)
      (deriv (virialMomentum ψ j) t) t := by
    have h := hasDerivAt_virialMomentum hI hSmooth hDecay ht j
    rw [h.deriv]
    exact h
  have hS := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d))) (fun j _ ↦ hDiff j)
  rw [he.deriv_eq, (hS.const_mul (4 : ℝ)).deriv]
  simp_rw [deriv_virialMomentum_eq_kinetic hI hSmooth hDecay hp hEq ht, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  have hJ (j : Fin d) (x : Space) : fderiv ℝ (u t : Space → ℂ) x (e j) =
      virialDirection ψ (0, e j) t x :=
    virialDirection_spatial (u := ψ)
      ((virial_contDiffAt hI hSmooth ht x).differentiableAt (by norm_num)) (e j)
  have hKin (j : Fin d) : virialKinetic ψ j t =
      ∫ x, ‖fderiv ℝ (u t : Space → ℂ) x (e j)‖ ^ 2 := by
    simp only [virialKinetic, hJ]
  rw [focusingNLSEnergy_def, integral_finsetSum _ (fun j _ ↦ ?_)]
  · simp_rw [← hKin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [show p + 1 ≠ 0 by linarith]
    ring
  · simpa only [hJ] using virial_norm_sq_kinetic_integrable hI hSmooth hDecay ht j

end Virial

end CKMA
