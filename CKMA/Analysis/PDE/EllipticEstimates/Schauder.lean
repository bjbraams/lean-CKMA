/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.HolderCoefficient
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecificLimits.Absorption
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Topology.MetricSpace.Holder

/-!
# Interior Schauder estimates with lower-order coefficients

The scaled principal-part estimate and interpolation on concentric balls give a quantitative
estimate when the Hessian is locally Hölder. To get that qualitative regularity from a classical
`C²` solution, we use smooth mollification. The coefficient-convolution commutator has a uniform
Hölder bound, so the compact-set Schauder estimate applies to the approximating Hessians and
passes to their limit.

## Main result

* `CKMA.exists_interior_schauder_bound`: the interior Hölder and supremum bounds for the second
  derivative of a `C²` solution, and a supremum bound for its first derivative.
-/

public section

noncomputable section

namespace CKMA

open Metric Set TauCeti TauCeti.PDE ContinuousLinearMap MeasureTheory Filter Function Module
open scoped NNReal ContDiff Topology InnerProductSpace RealInnerProductSpace ENNReal Convolution

section Mollifier

variable {d : ℕ}
local notation "Space" => EuclideanSpace ℝ (Fin d)
local notation "vol" => (volume : Measure Space)

/-- The normalized bump of a shrinking sequence is a density dilation of its first term. -/
private lemma schauder_normed_shrinking_eq {R : ℝ} (hR : 0 < R) (n : ℕ) (x : Space) :
    (ContDiffBump.shrinking (c := (0 : Space)) hR n).normed vol x =
      ((n : ℝ) + 1) ^ d * (ContDiffBump.shrinking (c := (0 : Space)) hR 0).normed vol
        (((n : ℝ) + 1) • x) := by
  let S : ℝ := (n : ℝ) + 1
  have hS : 0 < S := by dsimp [S]; positivity
  have hI : (∫ x, (ContDiffBump.shrinking (c := (0 : Space)) hR n) x ∂vol) =
      (S ^ d)⁻¹ * ∫ x, (ContDiffBump.shrinking (c := (0 : Space)) hR 0) x ∂vol := by
    simp_rw [ContDiffBump.shrinking_apply_eq hR n]
    rw [Measure.integral_comp_smul_of_nonneg vol _ S (hR := hS.le),
      finrank_euclideanSpace_fin, smul_eq_mul]
  rw [ContDiffBump.normed_def, hI, ContDiffBump.shrinking_apply_eq hR n,
    ContDiffBump.normed_def]
  change _ / ((S ^ d)⁻¹ * _) = S ^ d * (_ / _)
  rw [div_mul_eq_div_div, div_inv_eq_mul]
  ring

/-- Translating the base normalized kernel costs at most its `L¹` gradient times the shift. -/
private lemma schauder_integral_abs_sub_translate_le (ρ : ContDiffBump (0 : Space)) (h : Space) :
    (∫ x, |ρ.normed vol (x + h) - ρ.normed vol x| ∂vol) ≤
      ‖h‖ * ∫ x, ‖fderiv ℝ (ρ.normed vol) x‖ ∂vol := by
  have hρ := ρ.contDiff_normed (μ := vol) (n := 1)
  have he := hρ.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv (mu := vol) (p := 1) le_rfl h
  have hi : Integrable (fderiv ℝ (ρ.normed vol)) vol :=
    (hρ.continuous_fderiv (by norm_num)).integrable_of_hasCompactSupport
      (ρ.hasCompactSupport_normed.fderiv ℝ)
  have hj : Integrable (fun x ↦ ρ.normed vol (x + h) - ρ.normed vol x) vol :=
    ((ρ.integrable_normed (μ := vol)).comp_add_right h).sub ρ.integrable_normed
  have hfin : ‖h‖ₑ * eLpNorm (fderiv ℝ (ρ.normed vol)) 1 vol ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by simp) (memLp_one_iff_integrable.mpr hi).eLpNorm_ne_top
  have he' := ENNReal.toReal_mono hfin he
  rw [ENNReal.toReal_mul, toReal_eNorm, toReal_eLpNorm, toReal_eLpNorm,
    lpNorm_one_eq_integral_norm hj.aestronglyMeasurable,
    lpNorm_one_eq_integral_norm hi.aestronglyMeasurable] at he'
  simpa only [Real.norm_eq_abs] using he'

/-- The variation of a shrinking mollifier is controlled in `L¹` at the reciprocal spatial scale. -/
private lemma schauder_integral_abs_sub_shrinking_translate_le {R : ℝ} (hR : 0 < R) (n : ℕ)
    (h : Space) :
    (∫ x, |(ContDiffBump.shrinking (c := (0 : Space)) hR n).normed vol (x + h) -
      (ContDiffBump.shrinking (c := (0 : Space)) hR n).normed vol x| ∂vol) ≤
        ((n : ℝ) + 1) * ‖h‖ *
          ∫ x, ‖fderiv ℝ ((ContDiffBump.shrinking (c := (0 : Space)) hR 0).normed vol) x‖ ∂vol := by
  let S : ℝ := (n : ℝ) + 1
  let ρ := ContDiffBump.shrinking (c := (0 : Space)) hR 0
  let g : Space → ℝ := fun x ↦ |ρ.normed vol (x + S • h) - ρ.normed vol x|
  have hS : 0 < S := by dsimp [S]; positivity
  have hEq (x : Space) : |(ContDiffBump.shrinking (c := (0 : Space)) hR n).normed vol (x + h) -
      (ContDiffBump.shrinking (c := (0 : Space)) hR n).normed vol x| = S ^ d * g (S • x) := by
    rw [schauder_normed_shrinking_eq hR n, schauder_normed_shrinking_eq hR n]
    dsimp only [g, ρ, S]
    rw [smul_add, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  simp_rw [hEq]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg vol g S (hR := hS.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hS.ne'), one_mul]
  have he := schauder_integral_abs_sub_translate_le ρ (S • h)
  simpa only [norm_smul, Real.norm_of_nonneg hS.le, S, g, ρ] using he

/-- The normalized kernel written as a function of the integration point. -/
private def schauderKernel (ρ : ContDiffBump (0 : Space)) (x z : Space) : ℝ :=
  ρ.normed vol (x - z)

/-- Convolution with a normalized bump. -/
private def schauderMollify (ρ : ContDiffBump (0 : Space)) (f : Space → ℝ) (x : Space) : ℝ :=
  ∫ z, schauderKernel ρ x z * f z ∂vol

private lemma schauderMollify_eq_convolution (ρ : ContDiffBump (0 : Space)) (f : Space → ℝ) :
    schauderMollify ρ f = ρ.normed vol ⋆[lsmul ℝ ℝ, vol] f := by
  funext x
  rw [convolution_lsmul_swap]
  rfl

private lemma schauderKernel_integrable (ρ : ContDiffBump (0 : Space)) (x : Space) :
    Integrable (schauderKernel ρ x) vol :=
  ((vol).measurePreserving_sub_left x).integrable_comp_of_integrable ρ.integrable_normed

private lemma schauderKernel_integral (ρ : ContDiffBump (0 : Space)) (x : Space) :
    ∫ z, schauderKernel ρ x z ∂vol = 1 := by
  have he := ((vol).measurePreserving_sub_left x).integral_comp
    (Homeomorph.subLeft x).measurableEmbedding (ρ.normed vol)
  exact he.trans ρ.integral_normed

private lemma schauderKernel_nonneg (ρ : ContDiffBump (0 : Space)) (x z : Space) :
    0 ≤ schauderKernel ρ x z := ρ.nonneg_normed _

private lemma dist_lt_of_schauderKernel_ne_zero {ρ : ContDiffBump (0 : Space)} {x z : Space}
    (h : schauderKernel ρ x z ≠ 0) : dist x z < ρ.rOut := by
  rw [dist_eq_norm, ← dist_zero_right, ← mem_ball]
  exact (ρ.support_normed_eq (μ := vol) ▸ h)

private lemma abs_integral_schauderKernel_le {ρ : ContDiffBump (0 : Space)} {x : Space}
    {f : Space → ℝ} (hf : AEStronglyMeasurable f vol) {M N : ℝ}
    (hM : ∀ z, ‖f z‖ ≤ M) (hN : ∀ z, schauderKernel ρ x z ≠ 0 → ‖f z‖ ≤ N) :
    |∫ z, schauderKernel ρ x z * f z ∂vol| ≤ N := by
  have hI := (schauderKernel_integrable ρ x).mul_bdd hf (.of_forall hM)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ z, schauderKernel ρ x z * N ∂vol := integral_mono hI.norm
      ((schauderKernel_integrable ρ x).mul_const N) fun z ↦ by
        by_cases h : schauderKernel ρ x z = 0
        · simp only [h, zero_mul, norm_zero, le_rfl]
        · rw [norm_mul, Real.norm_of_nonneg (schauderKernel_nonneg ρ x z)]
          exact mul_le_mul_of_nonneg_left (hN z h) (schauderKernel_nonneg ρ x z)
    _ = _ := by rw [integral_mul_const, schauderKernel_integral, one_mul]

private lemma abs_schauderMollify_le {ρ : ContDiffBump (0 : Space)} {x : Space}
    {f : Space → ℝ} (hf : AEStronglyMeasurable f vol) {M : ℝ} (hM : ∀ z, ‖f z‖ ≤ M) :
    |schauderMollify ρ f x| ≤ M :=
  abs_integral_schauderKernel_le hf hM (fun z _ ↦ hM z)

/-- The `L¹` bound for differences of two shifted shrinking kernels. -/
private lemma schauderKernel_abs_sub_le {R : ℝ} (hR : 0 < R) (n : ℕ) (x y : Space) :
    let ρ := ContDiffBump.shrinking (c := (0 : Space)) hR n
    let ρ₀ := ContDiffBump.shrinking (c := (0 : Space)) hR 0
    (∫ z, |schauderKernel ρ x z - schauderKernel ρ y z| ∂vol) ≤
      ((n : ℝ) + 1) * dist x y * ∫ z, ‖fderiv ℝ (ρ₀.normed vol) z‖ ∂vol := by
  dsimp only
  let ρ := ContDiffBump.shrinking (c := (0 : Space)) hR n
  let F : Space → ℝ := fun z ↦ |ρ.normed vol (z + (x - y)) - ρ.normed vol z|
  have heq : (fun z ↦ |schauderKernel ρ x z - schauderKernel ρ y z|) = F ∘ (fun z ↦ y - z) := by
    funext z
    simp only [Function.comp_apply, F, schauderKernel]
    rw [show (y - z) + (x - y) = x - z by abel]
  rw [heq]
  have he := ((vol).measurePreserving_sub_left y).integral_comp
    (Homeomorph.subLeft y).measurableEmbedding F
  change (∫ z, F (y - z) ∂vol) = ∫ z, F z ∂vol at he
  change (∫ z, F (y - z) ∂vol) ≤ _
  rw [he]
  simpa only [F, ρ, dist_eq_norm] using
    schauder_integral_abs_sub_shrinking_translate_le hR n (x - y)

/-- Convolution preserves a Hölder bound on the region from which it samples values. -/
private lemma holderOnWith_schauderMollify {ρ : ContDiffBump (0 : Space)}
    {s S : Set Space} {f : Space → ℝ} {K α : ℝ≥0} (hF : HolderOnWith K α f S)
    (hf : AEStronglyMeasurable f vol) {M : ℝ} (hM : ∀ z, ‖f z‖ ≤ M)
    (hs : ∀ x ∈ s, ∀ z ∈ ball (0 : Space) ρ.rOut, x - z ∈ S) :
    HolderOnWith K α (schauderMollify ρ f) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [schauderMollify_eq_convolution, Real.dist_eq]
  change |(∫ z, ρ.normed vol z * f (x - z) ∂vol) -
    (∫ z, ρ.normed vol z * f (y - z) ∂vol)| ≤ _
  have hfx : AEStronglyMeasurable (fun z ↦ f (x - z)) vol :=
    hf.comp_measurePreserving ((vol).measurePreserving_sub_left x)
  have hfy : AEStronglyMeasurable (fun z ↦ f (y - z)) vol :=
    hf.comp_measurePreserving ((vol).measurePreserving_sub_left y)
  have hix := ρ.integrable_normed.mul_bdd hfx (.of_forall fun z ↦ hM (x - z))
  have hiy := ρ.integrable_normed.mul_bdd hfy (.of_forall fun z ↦ hM (y - z))
  rw [← integral_sub hix hiy]
  simp_rw [← mul_sub]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ z, ρ.normed vol z * ((K : ℝ) * dist x y ^ (α : ℝ)) ∂vol :=
      integral_mono (by simpa only [Pi.sub_apply, ← mul_sub] using (hix.sub hiy).norm)
        (ρ.integrable_normed.mul_const _) fun z ↦ by
          by_cases h : ρ.normed vol z = 0
          · simp only [h, zero_mul, norm_zero, le_rfl]
          · have hz : z ∈ ball (0 : Space) ρ.rOut := ρ.support_normed_eq (μ := vol) ▸ h
            have he := hF.dist_le (hs x hx z hz) (hs y hy z hz)
            simpa only [norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed z),
              ← dist_eq_norm, dist_sub_right] using
              mul_le_mul_of_nonneg_left he (ρ.nonneg_normed z)
    _ = _ := by rw [integral_mul_const, ρ.integral_normed, one_mul]

/-- The coefficient-convolution commutator with a scalar field `h`. -/
private def schauderComm (ρ : ContDiffBump (0 : Space)) (a h : Space → ℝ) (x : Space) : ℝ :=
  a x * schauderMollify ρ h x - schauderMollify ρ (fun z ↦ a z * h z) x

private lemma norm_schauderCoeffDiff_le {a h : Space → ℝ} {A H : ℝ}
    (ha : ∀ z, ‖a z‖ ≤ A) (hh : ∀ z, ‖h z‖ ≤ H) (x z : Space) :
    ‖(a x - a z) * h z‖ ≤ (2 * A) * H := by
  rw [norm_mul]
  apply mul_le_mul _ (hh z) (norm_nonneg _) (by linarith [norm_nonneg (a x), ha x])
  linarith only [norm_sub_le (a x) (a z), ha x, ha z]

private lemma schauderComm_eq_integral {ρ : ContDiffBump (0 : Space)} {a h : Space → ℝ}
    (ha : AEStronglyMeasurable a vol) (hh : AEStronglyMeasurable h vol) {A H : ℝ}
    (hA : ∀ z, ‖a z‖ ≤ A) (hH : ∀ z, ‖h z‖ ≤ H) (x : Space) :
    schauderComm ρ a h x = ∫ z, schauderKernel ρ x z * ((a x - a z) * h z) ∂vol := by
  unfold schauderComm schauderMollify
  have hI := schauderKernel_integrable ρ x
  have h₁ := (hI.mul_bdd hh (.of_forall hH)).const_mul (a x)
  have hg : AEStronglyMeasurable (fun z ↦ a z * h z) vol := ha.mul hh
  have h₂ := hI.mul_bdd hg (c := A * H) (.of_forall fun z ↦ by
    change ‖a z * h z‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hA z) (hH z) (norm_nonneg _) ((norm_nonneg _).trans (hA z)))
  rw [← integral_const_mul, ← integral_sub h₁ h₂]
  exact integral_congr_ae (.of_forall fun z ↦ by change _ - _ = _; ring)

/-- The commutator is pointwise small because its integrand contains a coefficient difference. -/
private lemma abs_schauderComm_le {ρ : ContDiffBump (0 : Space)} {a h : Space → ℝ}
    (ha : AEStronglyMeasurable a vol) (hh : AEStronglyMeasurable h vol) {A H : ℝ}
    (hA : ∀ z, ‖a z‖ ≤ A) (hH : ∀ z, ‖h z‖ ≤ H) {S : Set Space} {α L : ℝ≥0}
    (hL : HolderOnWith L α a S) {x : Space} (hx : x ∈ S)
    (hS : ∀ z, dist x z < ρ.rOut → z ∈ S) :
    |schauderComm ρ a h x| ≤ (L : ℝ) * H * ρ.rOut ^ (α : ℝ) := by
  rw [schauderComm_eq_integral ha hh hA hH x]
  apply abs_integral_schauderKernel_le ((aestronglyMeasurable_const.sub ha).mul hh)
    (norm_schauderCoeffDiff_le hA hH x)
  intro z hz
  have hd := dist_lt_of_schauderKernel_ne_zero hz
  change ‖(a x - a z) * h z‖ ≤ _
  rw [norm_mul, ← dist_eq_norm]
  calc
    _ ≤ ((L : ℝ) * dist x z ^ (α : ℝ)) * H :=
      mul_le_mul (hL.dist_le hx (hS z hd)) (hH z) (norm_nonneg _) (by positivity)
    _ ≤ ((L : ℝ) * ρ.rOut ^ (α : ℝ)) * H := by
      have hH₀ : 0 ≤ H := (norm_nonneg _).trans (hH z)
      gcongr
    _ = _ := by ring

/-- Split a commutator difference into a kernel difference and a coefficient difference. -/
private lemma schauderComm_sub {ρ : ContDiffBump (0 : Space)} {a h : Space → ℝ}
    (ha : AEStronglyMeasurable a vol) (hh : AEStronglyMeasurable h vol) {A H : ℝ}
    (hA : ∀ z, ‖a z‖ ≤ A) (hH : ∀ z, ‖h z‖ ≤ H) (x y : Space) :
    schauderComm ρ a h x - schauderComm ρ a h y =
      (∫ z, (schauderKernel ρ x z - schauderKernel ρ y z) * ((a x - a z) * h z) ∂vol) +
        (a x - a y) * schauderMollify ρ h y := by
  simp only [schauderComm_eq_integral ha hh hA hH, schauderMollify]
  have hx := schauderKernel_integrable ρ x
  have hy := schauderKernel_integrable ρ y
  have hmeas (p : Space) : AEStronglyMeasurable (fun z ↦ (a p - a z) * h z) vol :=
    (aestronglyMeasurable_const.sub ha).mul hh
  have hb (p : Space) : ∀ᵐ z ∂vol, ‖(a p - a z) * h z‖ ≤ (2 * A) * H :=
    Filter.Eventually.of_forall (norm_schauderCoeffDiff_le hA hH p)
  have hxy : Integrable (fun z ↦ schauderKernel ρ x z - schauderKernel ρ y z) vol := hx.sub hy
  rw [← integral_sub (hx.mul_bdd (hmeas x) (hb x)) (hy.mul_bdd (hmeas y) (hb y)),
    ← integral_const_mul,
    ← integral_add (hxy.mul_bdd (hmeas x) (hb x))
      ((hy.mul_bdd hh (.of_forall hH)).const_mul (a x - a y))]
  apply integral_congr_ae
  exact .of_forall fun _ ↦ by ring

private lemma abs_integral_schauderKernel_sub_le {ρ : ContDiffBump (0 : Space)} {x y : Space}
    {f : Space → ℝ} (hf : AEStronglyMeasurable f vol) {M N : ℝ}
    (hM : ∀ z, ‖f z‖ ≤ M)
    (hN : ∀ z, schauderKernel ρ x z - schauderKernel ρ y z ≠ 0 → ‖f z‖ ≤ N) :
    |∫ z, (schauderKernel ρ x z - schauderKernel ρ y z) * f z ∂vol| ≤
      N * ∫ z, |schauderKernel ρ x z - schauderKernel ρ y z| ∂vol := by
  have hI : Integrable (fun z ↦ schauderKernel ρ x z - schauderKernel ρ y z) vol :=
    (schauderKernel_integrable ρ x).sub (schauderKernel_integrable ρ y)
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (hI.mul_bdd hf (.of_forall hM)).norm (hI.abs.const_mul N) fun z ↦ ?_
  by_cases h : schauderKernel ρ x z - schauderKernel ρ y z = 0
  · simp only [h, zero_mul, norm_zero, abs_zero, mul_zero, le_rfl]
  · rw [norm_mul, Real.norm_eq_abs (schauderKernel ρ x z - schauderKernel ρ y z), mul_comm N]
    exact mul_le_mul_of_nonneg_left (hN z h) (abs_nonneg _)

private lemma mul_rpow_le_mul_rpow_of_le {α δ r : ℝ} (hα₁ : α ≤ 1)
    (hδ : 0 ≤ δ) (h : δ ≤ r) (hr : 0 < r) : δ * r ^ α ≤ r * δ ^ α := by
  rcases hδ.eq_or_lt with hzero | hδ
  · rw [← hzero, zero_mul]
    positivity
  have h' := Real.rpow_le_rpow hδ.le h (sub_nonneg.mpr hα₁)
  calc
    _ = r ^ α * δ ^ α * δ ^ (1 - α) := by
      rw [mul_assoc, ← Real.rpow_add hδ, show α + (1 - α) = 1 by ring, Real.rpow_one, mul_comm]
    _ ≤ r ^ α * δ ^ α * r ^ (1 - α) := mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by rw [mul_right_comm, ← Real.rpow_add hr, show α + (1 - α) = 1 by ring, Real.rpow_one]

/-- The part of the commutator difference coming from varying the kernel is controlled uniformly
at distances smaller than the mollification radius. -/
private lemma abs_schauderComm_kernelDiff_le {a h : Space → ℝ}
    (ha : AEStronglyMeasurable a vol) (hh : AEStronglyMeasurable h vol) {A H : ℝ}
    (hA : ∀ z, ‖a z‖ ≤ A) (hH : ∀ z, ‖h z‖ ≤ H) (hH₀ : 0 ≤ H)
    {S : Set Space} {α L : ℝ≥0} (hα : α ≤ 1) (hL : HolderOnWith L α a S) {R : ℝ}
    (hR : 0 < R) (n : ℕ) {x y : Space} (hx : x ∈ S)
    (hSx : ∀ z, dist x z < R / ((n : ℝ) + 1) → z ∈ S)
    (hSy : ∀ z, dist y z < R / ((n : ℝ) + 1) → z ∈ S)
    (hxy : dist x y ≤ R / ((n : ℝ) + 1)) :
    let ρ := ContDiffBump.shrinking (c := (0 : Space)) hR n
    let ρ₀ := ContDiffBump.shrinking (c := (0 : Space)) hR 0
    |∫ z, (schauderKernel ρ x z - schauderKernel ρ y z) * ((a x - a z) * h z) ∂vol| ≤
      (L : ℝ) * H * (2 ^ (α : ℝ) * R * ∫ z, ‖fderiv ℝ (ρ₀.normed vol) z‖ ∂vol) *
        dist x y ^ (α : ℝ) := by
  let ρ := ContDiffBump.shrinking (c := (0 : Space)) hR n
  let ρ₀ := ContDiffBump.shrinking (c := (0 : Space)) hR 0
  let r := R / ((n : ℝ) + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : ρ.rOut = r := ContDiffBump.rOut_shrinking hR n
  have hCoeff (z : Space) (hz : schauderKernel ρ x z - schauderKernel ρ y z ≠ 0) :
      ‖(a x - a z) * h z‖ ≤ (L : ℝ) * H * (2 * r) ^ (α : ℝ) := by
    have hZ : z ∈ S ∧ dist x z ≤ 2 * r := by
      by_cases hxz : schauderKernel ρ x z = 0
      · have hy' : schauderKernel ρ y z ≠ 0 := by simpa only [hxz, zero_sub, neg_ne_zero] using hz
        have hyz := dist_lt_of_schauderKernel_ne_zero hy'
        rw [hr'] at hyz
        exact ⟨hSy z hyz, (dist_triangle x y z).trans (by linarith)⟩
      · have hx' := dist_lt_of_schauderKernel_ne_zero hxz
        rw [hr'] at hx'
        exact ⟨hSx z hx', by linarith⟩
    rw [norm_mul, ← dist_eq_norm]
    calc
      _ ≤ ((L : ℝ) * dist x z ^ (α : ℝ)) * H :=
        mul_le_mul (hL.dist_le hx hZ.1) (hH z) (norm_nonneg _) (by positivity)
      _ ≤ ((L : ℝ) * (2 * r) ^ (α : ℝ)) * H := by gcongr; exact hZ.2
      _ = _ := by ring
  have hInt := abs_integral_schauderKernel_sub_le ((aestronglyMeasurable_const.sub ha).mul hh)
    (norm_schauderCoeffDiff_le hA hH x) hCoeff
  have hD₀ : 0 ≤ ∫ z, ‖fderiv ℝ (ρ₀.normed vol) z‖ ∂vol :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have hvar := schauderKernel_abs_sub_le hR n x y
  dsimp only at hvar
  refine hInt.trans ((mul_le_mul_of_nonneg_left hvar (by positivity)).trans ?_)
  have hscale : ((n : ℝ) + 1) * r = R := by dsimp [r]; field_simp
  have hPow := mul_rpow_le_mul_rpow_of_le (show (α : ℝ) ≤ 1 from hα)
    (dist_nonneg : 0 ≤ dist x y) hxy hr
  set D := ∫ z, ‖fderiv ℝ (ρ₀.normed vol) z‖ ∂vol
  change (L : ℝ) * H * (2 * r) ^ (α : ℝ) * (((n : ℝ) + 1) * dist x y * D) ≤ _
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
  calc
    _ = ((L : ℝ) * H * (2 ^ (α : ℝ) * ((n : ℝ) + 1) * D)) * (dist x y * r ^ (α : ℝ)) := by ring
    _ ≤ ((L : ℝ) * H * (2 ^ (α : ℝ) * ((n : ℝ) + 1) * D)) * (r * dist x y ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = _ := by
      rw [← hscale]
      ring

/-- The coefficient-convolution commutator has a Hölder bound independent of the mollification
radius. Only boundedness of the field multiplying the coefficient is used. -/
private lemma holderOnWith_schauderComm_shrinking {a h : Space → ℝ}
    (ha : AEStronglyMeasurable a vol) (hh : AEStronglyMeasurable h vol) {A H : ℝ}
    (hA : ∀ z, ‖a z‖ ≤ A) (hH : ∀ z, ‖h z‖ ≤ H) {s S : Set Space} {α L : ℝ≥0}
    (hα : α ≤ 1) (hL : HolderOnWith L α a S) (hs : s ⊆ S) {R : ℝ} (hR : 0 < R)
    (hS : ∀ x ∈ s, ∀ z, dist x z < R → z ∈ S) :
    ∃ C : ℝ≥0, ∀ n : ℕ,
      HolderOnWith C α (schauderComm (ContDiffBump.shrinking (c := (0 : Space)) hR n) a h) s := by
  let ρ₀ := ContDiffBump.shrinking (c := (0 : Space)) hR 0
  let D := ∫ z, ‖fderiv ℝ (ρ₀.normed vol) z‖ ∂vol
  have hD : 0 ≤ D := integral_nonneg fun _ ↦ norm_nonneg _
  have hH₀ : 0 ≤ H := (norm_nonneg _).trans (hH 0)
  let C := (L : ℝ) * H * (2 + 2 ^ (α : ℝ) * R * D)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg L.coe_nonneg hH₀)
    (add_nonneg (by norm_num) (mul_nonneg (by positivity) hD))
  refine ⟨C.toNNReal, fun n ↦ HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [Real.dist_eq, Real.coe_toNNReal _ hC]
  let ρ := ContDiffBump.shrinking (c := (0 : Space)) hR n
  have hr : ρ.rOut = R / ((n : ℝ) + 1) := ContDiffBump.rOut_shrinking hR n
  have hr' : ρ.rOut ≤ R := by
    rw [hr]
    exact div_le_self hR.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hS' (p : Space) (hp : p ∈ s) (z : Space) (hz : dist p z < ρ.rOut) : z ∈ S :=
    hS p hp z (hz.trans_le hr')
  by_cases hxy : dist x y ≤ ρ.rOut
  · rw [schauderComm_sub ha hh hA hH]
    refine (abs_add_le ..).trans ?_
    have hI := abs_schauderComm_kernelDiff_le ha hh hA hH hH₀ hα hL hR n (hs hx)
      (fun z hz ↦ hS' x hx z (hr ▸ hz)) (fun z hz ↦ hS' y hy z (hr ▸ hz)) (hr ▸ hxy)
    have hII : |(a x - a y) * schauderMollify ρ h y| ≤ (L : ℝ) * H * dist x y ^ (α : ℝ) := by
      rw [abs_mul, ← Real.dist_eq]
      calc _ ≤ ((L : ℝ) * dist x y ^ (α : ℝ)) * H :=
            mul_le_mul (hL.dist_le (hs hx) (hs hy)) (abs_schauderMollify_le hh hH) (abs_nonneg _)
              (by positivity)
           _ = _ := by ring
    dsimp only at hI
    refine (add_le_add hI hII).trans ?_
    dsimp only [C]
    nlinarith only [show 0 ≤ (L : ℝ) * H * dist x y ^ (α : ℝ) by positivity]
  · have hI := abs_schauderComm_le ha hh hA hH hL (hs hx) (hS' x hx)
    have hII := abs_schauderComm_le ha hh hA hH hL (hs hy) (hS' y hy)
    have hP := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ρ.rOut_pos.le (not_le.mp hxy).le
      α.coe_nonneg) (show 0 ≤ (L : ℝ) * H by positivity)
    have hQ : 0 ≤ (L : ℝ) * H * (2 ^ (α : ℝ) * R * D) * dist x y ^ (α : ℝ) := by positivity
    have h := (abs_sub _ _).trans (add_le_add (hI.trans hP) (hII.trans hP))
    dsimp only [C]
    nlinarith only [h, hQ]

end Mollifier

section SchauderLower

variable {n : ℕ}
local notation "Space" => EuclideanSpace ℝ (Fin (n + 1))
local notation "vol" => (volume : Measure Space)
local notation "B₂" => ball (0 : Space) 2
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
local notation "D₁" => fderiv ℝ
local notation "D₂" => iteratedFDeriv ℝ 2
local notation "e" => fun i ↦ EuclideanSpace.single i (1 : ℝ)

/-- The nondivergence principal part in matrix coordinates. -/
private def schauderPrincipal (a : Space → Mat) (u : Space → ℝ) (x : Space) : ℝ :=
  ∑ i, ∑ j, a x i j • D₁ (D₁ u) x (e i) (e j)

private def schauderLower (b : Space → Space) (c u : Space → ℝ) (x : Space) : ℝ :=
  D₁ u x (b x) + c x * u x

/-- A Lipschitz bound on a set of diameter at most four also gives a Hölder bound. -/
private lemma schauder_holderOnWith_of_lipschitzOnWith {F : Type*} [PseudoMetricSpace F]
    {s : Set Space} {α K : ℝ≥0} (hα : α ≤ 1) {f : Space → F} (hf : LipschitzOnWith K f s)
    (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 4) : HolderOnWith (4 * K) α f s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have h := hf.dist_le_mul x hx y hy
  have hd : dist x y ≤ 4 * dist x y ^ (α : ℝ) := by
    rcases le_or_gt (dist x y) 1 with h₁ | h₁
    · have h₂ : dist x y ≤ dist x y ^ (α : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h₁
          α.coe_nonneg (show (α : ℝ) ≤ 1 from hα)
      nlinarith only [h₂, Real.rpow_nonneg (dist_nonneg : 0 ≤ dist x y) (α : ℝ)]
    · have h₂ : 1 ≤ dist x y ^ (α : ℝ) := Real.one_le_rpow h₁.le α.coe_nonneg
      linarith only [h₂, hs x hx y hy]
  push_cast
  exact h.trans ((mul_le_mul_of_nonneg_left hd K.coe_nonneg).trans_eq (by ring))

/-- The supremum bound of the first and second derivatives on a closed concentric ball. -/
private def schauderJetBound (u : Space → ℝ) (r : ℝ) : ℝ≥0 :=
  (sSup ((fun x ↦ max ‖D₁ u x‖ ‖D₂ u x‖) '' closedBall (0 : Space) r)).toNNReal

private lemma schauderJetBound_bddAbove {u : Space → ℝ} (hu : ContDiffOn ℝ 2 u B₂)
    {r : ℝ} (hr : r < 2) :
    BddAbove ((fun x ↦ max ‖D₁ u x‖ ‖D₂ u x‖) '' closedBall (0 : Space) r) := by
  have hD₁ : ContinuousOn (fun x ↦ ‖D₁ u x‖) B₂ :=
    ((hu.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).continuousOn).norm
  have hU : IsOpen B₂ := isOpen_ball
  have hD₂' : ContinuousOn (iteratedFDerivWithin ℝ 2 u B₂) B₂ :=
    hu.continuousOn_iteratedFDerivWithin (by norm_num) hU.uniqueDiffOn
  have hD₂ : ContinuousOn (fun x ↦ ‖D₂ u x‖) B₂ :=
    (hD₂'.congr fun x hx ↦ (iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      (hu.contDiffAt (hU.mem_nhds hx)) hx).symm).norm
  exact (isCompact_closedBall _ _).bddAbove_image ((hD₁.sup hD₂).mono (closedBall_subset_ball hr))

private lemma norm_le_schauderJetBound {u : Space → ℝ} (hu : ContDiffOn ℝ 2 u B₂)
    {r : ℝ} (hr : r < 2) {x : Space} (hx : x ∈ closedBall 0 r) :
    ‖D₁ u x‖ ≤ schauderJetBound u r ∧ ‖D₂ u x‖ ≤ schauderJetBound u r := by
  have h := (le_csSup (schauderJetBound_bddAbove hu hr) (mem_image_of_mem _ hx)).trans
    (Real.le_coe_toNNReal _)
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

private lemma schauderJetBound_le {u : Space → ℝ} {r : ℝ} {P : ℝ}
    (hP : 0 ≤ P) (h : ∀ x ∈ closedBall (0 : Space) r, ‖D₁ u x‖ ≤ P ∧ ‖D₂ u x‖ ≤ P) :
    (schauderJetBound u r : ℝ) ≤ P := by
  rw [schauderJetBound, Real.coe_toNNReal']
  exact max_le (Real.sSup_le (by
    rintro y ⟨x, hx, rfl⟩
    exact max_le (h x hx).1 (h x hx).2) hP) hP

private lemma schauderJetBound_mono {u : Space → ℝ} (hu : ContDiffOn ℝ 2 u B₂)
    {s t : ℝ} (hst : s ≤ t) (ht : t < 2) : schauderJetBound u s ≤ schauderJetBound u t :=
  NNReal.coe_le_coe.mp (schauderJetBound_le (schauderJetBound u t).coe_nonneg fun _ hx ↦
    norm_le_schauderJetBound hu ht (closedBall_subset_closedBall hst hx))

/-- On a closed ball inside `B₂`, the size of the first two derivatives controls the
Hölder contribution of the lower-order coefficients. -/
private lemma holderOnWith_schauderLower {α L B M : ℝ≥0} (hα : α ≤ 1) {r : ℝ} (hr : r < 2)
    {b : Space → Space} {c u : Space → ℝ} (hu : ContDiffOn ℝ 2 u B₂)
    (hMu : ∀ x ∈ B₂, ‖u x‖ ≤ M) (hb : HolderOnWith L α b B₂) (hc : HolderOnWith L α c B₂)
    (hBb : ∀ x ∈ B₂, ‖b x‖ ≤ B) (hBc : ∀ x ∈ B₂, ‖c x‖ ≤ B) :
    HolderOnWith (L * M + (L + 8 * B) * schauderJetBound u r) α
      (schauderLower b c u) (closedBall (0 : Space) r) := by
  let S := closedBall (0 : Space) r
  let P := schauderJetBound u r
  have hS : S ⊆ B₂ := closedBall_subset_ball hr
  have hD (x : Space) (hx : x ∈ S) : ‖D₁ u x‖ ≤ P ∧ ‖D₂ u x‖ ≤ P :=
    norm_le_schauderJetBound hu hr hx
  have hdiam (x : Space) (hx : x ∈ S) (y : Space) (hy : y ∈ S) : dist x y ≤ 4 := by
    have hx' := mem_closedBall.mp hx
    have hy' := mem_closedBall.mp hy
    linarith only [dist_triangle_right x y (0 : Space), hx', hy', hr]
  have hLip₀ := (convex_closedBall (0 : Space) r).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x hx ↦ ((hu.contDiffAt (isOpen_ball.mem_nhds (hS hx))).differentiableAt (by norm_num)))
    (fun x hx ↦ NNReal.coe_le_coe.mp (hD x hx).1)
  have hLip₁ : LipschitzOnWith P (D₁ u) S :=
    (convex_closedBall (0 : Space) r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (((hu.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).contDiffAt
        (isOpen_ball.mem_nhds (hS hx))).differentiableAt (by norm_num))) (fun x hx ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one,
            norm_iteratedFDeriv_fderiv]
          exact (hD x hx).2)
  have hH₀ := schauder_holderOnWith_of_lipschitzOnWith hα hLip₀ hdiam
  have hH₁ := schauder_holderOnWith_of_lipschitzOnWith hα hLip₁ hdiam
  have h₁ := (ContinuousLinearMap.id ℝ (Space →L[ℝ] ℝ)).holderOnWith_comp₂
    hH₁ (hb.mono hS) (fun x hx ↦ (hD x hx).1) (fun x hx ↦ hBb x (hS hx))
  have h₂ := (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderOnWith_comp₂
    (hc.mono hS) hH₀ (fun x hx ↦ hBc x (hS hx)) (fun x hx ↦ hMu x (hS hx))
  simp only [ContinuousLinearMap.id_apply, lsmul_apply, smul_eq_mul] at h₁ h₂
  have hId : ‖(ContinuousLinearMap.id ℝ (Space →L[ℝ] ℝ))‖₊ ≤ 1 :=
    NNReal.coe_le_coe.mp (by simpa only [coe_nnNorm, NNReal.coe_one] using norm_id_le)
  have he := (h₁.mono_const (mul_le_of_le_one_left zero_le hId)).add
    (h₂.mono_const (mul_le_of_le_one_left zero_le opNNNorm_lsmul_le))
  refine he.mono_const ?_
  change P * L + B * (4 * P) + (B * (4 * P) + M * L) ≤ L * M + (L + 8 * B) * P
  exact le_of_eq (by ring)

/-- Apply the scaled principal estimate to a ball centered at one member of a close pair. -/
private lemma exists_schauderHolderNear {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (lam Lam : ℝ) (L B : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : Space → Mat} {b : Space → Space} {c u : Space → ℝ} {M K : ℝ≥0},
        TauCeti.PDE.UniformlyEllipticOn B₂ a lam Lam →
        (∀ i j, HolderOnWith L α (fun x ↦ a x i j) B₂) →
        HolderOnWith L α b B₂ → HolderOnWith L α c B₂ →
        (∀ x ∈ B₂, ‖b x‖ ≤ B) → (∀ x ∈ B₂, ‖c x‖ ≤ B) →
        ContDiffOn ℝ 2 u B₂ → (∀ x ∈ B₂, ‖u x‖ ≤ M) →
        (∀ r < 2, ∃ V : ℝ≥0, HolderOnWith V α (D₂ u) (closedBall (0 : Space) r)) →
        HolderOnWith K α (fun x ↦ schauderPrincipal a u x + schauderLower b c u x) B₂ →
        ∀ s t : ℝ, 0 ≤ s → s < t → t < 2 → ∀ x ∈ closedBall (0 : Space) s,
          ∀ y, dist x y ≤ (t - s) / 4 →
            dist (D₂ u x) (D₂ u y) ≤ C * (((t - s) / 4) ^ (-(2 + (α : ℝ))) * M +
              (K + L * M + (L + 8 * B) * schauderJetBound u t)) * dist x y ^ (α : ℝ) := by
  obtain ⟨C, hC, hS⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
      (n := n) hα hα1 lam Lam L
  refine ⟨C, hC, ?_⟩
  intro a b c u M K hEll hA hb hc hB hB' hu hM hV hF s t hs hst ht x hx y hxy
  let ρ := (t - s) / 4
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρ₁ : ρ ≤ 1 := by dsimp [ρ]; linarith
  have hCsub : closedBall x (2 * ρ) ⊆ closedBall (0 : Space) t := by
    intro z hz
    rw [mem_closedBall] at hz hx ⊢
    exact (dist_triangle z x 0).trans (by dsimp [ρ] at hz; linarith)
  have hSub : ball x (2 * ρ) ⊆ closedBall (0 : Space) t := ball_subset_closedBall.trans hCsub
  have hSdom := hSub.trans (closedBall_subset_ball ht)
  have hLow := holderOnWith_schauderLower hα1.le ht hu hM hb hc hB hB'
  let P := schauderJetBound u t
  let K' := K + (L * M + (L + 8 * B) * P)
  have hK : HolderOnWith K' α (schauderPrincipal a u) (ball x (2 * ρ)) := by
    have he : (fun x ↦ schauderPrincipal a u x + schauderLower b c u x) - schauderLower b c u =
        schauderPrincipal a u := by
      funext z
      exact add_sub_cancel_right _ _
    rw [← he]
    exact (hF.mono hSdom).sub (hLow.mono hSub)
  have hScale : L * ρ ^ (α : ℝ) ≤ L :=
    mul_le_of_le_one_right L.coe_nonneg (Real.rpow_le_one hρ.le hρ₁ α.coe_nonneg)
  have hV' (r : ℝ) (hr : r < 2 * ρ) :
      ∃ V : ℝ≥0, HolderOnWith V α (D₂ u) (closedBall x r) :=
    let ⟨V, hV⟩ := hV t ht
    ⟨V, hV.mono ((closedBall_subset_closedBall hr.le).trans hCsub)⟩
  have hE := TauCeti.PDE.uniformlyEllipticOn_iff.mp hEll
  have hEloc : TauCeti.PDE.UniformlyEllipticOn (ball x (2 * ρ)) a lam Lam :=
    TauCeti.PDE.uniformlyEllipticOn_iff.mpr ⟨hE.1, hE.2.1, fun {_} hz ↦ hE.2.2 (hSdom hz)⟩
  have h := hS hρ hEloc (fun i j ↦ (hA i j).mono hSdom) hScale (hu.mono hSdom)
    (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hM z (hSdom hz)) hV' hK
  have he := h.dist_le (mem_closedBall_self hρ.le) (mem_closedBall.mpr (dist_comm y x ▸ hxy))
  rw [Real.coe_toNNReal _ (by positivity)] at he
  convert he using 2
  push_cast [K']
  ring

/-- Compare the nearby-pair bound with the common bound for the covering argument. -/
private lemma schauderNearBound_le {α L B M K P ρ C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M) (hP : 0 ≤ P) (hK : 0 ≤ K)
    (hDa : 1 ≤ ρ ^ (-(2 + α))) (hDb : 1 ≤ ρ ^ (-α)) :
    let Q := L + 8 * B + 1
    let H := ρ ^ (-(2 + α)) * M + K + ρ ^ (-α) * P
    C₀ * (ρ ^ (-(2 + α)) * M + (K + L * M + (L + 8 * B) * P)) ≤ (C₀ * (Q + 1) + 2) * H := by
  let Q := L + 8 * B + 1
  let H := ρ ^ (-(2 + α)) * M + K + ρ ^ (-α) * P
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hLA : L * M ≤ Q * (ρ ^ (-(2 + α)) * M) := by
    have hL : L ≤ Q := by dsimp [Q]; linarith [hB]
    calc _ ≤ Q * M := mul_le_mul_of_nonneg_right hL hM
         _ ≤ _ := mul_le_mul_of_nonneg_left
           (le_mul_of_one_le_left hM hDa) (by dsimp [Q]; positivity)
  have hLP : (L + 8 * B) * P ≤ Q * (ρ ^ (-α) * P) := by
    have hL : L + 8 * B ≤ Q := by dsimp [Q]; linarith
    calc _ ≤ Q * P := mul_le_mul_of_nonneg_right hL hP
         _ ≤ _ := mul_le_mul_of_nonneg_left
           (le_mul_of_one_le_left hP hDb) (by dsimp [Q]; positivity)
  have he : ρ ^ (-(2 + α)) * M + (K + L * M + (L + 8 * B) * P) ≤ (Q + 1) * H := by
    dsimp only [H]
    nlinarith only [hLA, hLP, show 0 ≤ Q * K by positivity,
      show 0 ≤ ρ ^ (-α) * P by positivity]
  exact (mul_le_mul_of_nonneg_left he hC₀).trans (by nlinarith only [hH])

/-- A scaled principal-part estimate controls Hessian oscillation on an inner ball. The loss from
lower-order terms is bounded by the supremum of the first two derivatives on the larger ball. -/
private lemma exists_schauderHolderStep {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (lam Lam : ℝ) (L B : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : Space → Mat} {b : Space → Space} {c u : Space → ℝ} {M K : ℝ≥0},
        TauCeti.PDE.UniformlyEllipticOn B₂ a lam Lam →
        (∀ i j, HolderOnWith L α (fun x ↦ a x i j) B₂) →
        HolderOnWith L α b B₂ → HolderOnWith L α c B₂ →
        (∀ x ∈ B₂, ‖b x‖ ≤ B) → (∀ x ∈ B₂, ‖c x‖ ≤ B) →
        ContDiffOn ℝ 2 u B₂ → (∀ x ∈ B₂, ‖u x‖ ≤ M) →
        (∀ r < 2, ∃ V : ℝ≥0, HolderOnWith V α (D₂ u) (closedBall (0 : Space) r)) →
        HolderOnWith K α (fun x ↦ schauderPrincipal a u x + schauderLower b c u x) B₂ →
        ∀ s t : ℝ, 0 ≤ s → s < t → t < 2 →
          HolderOnWith (C * (((t - s) / 4) ^ (-(2 + (α : ℝ))) * M + K +
            ((t - s) / 4) ^ (-(α : ℝ)) * schauderJetBound u t)).toNNReal α
            (D₂ u) (closedBall (0 : Space) s) := by
  obtain ⟨C₀, hC₀, hS⟩ := exists_schauderHolderNear (n := n) hα hα1 lam Lam L B
  let Q : ℝ := (L : ℝ) + 8 * B + 1
  let C := C₀ * (Q + 1) + 2
  have hC : 0 < C := by dsimp [C, Q]; positivity
  refine ⟨C, hC, ?_⟩
  intro a b c u M K hEll hA hb hc hB hB' hu hM hV hF s t hs hst ht
  let ρ := (t - s) / 4
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρ₁ : ρ ≤ 1 := by dsimp [ρ]; linarith
  let P := schauderJetBound u t
  let H := ρ ^ (-(2 + (α : ℝ))) * M + K + ρ ^ (-(α : ℝ)) * P
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hDa : 1 ≤ ρ ^ (-(2 + (α : ℝ))) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ₁ (neg_nonpos.mpr (by positivity))
  have hDb : 1 ≤ ρ ^ (-(α : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ₁ (neg_nonpos.mpr (by positivity))
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ (mul_nonneg hC.le hH)]
  by_cases hxy : dist x y ≤ ρ
  · have hsmall := hS hEll hA hb hc hB hB' hu hM hV hF s t hs hst ht x hx y hxy
    refine hsmall.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
    change C₀ * (ρ ^ (-(2 + (α : ℝ))) * M + (K + L * M + (L + 8 * B) * P)) ≤ C * H
    exact schauderNearBound_le hC₀ L.coe_nonneg B.coe_nonneg M.coe_nonneg P.coe_nonneg
      K.coe_nonneg hDa hDb
  · have hx' := closedBall_subset_closedBall hst.le hx
    have hy' := closedBall_subset_closedBall hst.le hy
    have hd := (norm_sub_le _ _).trans
      (add_le_add (norm_le_schauderJetBound hu ht hx').2 (norm_le_schauderJetBound hu ht hy').2)
    have he : 1 ≤ ρ ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by
      rw [Real.rpow_neg hρ.le, ← div_eq_inv_mul]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hρ _)).2
        (by simpa using Real.rpow_le_rpow hρ.le (not_le.mp hxy).le α.coe_nonneg)
    rw [dist_eq_norm]
    calc
      _ ≤ (P : ℝ) + P := hd
      _ = 2 * (P : ℝ) := by ring
      _ ≤ 2 * P * (ρ ^ (-(α : ℝ)) * dist x y ^ (α : ℝ)) := le_mul_of_one_le_right (by positivity) he
      _ = (2 * (ρ ^ (-(α : ℝ)) * P)) * dist x y ^ (α : ℝ) := by ring
      _ ≤ C * H * dist x y ^ (α : ℝ) := by
        have hCP : 2 ≤ C := by
          dsimp only [C]
          exact le_add_of_nonneg_left (mul_nonneg hC₀ (by dsimp [Q]; positivity))
        have hPH : ρ ^ (-(α : ℝ)) * P ≤ H := by
          dsimp only [H]
          exact le_add_of_nonneg_left (by positivity)
        gcongr

/-- Interpolate both derivative norms inside the larger ball at scale `ε`. -/
private lemma schauderJetBound_le_interpolation {α H : ℝ≥0} {u : Space → ℝ}
    (hu : ContDiffOn ℝ 2 u B₂) {M : ℝ≥0} (hM : ∀ x ∈ B₂, ‖u x‖ ≤ M)
    {s t ε : ℝ} (ht : t < 2) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hs : s + 2 * ε ≤ t)
    (hH : HolderOnWith H α (D₂ u) (closedBall (0 : Space) t)) :
    (schauderJetBound u s : ℝ) ≤ 2 * M / ε ^ 2 + 3 * H * ε ^ (α : ℝ) := by
  refine schauderJetBound_le (by positivity) fun x hx ↦ ?_
  have hsub : closedBall x (2 * ε) ⊆ closedBall (0 : Space) t := by
    intro y hy
    rw [mem_closedBall] at hx hy ⊢
    exact (dist_triangle y x 0).trans (by linarith)
  have hsub' := (closedBall_subset_closedBall (by linarith : ε ≤ 2 * ε)).trans hsub
  have hdom := closedBall_subset_ball (x := (0 : Space)) ht
  have h₁ := hH.norm_fderiv_le_of_contDiffOn isOpen_ball hu hdom
    (fun z hz ↦ hM z (hdom hz)) hε hsub'
  have h₂ := hH.norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball hu hdom
    (fun z hz ↦ hM z (hdom hz)) hε hsub
  refine ⟨h₁.trans ?_, h₂⟩
  rw [Real.rpow_add hε, Real.rpow_one]
  have hA : (M : ℝ) / ε ≤ 2 * M / ε ^ 2 := by
    rw [div_le_div_iff₀ hε (by positivity)]
    have h := mul_le_mul_of_nonneg_left hε₁ (mul_nonneg M.coe_nonneg hε.le)
    nlinarith only [h, mul_nonneg M.coe_nonneg hε.le]
  have hB : (H : ℝ) * (ε * ε ^ (α : ℝ)) ≤ 3 * H * ε ^ (α : ℝ) := by
    have hb : (H : ℝ) * ε ≤ 3 * H := by
      have h := mul_le_mul_of_nonneg_left hε₁ H.coe_nonneg
      linarith only [h, H.coe_nonneg]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hε.le _)
  exact add_le_add hA hB

/-- The arithmetic of interpolating a scaled Hölder bound, with a small coefficient of the outer
jet supremum. -/
private lemma schauderJetBound_step_arithmetic {α C κ ρ M K P : ℝ}
    (hα : 0 ≤ α) (hC : 0 ≤ C) (hκ : 0 < κ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hP : 0 ≤ P) (hSmall : 3 * C * κ ^ α ≤ 1 / 2) :
    2 * M / (κ * ρ) ^ 2 + 3 * (C * (ρ ^ (-(2 + α)) * M + K + ρ ^ (-α) * P)) *
        (κ * ρ) ^ α ≤ 1 / 2 * P + (2 / κ ^ 2 + 1) * (M / ρ ^ 2) + K := by
  have hA : ρ ^ (-(2 + α)) * ρ ^ α = (ρ ^ 2)⁻¹ := by
    rw [← Real.rpow_add hρ, show -(2 + α) + α = -(2 : ℝ) by ring,
      Real.rpow_neg hρ.le, Real.rpow_two]
  have hB : ρ ^ (-α) * ρ ^ α = 1 := by
    rw [← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero]
  have hC₀ : 0 ≤ 3 * C * κ ^ α := by positivity
  have hD : ρ ^ α * K ≤ K :=
    mul_le_of_le_one_left hK (Real.rpow_le_one hρ.le hρ₁ hα)
  have hE : 2 * M / (κ * ρ) ^ 2 = (2 / κ ^ 2) * (M / ρ ^ 2) := by ring
  rw [hE, Real.mul_rpow hκ.le hρ.le]
  have he : 3 * (C * (ρ ^ (-(2 + α)) * M + K + ρ ^ (-α) * P)) * (κ ^ α * ρ ^ α) =
      (3 * C * κ ^ α) * (M / ρ ^ 2 + ρ ^ α * K + P) := by
    calc
      _ = (3 * C * κ ^ α) * ((ρ ^ (-(2 + α)) * ρ ^ α) * M + ρ ^ α * K +
          (ρ ^ (-α) * ρ ^ α) * P) := by ring
      _ = _ := by rw [hA, hB, one_mul, div_eq_mul_inv, mul_comm ((ρ ^ 2)⁻¹) M]
  rw [he]
  have hM' : (3 * C * κ ^ α) * (M / ρ ^ 2) ≤ 1 * (M / ρ ^ 2) :=
    mul_le_mul_of_nonneg_right (hSmall.trans (by norm_num)) (by positivity)
  have hK' : (3 * C * κ ^ α) * (ρ ^ α * K) ≤ K := by
    exact (mul_le_mul_of_nonneg_left hD hC₀).trans
      (mul_le_of_le_one_left hK (hSmall.trans (by norm_num)))
  have hP' := mul_le_mul_of_nonneg_right hSmall hP
  linarith only [hM', hK', hP']

/-- The supremum of the derivatives on a smaller ball satisfies the absorption inequality. -/
private lemma schauderJetBound_step {α : ℝ≥0} {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hSmall : 3 * C * κ ^ (α : ℝ) ≤ 1 / 2) {u : Space → ℝ} (hu : ContDiffOn ℝ 2 u B₂)
    {M K : ℝ≥0} (hM : ∀ x ∈ B₂, ‖u x‖ ≤ M) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < 2)
    (hH : HolderOnWith (C * (((t - s) / 8) ^ (-(2 + (α : ℝ))) * M + K +
      ((t - s) / 8) ^ (-(α : ℝ)) * schauderJetBound u t)).toNNReal α
      (D₂ u) (closedBall (0 : Space) ((s + t) / 2))) :
    (schauderJetBound u s : ℝ) ≤ 1 / 2 * schauderJetBound u t +
      (64 * (2 / κ ^ 2 + 1) * M) * (t - s) ^ (-(2 : ℝ)) + K := by
  let ρ := (t - s) / 8
  let ε := κ * ρ
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρ₁ : ρ ≤ 1 := by dsimp [ρ]; linarith
  have hε : 0 < ε := mul_pos hκ hρ
  have hε' : ε ≤ ρ := mul_le_of_le_one_left hρ.le hκ₁
  have hε₁ : ε ≤ 1 := hε'.trans hρ₁
  have hsub : s + 2 * ε ≤ (s + t) / 2 := by dsimp [ρ] at hε'; linarith
  have hB := schauderJetBound_le_interpolation hu hM (by linarith : (s + t) / 2 < 2)
    hε hε₁ hsub hH
  rw [Real.coe_toNNReal _ (by positivity)] at hB
  apply hB.trans
  have he := schauderJetBound_step_arithmetic α.coe_nonneg hC hκ hρ hρ₁
    M.coe_nonneg K.coe_nonneg (schauderJetBound u t).coe_nonneg hSmall
  convert he using 1
  rw [Real.rpow_neg (by linarith : 0 ≤ t - s), Real.rpow_two]
  dsimp only [ρ]
  field_simp [show t - s ≠ 0 by linarith]
  ring

/-- Use the absorbed jet bound in the final Hessian oscillation estimate. -/
private lemma schauderFinalHolder_bound {C₀ D H M K P a b : ℝ} (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D)
    (hH : H = C₀ * (a + 1 + b * D)) (hM : 0 ≤ M) (hK : 0 ≤ K) (hP : P ≤ D * (M + K))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : C₀ * (a * M + K + b * P) ≤ (D + H + 1) * (M + K) := by
  calc
    _ ≤ H * (M + K) := by
      rw [hH, mul_assoc, add_mul, add_mul, one_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) hC₀
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hK) ha
      · exact le_add_of_nonneg_left hM
      · exact mul_le_mul_of_nonneg_left hP hb
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hD]) (add_nonneg hM hK)

/-- Quantitative interior Schauder estimate with lower-order terms, for a solution whose
Hessian is locally Hölder. The constant depends only on the indicated bounds. -/
private theorem exists_interior_schauder_bound_of_holder {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (lam Lam : ℝ) (L B : ℝ≥0) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ {a : Space → Mat} {b : Space → Space} {c u : Space → ℝ} {M K : ℝ≥0},
        TauCeti.PDE.UniformlyEllipticOn B₂ a lam Lam →
        (∀ i j, HolderOnWith L α (fun x ↦ a x i j) B₂) →
        HolderOnWith L α b B₂ → HolderOnWith L α c B₂ →
        (∀ x ∈ B₂, ‖b x‖ ≤ B) → (∀ x ∈ B₂, ‖c x‖ ≤ B) →
        ContDiffOn ℝ 2 u B₂ → (∀ x ∈ B₂, ‖u x‖ ≤ M) →
        (∀ r < 2, ∃ V : ℝ≥0, HolderOnWith V α (D₂ u) (closedBall (0 : Space) r)) →
        HolderOnWith K α (fun x ↦ schauderPrincipal a u x + schauderLower b c u x) B₂ →
        HolderOnWith (C * (M + K)) α (D₂ u) (closedBall (0 : Space) 1) ∧
          ∀ x ∈ closedBall (0 : Space) 1, ‖D₁ u x‖ ≤ C * (M + K) ∧ ‖D₂ u x‖ ≤ C * (M + K) := by
  obtain ⟨C₀, hC₀, hstep⟩ := exists_schauderHolderStep (n := n) hα hα1 lam Lam L B
  obtain ⟨κ, hκ, hκ₁, hsmall⟩ := Real.exists_pos_le_one_mul_rpow_le (3 * C₀)
    (NNReal.coe_pos.mpr hα) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨A, hA, habs⟩ := exists_le_mul_mul_rpow_add_of_le_mul_add (θ := 1 / 2) (by norm_num)
    (by norm_num) 2
  let P := 64 * (2 / κ ^ 2 + 1)
  let D := A * (16 * P + 1)
  let H := C₀ * ((1 / 8 : ℝ) ^ (-(2 + (α : ℝ))) + 1 + (1 / 8 : ℝ) ^ (-(α : ℝ)) * D)
  have hD : 0 ≤ D := by dsimp [D, P]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let C : ℝ≥0 := (D + H + 1).toNNReal
  have hC : (C : ℝ) = D + H + 1 := Real.coe_toNNReal _ (by positivity)
  refine ⟨C, NNReal.coe_pos.mp (by rw [hC]; positivity), ?_⟩
  intro a b c u M K hEll hLa hb hc hbB hcB hu hM hV hF
  have hStep := hstep hEll hLa hb hc hbB hcB hu hM hV hF
  let J := fun r : ℝ ↦ (schauderJetBound u r : ℝ)
  have hJB : BddAbove (J '' Icc (3 / 2) (7 / 4)) := by
    refine ⟨J (7 / 4), ?_⟩
    rintro y ⟨r, hr, rfl⟩
    exact NNReal.coe_le_coe.mpr (schauderJetBound_mono hu hr.2 (by norm_num))
  have hAbs (s t : ℝ) (hs : 3 / 2 ≤ s) (hst : s < t) (ht : t ≤ 7 / 4) :
      J s ≤ 1 / 2 * J t + (P * M) * (t - s) ^ (-(2 : ℝ)) + K := by
    have h := hStep ((s + t) / 2) t (by linarith) (by linarith) (by linarith)
    have he : (t - (s + t) / 2) / 4 = (t - s) / 8 := by ring
    rw [he] at h
    exact schauderJetBound_step hC₀.le hκ hκ₁ hsmall hu hM (by linarith) hst (by linarith) h
  have hJ := habs (show (3 : ℝ) / 2 < 7 / 4 by norm_num) (A := P * M) (B := K)
    (by dsimp [P]; positivity) K.coe_nonneg hJB hAbs
  have he : ((7 : ℝ) / 4 - 3 / 2) ^ (-(2 : ℝ)) = 16 := by
    norm_num [show ((7 : ℝ) / 4 - 3 / 2) = 1 / 4 by norm_num, Real.rpow_neg, Real.rpow_two]
  rw [he] at hJ
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hJi : J (3 / 2) ≤ D * (M + K) := by
    apply hJ.trans
    dsimp only [D]
    conv_rhs => rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA.le
    nlinarith only [mul_nonneg hP K.coe_nonneg, M.coe_nonneg]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have h := hStep 1 (3 / 2) (by norm_num) (by norm_num) (by norm_num)
    refine h.mono_const (NNReal.coe_le_coe.mp ?_)
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_mul, hC]
    norm_num only [show ((3 : ℝ) / 2 - 1) / 4 = 1 / 8 by norm_num]
    change C₀ * ((1 / 8 : ℝ) ^ (-(2 + (α : ℝ))) * M + K + (1 / 8 : ℝ) ^ (-(α : ℝ)) * J (3 / 2)) ≤ _
    exact schauderFinalHolder_bound hC₀.le hD rfl M.coe_nonneg K.coe_nonneg hJi
      (by positivity) (by positivity)
  · have h := norm_le_schauderJetBound hu (show (3 : ℝ) / 2 < 2 by norm_num)
      (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 3 / 2) hx)
    have hJ' : J (3 / 2) ≤ C * (M + K) := by
      exact hJi.trans (mul_le_mul_of_nonneg_right (by rw [hC]; linarith only [hH]) (by positivity))
    exact ⟨h.1.trans hJ', h.2.trans hJ'⟩

/-- The selected coordinate entry of the Hessian is evaluation of its Fréchet tensor. -/
private def schauderSecondEntry (u : Space → ℝ) (i j : Fin (n + 1)) (x : Space) : ℝ :=
  D₂ u x ![e i, e j]

private lemma schauderSecondEntry_eq (u : Space → ℝ) (i j : Fin (n + 1)) (x : Space) :
    schauderSecondEntry u i j x = D₁ (D₁ u) x (e i) (e j) := by
  simp [schauderSecondEntry, iteratedFDeriv_two_apply]

private lemma continuous_schauderSecondEntry {u : Space → ℝ} (hu : ContDiff ℝ 2 u)
    (i j : Fin (n + 1)) : Continuous (schauderSecondEntry u i j) := by
  let eval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Space) ℝ ![e i, e j]
  have hD : Continuous (D₂ u) := hu.continuous_iteratedFDeriv (by norm_num)
  exact eval.continuous.comp hD

private lemma schauderSecondEntry_mollify {u : Space → ℝ} (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) (ρ : ContDiffBump (0 : Space)) (i j : Fin (n + 1)) :
    schauderSecondEntry (schauderMollify ρ u) i j =
      schauderMollify ρ (schauderSecondEntry u i j) := by
  funext x
  unfold schauderSecondEntry
  rw [schauderMollify_eq_convolution,
    huc.iteratedFDeriv_normed_convolution hu ρ (by norm_num : (2 : ℕ) ≤ (2 : ℕ∞)),
    convolution_lsmul_swap]
  have hD : Continuous (D₂ u) := hu.continuous_iteratedFDeriv (by norm_num)
  have hK := (schauderKernel_integrable ρ x)
  have hB := ((huc.iteratedFDeriv 2).norm).isCompact_range hD.norm |>.bddAbove
  obtain ⟨B, hB⟩ := hB
  have hI : Integrable (fun z ↦ schauderKernel ρ x z • D₂ u z) vol :=
    hK.smul_bdd B hD.aestronglyMeasurable (.of_forall fun z ↦ hB (mem_range_self z))
  change (∫ z, schauderKernel ρ x z • D₂ u z ∂vol) ![e i, e j] = _
  rw [ContinuousMultilinearMap.integral_apply hI]
  rfl

/-- The scalar Hölder functions used in the commutator may be extended by zero off the
compact sampling region. -/
private lemma schauder_indicator_data {f : Space → ℝ} {S : Set Space} (hS : IsCompact S)
    {α L : ℝ≥0} (hα : 0 < α) (hL : HolderOnWith L α f S) :
    AEStronglyMeasurable (S.indicator f) vol ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖S.indicator f x‖ ≤ B) ∧
      HolderOnWith L α (S.indicator f) S := by
  refine ⟨(aestronglyMeasurable_indicator_iff hS.measurableSet).mpr
    ((hL.continuousOn hα).aestronglyMeasurable hS.measurableSet), ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hS.bddAbove_image (hL.continuousOn hα).norm
    refine ⟨max B 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · rw [indicator_of_notMem hx, norm_zero]
      exact le_max_right _ _
  · exact hL.congr (fun _ hx ↦ (indicator_of_mem hx _).symm)

/-- A finite sum of normalized averages can be averaged term by term. -/
private lemma schauderMollify_sum {ι : Type*} (I : Finset ι) (ρ : ContDiffBump (0 : Space))
    {f : ι → Space → ℝ} {x : Space} (hF : ∀ i ∈ I, AEStronglyMeasurable (f i) vol)
    (hB : ∀ i ∈ I, ∃ B : ℝ, ∀ z, ‖f i z‖ ≤ B) :
    schauderMollify ρ (fun z ↦ ∑ i ∈ I, f i z) x = ∑ i ∈ I, schauderMollify ρ (f i) x := by
  simp only [schauderMollify, Finset.mul_sum]
  apply integral_finsetSum
  intro i hi
  obtain ⟨B, hB⟩ := hB i hi
  exact (schauderKernel_integrable ρ x).mul_bdd (hF i hi) (.of_forall hB)

/-- A compactly supported `C²` function has uniformly bounded jets of orders zero to two. -/
private lemma schauder_globalJet_bound {u : Space → ℝ} (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ B := by
  have hC (k : ℕ) (hk : k ≤ 2) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ B := by
    have H := (hu.continuous_iteratedFDeriv (by exact_mod_cast hk)).norm
    obtain ⟨B, hB⟩ := H.bddAbove_range_of_hasCompactSupport ((huc.iteratedFDeriv k).norm)
    exact ⟨B, (norm_nonneg _).trans (hB (mem_range_self 0)), fun x ↦ hB (mem_range_self x)⟩
  obtain ⟨B₀, hB₀, h₀⟩ := hC 0 (by decide)
  obtain ⟨B₁, hB₁, h₁⟩ := hC 1 (by decide)
  obtain ⟨Btwo, hB₂, h₂⟩ := hC 2 le_rfl
  refine ⟨B₀ + B₁ + Btwo, by positivity, fun k hk x ↦ ?_⟩
  interval_cases k
  · linarith only [h₀ x, hB₁, hB₂]
  · linarith only [h₁ x, hB₀, hB₂]
  · linarith only [h₂ x, hB₀, hB₁]

private lemma schauderSecondEntry_has_bound {u : Space → ℝ} (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) (i j : Fin (n + 1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖schauderSecondEntry u i j z‖ ≤ B := by
  obtain ⟨B, hB, h⟩ := schauder_globalJet_bound hu huc
  refine ⟨B, hB, fun z ↦ ?_⟩
  apply ((D₂ u z).le_opNorm ![e i, e j]).trans
  have hP : ∏ k : Fin 2, ‖(![e i, e j] : Fin 2 → Space) k‖ = 1 := by
    rw [Fin.prod_univ_two]
    simp
  rw [hP, mul_one]
  exact h 2 le_rfl z

private lemma schauder_principal_product_data {a : Space → Mat} {u : Space → ℝ}
    (hu : ContDiff ℝ 2 u) (ha : ∀ i j, AEStronglyMeasurable (fun z ↦ a z i j) vol)
    (hA : ∀ i j, ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖a z i j‖ ≤ B)
    (hH : ∀ i j, ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖schauderSecondEntry u i j z‖ ≤ B) :
    AEStronglyMeasurable (schauderPrincipal a u) vol ∧
      ∃ B : ℝ, ∀ z, ‖schauderPrincipal a u z‖ ≤ B := by
  classical
  have he : schauderPrincipal a u = fun z ↦ ∑ i, ∑ j, a z i j * schauderSecondEntry u i j z := by
    funext z
    simp only [schauderPrincipal, smul_eq_mul, schauderSecondEntry_eq]
  rw [he]
  refine ⟨Finset.aestronglyMeasurable_fun_sum _ (fun i _ ↦
    Finset.aestronglyMeasurable_fun_sum _ (fun j _ ↦
      (ha i j).mul (continuous_schauderSecondEntry hu i j).aestronglyMeasurable)), ?_⟩
  choose A hA₀ hA using hA
  choose H _ hH using hH
  refine ⟨∑ i, ∑ j, A i j * H i j, fun z ↦ ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  rw [norm_mul]
  exact mul_le_mul (hA i j z) (hH i j z) (norm_nonneg _) (hA₀ i j)

private lemma schauder_principal_mollify_eq {a a' : Space → Mat} {u : Space → ℝ}
    (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) {x : Space} (heq : a' x = a x)
    (ha : ∀ i j, AEStronglyMeasurable (fun z ↦ a' z i j) vol)
    (hA : ∀ i j, ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖a' z i j‖ ≤ B)
    (hH : ∀ i j, ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖schauderSecondEntry u i j z‖ ≤ B)
    (ρ : ContDiffBump (0 : Space)) :
    schauderPrincipal a (schauderMollify ρ u) x = schauderMollify ρ (schauderPrincipal a' u) x +
      ∑ i, ∑ j, schauderComm ρ (fun z ↦ a' z i j) (schauderSecondEntry u i j) x := by
  classical
  let f := fun (i j : Fin (n + 1)) z ↦ a' z i j * schauderSecondEntry u i j z
  have hMeas (i j : Fin (n + 1)) : AEStronglyMeasurable (f i j) vol :=
    (ha i j).mul (continuous_schauderSecondEntry hu i j).aestronglyMeasurable
  have hBound (i j : Fin (n + 1)) : ∃ B : ℝ, ∀ z, ‖f i j z‖ ≤ B := by
    obtain ⟨A, hA₀, hA⟩ := hA i j
    obtain ⟨H, _, hH⟩ := hH i j
    refine ⟨A * H, fun z ↦ ?_⟩
    dsimp only [f]
    rw [norm_mul]
    exact mul_le_mul (hA z) (hH z) (norm_nonneg _) hA₀
  choose B hB using hBound
  have he : schauderPrincipal a' u = fun z ↦ ∑ i, ∑ j, f i j z := by
    funext z
    simp only [schauderPrincipal, smul_eq_mul, f, schauderSecondEntry_eq]
  rw [he, schauderMollify_sum Finset.univ ρ (fun i _ ↦ by
    classical
    exact Finset.aestronglyMeasurable_fun_sum _ (fun j _ ↦ hMeas i j))
    (fun i _ ↦ ⟨∑ j, B i j, fun z ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hB i j z)⟩)]
  simp_rw [schauderMollify_sum Finset.univ ρ (fun j _ ↦ hMeas _ j) (fun j _ ↦ ⟨_, hB _ j⟩)]
  simp only [← Finset.sum_add_distrib, schauderComm, f, add_sub_cancel,
    schauderPrincipal, smul_eq_mul, ← schauderSecondEntry_eq, schauderSecondEntry_mollify hu huc,
    heq]

private lemma holderOnWith_schauder_finsetSum {ι : Type*} (I : Finset ι) {s : Set Space}
    {α : ℝ≥0} {C : ι → ℝ≥0} {f : ι → Space → ℝ}
    (hf : ∀ i ∈ I, HolderOnWith (C i) α (f i) s) :
    HolderOnWith (∑ i ∈ I, C i) α (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp
  | @insert i I hi hI =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self _ _)).add
        (hI fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma schauderPrincipal_of_ext_eq {a a' : Space → Mat} {u u' : Space → ℝ} {S : Set Space}
    (ha : EqOn a' a S) (hu : ∀ x ∈ S, u' =ᶠ[𝓝 x] u) :
    EqOn (schauderPrincipal a' u') (schauderPrincipal a u) S := by
  intro x hx
  have he : D₁ (D₁ u') x = D₁ (D₁ u) x := ((hu x hx).fderiv (𝕜 := ℝ)).fderiv_eq
  simp only [schauderPrincipal, ha hx, he]

/-- Principal parts of the mollified functions are uniformly Hölder, with the commutator
accounting for the difference between multiplication and convolution. -/
private lemma exists_holderOnWith_schauderPrincipal_mollify {α : ℝ≥0} (hα : 0 < α) (hα₁ : α ≤ 1)
    {a : Space → Mat} {u w : Space → ℝ} (hw : ContDiff ℝ 2 w) (hwc : HasCompactSupport w)
    {s S : Set Space} (hS : IsCompact S) (hs : s ⊆ S) {L K : ℝ≥0}
    (hA : ∀ i j, HolderOnWith L α (fun x ↦ a x i j) S)
    (hu : ∀ x ∈ S, w =ᶠ[𝓝 x] u)
    (hF : HolderOnWith K α (schauderPrincipal a u) S)
    {R : ℝ} (hR : 0 < R) (hBuffer : ∀ x ∈ s, ∀ z, dist x z < R → z ∈ S) :
    ∃ C : ℝ≥0, ∀ N : ℕ,
      HolderOnWith C α (schauderPrincipal a
        (schauderMollify (ContDiffBump.shrinking (c := (0 : Space)) hR N) w)) s := by
  classical
  let a' : Space → Mat := S.indicator a
  have haEq : EqOn a' a S := fun _ hx ↦ indicator_of_mem hx _
  have hEntry (i j : Fin (n + 1)) : (fun x ↦ a' x i j) = S.indicator (fun x ↦ a x i j) := by
    funext x
    by_cases hx : x ∈ S <;> simp [a', indicator_of_mem, indicator_of_notMem, hx]
  have haData (i j : Fin (n + 1)) := schauder_indicator_data hS hα (hA i j)
  simp_rw [← hEntry] at haData
  have hH (i j : Fin (n + 1)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖schauderSecondEntry w i j z‖ ≤ B :=
    schauderSecondEntry_has_bound hw hwc i j
  have hData := schauder_principal_product_data hw (fun i j ↦ (haData i j).1)
    (fun i j ↦ (haData i j).2.1) hH
  have hFS : HolderOnWith K α (schauderPrincipal a' w) S :=
    hF.congr (schauderPrincipal_of_ext_eq haEq hu).symm
  have hComm (i j : Fin (n + 1)) : ∃ C : ℝ≥0, ∀ N : ℕ,
      HolderOnWith C α (schauderComm (ContDiffBump.shrinking (c := (0 : Space)) hR N)
        (fun z ↦ a' z i j) (schauderSecondEntry w i j)) s := by
    obtain ⟨A, _, hAb⟩ := (haData i j).2.1
    obtain ⟨B, _, hHb⟩ := hH i j
    exact holderOnWith_schauderComm_shrinking (haData i j).1
      (continuous_schauderSecondEntry hw i j).aestronglyMeasurable hAb hHb hα₁
      (haData i j).2.2 hs hR hBuffer
  choose C hC using hComm
  refine ⟨K + ∑ i, ∑ j, C i j, fun N ↦ ?_⟩
  let ρ := ContDiffBump.shrinking (c := (0 : Space)) hR N
  obtain ⟨hMeas, M, hM⟩ := hData
  have hV := holderOnWith_schauderMollify (ρ := ρ) (s := s) hFS hMeas hM fun x hx z hz ↦ by
    have hρ : ρ.rOut ≤ R := (ContDiffBump.rOut_shrinking hR N).trans_le
      (div_le_self hR.le (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    apply hBuffer x hx
    rw [dist_eq_norm, show x - (x - z) = z by abel]
    exact (mem_ball_zero_iff.mp hz).trans_le hρ
  have hsum := holderOnWith_schauder_finsetSum Finset.univ (fun i _ ↦
    holderOnWith_schauder_finsetSum Finset.univ (fun j _ ↦ hC i j N))
  refine (hV.add hsum).congr fun x hx ↦ ?_
  exact (schauder_principal_mollify_eq hw hwc (haEq (hs hx)) (fun i j ↦ (haData i j).1)
    (fun i j ↦ (haData i j).2.1) hH ρ).symm

/-- Mollification preserves uniform bounds for the function and its first two derivatives. -/
private lemma schauderMollifiedJet_bound {u : Space → ℝ} (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) :
    ∃ B : ℝ≥0, ∀ (ρ : ContDiffBump (0 : Space)) (x : Space),
      |schauderMollify ρ u x| ≤ B ∧ ‖D₁ (schauderMollify ρ u) x‖ ≤ B ∧
        ‖D₂ (schauderMollify ρ u) x‖ ≤ B := by
  obtain ⟨B, hB, h⟩ := schauder_globalJet_bound hu huc
  refine ⟨⟨B, hB⟩, fun ρ x ↦ ?_⟩
  have he (k : ℕ) (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k (schauderMollify ρ u) x‖ ≤ B := by
    rw [schauderMollify_eq_convolution,
      huc.iteratedFDeriv_normed_convolution hu ρ (by exact_mod_cast hk)]
    exact ρ.norm_normed_convolution_le (h k hk) x
  refine ⟨?_, ?_, he 2 le_rfl⟩
  · change |schauderMollify ρ u x| ≤ B
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using he 0 (Nat.zero_le _)
  · change ‖D₁ (schauderMollify ρ u) x‖ ≤ B
    simpa only [norm_iteratedFDeriv_one] using he 1 (by decide)

/-- The Hessian of a compactly supported smooth function is Hölder on the outer ball. -/
private lemma schauderSmoothHessian_holder {u : Space → ℝ} {α : ℝ≥0} (hα : α ≤ 1)
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    ∃ H : ℝ≥0, HolderOnWith H α (D₂ u) B₂ := by
  have hD : ContDiff ℝ ∞ (D₂ u) := hu.iteratedFDeriv_right (by simp)
  have hDc := huc.iteratedFDeriv (𝕜 := ℝ) 2
  obtain ⟨Y, hY, h⟩ := hDc.exists_bound_iteratedFDeriv hD 1
  let P : ℝ≥0 := ⟨Y, hY⟩
  have hLip : LipschitzOnWith P (D₂ u) B₂ :=
    (convex_ball (0 : Space) 2).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ hD.differentiable (by simp) x) (fun x _ ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one]
        exact h 1 le_rfl x)
  refine ⟨4 * P, schauder_holderOnWith_of_lipschitzOnWith hα hLip fun x hx y hy ↦ ?_⟩
  exact (dist_triangle_right x y (0 : Space)).trans (by
    have hx' := mem_ball.mp hx
    have hy' := mem_ball.mp hy
    linarith)

/-- Use the compact-set Schauder estimate on the approximants and take the pointwise Hessian
limit with its common Hölder constant. -/
private lemma schauderHessian_holder_of_mollify_bound {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    {lam Lam : ℝ} {a : Space → Mat} {L : ℝ≥0}
    (hEll : TauCeti.PDE.UniformlyEllipticOn B₂ a lam Lam)
    (ha : ∀ i j, HolderOnWith L α (fun x ↦ a x i j) B₂)
    {u w : Space → ℝ} (hw : ContDiff ℝ 2 w) (hwc : HasCompactSupport w) {R : ℝ} (hR : 0 < R)
    {J U S : Set Space} (hwEq : ∀ x ∈ S, w =ᶠ[𝓝 x] u) (hJc : IsCompact J) (hUo : IsOpen U)
    (hJ : J ⊆ U) (hU : U ⊆ S) (hS : S ⊆ B₂) {C : ℝ≥0}
    (hC : ∀ N : ℕ, HolderOnWith C α (schauderPrincipal a
      (schauderMollify (ContDiffBump.shrinking (c := (0 : Space)) hR N) w)) U) :
    ∃ V : ℝ≥0, HolderOnWith V α (D₂ u) J := by
  have hJB := hJ.trans (hU.trans hS)
  have hA₀ (x : Space) (hx : x ∈ J) :
      ∃ r > 0, ∃ K : ℝ≥0, ∀ i j, HolderOnWith K α (fun y ↦ a y i j) (ball x r) := by
    obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds (hJB hx))
    exact ⟨r, hr, L, fun i j ↦ (ha i j).mono hR⟩
  have hE := TauCeti.PDE.uniformlyEllipticOn_iff.mp hEll
  have hEllJ (x : Space) (hx : x ∈ J) :
      ∃ lam' : ℝ, 0 < lam' ∧ ∀ ξ : Space, lam' * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ :=
    ⟨lam, hE.1, (hE.2.2 (hJB hx)).1⟩
  obtain ⟨A, hA⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv_of_holderOnWith
      hα hα₁ hUo hJc hJ hA₀ hEllJ
  obtain ⟨B, hB⟩ := schauderMollifiedJet_bound hw hwc
  let ρ := fun N : ℕ ↦ ContDiffBump.shrinking (c := (0 : Space)) hR N
  let g := fun N : ℕ ↦ schauderMollify (ρ N) w
  refine ⟨A * (C + B), HolderOnWith.of_tendsto (l := atTop) (u := fun N ↦ D₂ (g N)) ?_ ?_⟩
  · intro x hx
    have hlim := hwc.tendstoUniformly_iteratedFDeriv_normed_convolution (μ := vol) hw
      (ContDiffBump.tendsto_rOut_shrinking hR (c := (0 : Space))) (by norm_num : (2 : ℕ) ≤ (2 : ℕ∞))
    have he := ((hwEq x (hU (hJ hx))).iteratedFDeriv ℝ 2).eq_of_nhds
    rw [← he]
    simpa only [g, ρ, schauderMollify_eq_convolution] using hlim.tendsto_at x
  · refine .of_forall fun N ↦ ?_
    have hgc : ContDiff ℝ ∞ (g N) := by
      dsimp only [g]
      rw [schauderMollify_eq_convolution]
      exact (ρ N).hasCompactSupport_normed.contDiff_convolution_left _ (ρ N).contDiff_normed
        hw.continuous.locallyIntegrable
    have hgs : HasCompactSupport (g N) := by
      dsimp only [g]
      rw [schauderMollify_eq_convolution]
      exact ((isCompact_closedBall _ _).add hwc).of_isClosed_subset (isClosed_tsupport _)
        (ρ N).tsupport_normed_convolution_subset
    obtain ⟨V, hV⟩ := schauderSmoothHessian_holder hα₁.le hgc hgs
    exact hA (hgc.of_le (by simp)).contDiffOn
      (fun x _ ↦ (hB (ρ N) x).1) (fun x _ ↦ (hB (ρ N) x).2.1) (fun x _ ↦ (hB (ρ N) x).2.2)
      (fun S hSU _ ↦ ⟨V, hV.mono (hSU.trans (hU.trans hS))⟩) (hC N)

/-- A uniform Hölder bound for the principal parts of smooth approximants passes to the Hessian
of the original solution on smaller closed balls. -/
private lemma schauderHessian_holder_of_principal {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    {lam Lam : ℝ} {a : Space → Mat} {u : Space → ℝ}
    (hEll : TauCeti.PDE.UniformlyEllipticOn B₂ a lam Lam)
    {L : ℝ≥0} (ha : ∀ i j, HolderOnWith L α (fun x ↦ a x i j) B₂)
    (hu : ContDiffOn ℝ 2 u B₂)
    (hF : ∀ r < 2, ∃ K : ℝ≥0, HolderOnWith K α (schauderPrincipal a u) (closedBall (0 : Space) r))
    (r : ℝ) (hr : r < 2) : ∃ V : ℝ≥0, HolderOnWith V α (D₂ u) (closedBall (0 : Space) r) := by
  let s := (r + 2) / 2
  let t := (s + 2) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hst : s < t := by dsimp [t, s]; linarith
  have ht : t < 2 := by dsimp [t, s]; linarith
  let S := closedBall (0 : Space) t
  let U := ball (0 : Space) s
  let J := closedBall (0 : Space) r
  have hS : S ⊆ B₂ := closedBall_subset_ball ht
  have hU : U ⊆ S := ball_subset_closedBall.trans (closedBall_subset_closedBall hst.le)
  have hJ : J ⊆ U := closedBall_subset_ball hrs
  obtain ⟨w, hw, hwc, _, _, hwEq⟩ := hu.exists_contDiff_eventuallyEq_on_isCompact
    (isCompact_closedBall _ _) isOpen_ball hS
  obtain ⟨K, hK⟩ := hF t ht
  let R := t - s
  have hR : 0 < R := sub_pos.mpr hst
  have hBuffer (x : Space) (hx : x ∈ U) (z : Space) (hz : dist x z < R) : z ∈ S := by
    rw [mem_closedBall, dist_comm z _]
    have he := dist_triangle (0 : Space) x z
    rw [dist_comm (0 : Space) x] at he
    exact he.trans (by have hx' := mem_ball.mp hx; change dist x z < t - s at hz; linarith)
  obtain ⟨C, hC⟩ := exists_holderOnWith_schauderPrincipal_mollify hα hα₁.le hw hwc
    (isCompact_closedBall _ _) hU (fun i j ↦ (ha i j).mono hS) hwEq hK hR hBuffer
  exact schauderHessian_holder_of_mollify_bound hα hα₁ hEll ha hw hwc hR hwEq
    (isCompact_closedBall _ _) isOpen_ball hJ hU hS hC

/-- Interior Schauder estimate on concentric balls for classical `C²` solutions of a linear
operator with Hölder coefficients, including the first- and zeroth-order terms. -/
theorem exists_interior_schauder_bound {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    (lam Lam : ℝ) (L B : ℝ≥0) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ {a : Space → Mat} {b : Space → Space} {c u : Space → ℝ} {M K : ℝ≥0},
        TauCeti.PDE.UniformlyEllipticOn B₂ a lam Lam →
        (∀ i j, HolderOnWith L α (fun x ↦ a x i j) B₂) →
        HolderOnWith L α b B₂ → HolderOnWith L α c B₂ →
        (∀ x ∈ B₂, ‖b x‖ ≤ B) → (∀ x ∈ B₂, ‖c x‖ ≤ B) →
        ContDiffOn ℝ 2 u B₂ → (∀ x ∈ B₂, ‖u x‖ ≤ M) →
        HolderOnWith K α (fun x ↦ (∑ i, ∑ j, a x i j * D₁ (D₁ u) x (e i) (e j)) +
          D₁ u x (b x) + c x * u x) B₂ →
        HolderOnWith (C * (M + K)) α (D₂ u) (closedBall (0 : Space) 1) ∧
          ∀ x ∈ closedBall (0 : Space) 1, ‖D₁ u x‖ ≤ C * (M + K) ∧ ‖D₂ u x‖ ≤ C * (M + K) := by
  obtain ⟨C, hC, hA⟩ := exists_interior_schauder_bound_of_holder (n := n) hα hα₁ lam Lam L B
  refine ⟨C, hC, ?_⟩
  intro a b c u M K hEll ha hb hc hbB hcB hu hM hF
  have hFull : HolderOnWith K α (fun x ↦ schauderPrincipal a u x + schauderLower b c u x) B₂ := by
    simpa only [schauderPrincipal, smul_eq_mul, schauderLower, ← add_assoc] using hF
  have hPrin (r : ℝ) (hr : r < 2) :
      ∃ V : ℝ≥0, HolderOnWith V α (schauderPrincipal a u) (closedBall (0 : Space) r) := by
    have hLow := holderOnWith_schauderLower hα₁.le hr hu hM hb hc hbB hcB
    refine ⟨_, ((hFull.mono (closedBall_subset_ball hr)).sub hLow).congr ?_⟩
    intro x _
    exact add_sub_cancel_right _ _
  exact hA hEll ha hb hc hbB hcB hu hM
    (schauderHessian_holder_of_principal hα hα₁ hEll ha hu hPrin) hFull

end SchauderLower

end CKMA
