/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.NavierStokes
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.CriticalSobolev
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Solenoidal approximation for Navier–Stokes velocities

Distributional incompressibility is equivalent to the vanishing trace of the spatial weak
derivative. Convolution preserves it. In the plane the smooth mollifications have stream
functions, so compactly supported approximants can be constructed by cutting off the stream
function after subtracting its mean over the cutoff ball. Sobolev–Poincaré bounds this
mean-subtracted function in L² by the local L¹ norm of its gradient. That local norm grows
sublinearly with the radius because the gradient lies in L². The derivative terms from the
cutoffs therefore tend to zero in L².

## Main results

* `CKMA.isDivergenceFreeField_iff_ae_weakTrace_eq_zero`: the weak trace characterization.
* `CKMA.IsDivergenceFreeField.euclideanDivergence_convolution_eq_zero`: preservation under
  smooth compactly supported convolution.
* `CKMA.exists_streamFunction_of_euclideanDivergence_eq_zero`: the planar stream function.
* `CKMA.exists_contDiff_hasCompactSupport_of_isDivergenceFreeField`: approximation in the
  norm of the field and of its gradient.
-/

public section

noncomputable section

namespace CKMA

open Set Metric Filter MeasureTheory ContinuousLinearMap InnerProductSpace TauCeti
open scoped ENNReal NNReal InnerProductSpace ContDiff Topology Distributions Convolution

section Divergence

variable {d : ℕ}

local notation "Space" => EuclideanSpace ℝ (Fin d)

private def traceCLM (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  ∑ i : Fin d, (innerSL ℝ (euclideanUnitVector i)).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (euclideanUnitVector i))

private lemma traceCLM_apply (A : Space →L[ℝ] Space) :
    traceCLM d A = ∑ i : Fin d, ⟪euclideanUnitVector i, A (euclideanUnitVector i)⟫_ℝ := by
  simp [traceCLM]

private lemma integral_inner_gradient_eq_neg_integral_trace_mul
    {u : Space → Space} {G : Space → Space →L[ℝ] Space}
    (h : HasWeakFDerivOn volume ⊤ u G) (φ : TestFunction (⊤ : TopologicalSpace.Opens Space) ℝ ⊤) :
    (∫ x, ⟪u x, gradient (φ : Space → ℝ) x⟫_ℝ) =
      -(∫ x, φ x * traceCLM d (G x)) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have he (i : Fin d) : e i = euclideanUnitVector i := EuclideanSpace.basisFun_apply _ _ _
  let B (i : Fin d) := innerSL ℝ (e i)
  have hW (i : Fin d) := (h.hasWeakLineDerivOn (e i)).clm_comp (B i)
  have hφ : Differentiable ℝ (φ : Space → ℝ) := φ.contDiff.differentiable (by simp)
  have hf (i : Fin d) (x : Space) :
      lineDeriv ℝ (φ : Space → ℝ) x (e i) = ⟪gradient (φ : Space → ℝ) x, e i⟫_ℝ := by
    rw [(hφ x).lineDeriv_eq_fderiv, inner_gradient_left]
  calc
    _ = ∫ x, ∑ i, lineDeriv ℝ (φ : Space → ℝ) x (e i) • B i (u x) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [← e.sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hf, smul_eq_mul, real_inner_comm (e i) (u x),
        real_inner_comm (gradient (φ : Space → ℝ) x) (e i), mul_comm]
      rfl
    _ = ∑ i, ∫ x, lineDeriv ℝ (φ : Space → ℝ) x (e i) • B i (u x) :=
      integral_finsetSum _ fun i _ ↦
        integrable_lineDeriv_smul_of_locallyIntegrableOn (hW i).locallyIntegrableOn φ (e i)
    _ = ∑ i, -∫ x, φ x • B i (G x (e i)) :=
      Finset.sum_congr rfl fun i _ ↦ (hW i).integral_lineDeriv_smul_eq_neg_integral_smul φ
    _ = -(∫ x, ∑ i, φ x • B i (G x (e i))) := by
      rw [Finset.sum_neg_distrib, integral_finsetSum]
      exact fun i _ ↦ φ.integrable_smul (hW i).locallyIntegrableOn_deriv
    _ = _ := by
      congr 1
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [traceCLM_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ by simp [B, he, smul_eq_mul])

/-- Distributional incompressibility is equivalent to vanishing trace of the weak derivative
almost everywhere. -/
theorem isDivergenceFreeField_iff_ae_weakTrace_eq_zero
    {u : Space → Space} {G : Space → Space →L[ℝ] Space}
    (h : HasWeakFDerivOn volume ⊤ u G) :
    IsDivergenceFreeField u ↔
      ∀ᵐ x ∂volume, ∑ i : Fin d, ⟪euclideanUnitVector i, G x (euclideanUnitVector i)⟫_ℝ = 0 := by
  simp_rw [← traceCLM_apply]
  constructor
  · intro hu
    have hG := h.locallyIntegrableOn_deriv
    have hL : LocallyIntegrable (fun x ↦ traceCLM d (G x)) volume :=
      locallyIntegrableOn_univ.mp ((traceCLM d).locallyIntegrableOn_comp hG)
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hL
    intro φ hφ hc
    let ψ : TestFunction (⊤ : TopologicalSpace.Opens Space) ℝ ⊤ := ⟨φ, hφ, hc, subset_univ _⟩
    have hψ := integral_inner_gradient_eq_neg_integral_trace_mul h ψ
    change (∫ x, ⟪u x, gradient φ x⟫_ℝ) = -(∫ x, φ x * traceCLM d (G x)) at hψ
    rw [hu φ ⟨hφ, hc, subset_univ _⟩] at hψ
    exact neg_eq_zero.mp hψ.symm
  · intro hG φ hφ
    obtain ⟨ψ, rfl⟩ := (isCompactSmoothTestOn_iff_exists_testFunction
      (⊤ : TopologicalSpace.Opens Space) φ).mp hφ
    rw [integral_inner_gradient_eq_neg_integral_trace_mul h ψ]
    rw [integral_congr_ae (g := fun _ ↦ 0) (hG.mono fun x hx ↦ by rw [hx, mul_zero]),
      integral_zero, neg_zero]

/-- For a continuously differentiable field, distributional incompressibility is equivalent to
pointwise vanishing divergence. -/
theorem isDivergenceFreeField_iff_euclideanDivergence_eq_zero {u : Space → Space}
    (hu : ContDiff ℝ 1 u) :
    IsDivergenceFreeField u ↔ ∀ x, euclideanDivergence u x = 0 := by
  have hW : HasWeakFDerivOn volume ⊤ u (fderiv ℝ u) := by
    simpa only [TopologicalSpace.Opens.coe_top, fderivWithin_univ] using
      (hu.contDiffOn : ContDiffOn ℝ 1 u (⊤ : TopologicalSpace.Opens Space)).hasWeakFDerivOn_fderiv
  rw [isDivergenceFreeField_iff_ae_weakTrace_eq_zero hW]
  have hEq : euclideanDivergence u = fun x ↦ traceCLM d (fderiv ℝ u x) :=
    funext fun x ↦ (traceCLM_apply (fderiv ℝ u x)).symm
  have hc : Continuous (euclideanDivergence u) :=
    hEq ▸ (traceCLM d).continuous.comp (hu.continuous_fderiv (by norm_num))
  change (euclideanDivergence u =ᵐ[volume] (fun _ ↦ (0 : ℝ))) ↔ _
  rw [hc.ae_eq_iff_eq volume continuous_const]
  exact ⟨congrFun, funext⟩

/-- Spatial convolution with a smooth compact kernel preserves distributional
incompressibility and gives a pointwise divergence-free smooth field. -/
theorem IsDivergenceFreeField.euclideanDivergence_convolution_eq_zero
    {u : Space → Space} {G : Space → Space →L[ℝ] Space}
    (hu : IsDivergenceFreeField u) (h : HasWeakFDerivOn volume ⊤ u G)
    {ρ : Space → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hs : HasCompactSupport ρ) :
    ∀ x, euclideanDivergence (ρ ⋆[lsmul ℝ ℝ, volume] u) x = 0 := by
  let μ : Measure Space := volume
  have hLoc := locallyIntegrableOn_univ.mp h.locallyIntegrableOn
  have hG := locallyIntegrableOn_univ.mp h.locallyIntegrableOn_deriv
  have hTrace := (isDivergenceFreeField_iff_ae_weakTrace_eq_zero h).mp hu
  simp_rw [← traceCLM_apply] at hTrace
  intro x
  have hf := h.fderiv_convolution_right hLoc hG ρ (hρ.of_le (by norm_num)) hs x (by simp)
  have he : u ⋆[(lsmul ℝ ℝ).flip, μ] ρ = ρ ⋆[lsmul ℝ ℝ, μ] u := convolution_flip (lsmul ℝ ℝ)
  rw [he] at hf
  rw [euclideanDivergence_def, ← traceCLM_apply, hf, convolution_def]
  let g (y : Space) := ρ (x - y) • G y
  change traceCLM d (∫ y, g y ∂μ) = 0
  by_cases hg : Integrable g μ
  · rw [← (traceCLM d).integral_comp_comm hg]
    exact (integral_congr_ae (g := fun _ ↦ (0 : ℝ))
      (hTrace.mono fun y hy ↦ by change traceCLM d (ρ (x - y) • G y) = 0; rw [map_smul, hy, smul_zero])).trans
        (integral_zero _ _)
  · rw [integral_undef hg, map_zero]

end Divergence

section StreamFunction

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

private def planarFluxCLM : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  (innerSL ℝ (e 0)).smulRight (innerSL ℝ (e 1)) -
    (innerSL ℝ (e 1)).smulRight (innerSL ℝ (e 0))

private lemma planarFluxCLM_apply (u v : Plane) :
    planarFluxCLM u v = ⟪e 0, u⟫_ℝ * ⟪e 1, v⟫_ℝ - ⟪e 1, u⟫_ℝ * ⟪e 0, v⟫_ℝ := by
  simp [planarFluxCLM]

private lemma planarFluxCLM_trace_sub (A : Plane →L[ℝ] Plane) (x y : Plane) :
    planarFluxCLM (A x) y - planarFluxCLM (A y) x =
      traceCLM 2 A * planarFluxCLM x y := by
  have he (i : Fin 2) : e i = euclideanUnitVector i := EuclideanSpace.basisFun_apply _ _ _
  rw [traceCLM_apply, Fin.sum_univ_two, ← he, ← he]
  have hsum (v : Plane) : A v = ⟪e 0, v⟫_ℝ • A (e 0) + ⟪e 1, v⟫_ℝ • A (e 1) := by
    have hh := congrArg A (OrthonormalBasis.sum_repr' e v)
    simpa only [Fin.sum_univ_two, map_add, map_smul] using hh.symm
  rw [hsum x, hsum y]
  simp only [planarFluxCLM_apply, inner_add_right, inner_smul_right]
  ring

/-- A differentiable incompressible planar field admits a stream function. Its derivative
in the two coordinate directions gives the two signed velocity components. -/
theorem exists_streamFunction_of_euclideanDivergence_eq_zero {u : Plane → Plane}
    (hu : Differentiable ℝ u) (hdiv : ∀ x, euclideanDivergence u x = 0) :
    ∃ ψ : Plane → ℝ, ∀ x,
      HasFDerivAt ψ (⟪euclideanUnitVector 0, u x⟫_ℝ • innerSL ℝ (euclideanUnitVector 1) -
        ⟪euclideanUnitVector 1, u x⟫_ℝ • innerSL ℝ (euclideanUnitVector 0)) x := by
  have hclosed (a p q : Plane) :
      fderiv ℝ (planarFluxCLM ∘ u) a p q = fderiv ℝ (planarFluxCLM ∘ u) a q p := by
    rw [(planarFluxCLM.hasFDerivAt.comp a (hu a).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← sub_eq_zero,
      planarFluxCLM_trace_sub, traceCLM_apply]
    rw [← euclideanDivergence_def, hdiv a, zero_mul]
  obtain ⟨ψ, hψ⟩ := (convex_univ (𝕜 := ℝ) (E := Plane)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ ((planarFluxCLM.differentiable.comp hu).differentiableOn)
    (fun a _ p q ↦ hclosed a p q)
  refine ⟨ψ, fun x ↦ ?_⟩
  have hh := hψ x (mem_univ x)
  change HasFDerivAt ψ (planarFluxCLM (u x)) x at hh
  simpa only [planarFluxCLM, sub_apply, smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.basisFun_apply, euclideanUnitVector] using hh

private def streamVelocityCLM : (Plane →L[ℝ] ℝ) →L[ℝ] Plane :=
  (ContinuousLinearMap.apply ℝ ℝ (e 1)).smulRight (e 0) -
    (ContinuousLinearMap.apply ℝ ℝ (e 0)).smulRight (e 1)

private lemma streamVelocityCLM_apply (A : Plane →L[ℝ] ℝ) :
    streamVelocityCLM A = A (e 1) • e 0 - A (e 0) • e 1 := by
  simp [streamVelocityCLM]

private lemma planar_basis_inner (i j : Fin 2) :
    ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := OrthonormalBasis.inner_eq_ite e i j

private lemma streamVelocityCLM_planarFluxCLM (v : Plane) :
    streamVelocityCLM (planarFluxCLM v) = v := by
  rw [streamVelocityCLM_apply, planarFluxCLM_apply, planarFluxCLM_apply]
  simp only [planar_basis_inner]
  norm_num
  simpa only [Fin.sum_univ_two, EuclideanSpace.basisFun_apply] using OrthonormalBasis.sum_repr' e v

private lemma planarFluxCLM_streamVelocityCLM (A : Plane →L[ℝ] ℝ) :
    planarFluxCLM (streamVelocityCLM A) = A := by
  ext x
  rw [streamVelocityCLM_apply, planarFluxCLM_apply]
  simp only [inner_sub_right, inner_smul_right, planar_basis_inner]
  norm_num
  have hh := congrArg A (OrthonormalBasis.sum_repr' e x)
  simp only [Fin.sum_univ_two, map_add, map_smul, smul_eq_mul, EuclideanSpace.basisFun_apply] at hh
  linear_combination hh

private lemma euclideanDivergence_streamVelocity_eq_zero {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∀ x, euclideanDivergence (streamVelocityCLM ∘ fderiv ℝ ψ) x = 0 := by
  intro x
  let v := streamVelocityCLM ∘ fderiv ℝ ψ
  have hv : ContDiff ℝ ∞ v := streamVelocityCLM.contDiff.comp (contDiff_infty_iff_fderiv.mp hψ).2
  have he : planarFluxCLM ∘ v = fderiv ℝ ψ := funext fun _ ↦ planarFluxCLM_streamVelocityCLM _
  have hx := (hψ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω))
    (e 0) (e 1)
  rw [← he, (planarFluxCLM.hasFDerivAt.comp x ((hv.differentiable (by simp)) x).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← sub_eq_zero,
    planarFluxCLM_trace_sub] at hx
  have ht : planarFluxCLM (e 0) (e 1) = 1 := by
    simp only [planarFluxCLM_apply, planar_basis_inner]
    norm_num
  rw [ht, mul_one, traceCLM_apply, ← euclideanDivergence_def] at hx
  exact hx

private lemma exists_smooth_streamFunction {u : Plane → Plane}
    (hu : ContDiff ℝ ∞ u) (hdiv : ∀ x, euclideanDivergence u x = 0) :
    ∃ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ ∧ fderiv ℝ ψ = planarFluxCLM ∘ u := by
  obtain ⟨ψ, hψ⟩ := exists_streamFunction_of_euclideanDivergence_eq_zero
    (hu.differentiable (by simp)) hdiv
  have hf : fderiv ℝ ψ = planarFluxCLM ∘ u := by
    funext x
    have hh := (hψ x).fderiv
    have he (i : Fin 2) : e i = euclideanUnitVector i := EuclideanSpace.basisFun_apply _ _ _
    simpa only [Function.comp_apply, planarFluxCLM, sub_apply, smulRight_apply, innerSL_apply_apply, he] using hh
  exact ⟨ψ, contDiff_infty_iff_fderiv.mpr
    ⟨fun x ↦ (hψ x).differentiableAt, hf.symm ▸ planarFluxCLM.contDiff.comp hu⟩, hf⟩

local notation "vol" => (volume : Measure Plane)

private lemma eLpNorm_gradient_sub_setAverage_le :
    ∃ C : ℝ≥0, ∀ {R : ℝ}, 0 < R → ∀ {ψ : Plane → ℝ}, ContDiff ℝ 1 ψ →
      eLpNorm (fun x ↦ ψ x - ⨍ y in ball 0 R, ψ y) 2 ((vol).restrict (ball 0 R)) ≤
        (C : ℝ≥0∞) * eLpNorm (fderiv ℝ ψ) 1 ((vol).restrict (ball 0 R)) := by
  let P := 2 ^ (Module.finrank ℝ Plane + 5) * (2 : ℝ≥0∞).toReal /
    (vol).real (ball 0 1) ^ (Module.finrank ℝ Plane : ℝ)⁻¹
  refine ⟨P.toNNReal, fun {R} hR {ψ} hψ ↦ ?_⟩
  let B : TopologicalSpace.Opens Plane := ⟨ball 0 R, isOpen_ball⟩
  obtain ⟨U, hU, hG⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := vol) (Omega := B) (p := 1) isOpen_univ hψ.contDiffOn
    (isCompact_closedBall (0 : Plane) R) ball_subset_closedBall (subset_univ _)
  have he : (2 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ Plane : ℝ≥0∞)⁻¹ = (1 : ℝ≥0∞)⁻¹ := by
    rw [finrank_euclideanSpace_fin]
    norm_num only [ENNReal.coe_ofNat, inv_one]
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hh := W1p.eLpNorm_value_sub_setAverage_le_mul_eLpNorm_gradient_of_ball_subset
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) he (c := (0 : Plane)) (R := R) (Subset.rfl : ball 0 R ⊆ (B : Set Plane)) U
  change (↑(W1p.value U) : Plane → ℝ) =ᵐ[(vol).restrict (ball 0 R)] ψ at hU
  change (↑(W1p.gradient U) : Plane → Plane) =ᵐ[(vol).restrict (ball 0 R)] gradient ψ at hG
  rw [average_congr hU, eLpNorm_congr_ae (hU.mono fun _ hx ↦ by rw [hx]),
    eLpNorm_congr_ae hG] at hh
  have hg : eLpNorm (gradient ψ) 1 ((vol).restrict (ball 0 R)) =
      eLpNorm (fderiv ℝ ψ) 1 ((vol).restrict (ball 0 R)) := by
    have hd := hψ.continuous_fderiv (by norm_num)
    refine eLpNorm_congr_norm_ae
      ((Lp.aestronglyMeasurable (W1p.gradient U)).congr hG)
      hd.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [← toDual_gradient, (toDual ℝ Plane).norm_map]
  rw [hg] at hh
  change _ ≤ ENNReal.ofReal P * _ at hh
  simpa only [ENNReal.ofReal] using hh

private lemma tendsto_eLpNorm_compl_ball {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    (hf : MemLp f 2 vol) :
    Tendsto (fun n : ℕ ↦ eLpNorm (indicator (ball (0 : Plane) (n : ℝ))ᶜ f) 2 vol) atTop (𝓝 0) := by
  let g (n : ℕ) := (ball (0 : Plane) (n : ℝ))ᶜ.indicator f
  have hm (n : ℕ) : AEStronglyMeasurable (g n) vol :=
    hf.aestronglyMeasurable.indicator measurableSet_ball.compl
  have hLe (n : ℕ) (x : Plane) : ‖g n x‖ₑ ≤ ‖f x‖ₑ := by
    by_cases hx : x ∈ (ball (0 : Plane) (n : ℝ))ᶜ
    · simp [g, hx]
    · simp [g, hx]
  have hT (x : Plane) : Tendsto (fun n : ℕ ↦ g n x) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop n] with m hm
    have hh : x ∈ ball (0 : Plane) (m : ℝ) := mem_ball_zero_iff.mpr (hn.trans_le (by exact_mod_cast hm))
    simp [g, hh]
  have h := tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (.of_forall hm) hf (C := 1) (.of_forall fun n ↦ .of_forall fun x ↦ by
      simpa only [Pi.zero_apply, sub_zero, ENNReal.coe_one, one_mul] using hLe n x)
    (.of_forall hT : ∀ᵐ x ∂vol, Tendsto (fun n ↦ g n x) atTop (𝓝 ((0 : Plane → F) x)))
  simpa only [sub_zero] using h

private lemma root_measure_ball_mul_inv (R : ℝ) (hR : 0 < R) :
    ENNReal.ofReal R⁻¹ * vol (ball (0 : Plane) (2 * R)) ^ (1 / 2 : ℝ) =
      2 * vol (ball (0 : Plane) 1) ^ (1 / 2 : ℝ) := by
  rw [(vol).addHaar_ball_of_pos _ (by positivity), finrank_euclideanSpace_fin,
    ENNReal.ofReal_pow (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num only [Nat.cast_ofNat, show (2 * (1 / 2) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show R⁻¹ * (2 * R) = 2 by field_simp, ENNReal.ofReal_ofNat]

/-- On the plane, the L¹ norm of an L² function on a ball of radius R is sublinear in R.
The finite mass on a fixed inner ball contributes o(R), and Cauchy–Schwarz controls the tail. -/
private lemma tendsto_inv_mul_eLpNorm_ball_one {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    (hf : MemLp f 2 vol) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1)⁻¹ *
      eLpNorm f 1 ((vol).restrict (ball 0 (2 * ((n : ℝ) + 1))))) atTop (𝓝 0) := by
  let R (n : ℕ) : ℝ := n + 1
  let K := 2 * vol (ball (0 : Plane) 1) ^ (1 / 2 : ℝ)
  let W (n : ℕ) := (vol).restrict (ball 0 (2 * R n))
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ball_lt_top.ne))
  have hInv : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (R n)⁻¹) atTop (𝓝 0) := by
    have hrT : Tendsto R atTop atTop := by
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hRt : Tendsto (fun n ↦ (R n)⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero.comp hrT
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hRt
  have hNorm {ν : Measure Plane} {g : Plane → F} (hg : MemLp g 2 ν) :
      eLpNorm g 1 ν ≤ eLpNorm g 2 ν * ν univ ^ (1 / 2 : ℝ) := by
    have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      hg.aestronglyMeasurable
    simpa only [ENNReal.toReal_one, ENNReal.toReal_ofNat, show (1 / 1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] using hh
  have hTail :
      Tendsto (fun n : ℕ ↦ K * eLpNorm (indicator (ball (0 : Plane) (n : ℝ))ᶜ f) 2 vol) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (tendsto_eLpNorm_compl_ball hf) (Or.inr hK)
  refine tendsto_order.mpr ⟨fun a ha ↦ (False.elim (not_lt_zero ha)), fun a ha ↦ ?_⟩
  obtain ⟨N, hN⟩ := ((tendsto_order.mp hTail).2 (a / 2)
    (ENNReal.div_pos ha.ne' (by norm_num))).exists
  let v := (ball (0 : Plane) (N : ℝ)).indicator f
  let w := (ball (0 : Plane) (N : ℝ))ᶜ.indicator f
  have hv : MemLp v 2 vol := hf.indicator measurableSet_ball.nullMeasurableSet
  have hw : MemLp w 2 vol := hf.indicator measurableSet_ball.compl.nullMeasurableSet
  have hvFin : eLpNorm v 1 vol ≠ ⊤ := by
    dsimp only [v]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    have hm : MemLp f 2 ((vol).restrict (ball 0 (N : ℝ))) := hf.mono_measure Measure.restrict_le_self
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hm.eLpNorm_ne_top ?_) (hNorm hm)
    rw [Measure.restrict_apply_univ]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne
  have hV : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (R n)⁻¹ * eLpNorm v 1 vol) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hInv (Or.inr hvFin)
  have hSum : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (R n)⁻¹ * eLpNorm v 1 vol +
      K * eLpNorm w 2 vol) atTop (𝓝 (K * eLpNorm w 2 vol)) := by
    simpa only [zero_add] using hV.add tendsto_const_nhds
  filter_upwards [(tendsto_order.mp hSum).2 a (hN.trans_le (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right bot_le (by norm_num))))] with n hn
  refine lt_of_le_of_lt ?_ hn
  have hEq : v + w = f := by
    funext x
    by_cases hx : x ∈ ball (0 : Plane) (N : ℝ) <;> simp [v, w, hx]
  have hT : eLpNorm f 1 (W n) ≤ eLpNorm v 1 (W n) + eLpNorm w 1 (W n) := by
    exact hEq ▸ eLpNorm_add_le (f := v) (g := w) le_rfl
  change ENNReal.ofReal (R n)⁻¹ * eLpNorm f 1 (W n) ≤ _
  refine (mul_le_mul' le_rfl hT).trans ?_
  rw [mul_add]
  refine add_le_add (mul_le_mul' le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self)) ?_
  have hM : MemLp w 2 (W n) := hw.mono_measure Measure.restrict_le_self
  have hW := hNorm hM
  dsimp only [W] at hW
  rw [Measure.restrict_apply_univ] at hW
  calc
    _ ≤ ENNReal.ofReal (R n)⁻¹ * (eLpNorm w 2 vol * vol (ball (0 : Plane) (2 * R n)) ^ (1 / 2 : ℝ)) :=
      mul_le_mul' le_rfl (hW.trans (mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) le_rfl))
    _ = _ := by
      rw [mul_left_comm, root_measure_ball_mul_inv _ (hR n), mul_comm]

private def baseStreamCutoff : ContDiffBump (0 : Plane) where
  rIn := 1
  rOut := 3 / 2
  rIn_pos := one_pos
  rIn_lt_rOut := by norm_num

private def streamCutoff (R : ℝ) : Plane → ℝ :=
  (baseStreamCutoff : Plane → ℝ) ∘ (R⁻¹ • ContinuousLinearMap.id ℝ Plane : Plane →L[ℝ] Plane)

private lemma contDiff_streamCutoff (R : ℝ) : ContDiff ℝ ∞ (streamCutoff R) :=
  baseStreamCutoff.contDiff.comp (R⁻¹ • ContinuousLinearMap.id ℝ Plane).contDiff

private lemma streamCutoff_mem_Icc (R : ℝ) (x : Plane) : streamCutoff R x ∈ Icc (0 : ℝ) 1 :=
  ⟨baseStreamCutoff.nonneg, baseStreamCutoff.le_one⟩

private lemma streamCutoff_eq_one {R : ℝ} (hR : 0 < R) {x : Plane} (hx : x ∈ ball (0 : Plane) R) :
    streamCutoff R x = 1 := by
  apply baseStreamCutoff.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff]
  change ‖R⁻¹ • x‖ ≤ 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul]
  exact (div_le_one₀ hR).mpr (mem_ball_zero_iff.mp hx).le

private lemma tsupport_streamCutoff_subset {R : ℝ} (hR : 0 < R) :
    tsupport (streamCutoff R) ⊆ closedBall (0 : Plane) (3 / 2 * R) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have he : R⁻¹ • x ∈ Function.support (baseStreamCutoff : Plane → ℝ) := hx
  rw [baseStreamCutoff.support_eq, mem_ball_zero_iff, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul] at he
  rw [mem_closedBall_zero_iff]
  exact ((div_lt_iff₀ hR).mp he).le

private lemma hasCompactSupport_streamCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (streamCutoff R) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (tsupport_streamCutoff_subset hR)

private lemma exists_iteratedFDeriv_streamCutoff_le :
    ∃ B : ℝ≥0, ∀ {R : ℝ}, 0 < R → ∀ {k : ℕ}, k ≤ 2 → ∀ x : Plane,
      ‖iteratedFDeriv ℝ k (streamCutoff R) x‖ ≤ (B : ℝ) * (R⁻¹) ^ k := by
  have hB (k : ℕ) : ∃ B : ℝ, ∀ x : Plane,
      ‖iteratedFDeriv ℝ k (baseStreamCutoff : Plane → ℝ) x‖ ≤ B := by
    have hc := (baseStreamCutoff.contDiff (n := (k : ℕ∞))).continuous_iteratedFDeriv'
    obtain ⟨B, hB⟩ := hc.norm.bddAbove_range_of_hasCompactSupport
      (baseStreamCutoff.hasCompactSupport.iteratedFDeriv k).norm
    exact ⟨B, fun x ↦ hB (mem_range_self _)⟩
  obtain ⟨C₀, h₀⟩ := hB 0
  obtain ⟨C₁, h₁⟩ := hB 1
  obtain ⟨C₂, h₂⟩ := hB 2
  let B : ℝ≥0 := (max C₀ (max C₁ C₂)).toNNReal
  have hU (k : ℕ) (hk : k ≤ 2) (x : Plane) :
      ‖iteratedFDeriv ℝ k (baseStreamCutoff : Plane → ℝ) x‖ ≤ (B : ℝ) := by
    interval_cases k
    · exact (h₀ x).trans ((le_max_left _ _).trans (Real.le_coe_toNNReal _))
    · exact (h₁ x).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (Real.le_coe_toNNReal _))
    · exact (h₂ x).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (Real.le_coe_toNNReal _))
  refine ⟨B, fun {R} hR {k} hk x ↦ ?_⟩
  let L : Plane →L[ℝ] Plane := R⁻¹ • ContinuousLinearMap.id ℝ Plane
  have hL : ‖L‖ ≤ R⁻¹ := by
    dsimp only [L]
    rw [norm_smul]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hR.le) norm_id_le
  change ‖iteratedFDeriv ℝ k ((baseStreamCutoff : Plane → ℝ) ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (baseStreamCutoff.contDiff (n := (k : ℕ∞))) x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (hU k hk _) (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) B.2

private lemma eLpNorm_norm_cutoff_error_le
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (n : ℕ) {B : ℝ≥0}
    (hB : ∀ {R : ℝ}, 0 < R → ∀ {k : ℕ}, k ≤ 2 → ∀ x : Plane,
      ‖iteratedFDeriv ℝ k (streamCutoff R) x‖ ≤ (B : ℝ) * (R⁻¹) ^ k)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) :
    let R : ℝ := n + 1
    let W := ball (0 : Plane) (2 * R)
    let w := fun x ↦ ψ x - ⨍ y in W, ψ y
    let E := fun x ↦ (streamCutoff R x - 1) • w x
    eLpNorm (iteratedFDeriv ℝ k E) 2 vol ≤
      eLpNorm ((ball (0 : Plane) (n : ℝ))ᶜ.indicator (iteratedFDeriv ℝ k ψ)) 2 vol +
        ENNReal.ofReal (2 * (B : ℝ) * R⁻¹) * eLpNorm (fderiv ℝ ψ) 2 vol +
        ENNReal.ofReal ((B : ℝ) * R⁻¹) * eLpNorm w 2 ((vol).restrict W) := by
  dsimp only
  let R : ℝ := n + 1
  let W := ball (0 : Plane) (2 * R)
  let V := ball (0 : Plane) (n : ℝ)
  let m := ⨍ y in W, ψ y
  let w := fun x ↦ ψ x - m
  let χ := streamCutoff R
  let χ' := fun x ↦ χ x - 1
  let E := fun x ↦ χ' x • w x
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := by dsimp [R]; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hw : ContDiff ℝ ∞ w := hψ.sub contDiff_const
  have hχ : ContDiff ℝ ∞ χ := contDiff_streamCutoff _
  have hχ' : ContDiff ℝ ∞ χ' := hχ.sub contDiff_const
  have hIw (j : ℕ) (hj : j ≠ 0) : iteratedFDeriv ℝ j w = iteratedFDeriv ℝ j ψ := by
    change iteratedFDeriv ℝ j (ψ - fun _ ↦ m) = _
    rw [iteratedFDeriv_sub (hψ.of_le (by simp)) contDiff_const,
      iteratedFDeriv_const_of_ne hj, sub_zero]
  have hIχ (j : ℕ) (hj : j ≠ 0) : iteratedFDeriv ℝ j χ' = iteratedFDeriv ℝ j χ := by
    change iteratedFDeriv ℝ j (χ - fun _ ↦ 1) = _
    rw [iteratedFDeriv_sub (hχ.of_le (by simp)) contDiff_const,
      iteratedFDeriv_const_of_ne hj, sub_zero]
  have hS (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ 2) (x : Plane) :
      ‖iteratedFDeriv ℝ j χ' x‖ ≤ (B : ℝ) * R⁻¹ := by
    rw [hIχ j (by omega)]
    refine (hB hR hj₂ x).trans (mul_le_mul_of_nonneg_left ?_ B.2)
    have hInv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
    interval_cases j
    · simp
    · rw [pow_two]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hR.le) hInv
  have hS₀ (j : ℕ) (hj : j ≠ 0) {x : Plane} (hx : x ∉ W) :
      ‖iteratedFDeriv ℝ j χ' x‖ = 0 := by
    rw [hIχ j hj]
    have hsub : tsupport χ ⊆ W :=
      (tsupport_streamCutoff_subset hR).trans (closedBall_subset_ball (by linarith))
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsub (tsupport_iteratedFDeriv_subset j h))),
      norm_zero]
  have hTail j (hj : j ≠ 0) (x : Plane) :
      ‖iteratedFDeriv ℝ 0 χ' x‖ * ‖iteratedFDeriv ℝ j w x‖ ≤
        ‖Vᶜ.indicator (iteratedFDeriv ℝ j ψ) x‖ := by
    rw [norm_iteratedFDeriv_zero, hIw j hj]
    by_cases hx : x ∈ V
    · have hV : x ∈ ball (0 : Plane) R := ball_subset_ball (by dsimp [R]; linarith) hx
      simp only [χ', χ, streamCutoff_eq_one hR hV, sub_self, norm_zero, zero_mul,
        indicator_of_notMem (show x ∉ Vᶜ from notMem_compl_iff.mpr hx), norm_zero, le_refl]
    · have hh : ‖χ' x‖ ≤ 1 := by
        obtain ⟨hl, hu⟩ := streamCutoff_mem_Icc R x
        rw [show χ' x = χ x - 1 from rfl, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hu)]
        linarith
      rw [indicator_of_mem hx]
      exact mul_le_of_le_one_left (norm_nonneg _) hh
  have hLast (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ 2) (x : Plane) :
      ‖iteratedFDeriv ℝ j χ' x‖ * ‖iteratedFDeriv ℝ 0 w x‖ ≤
        (B : ℝ) * R⁻¹ * ‖W.indicator w x‖ := by
    rw [norm_iteratedFDeriv_zero]
    by_cases hx : x ∈ W
    · rw [indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_right (hS j hj₁ hj₂ x) (norm_nonneg _)
    · rw [indicator_of_notMem hx, hS₀ j (by omega) hx, zero_mul, norm_zero, mul_zero]
  let a := fun x ↦ ‖Vᶜ.indicator (iteratedFDeriv ℝ k ψ) x‖ₑ
  let b := fun x ↦ ENNReal.ofReal (2 * (B : ℝ) * R⁻¹) * ‖fderiv ℝ ψ x‖ₑ
  let c := fun x ↦ ENNReal.ofReal ((B : ℝ) * R⁻¹) * ‖W.indicator w x‖ₑ
  have hPt (x : Plane) : ‖iteratedFDeriv ℝ k E x‖ₑ ≤ ‖(a + b + c) x‖ₑ := by
    have hh := norm_iteratedFDeriv_smul_le hχ' hw x (n := k) (by simp)
    have hM : (2 : ℝ) * ‖iteratedFDeriv ℝ 1 χ' x‖ * ‖iteratedFDeriv ℝ 1 w x‖ ≤
        2 * (B : ℝ) * R⁻¹ * ‖fderiv ℝ ψ x‖ := by
      rw [hIw 1 one_ne_zero, norm_iteratedFDeriv_one ψ]
      calc
        _ ≤ 2 * ((B : ℝ) * R⁻¹) * ‖fderiv ℝ ψ x‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hS 1 le_rfl (by norm_num) x) (show (0 : ℝ) ≤ 2 by norm_num))
            (norm_nonneg (fderiv ℝ ψ x))
        _ = _ := by ring
    have hReal : ‖iteratedFDeriv ℝ k E x‖ ≤
        ‖Vᶜ.indicator (iteratedFDeriv ℝ k ψ) x‖ +
          (2 * (B : ℝ) * R⁻¹ * ‖fderiv ℝ ψ x‖) + (B : ℝ) * R⁻¹ * ‖W.indicator w x‖ := by
      interval_cases k
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
          Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero] at hh
        rw [add_assoc]
        have hN : 0 ≤ 2 * (B : ℝ) * R⁻¹ * ‖fderiv ℝ ψ x‖ := by positivity
        exact hh.trans (add_le_add (hTail 1 one_ne_zero x)
          ((hLast 1 le_rfl (by norm_num) x).trans (le_add_of_nonneg_left hN)))
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
          Nat.choose_self, Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat, one_mul,
          Nat.sub_zero] at hh
        exact hh.trans (add_le_add (add_le_add (hTail 2 (by norm_num) x) hM) (hLast 2 (by norm_num) le_rfl x))
    calc
      _ = ENNReal.ofReal ‖iteratedFDeriv ℝ k E x‖ := (ofReal_norm _).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hReal
      _ = _ := by
        simp only [Pi.add_apply, eNorm_eq_self, a, b, c,
          ENNReal.ofReal_add (by positivity : 0 ≤ ‖Vᶜ.indicator (iteratedFDeriv ℝ k ψ) x‖ +
            2 * (B : ℝ) * R⁻¹ * ‖fderiv ℝ ψ x‖) (by positivity : 0 ≤ (B : ℝ) * R⁻¹ * ‖W.indicator w x‖),
          ENNReal.ofReal_add (norm_nonneg _) (by positivity : 0 ≤ 2 * (B : ℝ) * R⁻¹ * ‖fderiv ℝ ψ x‖),
          ENNReal.ofReal_mul (by positivity : 0 ≤ (B : ℝ) * R⁻¹),
          ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (B : ℝ) * R⁻¹), ofReal_norm]
  have hI : Continuous (iteratedFDeriv ℝ k ψ) := hψ.continuous_iteratedFDeriv (by simp)
  have he : Continuous (iteratedFDeriv ℝ k E) :=
    (hχ'.smul hw).continuous_iteratedFDeriv (by simp)
  have hb : AEStronglyMeasurable (fderiv ℝ ψ) vol :=
    (hψ.continuous_fderiv (by simp)).aestronglyMeasurable
  have hc : AEStronglyMeasurable (W.indicator w) vol := hw.continuous.aestronglyMeasurable.indicator measurableSet_ball
  have hab : eLpNorm (a + b + c) 2 vol ≤ eLpNorm a 2 vol + eLpNorm b 2 vol + eLpNorm c 2 vol :=
    (eLpNorm_add_le (by norm_num)).trans (add_le_add (eLpNorm_add_le (by norm_num)) le_rfl)
  have hle := (eLpNorm_mono_eNorm he.aestronglyMeasurable hPt).trans hab
  rw [show eLpNorm a 2 vol = eLpNorm (Vᶜ.indicator (iteratedFDeriv ℝ k ψ)) 2 vol from
    eLpNorm_eNorm _ (hI.aestronglyMeasurable.indicator measurableSet_ball.compl)] at hle
  rw [show eLpNorm b 2 vol = ENNReal.ofReal (2 * (B : ℝ) * R⁻¹) * eLpNorm (fderiv ℝ ψ) 2 vol by
    dsimp only [b]
    rw [eLpNorm_const_mul_ennreal hb.eNorm.aestronglyMeasurable, eLpNorm_eNorm _ hb]] at hle
  rw [show eLpNorm c 2 vol = ENNReal.ofReal ((B : ℝ) * R⁻¹) * eLpNorm w 2 ((vol).restrict W) by
    dsimp only [c]
    rw [eLpNorm_const_mul_ennreal hc.eNorm.aestronglyMeasurable, eLpNorm_eNorm _ hc,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]] at hle
  exact hle

private lemma eLpNorm_le_of_norm_le_mul
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {f : Plane → E} {g : Plane → F}
    (hf : AEStronglyMeasurable f vol) (hg : AEStronglyMeasurable g vol)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C * ‖g x‖) :
    eLpNorm f 2 vol ≤ ENNReal.ofReal C * eLpNorm g 2 vol := by
  calc
    _ ≤ eLpNorm (fun x ↦ ENNReal.ofReal C * ‖g x‖ₑ) 2 vol := by
      refine eLpNorm_mono_eNorm hf fun x ↦ ?_
      simpa only [eNorm_eq_self, ← ofReal_norm, ← ENNReal.ofReal_mul hC] using
        ENNReal.ofReal_le_ofReal (h x)
    _ = _ := by
      rw [eLpNorm_const_mul_ennreal hg.eNorm.aestronglyMeasurable, eLpNorm_eNorm _ hg]

set_option maxHeartbeats 800000 in
private lemma exists_smooth_compact_sequence_divergenceFree_of_smooth {u : Plane → Plane}
    (hu : ContDiff ℝ ∞ u) (hdiv : ∀ x, euclideanDivergence u x = 0)
    (hu₂ : MemLp u 2 vol) (hD₂ : MemLp (fderiv ℝ u) 2 vol) :
    ∃ v : ℕ → Plane → Plane,
      (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧ ∀ x, euclideanDivergence (v n) x = 0) ∧
      Tendsto (fun n ↦ eLpNorm (v n - u) 2 vol) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fderiv ℝ (v n) - fderiv ℝ u) 2 vol) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ, hDψ⟩ := exists_smooth_streamFunction hu hdiv
  let ℒ := streamVelocityCLM
  let D := fderiv ℝ ψ
  let R (n : ℕ) : ℝ := n + 1
  let W (n : ℕ) := ball (0 : Plane) (2 * R n)
  let m (n : ℕ) := ⨍ y in W n, ψ y
  let w (n : ℕ) := fun x ↦ ψ x - m n
  let χ (n : ℕ) := streamCutoff (R n)
  let θ (n : ℕ) := fun x : Plane ↦ χ n x • w n x
  let E (n : ℕ) := fun x : Plane ↦ (χ n x - 1) • w n x
  let v (n : ℕ) := ℒ ∘ fderiv ℝ (θ n)
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hw (n : ℕ) : ContDiff ℝ ∞ (w n) := hψ.sub contDiff_const
  have hχ (n : ℕ) : ContDiff ℝ ∞ (χ n) := contDiff_streamCutoff _
  have hθ (n : ℕ) : ContDiff ℝ ∞ (θ n) := (hχ n).smul (hw n)
  have hE (n : ℕ) : ContDiff ℝ ∞ (E n) := ((hχ n).sub contDiff_const).smul (hw n)
  have hv (n : ℕ) : ContDiff ℝ ∞ (v n) :=
    ℒ.contDiff.comp (contDiff_infty_iff_fderiv.mp (hθ n)).2
  have hD₂ψ : MemLp D 2 vol := by
    change MemLp (fderiv ℝ ψ) 2 vol
    rw [hDψ]
    exact planarFluxCLM.comp_memLp' hu₂
  have hD₂D : MemLp (fderiv ℝ D) 2 vol := by
    have hc : ContDiff ℝ ∞ D := (contDiff_infty_iff_fderiv.mp hψ).2
    have hDerivMeas : AEStronglyMeasurable (fderiv ℝ D) vol :=
      (hc.continuous_fderiv (by simp)).aestronglyMeasurable
    have hBound (x : Plane) : ‖fderiv ℝ D x‖ ≤ ‖planarFluxCLM‖ * ‖fderiv ℝ u x‖ := by
      change ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ _
      rw [hDψ, (planarFluxCLM.hasFDerivAt.comp x ((hu.differentiable (by simp)) x).hasFDerivAt).fderiv]
      exact opNorm_comp_le _ _
    have hb := eLpNorm_le_of_norm_le_mul (f := fderiv ℝ D) (g := fderiv ℝ u)
      (C := ‖planarFluxCLM‖) hDerivMeas hD₂.aestronglyMeasurable (norm_nonneg planarFluxCLM) hBound
    exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD₂.eLpNorm_lt_top)
  have hMk (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) :
      MemLp (iteratedFDeriv ℝ k ψ) 2 vol := by
    have hm := (hψ.continuous_iteratedFDeriv (m := k) (by simp)).aestronglyMeasurable (μ := vol)
    interval_cases k
    · exact (eLpNorm_congr_norm_ae hm hD₂ψ.aestronglyMeasurable
        (.of_forall fun x ↦ norm_iteratedFDeriv_one (𝕜 := ℝ) (x := x) ψ)).trans_lt hD₂ψ.eLpNorm_lt_top
    · have hEq (x : Plane) : ‖iteratedFDeriv ℝ 2 ψ x‖ = ‖fderiv ℝ D x‖ := by
        change ‖iteratedFDeriv ℝ (1 + 1) ψ x‖ = ‖fderiv ℝ (fderiv ℝ ψ) x‖
        rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
      have hNorm : eLpNorm (iteratedFDeriv ℝ 2 ψ) 2 vol = eLpNorm (fderiv ℝ D) 2 vol :=
        eLpNorm_congr_norm_ae (f := iteratedFDeriv ℝ 2 ψ) (g := fderiv ℝ D) hm
          hD₂D.aestronglyMeasurable (.of_forall hEq)
      exact hNorm.trans_lt hD₂D.eLpNorm_lt_top
  have hLim (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) :
      Tendsto (fun n ↦ eLpNorm (iteratedFDeriv ℝ k (E n)) 2 vol) atTop (𝓝 0) := by
    obtain ⟨B, hB⟩ := exists_iteratedFDeriv_streamCutoff_le
    obtain ⟨C, hC⟩ := eLpNorm_gradient_sub_setAverage_le
    have hInv : Tendsto (fun n ↦ ENNReal.ofReal (R n)⁻¹) atTop (𝓝 0) := by
      have hr : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have ht : Tendsto (fun n ↦ (R n)⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero.comp hr
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
    have hSmall : Tendsto (fun n ↦ ENNReal.ofReal (2 * (B : ℝ) * (R n)⁻¹) *
        eLpNorm D 2 vol) atTop (𝓝 0) := by
      simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (B : ℝ))]
      have ht : Tendsto (fun n ↦ ENNReal.ofReal (2 * (B : ℝ)) * ENNReal.ofReal (R n)⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hInv (Or.inr ENNReal.ofReal_ne_top)
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const ht (Or.inr hD₂ψ.eLpNorm_ne_top)
    have hMean : Tendsto (fun n ↦ ENNReal.ofReal ((B : ℝ) * (R n)⁻¹) *
        eLpNorm (w n) 2 ((vol).restrict (W n))) atTop (𝓝 0) := by
      have ht : Tendsto (fun n ↦ ((B : ℝ≥0∞) * C) *
          (ENNReal.ofReal (R n)⁻¹ * eLpNorm D 1 ((vol).restrict (W n)))) atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul
          (a := (B : ℝ≥0∞) * C) (tendsto_inv_mul_eLpNorm_ball_one hD₂ψ)
          (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ bot_le) (fun n ↦ ?_)
      have hCoef : ENNReal.ofReal ((B : ℝ) * (R n)⁻¹) = (B : ℝ≥0∞) * ENNReal.ofReal (R n)⁻¹ := by
        simpa only [ENNReal.ofReal_coe_nnreal] using
          ENNReal.ofReal_mul (p := (B : ℝ)) (q := (R n)⁻¹) (NNReal.coe_nonneg B)
      rw [hCoef]
      have hW : eLpNorm (w n) 2 ((vol).restrict (W n)) ≤
          (C : ℝ≥0∞) * eLpNorm D 1 ((vol).restrict (W n)) :=
        hC (R := 2 * R n) (mul_pos two_pos (hR n)) (hψ.of_le (by simp))
      exact (mul_le_mul' le_rfl hW).trans_eq (by ac_rfl)
    have ht := (tendsto_eLpNorm_compl_ball (hMk k hk₁ hk₂)).add hSmall |>.add hMean
    simp only [add_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ bot_le)
      (fun n ↦ eLpNorm_norm_cutoff_error_le hψ n hB hk₁ hk₂)
  have hV (n : ℕ) : v n - u = ℒ ∘ fderiv ℝ (E n) := by
    have he : E n = θ n - w n := funext fun x ↦ by simp [E, θ, sub_mul]
    have hW : fderiv ℝ (w n) = D := funext fun x ↦ fderiv_sub_const (m n)
    have hs : fderiv ℝ (θ n - w n) = fderiv ℝ (θ n) - fderiv ℝ (w n) :=
      funext fun x ↦ fderiv_sub ((hθ n).differentiable (by simp) x) ((hw n).differentiable (by simp) x)
    rw [he, hs, hW]
    have hU (x : Plane) : ℒ (D x) = u x := by
      change streamVelocityCLM (fderiv ℝ ψ x) = u x
      rw [hDψ]
      exact streamVelocityCLM_planarFluxCLM _
    exact funext fun x ↦ by simp [v, hU]
  refine ⟨v, fun n ↦ ⟨hv n, ?_, euclideanDivergence_streamVelocity_eq_zero (hθ n)⟩, ?_, ?_⟩
  · have hSupp : HasCompactSupport (θ n) := (hasCompactSupport_streamCutoff (hR n)).smul_right
    exact (hSupp.fderiv ℝ).comp_left (map_zero ℒ)
  · have hT : Tendsto (fun n ↦ ‖ℒ‖ₑ * eLpNorm (iteratedFDeriv ℝ 1 (E n)) 2 vol) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hLim 1 le_rfl (by norm_num))
        (Or.inr (eNorm_ne_top : ‖ℒ‖ₑ ≠ ⊤))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ ↦ bot_le) (fun n ↦ ?_)
    have hf : ContDiff ℝ ∞ (fderiv ℝ (E n)) := (contDiff_infty_iff_fderiv.mp (hE n)).2
    have he : eLpNorm (fderiv ℝ (E n)) 2 vol = eLpNorm (iteratedFDeriv ℝ 1 (E n)) 2 vol :=
      (eLpNorm_congr_norm_ae ((hE n).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
        hf.continuous.aestronglyMeasurable (.of_forall fun x ↦ norm_iteratedFDeriv_one (E n))).symm
    rw [hV, ← he]
    rw [← ofReal_norm]
    exact eLpNorm_le_of_norm_le_mul
      (ℒ.continuous.comp_aestronglyMeasurable hf.continuous.aestronglyMeasurable)
      hf.continuous.aestronglyMeasurable (norm_nonneg _) (fun x ↦ ℒ.le_opNorm _)
  · have hT : Tendsto (fun n ↦ ‖ℒ‖ₑ * eLpNorm (iteratedFDeriv ℝ 2 (E n)) 2 vol) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hLim 2 (by norm_num) le_rfl)
        (Or.inr (eNorm_ne_top : ‖ℒ‖ₑ ≠ ⊤))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ ↦ bot_le) (fun n ↦ ?_)
    have hf : ContDiff ℝ ∞ (fderiv ℝ (E n)) := (contDiff_infty_iff_fderiv.mp (hE n)).2
    have hm : AEStronglyMeasurable (fderiv ℝ (fderiv ℝ (E n))) vol :=
      (hf.continuous_fderiv (by simp)).aestronglyMeasurable
    have hEq (x : Plane) : ‖iteratedFDeriv ℝ 2 (E n) x‖ = ‖fderiv ℝ (fderiv ℝ (E n)) x‖ := by
      change ‖iteratedFDeriv ℝ (1 + 1) (E n) x‖ = _
      rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    have he : eLpNorm (iteratedFDeriv ℝ 2 (E n)) 2 vol = eLpNorm (fderiv ℝ (fderiv ℝ (E n))) 2 vol :=
      eLpNorm_congr_norm_ae (f := iteratedFDeriv ℝ 2 (E n)) (g := fderiv ℝ (fderiv ℝ (E n)))
        ((hE n).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable hm (.of_forall hEq)
    have hs : fderiv ℝ (v n - u) = fderiv ℝ (v n) - fderiv ℝ u :=
      funext fun x ↦ fderiv_sub ((hv n).differentiable (by simp) x) (hu.differentiable (by simp) x)
    rw [he, ← hs, hV, ← ofReal_norm]
    have hBound (x : Plane) : ‖fderiv ℝ (ℒ ∘ fderiv ℝ (E n)) x‖ ≤ ‖ℒ‖ * ‖fderiv ℝ (fderiv ℝ (E n)) x‖ := by
      rw [(ℒ.hasFDerivAt.comp x ((hf.differentiable (by simp)) x).hasFDerivAt).fderiv]
      exact opNorm_comp_le _ _
    have hM : AEStronglyMeasurable (fderiv ℝ (ℒ ∘ fderiv ℝ (E n))) vol :=
      ((ℒ.contDiff.comp hf : ContDiff ℝ ∞ _).continuous_fderiv (by simp)).aestronglyMeasurable
    exact eLpNorm_le_of_norm_le_mul (f := fderiv ℝ (ℒ ∘ fderiv ℝ (E n)))
      (g := fderiv ℝ (fderiv ℝ (E n))) (C := ‖ℒ‖) hM hm (norm_nonneg ℒ) hBound

/-- Smooth compactly supported solenoidal fields are dense among planar divergence-free
fields with square-integrable values and weak gradients. -/
theorem exists_contDiff_hasCompactSupport_of_isDivergenceFreeField
    {u : Plane → Plane} {G : Plane → Plane →L[ℝ] Plane}
    (hdiv : IsDivergenceFreeField u) (h : HasWeakFDerivOn vol ⊤ u G)
    (hu : MemLp u 2 vol) (hG : MemLp G 2 vol) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ v : Plane → Plane, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      (∀ x, euclideanDivergence v x = 0) ∧ eLpNorm (v - u) 2 vol < ε ∧
      eLpNorm (fderiv ℝ v - G) 2 vol < ε := by
  let ρ : ℕ → ContDiffBump (0 : Plane) := ContDiffBump.shrinking one_pos
  let v (n : ℕ) := (ρ n).normed vol ⋆[lsmul ℝ ℝ, vol] u
  let D (n : ℕ) := (ρ n).normed vol ⋆[lsmul ℝ ℝ, vol] G
  have hLoc := hu.locallyIntegrable (by norm_num)
  have hLocG := hG.locallyIntegrable (by norm_num)
  have hvc (n : ℕ) : ContDiff ℝ ∞ (v n) :=
    ((ρ n).hasCompactSupport_normed).contDiff_convolution_left (lsmul ℝ ℝ) ((ρ n).contDiff_normed) hLoc
  have hVD (n : ℕ) : fderiv ℝ (v n) = D n := by
    funext x
    have hh := h.fderiv_convolution_right hLoc hLocG ((ρ n).normed vol)
      (ρ n).contDiff_normed (ρ n).hasCompactSupport_normed x (by simp)
    have hF : u ⋆[(lsmul ℝ ℝ).flip, vol] (ρ n).normed vol = v n := convolution_flip (lsmul ℝ ℝ)
    have he : G ⋆[(lsmul ℝ ℝ).flip, vol] (ρ n).normed vol = D n := convolution_flip (lsmul ℝ ℝ)
    rwa [hF, he] at hh
  have hvMem (n : ℕ) : MemLp (v n) 2 vol :=
    (eLpNorm_normed_convolution_le (by norm_num) (ρ n) hu).trans_lt hu.eLpNorm_lt_top
  have hDMem (n : ℕ) : MemLp (fderiv ℝ (v n)) 2 vol := by
    rw [hVD]
    exact (eLpNorm_normed_convolution_le (by norm_num) (ρ n) hG).trans_lt hG.eLpNorm_lt_top
  have hvdiv (n : ℕ) : ∀ x, euclideanDivergence (v n) x = 0 :=
    hdiv.euclideanDivergence_convolution_eq_zero h (ρ n).contDiff_normed (ρ n).hasCompactSupport_normed
  have hvT : Tendsto (fun n ↦ eLpNorm (v n - u) 2 vol) atTop (𝓝 0) :=
    tendsto_eLpNorm_normed_convolution_sub (by norm_num) (ContDiffBump.tendsto_rOut_shrinking one_pos) hu
  have hDT : Tendsto (fun n ↦ eLpNorm (fderiv ℝ (v n) - G) 2 vol) atTop (𝓝 0) := by
    simp only [hVD]
    exact tendsto_eLpNorm_normed_convolution_sub (by norm_num)
      (ContDiffBump.tendsto_rOut_shrinking one_pos) hG
  let δ := ε / 2
  have hδ : 0 < δ := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨n, hn₁, hn₂⟩ := (((tendsto_order.mp hvT).2 δ hδ).and ((tendsto_order.mp hDT).2 δ hδ)).exists
  obtain ⟨w, hw, hwT, hwDT⟩ := exists_smooth_compact_sequence_divergenceFree_of_smooth
    (hvc n) (hvdiv n) (hvMem n) (hDMem n)
  obtain ⟨m, hm₁, hm₂⟩ := (((tendsto_order.mp hwT).2 δ hδ).and ((tendsto_order.mp hwDT).2 δ hδ)).exists
  refine ⟨w m, (hw m).1, (hw m).2.1, (hw m).2.2, ?_, ?_⟩
  · rw [← ENNReal.add_halves ε]
    have he : w m - u = (w m - v n) + (v n - u) := by abel
    rw [he]
    exact (eLpNorm_add_le (by norm_num)).trans_lt (ENNReal.add_lt_add hm₁ hn₁)
  · rw [← ENNReal.add_halves ε]
    have he : fderiv ℝ (w m) - G =
        (fderiv ℝ (w m) - fderiv ℝ (v n)) + (fderiv ℝ (v n) - G) := by abel
    rw [he]
    have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
    have hh := eLpNorm_add_le (μ := vol) (f := fderiv ℝ (w m) - fderiv ℝ (v n))
      (g := fderiv ℝ (v n) - G) hp
    exact hh.trans_lt (ENNReal.add_lt_add hm₂ hn₂)

end StreamFunction

end CKMA
