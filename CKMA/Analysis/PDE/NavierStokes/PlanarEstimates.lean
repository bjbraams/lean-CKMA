/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.NavierStokes
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.FunctionalSpaces.SobolevInequality
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Planar Leray–Hopf estimates

Spatial mollification extends Ladyzhenskaya's inequality to velocities with square-integrable
weak derivatives. The energy inequality controls the corresponding spacetime L⁴ integral and
the accumulated viscous dissipation. Ladyzhenskaya's inequality also bounds the convection
term that arises in the energy estimate for the difference of two velocities.

## Main results

* `CKMA.IsLerayHopfSolution.exists_lintegral_eLpNorm_four_le`: the local spacetime L⁴ estimate.
* `CKMA.IsLerayHopfSolution.lintegral_dissipation_Ioi_le`: the bound for total dissipation.
* `CKMA.IsLerayHopfSolution.eLpNorm_gradient_sq_le`: the global spacetime L² gradient bound.
* `CKMA.IsLerayHopfSolution.exists_lintegral_Ioi_eLpNorm_four_le`: the global spacetime L⁴ estimate.
* `CKMA.exists_eNorm_integral_inner_apply_le`: the bound for the convection term.
-/

public section

noncomputable section

namespace CKMA

open Set Metric MeasureTheory Filter Function ContinuousLinearMap InnerProductSpace TauCeti
open scoped ENNReal NNReal InnerProductSpace ContDiff Topology Convolution

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "vol" => (volume : Measure Plane)

private def ladyzhenskayaConst : ℝ≥0 :=
  2 * eLpNormLESNormFDerivOneConst vol 2

private lemma norm_fderiv_norm_sq_le {f : Plane → Plane} {x : Plane} (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ (fun y ↦ ‖f y‖ ^ 2) x‖ ≤ 2 * ‖f x‖ * ‖fderiv ℝ f x‖ := by
  rw [hf.hasFDerivAt.norm_sq.fderiv, two_nsmul]
  refine (norm_add_le _ _).trans ?_
  rw [← two_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans_eq ?_) (by norm_num)
  rw [innerSL_apply_norm]

private lemma ladyzhenskaya_smooth {f : Plane → Plane} (hf : ContDiff ℝ 1 f)
    (h₂ : MemLp f 2 vol) : eLpNorm f 4 vol ^ (2 : ℝ) ≤
      (ladyzhenskayaConst : ℝ≥0∞) * eLpNorm f 2 vol * eLpNorm (fderiv ℝ f) 2 vol := by
  let w (x : Plane) := ‖f x‖ ^ 2
  let D := fderiv ℝ f
  have hw : ContDiff ℝ 1 w := hf.norm_sq (𝕜 := ℝ)
  have hD : Continuous D := hf.continuous_fderiv (by norm_num)
  have he (p : ℝ≥0∞) : eLpNorm w p vol = eLpNorm f (p * 2) vol ^ (2 : ℝ) := by
    simpa only [w, ENNReal.ofReal_ofNat, Real.rpow_two] using
      eLpNorm_norm_rpow (p := p) (q := 2) f h₂.aestronglyMeasurable (by norm_num)
  have hwi : Integrable w vol := memLp_one_iff_integrable.mp (by
    rw [memLp_iff, he, one_mul]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h₂.eLpNorm_ne_top)
  have hHC : NNReal.HolderConjugate (Module.finrank ℝ Plane) 2 := by
    rw [finrank_euclideanSpace_fin]
    exact NNReal.holderConjugate_coe_iff.mp Real.HolderConjugate.two_two
  have hGN := eLpNorm_le_eLpNorm_fderiv_one_of_integrable vol hw hwi hHC
  rw [he, ENNReal.coe_ofNat, show (2 : ℝ≥0∞) * 2 = 4 by norm_num] at hGN
  have : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 :=
    by simpa using Real.HolderConjugate.two_two.ennrealOfReal
  let P (x : Plane) := ‖f x‖ₑ * ‖D x‖ₑ
  have hP : AEStronglyMeasurable P vol :=
    (hf.continuous.measurable.eNorm.mul hD.measurable.eNorm).aestronglyMeasurable
  have hH : eLpNorm P 1 vol ≤ eLpNorm f 2 vol * eLpNorm D 2 vol := by
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos (μ := vol) (r := 1) (p := 2) (q := 2)
      (f := fun x ↦ ‖f x‖ₑ) (g := fun x ↦ ‖D x‖ₑ) one_pos
    rw [eLpNorm_eNorm f h₂.aestronglyMeasurable, eLpNorm_eNorm D hD.aestronglyMeasurable] at h
    exact h
  have hDw : eLpNorm (fderiv ℝ w) 1 vol ≤ 2 * eLpNorm f 2 vol * eLpNorm D 2 vol := by
    calc
      _ ≤ eLpNorm (fun x ↦ (2 : ℝ≥0∞) * P x) 1 vol := by
        refine eLpNorm_mono_eNorm (hw.continuous_fderiv (by norm_num)).aestronglyMeasurable fun x ↦ ?_
        simp only [eNorm_eq_self, P, ← ofReal_norm]
        have h := ENNReal.ofReal_le_ofReal (norm_fderiv_norm_sq_le (hf.differentiable (by norm_num) x))
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_ofNat] at h
        exact h.trans_eq (by ac_rfl)
      _ = 2 * eLpNorm P 1 vol := eLpNorm_const_mul_ennreal hP
      _ ≤ _ := (mul_le_mul' le_rfl hH).trans_eq (mul_assoc _ _ _).symm
  refine hGN.trans ((mul_le_mul' le_rfl hDw).trans_eq ?_)
  rw [ladyzhenskayaConst, ENNReal.coe_mul, ENNReal.coe_ofNat]
  change ((eLpNormLESNormFDerivOneConst vol 2 : ℝ≥0) : ℝ≥0∞) *
    (2 * eLpNorm f 2 vol * eLpNorm D 2 vol) = _
  dsimp only [D]
  ring

/-- Ladyzhenskaya's inequality on the plane for an actual square-integrable weak derivative. -/
private theorem ladyzhenskaya_weak {f : Plane → Plane} {G : Plane → Plane →L[ℝ] Plane}
    (hf : MemLp f 2 vol) (hG : MemLp G 2 vol)
    (hw : HasWeakFDerivOn vol ⊤ f G) :
    eLpNorm f 4 vol ^ (2 : ℝ) ≤ (ladyzhenskayaConst : ℝ≥0∞) * eLpNorm f 2 vol * eLpNorm G 2 vol := by
  let ρ : ℕ → ContDiffBump (0 : Plane) := ContDiffBump.shrinking one_pos
  let v (n : ℕ) := (ρ n).normed vol ⋆[lsmul ℝ ℝ, vol] f
  have hLoc : LocallyIntegrable f vol := hf.locallyIntegrable (by norm_num)
  have hLocG : LocallyIntegrable G vol := hG.locallyIntegrable (by norm_num)
  have hvc (n : ℕ) : ContDiff ℝ 1 (v n) :=
    ((ρ n).hasCompactSupport_normed).contDiff_convolution_left (lsmul ℝ ℝ) ((ρ n).contDiff_normed) hLoc
  have hVD (n : ℕ) :
      fderiv ℝ (v n) = (ρ n).normed vol ⋆[lsmul ℝ ℝ, vol] G := by
    funext x
    have h := hw.fderiv_convolution_right hLoc hLocG ((ρ n).normed vol)
      (ρ n).contDiff_normed (ρ n).hasCompactSupport_normed x (by simp)
    have hF : f ⋆[(lsmul ℝ ℝ).flip, vol] (ρ n).normed vol = v n := convolution_flip (lsmul ℝ ℝ)
    have hG' : G ⋆[(lsmul ℝ ℝ).flip, vol] (ρ n).normed vol =
        (ρ n).normed vol ⋆[lsmul ℝ ℝ, vol] G := convolution_flip (lsmul ℝ ℝ)
    rwa [hF, hG'] at h
  have hvNorm (n : ℕ) : eLpNorm (v n) 2 vol ≤ eLpNorm f 2 vol :=
    eLpNorm_normed_convolution_le (by norm_num) (ρ n) hf
  have hGNorm (n : ℕ) : eLpNorm (fderiv ℝ (v n)) 2 vol ≤ eLpNorm G 2 vol := by
    rw [hVD n]
    exact eLpNorm_normed_convolution_le (by norm_num) (ρ n) hG
  let K := (ladyzhenskayaConst : ℝ≥0∞) * eLpNorm f 2 vol * eLpNorm G 2 vol
  have hK (n : ℕ) : eLpNorm (v n) 4 vol ^ (2 : ℝ) ≤ K :=
    (ladyzhenskaya_smooth (hvc n) ((hvNorm n).trans_lt hf.eLpNorm_lt_top)).trans
      (mul_le_mul' (mul_le_mul' le_rfl (hvNorm n)) (hGNorm n))
  have hT : Tendsto (fun n ↦ eLpNorm (v n - f) 2 vol) atTop (𝓝 0) :=
    tendsto_eLpNorm_normed_convolution_sub (by norm_num) (ContDiffBump.tendsto_rOut_shrinking one_pos) hf
  obtain ⟨ns, _, hAE⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hT).exists_seq_tendsto_ae
  have hLe (n : ℕ) : eLpNorm (v n) 4 vol ≤ K ^ (1 / 2 : ℝ) := by
    have h := ENNReal.rpow_le_rpow (hK n) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_mul, show (2 * (1 / 2) : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h
  have h := (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (p := 4) (fun n ↦ (hvc (ns n)).continuous.aestronglyMeasurable) f hf.aestronglyMeasurable hAE).trans
    ((liminf_le_liminf (.of_forall fun n ↦ hLe (ns n))).trans_eq (liminf_const _))
  have hh := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  rwa [← ENNReal.rpow_mul, show ((1 / 2) * 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hh

/-- The square of the planar L⁴ seminorm is controlled by the product of the L² seminorms
of a field and its weak derivative. -/
theorem exists_eLpNorm_four_sq_le_of_hasWeakFDerivOn :
    ∃ C : ℝ≥0, ∀ {w : Plane → Plane} {D : Plane → Plane →L[ℝ] Plane},
      MemLp w 2 vol → MemLp D 2 vol → HasWeakFDerivOn vol ⊤ w D →
      eLpNorm w 4 vol ^ (2 : ℝ) ≤ (C : ℝ≥0∞) * eLpNorm w 2 vol * eLpNorm D 2 vol :=
  ⟨ladyzhenskayaConst, fun hw hD h ↦ ladyzhenskaya_weak hw hD h⟩

private lemma norm_sq_le_card_vectorGradientEnergy {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖A‖ ^ 2 ≤ d * vectorGradientEnergy A := by
  simpa only [vectorGradientEnergy, Fintype.card_fin,
    euclideanUnitVector, EuclideanSpace.basisFun_apply] using
    A.opNorm_sq_le_card_mul_sum_norm_apply_sq_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)

private lemma continuous_vectorGradientEnergy {d : ℕ} :
    Continuous (vectorGradientEnergy :
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) → ℝ) := by
  change Continuous (fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
    ∑ i : Fin d, ‖A (euclideanUnitVector i)‖ ^ 2)
  fun_prop

private lemma eLpNorm_derivative_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : ℕ}
    {G : X → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hG : AEStronglyMeasurable G μ) :
    eLpNorm G 2 μ ^ (2 : ℝ) ≤ (d : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (vectorGradientEnergy (G x)) ∂μ := by
  have he : eLpNorm G 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖G x‖ₑ ^ (2 : ℝ) ∂μ := by
    symm
    simpa only [ENNReal.toReal_ofNat] using lintegral_rpow_enorm_eq_eLpNorm_rpow
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hG
  have hm := (continuous_vectorGradientEnergy.comp_aestronglyMeasurable hG).aemeasurable.ennreal_ofReal
  rw [he, ← lintegral_const_mul'' _ hm]
  apply lintegral_mono
  intro x
  have h := ENNReal.ofReal_le_ofReal (norm_sq_le_card_vectorGradientEnergy (G x))
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ d),
    ENNReal.ofReal_natCast] at h
  simpa only [ENNReal.rpow_two] using h

/-- Two-dimensional Leray–Hopf velocities have a local spacetime L⁴ estimate in terms of
their initial L² energy and their accumulated viscous dissipation. -/
theorem IsLerayHopfSolution.exists_lintegral_eLpNorm_four_le {ν : ℝ} (hν : 0 ≤ ν)
    {u₀ : VelocityLTwo 2} {u : ℝ≥0 → VelocityLTwo 2}
    {G : ℝ≥0 → Plane → Plane →L[ℝ] Plane} (h : IsLerayHopfSolution ν u₀ u G) :
    ∃ C : ℝ≥0, ∀ T : ℝ, 0 < T →
      (∫⁻ t in Ioo (0 : ℝ) T, eLpNorm (u t.toNNReal) 4 vol ^ (4 : ℕ)) ≤
        (C : ℝ≥0∞) * ‖u₀‖ₑ ^ (2 : ℕ) *
          ∫⁻ t in Ioo (0 : ℝ) T, ∫⁻ x, ENNReal.ofReal (vectorGradientEnergy (G t.toNNReal x)) := by
  let C := ladyzhenskayaConst
  refine ⟨2 * C ^ 2, fun T hT ↦ ?_⟩
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  let μpos := (volume : Measure ℝ).restrict (Ioi 0)
  let D (t : ℝ) := ∫⁻ x, ENNReal.ofReal (vectorGradientEnergy (G t.toNNReal x))
  have hμ : μ ≤ μpos := Measure.restrict_mono Ioo_subset_Ioi_self le_rfl
  obtain ⟨_, _, _, _, hG, hWeak, hEnergy, _, _, _⟩ := isLerayHopfSolution_iff.mp h
  have hm : AEStronglyMeasurable (fun z : ℝ × Plane ↦ G z.1.toNNReal z.2) (μ.prod vol) :=
    hG.mono_measure (Measure.prod_mono hμ le_rfl)
  have he : AEMeasurable (fun z : ℝ × Plane ↦ ENNReal.ofReal
      (vectorGradientEnergy (G z.1.toNNReal z.2))) (μ.prod vol) :=
    (continuous_vectorGradientEnergy.comp_aestronglyMeasurable hm).aemeasurable.ennreal_ofReal
  have hDm : AEMeasurable D μ := he.lintegral_prod_right'
  have hDfin : ∀ᵐ t ∂μ, D t < (∞ : ℝ≥0∞) := ae_lt_top' hDm (hEnergy T hT).ne
  have hStep : ∀ᵐ t ∂μ, eLpNorm (u t.toNNReal) 4 vol ^ (4 : ℕ) ≤
      (2 * (C : ℝ≥0∞) ^ 2 * ‖u₀‖ₑ ^ (2 : ℕ)) * D t := by
    filter_upwards [hDfin, hm.prodMk_left, hWeak.filter_mono (ae_mono hμ)] with t ht htG htW
    have hG₂ := eLpNorm_derivative_sq_le htG
    have hGMem : MemLp (G t.toNNReal) 2 vol := by
      apply (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mp
      exact hG₂.trans_lt (ENNReal.mul_lt_top (by norm_num) ht)
    have hU₂ : eLpNorm (u t.toNNReal : Plane → Plane) 2 vol ≤ ‖u₀‖ₑ := by
      rw [← Lp.eNorm_def]
      exact eNorm_le_iff_norm_le.mpr (h.norm_le hν t.toNNReal)
    have hLady := ladyzhenskaya_weak (Lp.memLp (u t.toNNReal)) hGMem htW
    have hU : eLpNorm (u t.toNNReal : Plane → Plane) 4 vol ^ (2 : ℝ) ≤
        (C : ℝ≥0∞) * ‖u₀‖ₑ * eLpNorm (G t.toNNReal) 2 vol := by
      exact hLady.trans (mul_le_mul' (mul_le_mul' le_rfl hU₂) le_rfl)
    have hPow := ENNReal.rpow_le_rpow hU (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (2 * 2 : ℝ) = 4 by norm_num, ENNReal.rpow_ofNat,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.rpow_two, ENNReal.rpow_two] at hPow
    refine hPow.trans ((mul_le_mul' le_rfl hG₂).trans_eq ?_)
    dsimp only [D]
    ac_rfl
  refine (lintegral_mono_ae hStep).trans_eq ?_
  rw [lintegral_const_mul'' _ hDm, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]

private lemma integrable_of_nonneg_of_lintegral_ofReal_lt_top
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hm : AEStronglyMeasurable f μ) (h₀ : ∀ x, 0 ≤ f x)
    (hFin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < (∞ : ℝ≥0∞)) : Integrable f μ :=
  ⟨hm, hasFiniteIntegral_iff_eNorm.mpr (by simpa only [Real.eNorm_of_nonneg (h₀ _)] using hFin)⟩

/-- Positive viscosity bounds the accumulated dissipation by the initial kinetic energy. -/
theorem IsLerayHopfSolution.lintegral_dissipation_Ioo_le {d : ℕ} {ν : ℝ}
    {u₀ : VelocityLTwo d} {u : ℝ≥0 → VelocityLTwo d}
    {G : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d)} (h : IsLerayHopfSolution ν u₀ u G) (hν : 0 < ν)
    {T : ℝ} (hT : 0 < T) :
    (∫⁻ t in Ioo (0 : ℝ) T, ∫⁻ x, ENNReal.ofReal (vectorGradientEnergy (G t.toNNReal x))) ≤
      ENNReal.ofReal (‖u₀‖ ^ 2 / (2 * ν)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μE : Measure E := volume
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  let μpos := (volume : Measure ℝ).restrict (Ioi 0)
  let D (t : ℝ) := ∫⁻ x, ENNReal.ofReal (vectorGradientEnergy (G t.toNNReal x))
  have hμ : μ ≤ μpos := Measure.restrict_mono Ioo_subset_Ioi_self le_rfl
  obtain ⟨_, _, _, _, hG, _, hEnergy, _, _, _⟩ := isLerayHopfSolution_iff.mp h
  have hm : AEStronglyMeasurable (fun z : ℝ × E ↦ G z.1.toNNReal z.2) (μ.prod μE) :=
    hG.mono_measure (Measure.prod_mono hμ le_rfl)
  have he : AEStronglyMeasurable (fun z : ℝ × E ↦
      vectorGradientEnergy (G z.1.toNNReal z.2)) (μ.prod μE) :=
    continuous_vectorGradientEnergy.comp_aestronglyMeasurable hm
  have hDm : AEMeasurable D μ := he.aemeasurable.ennreal_ofReal.lintegral_prod_right'
  have hDfin : ∀ᵐ t ∂μ, D t < (∞ : ℝ≥0∞) := ae_lt_top' hDm (hEnergy T hT).ne
  have hE : (fun t ↦ ENNReal.ofReal (viscousDissipation G t)) =ᵐ[μ] D := by
    filter_upwards [hDfin, he.prodMk_left] with t ht htM
    rw [viscousDissipation_def]
    exact ofReal_integral_eq_lintegral_ofReal
      (integrable_of_nonneg_of_lintegral_ofReal_lt_top htM (fun x ↦ vectorGradientEnergy_nonneg _) ht)
      (.of_forall fun x ↦ vectorGradientEnergy_nonneg _)
  have hInt : Integrable (viscousDissipation G) μ :=
    integrable_of_nonneg_of_lintegral_ofReal_lt_top he.integral_prod_right'
      (viscousDissipation_nonneg G) ((lintegral_congr_ae hE).trans_lt (hEnergy T hT))
  have hi : (∫⁻ t, D t ∂μ) = ENNReal.ofReal (∫ t in (0 : ℝ)..T, viscousDissipation G t) := by
    rw [← lintegral_congr_ae hE, ← ofReal_integral_eq_lintegral_ofReal hInt
      (.of_forall (viscousDissipation_nonneg G)), intervalIntegral.integral_of_le hT.le]
    congr 1
    exact integral_Ioc_eq_integral_Ioo.symm
  have hEn := h.energy_le (⟨T, hT.le⟩ : ℝ≥0)
  change ‖u ⟨T, hT.le⟩‖ ^ 2 + 2 * ν * (∫ t in (0 : ℝ)..T, viscousDissipation G t) ≤ ‖u₀‖ ^ 2 at hEn
  change (∫⁻ t, D t ∂μ) ≤ _
  rw [hi]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (mul_pos two_pos hν)]
  linarith [sq_nonneg ‖u (⟨T, hT.le⟩ : ℝ≥0)‖]

private lemma lintegral_Ioi_le_of_Ioo_le {f : ℝ → ℝ≥0∞} {C : ℝ≥0∞}
    (hf : ∀ T : ℝ, 0 < T → (∫⁻ t in Ioo (0 : ℝ) T, f t) ≤ C) :
    (∫⁻ t in Ioi (0 : ℝ), f t) ≤ C := by
  let W (n : ℕ) := Ioo (0 : ℝ) ((n : ℝ) + 1)
  have hW : Monotone W := by
    intro m n hmn
    have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact Ioo_subset_Ioo_right (add_le_add hmnR le_rfl)
  have hCov : (⋃ n, W n) = Ioi (0 : ℝ) := by
    ext t
    simp only [W, mem_iUnion, mem_Ioo, mem_Ioi]
    refine ⟨fun ⟨n, hn, _⟩ ↦ hn, fun ht ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, ht, by linarith⟩
  rw [← hCov, setLIntegral_iUnion_of_directed _ hW.directed_le]
  refine iSup_le fun n ↦ ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact hf _ hn

/-- For positive viscosity the total dissipation over the positive time axis is bounded by the
initial kinetic energy divided by twice the viscosity. -/
theorem IsLerayHopfSolution.lintegral_dissipation_Ioi_le {d : ℕ} {ν : ℝ}
    {u₀ : VelocityLTwo d} {u : ℝ≥0 → VelocityLTwo d}
    {G : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d)} (h : IsLerayHopfSolution ν u₀ u G) (hν : 0 < ν) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, ENNReal.ofReal (vectorGradientEnergy (G t.toNNReal x))) ≤
      ENNReal.ofReal (‖u₀‖ ^ 2 / (2 * ν)) :=
  lintegral_Ioi_le_of_Ioo_le (fun _ hT ↦ h.lintegral_dissipation_Ioo_le hν hT)

/-- The weak gradient has finite global spacetime L² seminorm in every dimension. -/
theorem IsLerayHopfSolution.eLpNorm_gradient_sq_le {d : ℕ} {ν : ℝ}
    {u₀ : VelocityLTwo d} {u : ℝ≥0 → VelocityLTwo d}
    {G : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d)} (h : IsLerayHopfSolution ν u₀ u G) (hν : 0 < ν) :
    eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ G z.1.toNNReal z.2) 2
      (((volume : Measure ℝ).restrict (Ioi 0)).prod volume) ^ (2 : ℝ) ≤
      (d : ℝ≥0∞) * ENNReal.ofReal (‖u₀‖ ^ 2 / (2 * ν)) := by
  obtain ⟨_, _, _, _, hG, _, _, _, _, _⟩ := isLerayHopfSolution_iff.mp h
  have hm := (continuous_vectorGradientEnergy.comp_aestronglyMeasurable hG).aemeasurable.ennreal_ofReal
  have hb := eLpNorm_derivative_sq_le hG
  rw [lintegral_prod _ hm] at hb
  exact hb.trans (mul_le_mul' le_rfl (h.lintegral_dissipation_Ioi_le hν))

/-- With positive viscosity, the two-dimensional Leray–Hopf velocity has finite global
spacetime L⁴ norm, bounded in terms of its initial L² norm and the viscosity. -/
theorem IsLerayHopfSolution.exists_lintegral_Ioi_eLpNorm_four_le {ν : ℝ} (hν : 0 < ν)
    {u₀ : VelocityLTwo 2} {u : ℝ≥0 → VelocityLTwo 2}
    {G : ℝ≥0 → Plane → Plane →L[ℝ] Plane} (h : IsLerayHopfSolution ν u₀ u G) :
    ∃ C : ℝ≥0, (∫⁻ t in Ioi (0 : ℝ), eLpNorm (u t.toNNReal) 4 vol ^ (4 : ℕ)) ≤
      (C : ℝ≥0∞) * ‖u₀‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (‖u₀‖ ^ 2 / (2 * ν)) := by
  obtain ⟨C, hC⟩ := h.exists_lintegral_eLpNorm_four_le hν.le
  refine ⟨C, ?_⟩
  apply lintegral_Ioi_le_of_Ioo_le
  intro T hT
  exact (hC _ hT).trans (mul_le_mul' le_rfl (h.lintegral_dissipation_Ioo_le hν hT))

/-- For positive viscosity, the spatial weak gradient is square integrable at almost every
positive time. -/
theorem IsLerayHopfSolution.ae_memLp_gradient_two {d : ℕ} {ν : ℝ}
    {u₀ : VelocityLTwo d} {u : ℝ≥0 → VelocityLTwo d}
    {G : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d)} (h : IsLerayHopfSolution ν u₀ u G) (hν : 0 < ν) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), MemLp (G t.toNNReal) 2 volume := by
  obtain ⟨_, _, _, _, hG, _, _, _, _, _⟩ := isLerayHopfSolution_iff.mp h
  have he := (continuous_vectorGradientEnergy.comp_aestronglyMeasurable hG).aemeasurable.ennreal_ofReal
  have hFin := (h.lintegral_dissipation_Ioi_le hν).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' he.lintegral_prod_right' hFin.ne, hG.prodMk_left] with t ht htG
  apply (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mp
  exact (eLpNorm_derivative_sq_le htG).trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top d) ht)

/-- For positive viscosity, the planar Leray–Hopf velocity is in L⁴ at almost every
positive time. -/
theorem IsLerayHopfSolution.ae_memLp_velocity_four {ν : ℝ}
    {u₀ : VelocityLTwo 2} {u : ℝ≥0 → VelocityLTwo 2}
    {G : ℝ≥0 → Plane → Plane →L[ℝ] Plane} (h : IsLerayHopfSolution ν u₀ u G) (hν : 0 < ν) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), MemLp (u t.toNNReal) 4 vol := by
  obtain ⟨_, _, _, _, _, hW, _, _, _, _⟩ := isLerayHopfSolution_iff.mp h
  filter_upwards [h.ae_memLp_gradient_two hν, hW] with t hG hwt
  have hu := Lp.memLp (u t.toNNReal)
  apply (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mp
  exact (ladyzhenskaya_weak hu hG hwt).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.eLpNorm_lt_top) hG.eLpNorm_lt_top)

/-- For a planar velocity with square-integrable weak derivative, its two factors in the
convection form can be bounded by one velocity norm and one derivative norm. -/
theorem exists_eNorm_integral_inner_apply_le :
    ∃ C : ℝ≥0, ∀ {w : Plane → Plane} {D G : Plane → Plane →L[ℝ] Plane},
      MemLp w 2 vol → MemLp D 2 vol → MemLp G 2 vol → HasWeakFDerivOn vol ⊤ w D →
      ‖∫ x, ⟪w x, G x (w x)⟫_ℝ‖ₑ ≤
        (C : ℝ≥0∞) * eLpNorm w 2 vol * eLpNorm D 2 vol * eLpNorm G 2 vol := by
  refine ⟨ladyzhenskayaConst, ?_⟩
  intro w D G hw hD hG hd
  let f (x : Plane) := ‖w x‖ ^ 2
  have hf : AEStronglyMeasurable f vol := hw.aestronglyMeasurable.norm.pow _
  have hfe : eLpNorm f 2 vol = eLpNorm w 4 vol ^ (2 : ℝ) := by
    simpa only [f, ENNReal.ofReal_ofNat, Real.rpow_two, show (2 : ℝ≥0∞) * 2 = 4 by norm_num] using
      eLpNorm_norm_rpow (p := 2) (q := 2) w hw.aestronglyMeasurable (by norm_num)
  have hc : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 := by
    simpa using Real.HolderConjugate.two_two.ennrealOfReal
  let P (x : Plane) := ‖f x‖ₑ * ‖G x‖ₑ
  have hP : AEMeasurable P vol := hf.eNorm.mul hG.aestronglyMeasurable.eNorm
  have hH : eLpNorm P 1 vol ≤ eLpNorm f 2 vol * eLpNorm G 2 vol := by
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos (μ := vol) (r := 1) (p := 2) (q := 2)
      (f := fun x ↦ ‖f x‖ₑ) (g := fun x ↦ ‖G x‖ₑ) one_pos
    rw [eLpNorm_eNorm f hf, eLpNorm_eNorm G hG.aestronglyMeasurable] at h
    exact h
  calc
    _ ≤ ∫⁻ x, ‖⟪w x, G x (w x)⟫_ℝ‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x, P x := by
      refine lintegral_mono fun x ↦ ?_
      have hx : ‖⟪w x, G x (w x)⟫_ℝ‖ ≤ ‖f x‖ * ‖G x‖ := by
        calc
          _ ≤ ‖w x‖ * ‖G x (w x)‖ := norm_inner_le_norm _ _
          _ ≤ ‖w x‖ * (‖G x‖ * ‖w x‖) :=
            mul_le_mul_of_nonneg_left ((G x).le_opNorm _) (norm_nonneg _)
          _ = _ := by
            dsimp only [f]
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            ring
      dsimp only [P]
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hx
    _ = eLpNorm P 1 vol := by rw [eLpNorm_one_eq_lintegral_eNorm hP.aestronglyMeasurable]; simp only [eNorm_eq_self]
    _ ≤ _ := hH.trans (mul_le_mul' (hfe.trans_le (ladyzhenskaya_weak hw hD hd)) le_rfl)

end CKMA
