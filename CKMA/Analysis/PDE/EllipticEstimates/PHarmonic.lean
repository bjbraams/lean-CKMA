/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.Euclidean
public import CKMA.Analysis.PDE.HolderGauge
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Harnack.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import Mathlib.Analysis.Calculus.Gradient.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Weak p-harmonic regularity on Euclidean balls

For p = 2, the weak equation is the zero Laplacian energy pairing, so Weyl's lemma
gives a harmonic representative. In dimension one, the weak equation makes the
strictly increasing scalar p-Laplacian flux constant. The weak derivative is
then constant, giving an affine representative. Both cases use the classical
Harnack inequality and interior smoothness on the smaller ball.

* `CKMA.weakPHarmonic_regular_two` and `CKMA.weakPHarmonic_regular_fin_one`
  give the linear and one-dimensional cases of **33.34**.
-/

public section

noncomputable section

namespace CKMA

open Set Metric MeasureTheory TauCeti InnerProductSpace Filter
open scoped ENNReal NNReal InnerProductSpace Gradient Distributions

/-- Weak `p`-harmonicity using the actual weak-gradient component of `W^{1,p}`.
The identity is a Bochner integral, so a non-integrable integrand has integral `0`.
The exponent uses `p.toReal`, and `ENNReal.toReal ⊤ = 0`. -/
@[expose]
def IsWeakPHarmonic {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (u : TauCeti.W1p volume Ω p) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsCompactSmoothTestOn Ω φ →
    ∫ x in Ω, ‖(TauCeti.W1p.gradient u) x‖ ^ (p.toReal - 2) *
      ⟪(TauCeti.W1p.gradient u) x, gradient φ x⟫_ℝ = 0

/-- The defining test identity of weak `p`-harmonicity. -/
theorem isWeakPHarmonic_iff {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} {u : TauCeti.W1p volume Ω p} :
    IsWeakPHarmonic Ω u ↔ ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsCompactSmoothTestOn Ω φ →
      ∫ x in Ω, ‖(TauCeti.W1p.gradient u) x‖ ^ (p.toReal - 2) *
        ⟪(TauCeti.W1p.gradient u) x, gradient φ x⟫_ℝ = 0 :=
  Iff.rfl

private lemma exists_harmonicOnNhd_ae_eq_of_isWeakPHarmonic_two {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {u : W1p volume Ω 2} (hu : IsWeakPHarmonic Ω u) :
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, HarmonicOnNhd v Ω ∧
      (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] v := by
  apply PDE.exists_harmonicOnNhd_ae_eq_of_forall_energyFormH1_eq_zero
  intro φ
  rw [PDE.energyFormH1_one_zero_zero_eq_inner, L2.inner_def]
  have hφ : IsCompactSmoothTestOn Ω φ := ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
  have he := (isWeakPHarmonic_iff.mp hu) φ hφ
  have hGrad : (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict Ω] gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 φ
  have he' : (∫ x in Ω, ⟪(W1p.gradient u) x, gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) = 0 := by
    simpa only [ENNReal.toReal_ofNat, sub_self, Real.rpow_zero, one_mul] using he
  refine (integral_congr_ae (hGrad.mono fun x hx ↦ ?_)).trans he'
  change ⟪(W1p.gradient u) x, (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)) x⟫_ℝ = _
  rw [hx]

private lemma holderSeminormOn_fderiv_half_ne_top_of_contDiffOn {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiffOn ℝ 3 v (ball 0 2)) :
    holderSeminormOn (1 / 2) (fderiv ℝ v) (ball 0 1) ≠ ∞ := by
  let E := EuclideanSpace ℝ (Fin d)
  let A : Set E := ball 0 1
  let K : Set E := closedBall 0 1
  let U : Set E := ball 0 2
  have hKU : K ⊆ U := closedBall_subset_ball (by norm_num)
  have hAK : A ⊆ K := ball_subset_closedBall
  have hF : ContDiffOn ℝ 2 (fderiv ℝ v) U :=
    hv.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hFF : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
    (hF.fderiv_of_isOpen (m := 0) isOpen_ball (by norm_num)).continuousOn
  have hN : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖fderiv ℝ (fderiv ℝ v) x‖) U := by
    have hNorm : Continuous (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ ‖T‖) := @continuous_norm _ ContinuousLinearMap.toSeminormedAddCommGroup.toSeminormedAddGroup
    exact hNorm.comp_continuousOn hFF
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 1).bddAbove_image (hN.mono hKU)
  let L := max B 0
  have hL : 0 ≤ L := le_max_right _ _
  have hBound (x : E) (hx : x ∈ A) : ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ L :=
    (hB (mem_image_of_mem _ (hAK hx))).trans (le_max_left _ _)
  have hDiff (x : E) (hx : x ∈ A) : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hF.differentiableOn (by norm_num) x (hKU (hAK hx))).differentiableAt
      (isOpen_ball.mem_nhds (hKU (hAK hx)))
  refine ((holderSeminormOn_le_of_dist_le (show (0 : ℝ) < 1 / 2 by norm_num)
    (show 0 ≤ 2 * L by positivity) (Ω := A) (f := fderiv ℝ v) ?_).trans_lt ENNReal.ofReal_lt_top).ne
  intro x hx y hy
  have hh := (convex_ball (0 : E) 1).norm_image_sub_le_of_norm_fderiv_le hDiff hBound hy hx
  have hXY : dist x y ≤ 2 := by
    have hX : dist x 0 < 1 := hx
    have hY : dist y 0 < 1 := hy
    linarith [dist_triangle_right x y (0 : E)]
  have he : dist x y ≤ 2 * dist x y ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hS : Real.sqrt (dist x y) ≤ 2 := Real.sqrt_le_left (by norm_num) |>.mpr (hXY.trans (by norm_num))
    nlinarith [Real.sq_sqrt (dist_nonneg : 0 ≤ dist x y), Real.sqrt_nonneg (dist x y),
      mul_nonneg (sub_nonneg.mpr hS) (Real.sqrt_nonneg (dist x y))]
  calc
    _ ≤ L * dist x y := by simpa only [dist_eq_norm] using hh
    _ ≤ _ := (mul_le_mul_of_nonneg_left he hL).trans_eq (by ring)

private lemma weakPHarmonic_regular_of_harmonicRepresentative {d : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)]
    (hRep : ∀ u : W1p volume (euclideanOpenBall d 2) p,
      IsWeakPHarmonic (euclideanOpenBall d 2) u →
      ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, HarmonicOnNhd v (ball 0 2) ∧
        (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (ball 0 2)] v) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
    ∀ u : W1p volume (euclideanOpenBall d 2) p,
      IsWeakPHarmonic (euclideanOpenBall d 2) u →
      ∃ v : EuclideanSpace ℝ (Fin d) → ℝ,
        v =ᵐ[volume.restrict (ball 0 1)] (W1p.value u) ∧ ContDiffOn ℝ 1 v (ball 0 1) ∧
        holderSeminormOn α (fderiv ℝ v) (ball 0 1) ≠ ∞ ∧
        ((∀ᵐ x ∂volume.restrict (ball 0 2), 0 ≤ (W1p.value u) x) →
          sSup (v '' ball 0 1) ≤ C * sInf (v '' ball 0 1)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let A : Set E := ball 0 1
  let K : Set E := closedBall 0 1
  let U : Set E := ball 0 2
  have hA : A.Nonempty := ⟨0, mem_ball_self one_pos⟩
  have hAK : A ⊆ K := ball_subset_closedBall
  have hKU : K ⊆ U := closedBall_subset_ball (by norm_num)
  have hAU := hAK.trans hKU
  obtain ⟨C, hC, hCompare⟩ := (isCompact_closedBall (0 : E) 1).harnack_inequality
    (isOpen_ball : IsOpen U) (convex_ball (0 : E) 2).isPreconnected hKU
  refine ⟨1 / 2, C + 1, by norm_num, by norm_num, by positivity, fun u hu ↦ ?_⟩
  obtain ⟨v, hv, hEq⟩ := hRep u hu
  have hV : ContDiffOn ℝ 3 v U := hv.analyticOnNhd.contDiffOn_of_completeSpace
  refine ⟨v, hEq.symm.filter_mono (ae_mono (Measure.restrict_mono hAU le_rfl)),
    (hV.of_le (by norm_num)).mono hAU,
    holderSeminormOn_fderiv_half_ne_top_of_contDiffOn hV, ?_⟩
  intro hNonneg
  have hv₀ : ∀ x ∈ U, 0 ≤ v x := ContinuousOn.le_of_ae_le isOpen_ball continuousOn_const hV.continuousOn
    (by filter_upwards [hNonneg, hEq] with x hx he; exact he ▸ hx)
  have hSup (y : E) (hy : y ∈ A) : sSup (v '' A) ≤ (C + 1) * v y := by
    refine csSup_le (hA.image v) ?_
    rintro z ⟨x, hx, rfl⟩
    exact (hCompare v hv hv₀ x (hAK hx) y (hAK hy)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hv₀ y (hAU hy)))
  have hPos : 0 < C + 1 := by positivity
  have hh : sSup (v '' A) / (C + 1) ≤ sInf (v '' A) := by
    refine le_csInf (hA.image v) ?_
    rintro z ⟨y, hy, rfl⟩
    rw [div_le_iff₀ hPos, mul_comm]
    exact hSup y hy
  exact ((div_le_iff₀ hPos).mp hh).trans_eq (mul_comm _ _)

private def pHarmonicFlux (p t : ℝ) : ℝ :=
  if 0 ≤ t then t ^ (p - 1) else -(-t) ^ (p - 1)

private lemma pHarmonicFlux_eq (p : ℝ) (hp : 1 < p) (t : ℝ) :
    pHarmonicFlux p t = |t| ^ (p - 2) * t := by
  have hPow (z : ℝ) (hz : 0 < z) : z ^ (p - 2) * z = z ^ (p - 1) := by
    calc
      _ = z ^ (p - 2) * z ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = z ^ (p - 2 + 1) := (Real.rpow_add hz _ _).symm
      _ = _ := by congr 1; ring
  by_cases ht : 0 ≤ t
  · rw [pHarmonicFlux, ite_eq_left ht, abs_of_nonneg ht]
    rcases ht.eq_or_lt with rfl | ht'
    · simp [Real.zero_rpow (sub_pos.mpr hp).ne']
    · exact (hPow t ht').symm
  · have hNeg : t < 0 := lt_of_not_ge ht
    rw [pHarmonicFlux, ite_eq_right ht, abs_of_neg hNeg]
    calc
      _ = -((-t) ^ (p - 2) * (-t)) := by rw [hPow _ (neg_pos.mpr hNeg)]
      _ = _ := by rw [mul_neg, neg_neg]

private lemma strictMono_pHarmonicFlux {p : ℝ} (hp : 1 < p) :
    StrictMono (pHarmonicFlux p) := by
  intro x y hxy
  unfold pHarmonicFlux
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, ite_eq_left (hx.trans hxy.le)]
    exact Real.rpow_lt_rpow hx hxy (sub_pos.mpr hp)
  · rw [ite_eq_right hx]
    have hx' : 0 < -x := neg_pos.mpr (lt_of_not_ge hx)
    by_cases hy : 0 ≤ y
    · rw [ite_eq_left hy]
      exact (neg_lt_zero.mpr (Real.rpow_pos_of_pos hx' _)).trans_le (Real.rpow_nonneg hy _)
    · rw [ite_eq_right hy]
      exact neg_lt_neg (Real.rpow_lt_rpow (neg_nonneg.mpr (lt_of_not_ge hy).le)
        (neg_lt_neg hxy) (sub_pos.mpr hp))

private lemma norm_pHarmonicFlux (p : ℝ) (t : ℝ) :
    ‖pHarmonicFlux p t‖ = ‖t‖ ^ (p - 1) := by
  by_cases ht : 0 ≤ t
  · simp [pHarmonicFlux, ht, Real.norm_of_nonneg ht, Real.norm_of_nonneg (Real.rpow_nonneg ht _)]
  · have hn := (lt_of_not_ge ht : t < 0).le
    simp [pHarmonicFlux, ht, Real.norm_of_nonpos hn, Real.norm_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hn) _)]

private lemma integrable_pHarmonicFlux {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p < ∞) {μ : Measure ℝ} [IsFiniteMeasure μ] (g : Lp ℝ p μ) :
    Integrable (fun x ↦ pHarmonicFlux p.toReal (g x)) μ := by
  have hp' : 1 < p.toReal := by
    exact_mod_cast (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top.ne).mpr hp
  have hPow := Real.continuous_rpow_const (sub_pos.mpr hp').le
  have hm : Measurable (pHarmonicFlux p.toReal) :=
    hPow.measurable.ite (measurableSet_le measurable_const measurable_id)
      ((hPow.comp continuous_neg).neg.measurable)
  have hInt : Integrable (fun x ↦ 1 + ‖g x‖ ^ p.toReal) μ :=
    (integrable_const 1).add ((Lp.memLp g).integrable_norm_rpow (zero_lt_one.trans hp).ne' hp_top.ne)
  refine hInt.mono (hm.comp (Lp.stronglyMeasurable g).measurable).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  change ‖pHarmonicFlux p.toReal (g x)‖ ≤ ‖1 + ‖g x‖ ^ p.toReal‖
  rw [norm_pHarmonicFlux p.toReal, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖g x‖ ^ p.toReal)]
  rcases le_or_gt ‖g x‖ 1 with h | h
  · exact (Real.rpow_le_one (norm_nonneg _) h (sub_pos.mpr hp').le).trans (le_add_of_nonneg_right (by positivity))
  · exact (Real.rpow_le_rpow_of_exponent_le h.le (by linarith)).trans (le_add_of_nonneg_left zero_le_one)

private lemma exists_harmonicOnNhd_ae_eq_of_isWeakPHarmonic_fin_one {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p < ∞) {u : W1p volume (euclideanOpenBall 1 2) p}
    (hu : IsWeakPHarmonic (euclideanOpenBall 1 2) u) :
    ∃ v : EuclideanSpace ℝ (Fin 1) → ℝ, HarmonicOnNhd v (ball 0 2) ∧
      (W1p.value u : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict (ball 0 2)] v := by
  let E := EuclideanSpace ℝ (Fin 1)
  let Ω := euclideanOpenBall 1 2
  let J : TopologicalSpace.Opens ℝ := ⟨Ioo (-2 : ℝ) 2, isOpen_Ioo⟩
  let μ : Measure ℝ := volume.restrict J
  let e : ℝ ≃ₗᵢ[ℝ] E :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr.trans (EuclideanSpace.basisFun (Fin 1) ℝ).repr.symm
  have hJ : (J : Set ℝ) = e ⁻¹' Ω := by
    change Ioo (-2 : ℝ) 2 = e ⁻¹' ball 0 2
    rw [LinearIsometryEquiv.preimage_ball, map_zero, Real.ball_eq_Ioo]
    norm_num
  have hJe : (J : Set ℝ) = e.toAffineIsometryEquiv ⁻¹' Ω := hJ
  let w := W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hJe u
  let g : Lp ℝ p μ := W1p.gradient w
  have hg : (g : ℝ → ℝ) =ᵐ[μ] fun t ↦ e.symm (W1p.gradient u (e t)) :=
    W1p.gradient_compAffineIsometryEquivL_ae _ hJe u
  have hValue : (W1p.value w : ℝ → ℝ) =ᵐ[μ] fun t ↦ W1p.value u (e t) :=
    W1p.value_compAffineIsometryEquivL_ae _ hJe u
  let F : ℝ → ℝ := pHarmonicFlux p.toReal ∘ g
  let : IsFiniteMeasure μ := ⟨by
    rw [show μ univ = volume (J : Set ℝ) from Measure.restrict_apply_univ _]
    exact (measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  have hFin : Integrable F μ := integrable_pHarmonicFlux hp hp_top g
  have hp' : 1 < p.toReal := by
    exact_mod_cast (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top.ne).mpr hp
  have hWeak : HasWeakLineDerivOn volume J F 0 1 := by
    refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, IntegrableOn.locallyIntegrableOn hFin,
      locallyIntegrableOn_zero, fun φ ↦ ?_⟩
    simp only [Pi.zero_apply, smul_zero, integral_zero, neg_zero]
    let ψ := e.toContinuousLinearEquiv.transportTestFunction
      (mapsTo_iff_subset_preimage.mpr hJ.subset) φ
    have hψ : IsCompactSmoothTestOn Ω ψ := ⟨ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset⟩
    have hZero := isWeakPHarmonic_iff.mp hu ψ hψ
    have hφ (t : ℝ) : gradient (ψ : E → ℝ) (e t) = e (deriv (φ : ℝ → ℝ) t) := by
      have h := funext (ContinuousLinearEquiv.transportTestFunction_apply e.toContinuousLinearEquiv
        (mapsTo_iff_subset_preimage.mpr hJ.subset) φ)
      rw [show (ψ : E → ℝ) = (φ : ℝ → ℝ) ∘ e.symm from h]
      rw [gradient_comp_linearIsometryEquiv_right, LinearIsometryEquiv.symm_symm,
        LinearIsometryEquiv.symm_apply_apply, gradient_eq_deriv']
    have hSupp : ∀ t, t ∉ (J : Set ℝ) →
        lineDeriv ℝ (φ : ℝ → ℝ) t 1 • F t = 0 := by
      intro t ht
      rw [lineDeriv_one, deriv_of_notMem_tsupport (fun h ↦ ht (φ.tsupport_subset h)), zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hSupp, hJ]
    have hInt :=
      e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
        (fun x ↦ ‖W1p.gradient u x‖ ^ (p.toReal - 2) *
          ⟪W1p.gradient u x, gradient (ψ : E → ℝ) x⟫_ℝ) (Ω : Set E)
    refine (integral_congr_ae ?_).trans (hInt.trans hZero)
    have hRecover : (g : ℝ → ℝ) =ᵐ[volume.restrict (e ⁻¹' Ω)] fun t ↦ e.symm (W1p.gradient u (e t)) := by
      simpa only [μ, ← hJ] using hg
    filter_upwards [hRecover] with t ht
    change lineDeriv ℝ (φ : ℝ → ℝ) t 1 * pHarmonicFlux p.toReal (g t) = _
    rw [lineDeriv_one, pHarmonicFlux_eq _ hp', ht, ← Real.norm_eq_abs, LinearIsometryEquiv.norm_map,
      hφ]
    have hInner := e.symm.inner_map_eq_flip (W1p.gradient u (e t)) (deriv (φ : ℝ → ℝ) t)
    rw [LinearIsometryEquiv.symm_symm] at hInner
    rw [← hInner]
    change deriv (φ : ℝ → ℝ) t * (‖W1p.gradient u (e t)‖ ^ (p.toReal - 2) *
      e.symm (W1p.gradient u (e t))) = ‖W1p.gradient u (e t)‖ ^ (p.toReal - 2) *
      (deriv (φ : ℝ → ℝ) t * e.symm (W1p.gradient u (e t)))
    ring
  obtain ⟨c, hc⟩ := hWeak.exists_ae_eq_const
  have hν : μ ≠ 0 := by
    intro hZ
    have hv := congrArg (fun m : Measure ℝ ↦ m univ) hZ
    change volume.restrict (Ioo (-2 : ℝ) 2) univ = 0 at hv
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hv
    norm_num at hv
  let : NeZero μ := ⟨hν⟩
  obtain ⟨s, hs⟩ := hc.exists
  let a := g s
  have hgConst : (g : ℝ → ℝ) =ᵐ[μ] fun _ ↦ a :=
    hc.mono fun t ht ↦ (strictMono_pHarmonicFlux hp').injective (ht.trans hs.symm)
  have hLine : HasWeakLineDerivOn volume J (W1p.value w) g 1 := by
    have h := (W1p.hasWeakFDerivOn w).hasWeakLineDerivOn 1
    have he : (fun t ↦ ⟪W1p.gradient w t, (1 : ℝ)⟫_ℝ) = (g : ℝ → ℝ) := by
      funext t
      change 1 * g t = g t
      exact one_mul _
    simpa only [innerSL_apply_apply, he] using h
  have hLin := hLine.congr_ae_deriv hgConst
  obtain ⟨b, hb⟩ := hLin.exists_ae_eq_add_intervalIntegral
    (show (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 by constructor <;> norm_num)
  let v : E → ℝ := fun x ↦ b + a * e.symm x
  have heSymm : (Ω : Set E) = e.symm ⁻¹' (J : Set ℝ) := by
    rw [hJ, ← preimage_comp]
    simp
  have hMP : MeasurePreserving e.symm (volume.restrict (Ω : Set E)) μ :=
    heSymm ▸ e.symm.measurePreserving.restrict_preimage (J.isOpen.measurableSet)
  have hEq : (fun t ↦ W1p.value u (e t)) =ᵐ[μ] fun t ↦ b + a * t := by
    refine hValue.symm.trans (hb.mono fun t ht ↦ ?_)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t a] using ht
  have hBack : (W1p.value u : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] v := by
    filter_upwards [hMP.quasiMeasurePreserving.ae hEq] with x hx
    simpa only [v, LinearIsometryEquiv.apply_symm_apply] using hx
  refine ⟨v, ?_, hBack⟩
  let L : E →L[ℝ] ℝ := a • (e.symm : E →L[ℝ] ℝ)
  have hC : ContDiff ℝ 2 v := contDiff_const.add L.contDiff
  have hDer : fderiv ℝ v = fun _ ↦ L := funext fun x ↦ (L.hasFDerivAt.const_add b).fderiv
  intro x _
  refine ⟨hC.contDiffAt, .of_forall fun y ↦ ?_⟩
  rw [laplacian_eq_traceL, hDer]
  simp

/-- The p-harmonic regularity and Harnack statements at exponent two. -/
theorem weakPHarmonic_regular_two {d : ℕ} :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
    ∀ u : W1p volume (euclideanOpenBall d 2) 2,
      IsWeakPHarmonic (euclideanOpenBall d 2) u →
      ∃ v : EuclideanSpace ℝ (Fin d) → ℝ,
        v =ᵐ[volume.restrict (ball 0 1)] (W1p.value u) ∧ ContDiffOn ℝ 1 v (ball 0 1) ∧
        holderSeminormOn α (fderiv ℝ v) (ball 0 1) ≠ ∞ ∧
        ((∀ᵐ x ∂volume.restrict (ball 0 2), 0 ≤ (W1p.value u) x) →
          sSup (v '' ball 0 1) ≤ C * sInf (v '' ball 0 1)) :=
  weakPHarmonic_regular_of_harmonicRepresentative
    (fun _ hu ↦ exists_harmonicOnNhd_ae_eq_of_isWeakPHarmonic_two hu)

/-- The p-harmonic regularity and Harnack statements in dimension one. -/
theorem weakPHarmonic_regular_fin_one {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p < ∞) : ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
    ∀ u : W1p volume (euclideanOpenBall 1 2) p,
      IsWeakPHarmonic (euclideanOpenBall 1 2) u →
      ∃ v : EuclideanSpace ℝ (Fin 1) → ℝ,
        v =ᵐ[volume.restrict (ball 0 1)] (W1p.value u) ∧ ContDiffOn ℝ 1 v (ball 0 1) ∧
        holderSeminormOn α (fderiv ℝ v) (ball 0 1) ≠ ∞ ∧
        ((∀ᵐ x ∂volume.restrict (ball 0 2), 0 ≤ (W1p.value u) x) →
          sSup (v '' ball 0 1) ≤ C * sInf (v '' ball 0 1)) :=
  weakPHarmonic_regular_of_harmonicRepresentative
    (fun _ hu ↦ exists_harmonicOnNhd_ae_eq_of_isWeakPHarmonic_fin_one hp hp_top hu)

/-- **33.34**: local `C^{1,α}` representatives and the nonnegative Harnack inequality. -/
theorem weakPHarmonic_regular {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p < ∞) : ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
    ∀ u : TauCeti.W1p volume (euclideanOpenBall d 2) p,
      IsWeakPHarmonic (euclideanOpenBall d 2) u →
      ∃ v : EuclideanSpace ℝ (Fin d) → ℝ,
        v =ᵐ[volume.restrict (Metric.ball 0 1)] (TauCeti.W1p.value u) ∧ ContDiffOn ℝ 1 v
          (Metric.ball 0 1) ∧
        holderSeminormOn α (fderiv ℝ v) (Metric.ball 0 1) ≠ ∞ ∧
        ((∀ᵐ x ∂volume.restrict (Metric.ball 0 2), 0 ≤ (TauCeti.W1p.value u) x) →
          sSup (v '' Metric.ball 0 1) ≤ C * sInf (v '' Metric.ball 0 1)) := by
  by_cases h₁ : d = 1
  · subst d
    exact weakPHarmonic_regular_fin_one hp hp_top
  by_cases h₂ : p = 2
  · subst p
    exact weakPHarmonic_regular_two
  · sorry


end CKMA
