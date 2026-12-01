/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.NavierStokes.PlanarEstimates
public import CKMA.Analysis.PDE.NavierStokes.Solenoidal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Convection cancellation for planar incompressible flow

Testing distributional incompressibility against half the squared speed gives cancellation for
smooth compactly supported transported velocities. Solenoidal approximation in L² and
Ladyzhenskaya's inequality give convergence in L⁴, so Hölder's inequality extends the
cancellation to square-integrable velocities with square-integrable weak derivatives.
Polarization gives the skew-symmetry of the convection form.

## Main results

* `CKMA.integral_inner_weakFDeriv_apply_self_eq_zero`: the convection energy cancellation.
* `CKMA.integral_inner_weakFDeriv_apply_eq_neg_swap`: the corresponding skew-symmetry.
-/

public section

noncomputable section

namespace CKMA

open Filter Set MeasureTheory ContinuousLinearMap InnerProductSpace TauCeti
open scoped ENNReal NNReal Topology InnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "vol" => (volume : Measure Plane)

private lemma eLpNorm_inner_apply_le {u v : Plane → Plane} {G : Plane → Plane →L[ℝ] Plane}
    (hu : MemLp u 4 vol) (hv : MemLp v 4 vol) (hG : MemLp G 2 vol) :
    eLpNorm (fun x ↦ ⟪v x, G x (u x)⟫_ℝ) 1 vol ≤
      eLpNorm v 4 vol * eLpNorm G 2 vol * eLpNorm u 4 vol := by
  let P (x : Plane) := ‖v x‖ₑ * ‖u x‖ₑ
  have : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
    constructor
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 := by
    simpa using Real.HolderConjugate.two_two.ennrealOfReal
  have hV : eLpNorm P 2 vol ≤ eLpNorm v 4 vol * eLpNorm u 4 vol := by
    have hh := eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos (μ := vol) (r := 2) (p := 4) (q := 4)
      (f := fun x ↦ ‖v x‖ₑ) (g := fun x ↦ ‖u x‖ₑ) (by norm_num)
    change eLpNorm P 2 vol ≤ _ at hh
    rwa [eLpNorm_eNorm _ hu.aestronglyMeasurable, eLpNorm_eNorm _ hv.aestronglyMeasurable] at hh
  have hW : eLpNorm (fun x ↦ P x * ‖G x‖ₑ) 1 vol ≤ eLpNorm P 2 vol * eLpNorm G 2 vol := by
    have hh := eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos (μ := vol) (r := 1) (p := 2) (q := 2)
      (f := P) (g := fun x ↦ ‖G x‖ₑ) one_pos
    change eLpNorm (fun x ↦ P x * ‖G x‖ₑ) 1 vol ≤ _ at hh
    rwa [eLpNorm_eNorm _ hG.aestronglyMeasurable] at hh
  have hC : Continuous (fun p : (Plane →L[ℝ] Plane) × Plane ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm : AEStronglyMeasurable (fun x ↦ ⟪v x, G x (u x)⟫_ℝ) vol :=
    continuous_inner.comp_aestronglyMeasurable₂ hv.aestronglyMeasurable
      (hC.comp_aestronglyMeasurable₂ hG.aestronglyMeasurable hu.aestronglyMeasurable)
  have hPt (x : Plane) : ‖⟪v x, G x (u x)⟫_ℝ‖ₑ ≤ ‖P x * ‖G x‖ₑ‖ₑ := by
    have hh : ‖⟪v x, G x (u x)⟫_ℝ‖ ≤ (‖v x‖ * ‖u x‖) * ‖G x‖ := by
      calc
        _ ≤ ‖v x‖ * ‖G x (u x)‖ := norm_inner_le_norm _ _
        _ ≤ ‖v x‖ * (‖G x‖ * ‖u x‖) :=
          mul_le_mul_of_nonneg_left ((G x).le_opNorm _) (norm_nonneg _)
        _ = _ := by ring
    simpa only [P, eNorm_eq_self, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
      ENNReal.ofReal_le_ofReal hh
  exact ((eLpNorm_mono_eNorm hm hPt).trans hW).trans
    ((mul_le_mul' hV le_rfl).trans_eq (by ac_rfl))

private lemma integrable_inner_apply {u v : Plane → Plane} {G : Plane → Plane →L[ℝ] Plane}
    (hu : MemLp u 4 vol) (hv : MemLp v 4 vol) (hG : MemLp G 2 vol) :
    Integrable (fun x ↦ ⟪v x, G x (u x)⟫_ℝ) vol :=
  memLp_one_iff_integrable.mp ((eLpNorm_inner_apply_le hu hv hG).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hv.eLpNorm_lt_top hG.eLpNorm_lt_top) hu.eLpNorm_lt_top))

private lemma eNorm_integral_inner_apply_le {u v : Plane → Plane} {G : Plane → Plane →L[ℝ] Plane}
    (hu : MemLp u 4 vol) (hv : MemLp v 4 vol) (hG : MemLp G 2 vol) :
    ‖∫ x, ⟪v x, G x (u x)⟫_ℝ‖ₑ ≤ eLpNorm v 4 vol * eLpNorm G 2 vol * eLpNorm u 4 vol := by
  have h := integrable_inner_apply hu hv hG
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    ((eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable).symm.trans_le (eLpNorm_inner_apply_le hu hv hG))

private lemma integral_inner_fderiv_apply_self_smooth {u v : Plane → Plane}
    (hu : IsDivergenceFreeField u) (hv : ContDiff ℝ ∞ v) (hs : HasCompactSupport v) :
    ∫ x, ⟪v x, fderiv ℝ v x (u x)⟫_ℝ = 0 := by
  let ψ : Plane → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖v x‖ ^ 2
  have hc : ContDiff ℝ ∞ ψ := contDiff_const.mul (hv.norm_sq (𝕜 := ℝ))
  have hsψ : HasCompactSupport ψ :=
    hs.comp_left (g := fun w : Plane ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (by simp)
  have hψ := hu ψ ⟨hc, hsψ, subset_univ _⟩
  have he (x : Plane) : ⟪u x, gradient ψ x⟫_ℝ = ⟪v x, fderiv ℝ v x (u x)⟫_ℝ := by
    rw [real_inner_comm, inner_gradient_left]
    have hd := ((hv.differentiable (by simp) x).hasFDerivAt.norm_sq.const_mul (1 / 2 : ℝ)).fderiv
    change fderiv ℝ ψ x = _ at hd
    rw [hd]
    simp only [smul_apply, smul_eq_mul, two_nsmul, add_apply, comp_apply, innerSL_apply_apply]
    ring
  simpa only [he] using hψ

private lemma memLp_four_of_hasWeakFDerivOn
    {v : Plane → Plane} {G : Plane → Plane →L[ℝ] Plane}
    (hv : MemLp v 2 vol) (hG : MemLp G 2 vol) (hW : HasWeakFDerivOn vol ⊤ v G) :
    MemLp v 4 vol := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_four_sq_le_of_hasWeakFDerivOn
  apply (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mp
  exact (hC hv hG hW).trans_lt <| ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hv.eLpNorm_lt_top) hG.eLpNorm_lt_top

/-- For planar solenoidal fields, the convection term paired with the transported velocity
vanishes. The transported field and its weak derivative are square integrable, and the
advecting field is in L⁴. -/
theorem integral_inner_weakFDeriv_apply_self_eq_zero
    {u v : Plane → Plane} {G : Plane → Plane →L[ℝ] Plane}
    (huDiv : IsDivergenceFreeField u) (hvDiv : IsDivergenceFreeField v) (hu : MemLp u 4 vol)
    (hv : MemLp v 2 vol) (hG : MemLp G 2 vol) (hW : HasWeakFDerivOn vol ⊤ v G) :
    ∫ x, ⟪v x, G x (u x)⟫_ℝ = 0 := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_four_sq_le_of_hasWeakFDerivOn
  have hv₄ : MemLp v 4 vol := memLp_four_of_hasWeakFDerivOn hv hG hW
  let δ (n : ℕ) := ENNReal.ofReal ((n : ℝ) + 1)⁻¹
  have hδ (n : ℕ) : 0 < δ n := ENNReal.ofReal_pos.mpr (by positivity)
  have hδT : Tendsto δ atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hr
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  have hex (n : ℕ) := exists_contDiff_hasCompactSupport_of_isDivergenceFreeField hvDiv hW hv hG (hδ n)
  choose w hw hws _ hwTwo hwD using hex
  let Z (n : ℕ) := w n - v
  let H (n : ℕ) := fderiv ℝ (w n) - G
  have hwt (n : ℕ) (p : ℝ≥0∞) : MemLp (w n) p vol :=
    (hw n).continuous.memLp_of_hasCompactSupport (hws n)
  have hwg (n : ℕ) : MemLp (fderiv ℝ (w n)) 2 vol :=
    ((hw n).continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hws n).fderiv ℝ)
  have hZ₂ (n : ℕ) : MemLp (Z n) 2 vol := (hwt n 2).sub hv
  have hH₂ (n : ℕ) : MemLp (H n) 2 vol := (hwg n).sub hG
  have hZ₄ (n : ℕ) : MemLp (Z n) 4 vol := (hwt n 4).sub hv₄
  have hZweak (n : ℕ) : HasWeakFDerivOn vol ⊤ (Z n) (H n) := by
    have h : HasWeakFDerivOn vol ⊤ (w n) (fderiv ℝ (w n)) := by
      simpa only [TopologicalSpace.Opens.coe_top, fderivWithin_univ] using
        (((hw n).of_le (by simp) : ContDiff ℝ 1 (w n)).contDiffOn :
          ContDiffOn ℝ 1 (w n) (⊤ : TopologicalSpace.Opens Plane)).hasWeakFDerivOn_fderiv
    exact h.sub hW
  have hZ₂T : Tendsto (fun n ↦ eLpNorm (Z n) 2 vol) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT (fun _ ↦ bot_le) (fun n ↦ (hwTwo n).le)
  have hH₂T : Tendsto (fun n ↦ eLpNorm (H n) 2 vol) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT (fun _ ↦ bot_le) (fun n ↦ (hwD n).le)
  have hZ₄T : Tendsto (fun n ↦ eLpNorm (Z n) 4 vol) atTop (𝓝 0) := by
    have ht₁ : Tendsto (fun n ↦ (C : ℝ≥0∞) * eLpNorm (Z n) 2 vol) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hZ₂T (Or.inr ENNReal.coe_ne_top)
    have ht₂ : Tendsto (fun n ↦ (C : ℝ≥0∞) * eLpNorm (Z n) 2 vol * eLpNorm (H n) 2 vol)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.mul ht₁ (Or.inr (by norm_num)) hH₂T (Or.inr (by norm_num))
    have ht := Filter.Tendsto.ennrpow_const (1 / 2 : ℝ) ht₂
    rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ bot_le) (fun n ↦ ?_)
    have hh := ENNReal.rpow_le_rpow (hC (hZ₂ n) (hH₂ n) (hZweak n)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_mul, show (2 * (1 / 2) : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hh
  let K := 1 + eLpNorm v 4 vol
  have hK : K ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨by norm_num, hv₄.eLpNorm_ne_top⟩
  have hwBound : ∀ᶠ n in atTop, eLpNorm (w n) 4 vol ≤ K := by
    filter_upwards [(tendsto_order.mp hZ₄T).2 1 one_pos] with n hn
    have he : w n = Z n + v := (sub_add_cancel _ _).symm
    rw [he]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hn.le le_rfl)
  let A (n : ℕ) := fun x ↦ ⟪Z n x, G x (u x)⟫_ℝ
  let B (n : ℕ) := fun x ↦ ⟪w n x, H n x (u x)⟫_ℝ
  let D (n : ℕ) := fun x ↦ ⟪w n x, fderiv ℝ (w n) x (u x)⟫_ℝ
  let J := ∫ x, ⟪v x, G x (u x)⟫_ℝ
  have hBound : ∀ᶠ n in atTop, ‖J‖ₑ ≤
      eLpNorm (Z n) 4 vol * eLpNorm G 2 vol * eLpNorm u 4 vol +
        K * eLpNorm (H n) 2 vol * eLpNorm u 4 vol := by
    filter_upwards [hwBound] with n hn
    have hiA : Integrable (A n) vol := integrable_inner_apply hu (hZ₄ n) hG
    have hiB : Integrable (B n) vol := integrable_inner_apply hu (hwt n 4) (hH₂ n)
    have hiD : Integrable (D n) vol := integrable_inner_apply hu (hwt n 4) (hwg n)
    have hDecomp : (fun x ↦ ⟪v x, G x (u x)⟫_ℝ) = D n - (A n + B n) := by
      funext x
      simp only [A, B, D, Z, H, Pi.sub_apply, Pi.add_apply, inner_sub_left,
        sub_apply, inner_sub_right]
      ring
    have hJ : J = -(∫ x, A n x) - ∫ x, B n x := by
      dsimp only [J]
      rw [hDecomp]
      change (∫ x, D n x - (A n + B n) x) = _
      have hI : (∫ x, (A n + B n) x) = (∫ x, A n x) + ∫ x, B n x := integral_add hiA hiB
      rw [integral_sub hiD (hiA.add hiB), hI]
      have hZero : (∫ x, D n x) = 0 := integral_inner_fderiv_apply_self_smooth huDiv (hw n) (hws n)
      rw [hZero]
      ring
    rw [hJ, sub_eq_add_neg]
    refine (eNorm_add_le _ _).trans ?_
    rw [eNorm_neg, eNorm_neg]
    exact add_le_add (eNorm_integral_inner_apply_le hu (hZ₄ n) hG)
      ((eNorm_integral_inner_apply_le hu (hwt n 4) (hH₂ n)).trans
        (mul_le_mul' (mul_le_mul' hn le_rfl) le_rfl))
  have hAt : Tendsto (fun n ↦ eLpNorm (Z n) 4 vol * eLpNorm G 2 vol * eLpNorm u 4 vol) atTop (𝓝 0) := by
    simpa only [← mul_assoc, zero_mul] using ENNReal.Tendsto.mul_const hZ₄T
      (Or.inr (ENNReal.mul_ne_top hG.eLpNorm_ne_top hu.eLpNorm_ne_top))
  have hBt : Tendsto (fun n ↦ K * eLpNorm (H n) 2 vol * eLpNorm u 4 vol) atTop (𝓝 0) := by
    have hKt : Tendsto (fun n ↦ K * eLpNorm (H n) 2 vol) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hH₂T (Or.inr hK)
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hKt (Or.inr hu.eLpNorm_ne_top)
  have ht := hAt.add hBt
  rw [add_zero] at ht
  exact eNorm_eq_zero.mp (le_bot_iff.mp (ge_of_tendsto ht hBound))

/-- The planar convection form is skew in the two transported fields when the advecting
field is divergence free. The weak derivatives of the transported fields are in L². -/
theorem integral_inner_weakFDeriv_apply_eq_neg_swap
    {u v w : Plane → Plane} {G H : Plane → Plane →L[ℝ] Plane}
    (huDiv : IsDivergenceFreeField u) (hvDiv : IsDivergenceFreeField v) (hwDiv : IsDivergenceFreeField w)
    (hu : MemLp u 4 vol) (hv : MemLp v 2 vol) (hw : MemLp w 2 vol)
    (hG : MemLp G 2 vol) (hH : MemLp H 2 vol)
    (hV : HasWeakFDerivOn vol ⊤ v G) (hW : HasWeakFDerivOn vol ⊤ w H) :
    (∫ x, ⟪v x, H x (u x)⟫_ℝ) = -(∫ x, ⟪w x, G x (u x)⟫_ℝ) := by
  have hSum := hV.add hW
  have hSumDiv : IsDivergenceFreeField (v + w) := by
    apply (isDivergenceFreeField_iff_ae_weakTrace_eq_zero hSum).2
    filter_upwards [(isDivergenceFreeField_iff_ae_weakTrace_eq_zero hV).mp hvDiv,
      (isDivergenceFreeField_iff_ae_weakTrace_eq_zero hW).mp hwDiv] with x hx hx'
    simp only [Pi.add_apply, add_apply, inner_add_right, Finset.sum_add_distrib, hx, hx', zero_add]
  have hSelf := integral_inner_weakFDeriv_apply_self_eq_zero huDiv hSumDiv hu
    (hv.add hw) (hG.add hH) hSum
  have hV₄ := memLp_four_of_hasWeakFDerivOn hv hG hV
  have hW₄ := memLp_four_of_hasWeakFDerivOn hw hH hW
  let A (x : Plane) := ⟪v x, G x (u x)⟫_ℝ
  let B (x : Plane) := ⟪w x, H x (u x)⟫_ℝ
  let C (x : Plane) := ⟪v x, H x (u x)⟫_ℝ
  let D (x : Plane) := ⟪w x, G x (u x)⟫_ℝ
  have hA : Integrable A vol := integrable_inner_apply hu hV₄ hG
  have hB : Integrable B vol := integrable_inner_apply hu hW₄ hH
  have hC : Integrable C vol := integrable_inner_apply hu hV₄ hH
  have hD : Integrable D vol := integrable_inner_apply hu hW₄ hG
  have he : (fun x ↦ ⟪(v + w) x, (G + H) x (u x)⟫_ℝ) = (A + B) + (C + D) := by
    funext x
    simp only [A, B, C, D, Pi.add_apply, add_apply, inner_add_left, inner_add_right]
    ring
  have hAB : (∫ x, (A + B) x) = (∫ x, A x) + ∫ x, B x := integral_add hA hB
  have hCD : (∫ x, (C + D) x) = (∫ x, C x) + ∫ x, D x := integral_add hC hD
  have hABCD : (∫ x, ((A + B) + (C + D)) x) = (∫ x, (A + B) x) + ∫ x, (C + D) x :=
    integral_add (hA.add hB) (hC.add hD)
  have hA0 : (∫ x, A x) = 0 := integral_inner_weakFDeriv_apply_self_eq_zero huDiv hvDiv hu hv hG hV
  have hB0 : (∫ x, B x) = 0 := integral_inner_weakFDeriv_apply_self_eq_zero huDiv hwDiv hu hw hH hW
  rw [he, hABCD, hAB, hCD, hA0, hB0, zero_add, zero_add] at hSelf
  exact eq_neg_of_add_eq_zero_left hSelf

/-- The planar Leray–Hopf convection term paired with the velocity is zero at almost every
positive time. -/
theorem IsLerayHopfSolution.ae_integral_inner_gradient_self_eq_zero {ν : ℝ} (hν : 0 < ν)
    {u₀ : VelocityLTwo 2} {u : ℝ≥0 → VelocityLTwo 2}
    {G : ℝ≥0 → Plane → Plane →L[ℝ] Plane} (h : IsLerayHopfSolution ν u₀ u G) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ x, ⟪u t.toNNReal x, G t.toNNReal x (u t.toNNReal x)⟫_ℝ) = 0 := by
  obtain ⟨_, _, hdiv, _, _, hW, _, _, _, _⟩ := isLerayHopfSolution_iff.mp h
  filter_upwards [h.ae_memLp_velocity_four hν, h.ae_memLp_gradient_two hν, hW] with t ht htG htW
  exact integral_inner_weakFDeriv_apply_self_eq_zero (hdiv t.toNNReal) (hdiv t.toNNReal)
    ht (Lp.memLp (u t.toNNReal)) htG htW

end CKMA
