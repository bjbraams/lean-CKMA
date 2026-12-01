/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.Viscosity.Basic
public import CKMA.Analysis.PDE.HolderGauge
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Interior regularity for viscosity solutions on a line

In dimension one a uniformly elliptic Hessian operator is a strictly increasing
scalar map with a Lipschitz inverse. Integrate the inverted forcing twice and add
an affine function to match the two endpoints of a smaller interval. Strict
quadratic perturbations of this profile use the viscosity tests to show equality
of the solution and the profile. The derivative gauges then follow from the
Lipschitz inverse and the mean value theorem.

* `CKMA.evans_krylov_fin_one` (**33.30**) proves the one-dimensional estimate.
* `CKMA.evans_krylov_fin_zero` handles the zero-dimensional case.
-/

public section

noncomputable section

namespace CKMA

open Set Metric MeasureTheory Filter Function
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff

local notation "Line" => EuclideanSpace ℝ (Fin 1)

private def euclideanLineIsometry : ℝ ≃ₗᵢ[ℝ] Line :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr.trans (EuclideanSpace.basisFun (Fin 1) ℝ).repr.symm

private def euclideanLineCoord : Line →L[ℝ] ℝ :=
  (euclideanLineIsometry.symm : Line →L[ℝ] ℝ)

private lemma euclideanLineCoord_isometry : Isometry euclideanLineCoord :=
  euclideanLineIsometry.symm.isometry

private lemma euclideanLineCoord_norm (x : Line) : ‖euclideanLineCoord x‖ = ‖x‖ :=
  euclideanLineIsometry.symm.norm_map x

private lemma euclideanLineCoord_apply_isometry (t : ℝ) :
    euclideanLineCoord (euclideanLineIsometry t) = t :=
  euclideanLineIsometry.symm_apply_apply t

private lemma euclideanLineIsometry_apply_coord (x : Line) :
    euclideanLineIsometry (euclideanLineCoord x) = x :=
  euclideanLineIsometry.apply_symm_apply x

private lemma euclideanLineCoord_apply_unit : euclideanLineCoord (euclideanUnitVector (0 : Fin 1)) = 1 := by
  change euclideanLineIsometry.symm (euclideanUnitVector (0 : Fin 1)) = 1
  apply euclideanLineIsometry.injective
  simp only [LinearIsometryEquiv.apply_symm_apply]
  apply (EuclideanSpace.basisFun (Fin 1) ℝ).repr.injective
  change (EuclideanSpace.basisFun (Fin 1) ℝ).repr (euclideanUnitVector 0) =
    (EuclideanSpace.basisFun (Fin 1) ℝ).repr ((EuclideanSpace.basisFun (Fin 1) ℝ).repr.symm
      ((OrthonormalBasis.singleton (Fin 1) ℝ).repr 1))
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [euclideanUnitVector]

private def euclideanLineJet (r : ℝ) : HessianJet 1 :=
  r • euclideanLineCoord.smulRight euclideanLineCoord

private lemma euclideanLineJet_apply (r : ℝ) (x y : Line) :
    euclideanLineJet r x y = r * euclideanLineCoord x * euclideanLineCoord y := by
  simp [euclideanLineJet, mul_assoc]

private lemma euclideanLineJet_zero : euclideanLineJet 0 = 0 :=
  by
    ext x y
    simp [euclideanLineJet_apply]

private lemma euclideanLineJet_add (a b : ℝ) :
    euclideanLineJet (a + b) = euclideanLineJet a + euclideanLineJet b :=
  by
    ext x y
    simp only [euclideanLineJet_apply, add_apply]
    ring

private lemma euclideanLineJet_sub (a b : ℝ) :
    euclideanLineJet (a - b) = euclideanLineJet a - euclideanLineJet b :=
  by
    ext x y
    simp only [euclideanLineJet_apply, sub_apply]
    ring

private lemma euclideanHessianTrace_lineJet (r : ℝ) : euclideanHessianTrace (euclideanLineJet r) = r := by
  rw [euclideanHessianTrace, Fin.sum_univ_one, euclideanLineJet_apply, euclideanLineCoord_apply_unit,
    mul_one, mul_one]

private lemma isNonnegativeHessian_lineJet {r : ℝ} (hr : 0 ≤ r) :
    IsNonnegativeHessian (euclideanLineJet r) := by
  intro x
  rw [euclideanLineJet_apply, mul_assoc]
  exact mul_nonneg hr (mul_self_nonneg _)

private lemma norm_euclideanLineJet_le (r : ℝ) : ‖euclideanLineJet r‖ ≤ |r| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) fun y ↦ ?_
  rw [euclideanLineJet_apply, norm_mul, norm_mul, euclideanLineCoord_norm, euclideanLineCoord_norm, Real.norm_eq_abs]

private lemma exists_lineHessianInverse {F : HessianJet 1 → ℝ} {ell Λ : ℝ}
    (hE : IsUniformlyEllipticHessian F ell Λ) :
    ∃ B : ℝ → ℝ, (∀ t, F (euclideanLineJet (B t)) = t) ∧
      (∀ s t : ℝ, |B s - B t| ≤ ell⁻¹ * |s - t|) ∧
      (∀ s : ℝ, |B s| ≤ ell⁻¹ * (|s| + |F 0|)) ∧ Continuous B ∧
        StrictMono (fun t ↦ F (euclideanLineJet t)) := by
  let A (t : ℝ) := F (euclideanLineJet t)
  have he (x y : ℝ) (hxy : x ≤ y) :
      ell * (y - x) ≤ A y - A x ∧ A y - A x ≤ Λ * (y - x) := by
    have h := hE.2.2 (euclideanLineJet x) (euclideanLineJet (y - x))
      (isNonnegativeHessian_lineJet (sub_nonneg.mpr hxy))
    simpa only [euclideanHessianTrace_lineJet, ← euclideanLineJet_add, add_sub_cancel,
      show x + (y - x) = y by ring, A] using h
  have hMono : StrictMono A := by
    intro x y hxy
    exact sub_pos.mp ((mul_pos hE.1 (sub_pos.mpr hxy)).trans_le (he x y hxy.le).1)
  have hΛ : 0 ≤ Λ := hE.1.le.trans hE.2.1
  have hBounds (x y : ℝ) : ell * |x - y| ≤ |A x - A y| ∧ |A x - A y| ≤ Λ * |x - y| := by
    rcases le_total x y with hxy | hyx
    · simpa only [abs_sub_comm x y, abs_sub_comm (A x) (A y),
        abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr (hMono.monotone hxy))]
        using he x y hxy
    · simpa only [abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonneg (sub_nonneg.mpr (hMono.monotone hyx))]
        using he y x hyx
  have hlip : LipschitzWith ⟨Λ, hΛ⟩ A :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      exact (hBounds x y).2
  have hA := hlip.continuous
  have hSurj : Surjective A := by
    intro s
    let R := (|s - A 0| + 1) / ell
    have hR : 0 < R := div_pos (by positivity) hE.1
    have hEq : ell * R = |s - A 0| + 1 := by
      dsimp only [R]
      field_simp [hE.1.ne']
    have hL : A (-R) ≤ s := by
      have hh := (he (-R) 0 (neg_nonpos.mpr hR.le)).1
      rw [zero_sub, neg_neg, hEq] at hh
      linarith [neg_abs_le (s - A 0)]
    have hU : s ≤ A R := by
      have hh := (he 0 R hR.le).1
      rw [sub_zero, hEq] at hh
      linarith [le_abs_self (s - A 0)]
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show -R ≤ R by linarith)
      hA.continuousOn ⟨hL, hU⟩
    exact ⟨x, hx⟩
  let B := Function.surjInv hSurj
  have hB (t : ℝ) : A (B t) = t := Function.rightInverse_surjInv hSurj t
  have hInv (s t : ℝ) : |B s - B t| ≤ ell⁻¹ * |s - t| := by
    have h := (hBounds (B s) (B t)).1
    rwa [hB, hB, mul_comm ell, ← le_div_iff₀ hE.1, div_eq_mul_inv, mul_comm] at h
  have hZero : B (F 0) = 0 := hMono.injective ((hB (F 0)).trans
    (congrArg F euclideanLineJet_zero).symm)
  refine ⟨B, hB, hInv, fun s ↦ ?_, ?_, hMono⟩
  · have h := hInv s (F 0)
    rw [hZero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (inv_nonneg.mpr hE.1.le))
  · have hh : LipschitzWith ⟨ell⁻¹, inv_nonneg.mpr hE.1.le⟩ B :=
      lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
        rw [Real.dist_eq, Real.dist_eq]
        exact hInv x y
    exact hh.continuous

private lemma hasDerivAt_intervalPrimitive {g : ℝ → ℝ} {t : ℝ}
    (hg : ContinuousOn g (Ioo (-2 : ℝ) 2)) (ht : t ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, g s) (g t) t := by
  have hI : uIcc (0 : ℝ) t ⊆ Ioo (-2 : ℝ) 2 := ordConnected_Ioo.uIcc_subset
    (by norm_num : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2) ht
  have hc : ContinuousAt g t := hg.continuousAt (isOpen_Ioo.mem_nhds ht)
  exact intervalIntegral.integral_hasDerivAt_right (hg.mono hI).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hg t ht) hc

private lemma contDiffOn_line_of_hasDerivAt {v v' v'' : ℝ → ℝ}
    (hD : ∀ t ∈ Ioo (-2 : ℝ) 2, HasDerivAt v (v' t) t)
    (hDD : ∀ t ∈ Ioo (-2 : ℝ) 2, HasDerivAt v' (v'' t) t)
    (hCont : ContinuousOn v'' (Ioo (-2 : ℝ) 2)) :
    ContDiffOn ℝ 2 v (Ioo (-2 : ℝ) 2) := by
  have hD' : EqOn (deriv v) v' (Ioo (-2 : ℝ) 2) := fun t ht ↦ (hD t ht).deriv
  have hDD' : EqOn (deriv v') v'' (Ioo (-2 : ℝ) 2) := fun t ht ↦ (hDD t ht).deriv
  have hv' : ContDiffOn ℝ 1 v' (Ioo (-2 : ℝ) 2) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun t ht ↦ (hDD t ht).differentiableAt.differentiableWithinAt, by simp,
      (contDiffOn_zero.mpr hCont).congr hDD'⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun t ht ↦ (hD t ht).differentiableAt.differentiableWithinAt, by simp, hv'.congr hD'⟩

private lemma euclideanLineCoord_mem_Ioo_of_mem_ball {x : Line} (hx : x ∈ ball 0 2) :
    euclideanLineCoord x ∈ Ioo (-2 : ℝ) 2 := by
  have hN : ‖x‖ < 2 := mem_ball_zero_iff.mp hx
  have hH : |euclideanLineCoord x| < 2 := (Real.norm_eq_abs _ ▸ euclideanLineCoord_norm x) ▸ hN
  exact abs_lt.mp hH

private lemma lineProfile_derivs_eq {v v' v'' : ℝ → ℝ}
    (hD : ∀ t ∈ Ioo (-2 : ℝ) 2, HasDerivAt v (v' t) t)
    (hDD : ∀ t ∈ Ioo (-2 : ℝ) 2, HasDerivAt v' (v'' t) t) {x : Line}
    (hx : x ∈ ball 0 2) :
    fderiv ℝ (v ∘ euclideanLineCoord) x = v' (euclideanLineCoord x) • euclideanLineCoord ∧
      fderiv ℝ (fderiv ℝ (v ∘ euclideanLineCoord)) x = euclideanLineJet (v'' (euclideanLineCoord x)) := by
  have hF (y : Line) (hy : y ∈ ball 0 2) :
      fderiv ℝ (v ∘ euclideanLineCoord) y = v' (euclideanLineCoord y) • euclideanLineCoord :=
    ((hD _ (euclideanLineCoord_mem_Ioo_of_mem_ball hy)).comp_hasFDerivAt y
      euclideanLineCoord.hasFDerivAt).fderiv
  refine ⟨hF x hx, ?_⟩
  let T : ℝ →L[ℝ] (Line →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight euclideanLineCoord
  have hG := T.hasFDerivAt.comp x
    ((hDD _ (euclideanLineCoord_mem_Ioo_of_mem_ball hx)).comp_hasFDerivAt x
      euclideanLineCoord.hasFDerivAt)
  have he : fderiv ℝ (v ∘ euclideanLineCoord) =ᶠ[𝓝 x] fun y ↦ T (v' (euclideanLineCoord y)) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact hF y hy
  rw [he.fderiv_eq]
  change fderiv ℝ (T ∘ v' ∘ euclideanLineCoord) x = _
  rw [hG.fderiv]
  ext y z
  simp [T, euclideanLineJet_apply, mul_assoc]

private lemma lineProfile_contDiffOn {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Ioo (-2 : ℝ) 2)) :
    ContDiffOn ℝ 2 (v ∘ euclideanLineCoord) (ball 0 2) :=
  hv.comp euclideanLineCoord.contDiff.contDiffOn fun _ ↦ euclideanLineCoord_mem_Ioo_of_mem_ball

private lemma exists_isLocalMax_line_of_positive_gap {R : ℝ} {w : Line → ℝ}
    (hw : ContinuousOn w (closedBall 0 R)) (hbd : ∀ y : Line, ‖y‖ = R → w y ≤ 0)
    {x : Line} (hx : x ∈ ball 0 R) (hGap : 0 < w x) :
    ∃ y ∈ ball 0 R, IsLocalMax w y := by
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall (0 : Line) R).exists_isMaxOn
    ⟨x, ball_subset_closedBall hx⟩ hw
  have hyPos : 0 < w y := hGap.trans_le (hmax (ball_subset_closedBall hx))
  have hyB : y ∈ ball 0 R := by
    have hh : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy
    refine mem_ball_zero_iff.mpr (lt_of_le_of_ne hh fun he ↦ ?_)
    exact (not_le_of_gt hyPos) (hbd y he)
  exact ⟨y, hyB, hmax.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hyB) ball_subset_closedBall)⟩

private lemma eqOn_viscosity_of_lineProfile {R : ℝ} (hR₂ : R < 2)
    {F : HessianJet 1 → ℝ} {f u : Line → ℝ} {v v' v'' : ℝ → ℝ}
    (hMono : StrictMono (fun t ↦ F (euclideanLineJet t)))
    (hD : ∀ t ∈ Ioo (-2 : ℝ) 2, HasDerivAt v (v' t) t)
    (hDD : ∀ t ∈ Ioo (-2 : ℝ) 2, HasDerivAt v' (v'' t) t)
    (hCont : ContinuousOn v'' (Ioo (-2 : ℝ) 2))
    (hEq : ∀ x ∈ ball 0 2, F (euclideanLineJet (v'' (euclideanLineCoord x))) = f x)
    (hu : IsViscositySolution (fun x _ _ X ↦ f x - F X) (ball 0 2) u)
    (hbd : ∀ x : Line, ‖x‖ = R → u x = v (euclideanLineCoord x)) :
    EqOn u (v ∘ euclideanLineCoord) (ball 0 R) := by
  let b (t : ℝ) := R ^ 2 - t ^ 2
  have hbD (t : ℝ) : HasDerivAt b (-2 * t) t := by
    convert (hasDerivAt_const t (R ^ 2)).sub (hasDerivAt_pow 2 t) using 1
    ring
  have hbDD (t : ℝ) : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-2)
  have hK : closedBall (0 : Line) R ⊆ ball 0 2 := closedBall_subset_ball hR₂
  have hU : ball (0 : Line) R ⊆ ball 0 2 := ball_subset_ball hR₂.le
  have hbBd (x : Line) (hx : ‖x‖ = R) : b (euclideanLineCoord x) = 0 := by
    have h := euclideanLineCoord_norm x
    rw [Real.norm_eq_abs, hx] at h
    dsimp only [b]
    rw [← h, sq_abs, sub_self]
  have hbLe (t : ℝ) : b t ≤ R ^ 2 := sub_le_self _ (sq_nonneg t)
  let vε (ε t : ℝ) := v t + ε * b t
  have hvεD (ε : ℝ) (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) 2) :
      HasDerivAt (vε ε) (v' t + ε * (-2 * t)) t := (hD t ht).add ((hbD t).const_mul ε)
  have hvεDD (ε : ℝ) (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) 2) :
      HasDerivAt (fun s ↦ v' s + ε * (-2 * s)) (v'' t + ε * (-2)) t :=
    (hDD t ht).add ((hbDD t).const_mul ε)
  have hvεC (ε : ℝ) : ContDiffOn ℝ 2 (vε ε ∘ euclideanLineCoord) (ball 0 2) :=
    lineProfile_contDiffOn (contDiffOn_line_of_hasDerivAt (hvεD ε) (hvεDD ε)
      (hCont.add continuousOn_const))
  have hHess (ε : ℝ) (x : Line) (hx : x ∈ ball 0 2) :
      fderiv ℝ (fderiv ℝ (vε ε ∘ euclideanLineCoord)) x =
        euclideanLineJet (v'' (euclideanLineCoord x) + ε * (-2)) :=
    (lineProfile_derivs_eq (hvεD ε) (hvεDD ε) hx).2
  have hSub := (isViscositySubsolution_iff.mp hu.1).2
  have hSuper := (isViscositySupersolution_iff.mp hu.2).2
  have hUpper (ε : ℝ) (hε : 0 < ε) (x : Line) (hx : x ∈ ball 0 R) :
      u x ≤ vε ε (euclideanLineCoord x) := by
    by_contra! hGap
    let ψ := vε ε ∘ euclideanLineCoord
    have hp : 0 < u x - ψ x := sub_pos.mpr hGap
    have hBoundary (y : Line) (hy : ‖y‖ = R) : u y - ψ y ≤ 0 := by
      simp [ψ, vε, hbd y hy, hbBd y hy]
    obtain ⟨y, hy, hyM⟩ := exists_isLocalMax_line_of_positive_gap
      ((hu.continuousOn.mono hK).sub ((hvεC ε).continuousOn.mono hK)) hBoundary hx hp
    have hy₂ := hU hy
    have h := hSub y hy₂ ψ ((hvεC ε y hy₂).contDiffAt (isOpen_ball.mem_nhds hy₂)) (hyM.isLocalMaxOn (ball 0 2))
    change f y - F (fderiv ℝ (fderiv ℝ ψ) y) ≤ 0 at h
    rw [hHess ε y hy₂] at h
    have hLT := hMono (show v'' (euclideanLineCoord y) + ε * (-2) < v'' (euclideanLineCoord y) by linarith)
    change F (euclideanLineJet (v'' (euclideanLineCoord y) + ε * (-2))) <
      F (euclideanLineJet (v'' (euclideanLineCoord y))) at hLT
    rw [hEq y hy₂] at hLT
    linarith
  have hLower (ε : ℝ) (hε : 0 < ε) (x : Line) (hx : x ∈ ball 0 R) :
      vε (-ε) (euclideanLineCoord x) ≤ u x := by
    by_contra! hGap
    let ψ := vε (-ε) ∘ euclideanLineCoord
    have hp : 0 < ψ x - u x := sub_pos.mpr hGap
    have hBoundary (y : Line) (hy : ‖y‖ = R) : ψ y - u y ≤ 0 := by
      simp [ψ, vε, hbd y hy, hbBd y hy]
    obtain ⟨y, hy, hyM⟩ := exists_isLocalMax_line_of_positive_gap
      (((hvεC (-ε)).continuousOn.mono hK).sub (hu.continuousOn.mono hK)) hBoundary hx hp
    have hy₂ := hU hy
    have hMin : IsLocalMin (fun y ↦ u y - ψ y) y := by
      simpa only [Pi.neg_apply, Pi.sub_apply, neg_sub, ψ] using hyM.neg
    have h := hSuper y hy₂ ψ ((hvεC (-ε) y hy₂).contDiffAt (isOpen_ball.mem_nhds hy₂)) (hMin.isLocalMinOn (ball 0 2))
    change 0 ≤ f y - F (fderiv ℝ (fderiv ℝ ψ) y) at h
    rw [hHess (-ε) y hy₂] at h
    have hLT := hMono (show v'' (euclideanLineCoord y) < v'' (euclideanLineCoord y) + (-ε) * (-2) by linarith)
    change F (euclideanLineJet (v'' (euclideanLineCoord y))) <
      F (euclideanLineJet (v'' (euclideanLineCoord y) + (-ε) * (-2))) at hLT
    rw [hEq y hy₂] at hLT
    linarith
  intro x hx
  have hR₀ : 0 < R ^ 2 + 1 := by positivity
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro δ hδ
    let ε := δ / (R ^ 2 + 1)
    have hε := div_pos hδ hR₀
    have hE : ε * (R ^ 2 + 1) = δ := div_mul_cancel₀ _ hR₀.ne'
    have h := hUpper ε hε x hx
    have hεB : ε * b (euclideanLineCoord x) ≤ δ := calc
      _ ≤ ε * R ^ 2 := mul_le_mul_of_nonneg_left (hbLe _) hε.le
      _ ≤ ε * (R ^ 2 + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) hε.le
      _ = _ := hE
    dsimp only [vε, comp_apply] at h ⊢
    linarith only [h, hεB]
  · apply le_of_forall_pos_le_add
    intro δ hδ
    let ε := δ / (R ^ 2 + 1)
    have hε := div_pos hδ hR₀
    have hE : ε * (R ^ 2 + 1) = δ := div_mul_cancel₀ _ hR₀.ne'
    have h := hLower ε hε x hx
    have hεB : ε * b (euclideanLineCoord x) ≤ δ := calc
      _ ≤ ε * R ^ 2 := mul_le_mul_of_nonneg_left (hbLe _) hε.le
      _ ≤ ε * (R ^ 2 + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) hε.le
      _ = _ := hE
    dsimp only [vε, comp_apply] at h ⊢
    linarith only [h, hεB]

private lemma exists_lineDirichletProfile {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioo (-2 : ℝ) 2)) (u : Line → ℝ) :
    ∃ v v' : ℝ → ℝ, (∀ t ∈ Ioo (-2 : ℝ) 2, HasDerivAt v (v' t) t) ∧
      (∀ t ∈ Ioo (-2 : ℝ) 2, HasDerivAt v' (g t) t) ∧
      (∀ x : Line, ‖x‖ = R → u x = v (euclideanLineCoord x)) := by
  let G (t : ℝ) := ∫ s in (0 : ℝ)..t, g s
  have hG (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) 2) : HasDerivAt G (g t) t := hasDerivAt_intervalPrimitive hg ht
  have hGc : ContinuousOn G (Ioo (-2 : ℝ) 2) := fun t ht ↦ (hG t ht).continuousAt.continuousWithinAt
  let H (t : ℝ) := ∫ s in (0 : ℝ)..t, G s
  have hH (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) 2) : HasDerivAt H (G t) t := hasDerivAt_intervalPrimitive hGc ht
  let A := (u (euclideanLineIsometry R) - H R - (u (euclideanLineIsometry (-R)) - H (-R))) / (2 * R)
  let B := u (euclideanLineIsometry R) - H R - A * R
  let v (t : ℝ) := H t + A * t + B
  let v' (t : ℝ) := G t + A
  refine ⟨v, v', fun t ht ↦ ?_, fun t ht ↦ (hG t ht).add_const A, ?_⟩
  · simpa only [v, v', Pi.add_apply, id_eq, mul_one] using ((hH t ht).add ((hasDerivAt_id t).const_mul A)).add_const B
  · intro x hx
    have hA : A * (2 * R) = u (euclideanLineIsometry R) - H R -
        (u (euclideanLineIsometry (-R)) - H (-R)) := div_mul_cancel₀ _ (by positivity)
    have hEx : euclideanLineCoord x = R ∨ euclideanLineCoord x = -R :=
      abs_eq (hR.le) |>.mp (by rwa [← Real.norm_eq_abs, euclideanLineCoord_norm])
    rcases hEx with ht | ht
    · have he : x = euclideanLineIsometry R :=
        euclideanLineCoord_isometry.injective (ht.trans (euclideanLineCoord_apply_isometry R).symm)
      rw [ht, he]
      dsimp only [v, B]
      ring
    · have he : x = euclideanLineIsometry (-R) :=
        euclideanLineCoord_isometry.injective (ht.trans (euclideanLineCoord_apply_isometry (-R)).symm)
      rw [ht, he]
      dsimp only [v, B]
      linarith

private lemma norm_euclideanLineCoord_le : ‖euclideanLineCoord‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [euclideanLineCoord_norm, one_mul]

private lemma euclideanLineIsometry_mem_ball {r t : ℝ} (ht : |t| < r) :
    euclideanLineIsometry t ∈ ball 0 r := by
  rwa [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

private lemma euclideanLineCoord_abs_lt {r : ℝ} {x : Line} (hx : x ∈ ball 0 r) :
    |euclideanLineCoord x| < r := by
  rwa [← Real.norm_eq_abs, euclideanLineCoord_norm, ← mem_ball_zero_iff]

/-- The Evans–Krylov conclusion for a uniformly elliptic Hessian equation in dimension one. -/
theorem evans_krylov_fin_one {α ell Λ : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (F : HessianJet 1 → ℝ) (he : IsUniformlyEllipticHessian F ell Λ) :
    ∃ β C : ℝ, 0 < β ∧ β < 1 ∧ 0 < C ∧ ∀ u f : Line → ℝ,
      holderGaugeOn α f (ball 0 2) ≠ (∞ : ℝ≥0∞) → uniformGaugeOn u (ball 0 2) ≠ (∞ : ℝ≥0∞) →
      IsViscositySolution (fun x _ _ X ↦ f x - F X) (ball 0 2) u →
      ContDiffOn ℝ 2 u (ball 0 1) ∧
      cTwoHolderGauge β u (ball 0 1) ≤ ENNReal.ofReal C *
        (uniformGaugeOn u (ball 0 2) + holderGaugeOn α f (ball 0 2) + ENNReal.ofReal |F 0|) := by
  let C := 2 + 4 * ell⁻¹
  have hEll : 0 < ell⁻¹ := inv_pos.mpr he.1
  refine ⟨α, C, hα, hα₁, by dsimp only [C]; positivity, fun u f hf hu huv ↦ ?_⟩
  let U : Set Line := ball 0 2
  let V : Set Line := ball 0 1
  let R : ℝ := 3 / 2
  let W : Set Line := ball 0 R
  let I : Set ℝ := Ioo (-2 : ℝ) 2
  let K : Set ℝ := Icc (-1 : ℝ) 1
  have hR : 0 < R := by norm_num [R]
  have hR₂ : R < 2 := by norm_num [R]
  have hV : V ⊆ W := ball_subset_ball (by norm_num [R])
  have hW : W ⊆ U := ball_subset_ball hR₂.le
  have hKI : K ⊆ I := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let M := uniformGaugeOn u U + holderGaugeOn α f U + ENNReal.ofReal |F 0|
  let m := M.toReal
  let q := ell⁻¹ * m
  have hM : M ≠ (∞ : ℝ≥0∞) := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨hu, hf⟩, ENNReal.ofReal_ne_top⟩
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hq : 0 ≤ q := mul_nonneg hEll.le hm
  have hmEq : m = (uniformGaugeOn u U).toReal + (holderGaugeOn α f U).toReal + |F 0| := by
    dsimp only [m, M]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hu, hf⟩) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hu hf, ENNReal.toReal_ofReal (abs_nonneg _)]
  have huM (x : Line) (hx : x ∈ U) : |u x| ≤ m := by
    have hh := norm_le_toReal_uniformGaugeOn hu hx
    rw [Real.norm_eq_abs] at hh
    rw [hmEq]
    linarith [ENNReal.toReal_nonneg (a := holderGaugeOn α f U), abs_nonneg (F 0)]
  have hfM (x : Line) (hx : x ∈ U) : |f x| + |F 0| ≤ m := by
    have hh := norm_le_toReal_uniformGaugeOn (uniformGaugeOn_ne_top_of_holderGaugeOn hf) hx
    rw [Real.norm_eq_abs] at hh
    have h := ENNReal.toReal_mono hf (le_self_add (b := holderSeminormOn α f U) :
      uniformGaugeOn f U ≤ holderGaugeOn α f U)
    rw [hmEq]
    linarith [ENNReal.toReal_nonneg (a := uniformGaugeOn u U)]
  let N := (holderSeminormOn α f U).toNNReal
  have hNtop := holderSeminormOn_ne_top_of_holderGaugeOn hf
  have hN : (N : ℝ) ≤ m := by
    have h := ENNReal.toReal_mono hf (le_add_self (b := uniformGaugeOn f U) :
      holderSeminormOn α f U ≤ holderGaugeOn α f U)
    change (holderSeminormOn α f U).toReal ≤ m
    rw [hmEq]
    linarith [ENNReal.toReal_nonneg (a := uniformGaugeOn u U), abs_nonneg (F 0)]
  have hFHol : HolderOnWith N ⟨α, hα.le⟩ f U :=
    holderSeminormOn_le_coe_iff.mp (by
      change holderSeminormOn α f U ≤ ((holderSeminormOn α f U).toNNReal : ℝ≥0∞)
      rw [ENNReal.coe_toNNReal hNtop])
  have hFc : ContinuousOn f U := hFHol.continuousOn (show 0 < (⟨α, hα.le⟩ : ℝ≥0) from hα)
  obtain ⟨B, hB, hBL, hBN, hBc, hMono⟩ := exists_lineHessianInverse he
  let g (t : ℝ) := B (f (euclideanLineIsometry t))
  have hg (t : ℝ) (ht : t ∈ I) : |g t| ≤ q :=
    (hBN (f (euclideanLineIsometry t))).trans <| mul_le_mul_of_nonneg_left
      (hfM _ (euclideanLineIsometry_mem_ball (abs_lt.mpr ht))) hEll.le
  have hGc : ContinuousOn g I := hBc.comp_continuousOn
    (hFc.comp euclideanLineIsometry.continuous.continuousOn
      fun t ht ↦ euclideanLineIsometry_mem_ball (abs_lt.mpr ht))
  have hGE (x : Line) (_ : x ∈ U) : F (euclideanLineJet (g (euclideanLineCoord x))) = f x := by
    unfold g
    rw [euclideanLineIsometry_apply_coord, hB]
  obtain ⟨v, v', hD, hDD, hvBd⟩ := exists_lineDirichletProfile hR hGc u
  have hEq : EqOn u (v ∘ euclideanLineCoord) W :=
    eqOn_viscosity_of_lineProfile hR₂ hMono hD hDD hGc hGE huv hvBd
  have hvC := contDiffOn_line_of_hasDerivAt hD hDD hGc
  have hDiff : ContDiffOn ℝ 2 u V :=
    ((lineProfile_contDiffOn hvC).mono (hW)).congr hEq |>.mono hV
  refine ⟨hDiff, ?_⟩
  have hDF (x : Line) (hx : x ∈ W) :
      fderiv ℝ u x = v' (euclideanLineCoord x) • euclideanLineCoord := by
    have hAE : u =ᶠ[𝓝 x] v ∘ euclideanLineCoord := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hEq hy
    exact hAE.fderiv_eq.trans (lineProfile_derivs_eq hD hDD (hW hx)).1
  have hDDF (x : Line) (hx : x ∈ W) :
      fderiv ℝ (fderiv ℝ u) x = euclideanLineJet (g (euclideanLineCoord x)) := by
    have hAE : u =ᶠ[𝓝 x] v ∘ euclideanLineCoord := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hEq hy
    exact hAE.fderiv.fderiv_eq.trans (lineProfile_derivs_eq hD hDD (hW hx)).2
  have hvM (t : ℝ) (ht : t ∈ K) : |v t| ≤ m := by
    have ht' : |t| < R := (abs_le.mpr ht).trans_lt (by norm_num [R])
    have hB := euclideanLineIsometry_mem_ball ht'
    have h := huM (euclideanLineIsometry t) (hW hB)
    rw [hEq hB, comp_apply, euclideanLineCoord_apply_isometry] at h
    exact h
  obtain ⟨t₀, ht₀, ht₀D⟩ := exists_deriv_eq_slope v (by norm_num : (-1 : ℝ) < 1)
    (hvC.continuousOn.mono hKI)
    (fun t ht ↦ (hD t (hKI (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt)
  have ht₀K : t₀ ∈ K := Ioo_subset_Icc_self ht₀
  have hD₀ : |v' t₀| ≤ m := by
    rw [(hD _ (hKI ht₀K)).deriv] at ht₀D
    rw [ht₀D, abs_div, show |(1 : ℝ) - -1| = 2 by norm_num]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ((abs_sub _ _).trans
      (by linarith [hvM 1 (by norm_num [K]), hvM (-1) (by norm_num [K])]))
  have hD₁ (t : ℝ) (ht : t ∈ K) : |v' t| ≤ m + 2 * q := by
    have hNorm := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hDD t (hKI ht)).differentiableAt)
      (fun t ht ↦ by rw [(hDD t (hKI ht)).deriv, Real.norm_eq_abs]; exact hg t (hKI ht))
      (convex_Icc (-1 : ℝ) 1) ht₀K ht
    simp only [Real.norm_eq_abs] at hNorm
    have hDist : |t - t₀| ≤ 2 := (abs_sub _ _).trans
      (by linarith [abs_le.mpr ht, abs_le.mpr ht₀K])
    have hSub : |v' t - v' t₀| ≤ 2 * q :=
      (hNorm.trans (mul_le_mul_of_nonneg_left hDist hq)).trans_eq (mul_comm _ _)
    have hTri := abs_add_le (v' t - v' t₀) (v' t₀)
    rw [sub_add_cancel] at hTri
    linarith
  have hG₁ : uniformGaugeOn u V ≤ ENNReal.ofReal m :=
    uniformGaugeOn_le_iff.mpr fun x hx ↦ ENNReal.ofReal_le_ofReal (by
      rw [Real.norm_eq_abs]
      exact huM x (hW (hV hx)))
  have hG₂ : uniformGaugeOn (fderiv ℝ u) V ≤ ENNReal.ofReal (m + 2 * q) :=
    uniformGaugeOn_le_iff.mpr fun x hx ↦ ENNReal.ofReal_le_ofReal (by
      rw [hDF x (hV hx), norm_smul, Real.norm_eq_abs]
      have h := hD₁ (euclideanLineCoord x) (abs_le.mp (euclideanLineCoord_abs_lt hx).le)
      exact (mul_le_mul_of_nonneg_left norm_euclideanLineCoord_le (abs_nonneg _)).trans
        (by rwa [mul_one]))
  have hG₃ : uniformGaugeOn (fderiv ℝ (fderiv ℝ u)) V ≤ ENNReal.ofReal q :=
    uniformGaugeOn_le_iff.mpr fun x hx ↦ ENNReal.ofReal_le_ofReal (by
      rw [hDDF x (hV hx)]
      exact (norm_euclideanLineJet_le _).trans (hg _ (euclideanLineCoord_mem_Ioo_of_mem_ball (hW (hV hx)))))
  have hG₄ : holderSeminormOn α (fderiv ℝ (fderiv ℝ u)) V ≤ ENNReal.ofReal q := by
    refine holderSeminormOn_le_of_dist_le hα hq fun x hx y hy ↦ ?_
    rw [hDDF x (hV hx), hDDF y (hV hy), ← euclideanLineJet_sub]
    refine (norm_euclideanLineJet_le _).trans ?_
    have h := hBL (f x) (f y)
    have hF := hFHol.dist_le (hW (hV hx)) (hW (hV hy))
    rw [Real.dist_eq] at hF
    change |f x - f y| ≤ (N : ℝ) * dist x y ^ α at hF
    dsimp only [g]
    rw [euclideanLineIsometry_apply_coord, euclideanLineIsometry_apply_coord]
    exact h.trans (mul_le_mul_of_nonneg_left (hF.trans (mul_le_mul_of_nonneg_right hN
      (Real.rpow_nonneg dist_nonneg _))) hEll.le) |>.trans_eq (by dsimp only [q]; ring)
  rw [cTwoHolderGauge_def, holderGaugeOn_def]
  calc
    _ ≤ ENNReal.ofReal m + ENNReal.ofReal (m + 2 * q) + (ENNReal.ofReal q + ENNReal.ofReal q) :=
      add_le_add (add_le_add hG₁ hG₂) (add_le_add hG₃ hG₄)
    _ = ENNReal.ofReal (C * m) := by
      rw [← ENNReal.ofReal_add hm (by positivity : 0 ≤ m + 2 * q),
        ← ENNReal.ofReal_add hq hq, ← ENNReal.ofReal_add (by positivity : 0 ≤ m + (m + 2 * q))
          (by positivity : 0 ≤ q + q)]
      congr 1
      dsimp only [C, q]
      ring
    _ = _ := by
      rw [ENNReal.ofReal_mul (show 0 ≤ C by dsimp only [C]; positivity), ENNReal.ofReal_toReal hM]

/-- In dimension zero, each scalar function is constant and its derivative gauges vanish. -/
theorem evans_krylov_fin_zero {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (F : HessianJet 0 → ℝ) :
    ∃ β C : ℝ, 0 < β ∧ β < 1 ∧ 0 < C ∧
      ∀ u f : EuclideanSpace ℝ (Fin 0) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 1) ∧
        cTwoHolderGauge β u (ball 0 1) ≤ ENNReal.ofReal C *
          (uniformGaugeOn u (ball 0 2) + holderGaugeOn α f (ball 0 2) + ENNReal.ofReal |F 0|) := by
  let E := EuclideanSpace ℝ (Fin 0)
  refine ⟨α, 1, hα, hα₁, one_pos, fun u f ↦ ?_⟩
  have he : u = fun _ : E ↦ u 0 := funext fun x ↦ congrArg u (Subsingleton.elim x 0)
  have hc : ContDiff ℝ 2 u := he.symm ▸ contDiff_const
  have hD : fderiv ℝ u = fun _ : E ↦ (0 : E →L[ℝ] ℝ) := by
    funext x
    rw [he, fderiv_const_apply]
  have hDD : fderiv ℝ (fderiv ℝ u) = fun _ : E ↦ (0 : HessianJet 0) := by
    funext x
    rw [hD, fderiv_const_apply]
  have hU : uniformGaugeOn u (ball 0 1) ≤ uniformGaugeOn u (ball 0 2) :=
    uniformGaugeOn_le_iff.2 fun _ hx ↦ ofReal_norm_le_uniformGaugeOn
      (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hx)
  refine ⟨hc.contDiffOn, ?_⟩
  have hZ₁ : uniformGaugeOn (fun _ : E ↦ (0 : E →L[ℝ] ℝ)) (ball 0 1) = 0 :=
    le_antisymm (uniformGaugeOn_le_iff.2 fun _ _ ↦ by simp) bot_le
  have hZ₂ : uniformGaugeOn (fun _ : E ↦ (0 : HessianJet 0)) (ball 0 1) = 0 :=
    le_antisymm (uniformGaugeOn_le_iff.2 fun _ _ ↦ by simp) bot_le
  have hZ₃ : holderSeminormOn α (fun _ : E ↦ (0 : HessianJet 0)) (ball 0 1) = 0 :=
    le_antisymm (holderSeminormOn_le_iff.2 fun _ _ _ _ ↦ by simp) bot_le
  rw [cTwoHolderGauge_def, holderGaugeOn_def, hDD, hD, hZ₁, hZ₂, hZ₃,
    add_zero, add_zero, add_zero, ENNReal.ofReal_one, one_mul]
  exact hU.trans ((le_self_add : uniformGaugeOn u (ball 0 2) ≤ _ + _).trans le_self_add)


end CKMA
