/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.Entropy.Kruzhkov.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Kružkov existence for affine fluxes

Translations along straight characteristics preserve the essential bound and
have a strong local initial trace by continuity of translations in L¹.
The space-time shear takes the entropy test to a time derivative and gives
equality in the entropy identity.

* `CKMA.exists_kruzhkovSolution_affineFlux` proves existence in **34.9**
  for an affine flux and arbitrary bounded measurable data.
-/

public section

noncomputable section

namespace CKMA

open Set Metric MeasureTheory Filter Function InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace ContDiff Topology

section KruzhkovAffine

variable {d : ℕ}
local notation "Space" => EuclideanSpace ℝ (Fin d)
local notation "Spacetime" => ℝ × Space
local notation "vol" => (volume : Measure Space)
local notation "volST" => (volume : Measure Spacetime)
local notation "positiveTimes" => (Set.prod (Ioi (0 : ℝ)) (univ : Set Space))

private lemma kruzhkovFlux_affine (a b : Space) (k u : ℝ) :
    kruzhkovFlux (fun s ↦ s • a + b) k u = |u - k| • a := by
  rcases lt_trichotomy k u with h | rfl | h
  · rw [kruzhkovFlux_of_lt _ h, abs_of_nonneg (sub_nonneg.mpr h.le)]
    simp [sub_smul]
  · simp
  · rw [kruzhkovFlux_of_gt _ h, abs_of_nonpos (sub_nonpos.mpr h.le), neg_sub]
    simp [sub_smul]

private lemma kruzhkovEntropyVector_affine (a b : Space) (k u : ℝ) :
    kruzhkovEntropyVector (fun s ↦ s • a + b) k u = |u - k| • ((1, a) : Spacetime) := by
  simp [kruzhkovEntropyVector, kruzhkovFlux_affine]

private def kruzhkovTransportShear (a : Space) : Spacetime ≃ₜ Spacetime where
  toFun z := (z.1, z.2 + z.1 • a)
  invFun z := (z.1, z.2 - z.1 • a)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma hasCompactSupport_timeSlice {φ : Spacetime → ℝ} (hφ : HasCompactSupport φ) (x : Space) :
    HasCompactSupport (fun t : ℝ ↦ φ (t, x)) := by
  have hc : IsCompact (Prod.fst '' tsupport φ) := hφ.isCompact.image continuous_fst
  exact hc.of_isClosed_subset (isClosed_tsupport _) <|
    closure_minimal (fun t ht ↦ ⟨(t, x), subset_closure ht, rfl⟩) hc.isClosed

private lemma hasDerivAt_transportShear_time (a x : Space) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s, x + s • a)) ((1, a) : Spacetime) t := by
  let L : ℝ →L[ℝ] Space := (ContinuousLinearMap.id ℝ ℝ).smulRight a
  have he : (L : ℝ → Space) = fun s ↦ s • a :=
    funext fun s ↦ by simp [L]
  have hL₁ : L 1 = a := by simp [L]
  have hs : HasDerivAt (fun s : ℝ ↦ s • a) a t := by
    have hh := (L.hasFDerivAt (x := t)).hasDerivAt
    rw [hL₁, he] at hh
    exact hh
  exact (hasDerivAt_id t).prodMk (hs.const_add x)

private lemma integrable_mul_transportTimeDerivative {ψ : Spacetime → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {w : Space → ℝ} (hw : Measurable w) {B : ℝ} (hB : ∀ x, ‖w x‖ ≤ B) :
    Integrable (fun z : Spacetime ↦ w z.2 * fderiv ℝ ψ z (1, 0))
      (((volume : Measure ℝ).restrict (Ioi 0)).prod vol) := by
  let D (z : Spacetime) := fderiv ℝ ψ z (1, 0)
  have hD : Continuous D := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDc : HasCompactSupport D := (hψc.fderiv ℝ).mono' fun z hz ↦ by
    by_contra hZ
    apply hz
    change fderiv ℝ ψ z (1, 0) = 0
    rw [image_eq_zero_of_notMem_tsupport hZ, zero_apply]
  have hg : Integrable (fun z : Spacetime ↦ w z.2 * D z) volST :=
    ((hD.integrable_of_hasCompactSupport hDc).const_mul B).mono
      ((hw.comp measurable_snd).mul hD.measurable).aestronglyMeasurable <|
      .of_forall fun z ↦ by
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right ((hB z.2).trans (le_abs_self B)) (norm_nonneg _)
  rw [Measure.restrict_prod_eq_prod_univ]
  exact hg.integrableOn

private lemma transport_affine_entropy_eq {a b : Space} {u₀ : Space → ℝ}
    (hu : Measurable u₀) {M : ℝ} (hU : ∀ x, |u₀ x| ≤ M)
    (k : ℝ) {φ : Spacetime → ℝ} (hφ : IsCompactSmoothTestOn univ φ) :
    (∫ t in Ioi (0 : ℝ), ∫ x,
      |u₀ (x - t • a) - k| * deriv (fun s ↦ φ (s, x)) t +
        ⟪kruzhkovFlux (fun s ↦ s • a + b) k (u₀ (x - t • a)),
          gradient (fun y ↦ φ (t, y)) x⟫_ℝ) +
      (∫ x, |u₀ x - k| * φ (0, x)) = 0 := by
  let H := kruzhkovTransportShear a
  let ψ := φ ∘ H
  have hH : ContDiff ℝ ∞ (H : Spacetime → Spacetime) := by
    change ContDiff ℝ ∞ (fun z : Spacetime ↦ (z.1, z.2 + z.1 • a))
    fun_prop
  have hψ := hφ.contDiff.comp hH
  have hψc : HasCompactSupport ψ := hφ.hasCompactSupport.comp_homeomorph H
  let w (x : Space) := |u₀ x - k|
  have hw : Measurable w := by
    have hm : Measurable (fun x ↦ u₀ x - k) := hu.sub measurable_const
    simpa only [w, Real.norm_eq_abs] using hm.norm
  have hW (x : Space) : ‖w x‖ ≤ M + |k| := by
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans (add_le_add (hU x) le_rfl)
  let D (t : ℝ) (x : Space) := fderiv ℝ ψ (t, x) (1, 0)
  have hD (t : ℝ) (x : Space) : deriv (fun s ↦ ψ (s, x)) t = D t x :=
    ((hψ.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
  have hD' (t : ℝ) (x : Space) : D t x = fderiv ℝ φ (t, x + t • a) (1, a) := by
    rw [← hD t x]
    exact ((hφ.contDiff.differentiable (by simp) (t, x + t • a)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_transportShear_time a x t)).deriv
  have hTime (t : ℝ) :
      (∫ x, |u₀ (x - t • a) - k| * deriv (fun s ↦ φ (s, x)) t +
        ⟪kruzhkovFlux (fun s ↦ s • a + b) k (u₀ (x - t • a)),
          gradient (fun y ↦ φ (t, y)) x⟫_ℝ) =
      ∫ x, w x * D t x := by
    let h (x : Space) := fderiv ℝ φ (t, x)
      (kruzhkovEntropyVector (fun s ↦ s • a + b) k (u₀ (x - t • a)))
    calc
      _ = ∫ x, h x := integral_congr_ae (.of_forall fun x ↦
        (kruzhkov_test_integrand_eq (hφ.contDiff.differentiable (by simp)) _ _ _ _ _).symm)
      _ = ∫ y, h (y + t • a) := (integral_add_right_eq_self h (t • a)).symm
      _ = _ := by
        apply integral_congr_ae
        exact .of_forall fun x ↦ by
          simp only [h, w, add_sub_cancel_right, kruzhkovEntropyVector_affine, map_smul,
            smul_eq_mul, hD']
  have hInt : Integrable (uncurry fun t x ↦ w x * D t x)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod vol) :=
    integrable_mul_transportTimeDerivative hψ hψc hw hW
  simp_rw [hTime]
  rw [integral_integral_swap hInt]
  have hIoi (x : Space) : (∫ t in Ioi (0 : ℝ), w x * D t x) = -(w x * φ (0, x)) := by
    have hc : ContDiff ℝ 1 (fun t : ℝ ↦ ψ (t, x)) :=
      (hψ.of_le (by norm_num)).comp (by fun_prop)
    have h := (hasCompactSupport_timeSlice hψc x).integral_Ioi_deriv_eq hc 0
    simp_rw [hD] at h
    rw [integral_const_mul, h]
    simp [ψ, H, kruzhkovTransportShear, mul_neg]
  simp only [hIoi, integral_neg, w, neg_add_cancel]

private lemma hasLocalInitialTrace_translation (a : Space) {g : Space → ℝ}
    (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    HasLocalInitialTrace g (fun t x ↦ g (x - t • a)) := by
  intro R hR
  let K := closedBall (0 : Space) (R + ‖a‖ + 1)
  let v := K.indicator g
  have hK : IsCompact K := isCompact_closedBall _ _
  have hv : Measurable v := hg.indicator hK.measurableSet
  have hi : Integrable v vol :=
    (integrable_indicator_iff hK.measurableSet).mpr
      (IntegrableOn.of_bound hK.measure_lt_top hg.aestronglyMeasurable.restrict M
        (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hM x))
  have hT := (memLp_one_iff_integrable.mpr hi).tendsto_eLpNorm_comp_add_sub le_rfl ENNReal.one_ne_top
  have hShift : Tendsto (fun t : ℝ ↦ -(t • a)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ -(t • a)) := (continuous_id.smul continuous_const).neg
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hT.comp hShift)
    (.of_forall fun _ ↦ zero_le) ?_
  have hNear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ∈ ball (0 : ℝ) 1 := ball_mem_nhds 0 one_pos
  have hNear' : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ ball (0 : ℝ) 1 :=
    hNear.filter_mono nhdsWithin_le_nhds
  filter_upwards [hNear'] with t ht
  change (∫⁻ x in ball 0 R, ENNReal.ofReal |g (x - t • a) - g x|) ≤
    eLpNorm (fun x ↦ v (x + -(t • a)) - v x) 1 vol
  have ht₁ : |t| < 1 := by simpa only [mem_ball_zero_iff, Real.norm_eq_abs] using ht
  have hvM : AEStronglyMeasurable (fun x ↦ v (x + -(t • a)) - v x) vol :=
    ((hv.comp (measurable_id.add measurable_const)).sub hv).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hvM]
  calc
    _ = ∫⁻ x in ball 0 R, ‖v (x + -(t • a)) - v x‖ₑ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := vol) measurableSet_ball] with x hx
      have hx' : ‖x‖ < R := mem_ball_zero_iff.mp hx
      have hxK : x ∈ K := mem_closedBall_zero_iff.mpr (by linarith [norm_nonneg a])
      have hShiftK : x - t • a ∈ K := by
        apply mem_closedBall_zero_iff.mpr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        have hB := mul_le_mul_of_nonneg_right ht₁.le (norm_nonneg a)
        linarith
      rw [← sub_eq_add_neg, show v x = g x from indicator_of_mem hxK _,
        show v (x - t • a) = g (x - t • a) from indicator_of_mem hShiftK _, ← ofReal_norm,
        Real.norm_eq_abs]
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

/-- Bounded measurable data transported along affine-flux characteristics satisfy the
Kružkov entropy inequality and have their prescribed local initial trace. -/
theorem exists_kruzhkovSolution_affineFlux (a b : Space)
    (u₀ : Space → ℝ) (hu₀ : Measurable u₀) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ x ∂vol, |u₀ x| ≤ M) :
    ∃ u, IsKruzhkovSolution (fun s ↦ s • a + b) u₀ u ∧ HasLocalInitialTrace u₀ u ∧
      ∀ᵐ z ∂(volST).restrict positiveTimes, |u z.1 z.2| ≤ M := by
  let v (x : Space) := max (-M) (min M (u₀ x))
  have hv : Measurable v := measurable_const.max (measurable_const.min hu₀)
  have hV (x : Space) : |v x| ≤ M := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have he : v =ᵐ[vol] u₀ := hbound.mono fun x hx ↦ by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hx
    simp [v, min_eq_right h₂, max_eq_right h₁]
  let u (t : ℝ) (x : Space) := v (x - t • a)
  have hU : Measurable (uncurry u) := hv.comp
    (continuous_snd.sub (continuous_fst.smul continuous_const)).measurable
  have hUBound : ∀ᵐ z ∂(volST).restrict positiveTimes, |u z.1 z.2| ≤ M :=
    .of_forall fun z ↦ hV _
  refine ⟨u, ⟨hU, ⟨M, hUBound⟩, ?_⟩, ?_, hUBound⟩
  · intro k φ hφ _
    have ht := transport_affine_entropy_eq (a := a) (b := b) hv hV k hφ
    have hi : (∫ x, |v x - k| * φ (0, x)) = ∫ x, |u₀ x - k| * φ (0, x) :=
      integral_congr_ae (he.mono fun x hx ↦ by
        change |v x - k| * φ (0, x) = |u₀ x - k| * φ (0, x)
        rw [hx])
    rw [hi] at ht
    exact ht.ge
  · intro R hR
    have ht := (hasLocalInitialTrace_translation a hv hV) R hR
    refine ht.congr fun t ↦ lintegral_congr_ae ?_
    filter_upwards [he.filter_mono (ae_mono (Measure.restrict_le_self : (vol).restrict (ball 0 R) ≤ vol))]
      with x hx
    change ENNReal.ofReal |u t x - v x| = ENNReal.ofReal |u t x - u₀ x|
    rw [hx]

end KruzhkovAffine

end CKMA
