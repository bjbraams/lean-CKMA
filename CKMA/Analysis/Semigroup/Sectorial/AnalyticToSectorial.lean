/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Semigroup.Sectorial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Resolvent.Complex
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Sectoriality of the negative generator of an analytic semigroup

The generators along rays in the sector are scalar multiples of the original generator.
A complex Laplace resolvent along a suitable ray gives the sectorial resolvent estimate.
-/

public section

noncomputable section

namespace CKMA

open Filter Set Topology TauCeti.Semigroups
open scoped NNReal Interval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- A nonzero scalar rescales both the operator and its resolvent parameter. -/
private theorem mem_resolventSet_smul_and_resolvent_eq {A : X →ₗ.[ℂ] X} {a z : ℂ}
    (ha : a ≠ 0) (hz : z ∈ A.resolventSet) :
    a * z ∈ (a • A).resolventSet ∧ (a • A).resolvent (a * z) = a⁻¹ • A.resolvent z := by
  let R := A.resolvent z
  have h := LinearPMap.isResolventAt_resolvent hz
  have hdom (y : X) : (a⁻¹ • R) y ∈ (a • A).domain := A.domain.smul_mem _ (h.mem_domain y)
  have hR : LinearPMap.IsResolventAt (a • A) (a * z) (a⁻¹ • R) := by
    refine ⟨hdom, fun y ↦ ?_, fun x ↦ ?_⟩
    · change (a * z) • (a⁻¹ • R y) - a • A ⟨a⁻¹ • R y, hdom y⟩ = y
      have hAy : A ⟨a⁻¹ • R y, hdom y⟩ = a⁻¹ • A ⟨R y, h.mem_domain y⟩ :=
        A.map_smul a⁻¹ ⟨R y, h.mem_domain y⟩
      have haz : (a * z) * a⁻¹ = z := by field_simp
      rw [hAy, smul_smul, smul_smul, haz, mul_inv_cancel₀ ha, one_smul]
      exact h.smul_sub_apply y
    · change a⁻¹ • R ((a * z) • (x : X) - a • A x) = x
      rw [← smul_smul, ← smul_sub, map_smul, inv_smul_smul₀ ha]
      exact h.apply_smul_sub x
  exact ⟨hR.mem_resolventSet, LinearPMap.resolvent_eq_of_isResolventAt hR⟩

omit [CompleteSpace X] in
/-- A resolvent point of a nonzero scalar multiple gives a resolvent point of the original
operator by reciprocal scaling. -/
private theorem resolventSet_smul_to_resolventSet {A : X →ₗ.[ℂ] X} {a z : ℂ}
    (ha : a ≠ 0) (hz : a * z ∈ (a • A).resolventSet) :
    z ∈ A.resolventSet ∧ A.resolvent z = a • (a • A).resolvent (a * z) := by
  have h := mem_resolventSet_smul_and_resolvent_eq (inv_ne_zero ha) hz
  rwa [smul_smul, ← mul_assoc, inv_mul_cancel₀ ha, one_smul, one_mul, inv_inv] at h

omit [CompleteSpace X] in
/-- The complex derivative of the extended orbit of a vector in the generator domain
is obtained by applying the extension to its generator value. -/
private theorem hasDerivAt_analyticOrbit {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {F : ℂ → X →L[ℂ] X} {θ : ℝ} (hθ : 0 < θ) (hθπ : θ ≤ Real.pi)
    (hdiff : DifferentiableOn ℂ F (operatorSector θ))
    (heq : ∀ t : ℝ≥0, t ≠ 0 → F t = S.complexLinearOperator hS t)
    (hmul : ∀ z w, z ∈ operatorSector θ → w ∈ operatorSector θ → z + w ∈ operatorSector θ →
      F (z + w) = F z * F w)
    {z : ℂ} (hz : z ∈ operatorSector θ) (x : (S.complexGenerator hS).domain) :
    HasDerivAt (fun w : ℂ ↦ F w x) (F z (S.complexGenerator hS x)) z := by
  let g (w : ℂ) := F w x
  have hd : DifferentiableAt ℂ g z :=
    (ContinuousLinearMap.apply ℂ X (x : X)).differentiableAt.comp z
      (hdiff.differentiableAt ((isOpen_operatorSector hθπ).mem_nhds hz))
  have hline : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ)) (1 : ℂ) 0 := by
    simpa only [id_eq, Complex.ofReal_one] using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z)
  have hzline : (fun t : ℝ ↦ z + (t : ℂ)) 0 = z := by simp
  have hleft : HasDerivWithinAt (fun t : ℝ ↦ F (z + (t : ℂ)) x)
      (deriv g z) (Ici 0) 0 := by
    simpa only [one_smul, Function.comp_def, g] using
      (hd.hasDerivAt.scomp_of_eq 0 hline hzline.symm).hasDerivWithinAt (s := Ici 0)
  have hdom : (x : X) ∈ S.domain :=
    (S.mem_complexDomain_iff hS _).mp ((S.complexGenerator_domain hS) ▸ x.2)
  have hA : HasDerivWithinAt (fun t : ℝ ↦ S.realOperator t x)
      (S.complexGenerator hS x) (Ici 0) 0 := by
    apply (S.realOperator_hasDerivWithinAt_zero_iff _ _).mpr
    exact ⟨hdom, (S.complexGenerator_apply hS x).symm⟩
  have hF := ((F z).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hA
  have hfEq : (fun t : ℝ ↦ F (z + (t : ℂ)) x) =ᶠ[𝓝[Ici 0] 0] fun t ↦ F z (S.realOperator t x) := by
    have hc : Continuous fun t : ℝ ↦ z + (t : ℂ) := continuous_const.add Complex.continuous_ofReal
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, z + (t : ℂ) ∈ operatorSector θ :=
      have hn : operatorSector θ ∈ 𝓝 ((fun t : ℝ ↦ z + (t : ℂ)) 0) := by
        rw [hzline]
        exact (isOpen_operatorSector hθπ).mem_nhds hz
      hc.continuousAt.tendsto hn
    filter_upwards [self_mem_nhdsWithin, hmem.filter_mono nhdsWithin_le_nhds] with t ht ht'
    obtain rfl | ht₀ := eq_or_lt_of_le (show 0 ≤ t from ht)
    · rw [Complex.ofReal_zero, add_zero, S.realOperator_zero_apply]
    have htcoe := congrArg Complex.ofReal (Real.coe_toNNReal t ht₀.le)
    rw [hmul z (t : ℂ) hz (ofReal_mem_operatorSector hθ ht₀) ht', ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ← htcoe, heq _ (Real.toNNReal_pos.mpr ht₀).ne',
      S.complexLinearOperator_apply, S.realOperator_def]
  have hright : HasDerivWithinAt (fun t : ℝ ↦ F (z + (t : ℂ)) x)
      (F z (S.complexGenerator hS x)) (Ici 0) 0 := by
    refine hF.congr_of_eventuallyEq hfEq ?_
    change F (z + ((0 : ℝ) : ℂ)) x = F z (S.realOperator 0 x)
    rw [Complex.ofReal_zero, add_zero, S.realOperator_zero_apply]
  have hder : deriv g z = F z (S.complexGenerator hS x) :=
    (hleft.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hright.derivWithin (uniqueDiffWithinAt_Ici 0))
  exact hder ▸ hd.hasDerivAt

/-- On the original generator domain the generator along a ray is multiplied by the
direction of that ray. -/
private theorem smul_complexGenerator_le_analyticRay_generator {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {F : ℂ → X →L[ℂ] X} {θ : ℝ} (hθ : 0 < θ) (hθπ : θ ≤ Real.pi)
    (hdiff : DifferentiableOn ℂ F (operatorSector θ))
    (heq : ∀ t : ℝ≥0, t ≠ 0 → F t = S.complexLinearOperator hS t)
    (hmul : ∀ z w, z ∈ operatorSector θ → w ∈ operatorSector θ → z + w ∈ operatorSector θ →
      F (z + w) = F z * F w)
    (hlim : ∀ φ : ℝ, 0 < φ → φ < θ → ∀ x : X,
      Tendsto (fun z ↦ F z x) (𝓝[operatorSector φ] 0) (𝓝 x))
    {a : ℂ} (ha : a ∈ operatorSector θ) :
    a • S.complexGenerator hS ≤ (analyticRaySemigroup F ha hmul hlim).complexGenerator
      (analyticRaySemigroup_isComplexLinear F ha hmul hlim) := by
  let A := S.complexGenerator hS
  let R := analyticRaySemigroup F ha hmul hlim
  let hR := analyticRaySemigroup_isComplexLinear F ha hmul hlim
  apply le_complexGenerator_of_hasDerivAt_realOperator R hR (a • A)
  intro x t ht
  let y : A.domain := x
  have hd := hasDerivAt_analyticOrbit hS hθ hθπ hdiff heq hmul
    (ofReal_mul_mem_operatorSector ht ha) y
  have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * a) a t := by
    simpa only [Complex.ofReal_one, id_eq, one_mul] using
      ((hasDerivAt_id t).ofReal_comp.mul_const a)
  have hd' := hd.scomp t hline
  have hd'' : HasDerivAt (fun s : ℝ ↦ F ((s : ℂ) * a) (x : X))
      (R.realOperator t ((a • A) x)) t := by
    simpa only [LinearPMap.smul_apply, hR.realOperator_map_smul,
      R, analyticRaySemigroup_realOperator_apply ha hmul hlim ht, A, y,
      Function.comp_def] using hd'
  refine hd''.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact analyticRaySemigroup_realOperator_apply ha hmul hlim hs (x : X)

/-- The ray generator has no proper extension of the rescaled generator,
as they have a common resolvent point. -/
private theorem complexGenerator_analyticRaySemigroup {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {F : ℂ → X →L[ℂ] X} {θ M : ℝ}
    (hθ : 0 < θ) (hθπ : θ ≤ Real.pi / 2)
    (hdiff : DifferentiableOn ℂ F (operatorSector θ))
    (heq : ∀ t : ℝ≥0, t ≠ 0 → F t = S.complexLinearOperator hS t)
    (hmul : ∀ z w, z ∈ operatorSector θ → w ∈ operatorSector θ → z + w ∈ operatorSector θ →
      F (z + w) = F z * F w)
    (hlim : ∀ φ : ℝ, 0 < φ → φ < θ → ∀ x : X,
      Tendsto (fun z ↦ F z x) (𝓝[operatorSector φ] 0) (𝓝 x))
    (hM : ∀ z ∈ operatorSector θ, ‖F z‖ ≤ M)
    {a : ℂ} (ha : a ∈ operatorSector θ) :
    (analyticRaySemigroup F ha hmul hlim).complexGenerator
      (analyticRaySemigroup_isComplexLinear F ha hmul hlim) = a • S.complexGenerator hS := by
  let R := analyticRaySemigroup F ha hmul hlim
  let hR := analyticRaySemigroup_isComplexLinear F ha hmul hlim
  have hre : 0 < a.re :=
    (Complex.abs_arg_lt_pi_div_two_iff.mp (ha.2.trans_le hθπ)).resolve_right ha.1
  obtain ⟨ω, C, hb⟩ := S.existsGrowthBound
  let v : ℂ := (max ω 0 + 1 : ℝ)
  have hv : v ∈ (S.complexGenerator hS).resolventSet :=
    S.mem_resolventSet_complexGenerator hS hb (by dsimp [v]; linarith [le_max_left ω 0])
  have hav : 0 < (a * v).re := by
    change 0 < (a * ((max ω 0 + 1 : ℝ) : ℂ)).re
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using
      mul_pos hre (show 0 < max ω 0 + 1 by linarith [le_max_right ω 0])
  apply LinearPMap.eq_of_le_of_mem_resolventSet ?_
    (mem_resolventSet_smul_and_resolvent_eq ha.1 hv).1
    (R.mem_resolventSet_complexGenerator hR
      (analyticRaySemigroup_hasGrowthBound ha hmul hlim hM) hav) |>.symm
  exact smul_complexGenerator_le_analyticRay_generator hS hθ
    (hθπ.trans (by linarith [Real.pi_pos])) hdiff heq hmul hlim ha

/-- Laplace transformation along a ray gives a resolvent bound in the associated
rotated half-plane. -/
private theorem analyticExtension_resolvent_bound {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {F : ℂ → X →L[ℂ] X} {θ M : ℝ}
    (hθ : 0 < θ) (hθπ : θ ≤ Real.pi / 2)
    (hdiff : DifferentiableOn ℂ F (operatorSector θ))
    (heq : ∀ t : ℝ≥0, t ≠ 0 → F t = S.complexLinearOperator hS t)
    (hmul : ∀ z w, z ∈ operatorSector θ → w ∈ operatorSector θ → z + w ∈ operatorSector θ →
      F (z + w) = F z * F w)
    (hlim : ∀ φ : ℝ, 0 < φ → φ < θ → ∀ x : X,
      Tendsto (fun z ↦ F z x) (𝓝[operatorSector φ] 0) (𝓝 x))
    (hM : ∀ z ∈ operatorSector θ, ‖F z‖ ≤ M)
    {a : ℂ} (ha : a ∈ operatorSector θ)
    {z : ℂ} (hz : 0 < (a * z).re) :
    z ∈ (S.complexGenerator hS).resolventSet ∧
      ‖z • (S.complexGenerator hS).resolvent z‖ ≤ ‖a * z‖ * (max M 1 / (a * z).re) := by
  let R := analyticRaySemigroup F ha hmul hlim
  let hR := analyticRaySemigroup_isComplexLinear F ha hmul hlim
  let A := S.complexGenerator hS
  have hgen : R.complexGenerator hR = a • A :=
    complexGenerator_analyticRaySemigroup hS hθ hθπ hdiff heq hmul hlim hM ha
  have hb := analyticRaySemigroup_hasGrowthBound ha hmul hlim hM
  have hmem : a * z ∈ (a • A).resolventSet :=
    hgen ▸ R.mem_resolventSet_complexGenerator hR hb hz
  obtain ⟨hAz, hAz'⟩ := resolventSet_smul_to_resolventSet ha.1 hmem
  refine ⟨hAz, ?_⟩
  have hnb := R.norm_resolvent_complexGenerator_le (lambda := a * z) hR hb hz
  calc
    ‖z • A.resolvent z‖ = ‖(a * z) • (R.complexGenerator hR).resolvent (a * z)‖ := by
      rw [hAz', smul_smul, mul_comm z a, hgen]
    _ ≤ _ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using hnb) (norm_nonneg _)

/-- Rotate a point outside the smaller sector so that its negative enters a right half-plane,
with a uniform lower bound on its real part in terms of its modulus. -/
private theorem exists_ray_mul_neg_re_ge {θ : ℝ} (hθ : 0 < θ) (hθπ : θ ≤ Real.pi / 2)
    {z : ℂ} (harg : Real.pi / 2 - θ / 4 < |z.arg|) :
    ∃ a ∈ operatorSector θ, ‖a‖ = 1 ∧
      (-Real.cos (Real.pi / 2 + θ / 4)) * ‖z‖ ≤ (a * (-z)).re := by
  let β := Real.pi / 2 + θ / 4
  let γ := z.arg
  let α := max β |γ|
  let η := if 0 ≤ γ then α - γ else -α - γ
  have hβ : 0 < β := by dsimp [β]; positivity
  have hα : 0 ≤ α := hβ.le.trans (le_max_left _ _)
  have hαπ : α ≤ Real.pi :=
    max_le (by dsimp [β]; linarith [Real.pi_pos]) (Complex.abs_arg_le_pi z)
  have habs : |η| = α - |γ| := by
    by_cases h : 0 ≤ γ
    · have hγ : γ ≤ α := (le_abs_self γ).trans (le_max_right _ _)
      simp only [η, ite_eq_left h, abs_of_nonneg (sub_nonneg.mpr hγ), abs_of_nonneg h]
    · have hγ : -γ ≤ α := (neg_le_abs γ).trans (le_max_right _ _)
      have hh : -α - γ ≤ 0 := by linarith
      simp only [η, ite_eq_right h, abs_of_nonpos hh, abs_of_nonpos (le_of_not_ge h)]
      ring
  have hη : |η| < θ := by
    rw [habs]
    dsimp only [α]
    rcases le_total β |γ| with h | h
    · rw [max_eq_right h, sub_self]
      exact hθ
    · rw [max_eq_left h]
      dsimp only [β, γ]
      linarith
  have he : |γ + η| = α := by
    by_cases h : 0 ≤ γ
    · simp [η, h, abs_of_nonneg hα]
    · have hsum : γ + η = -α := by
        dsimp only [η]
        rw [ite_eq_right h]
        ring
      rw [hsum, abs_neg, abs_of_nonneg hα]
  let a := Complex.exp ((η : ℂ) * Complex.I)
  have hηπ : η ∈ Ioc (-Real.pi) Real.pi := by
    rcases abs_lt.mp hη with ⟨h₁, h₂⟩
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hAarg : a.arg = η := by
    dsimp only [a]
    rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hηπ]
  refine ⟨a, ⟨Complex.exp_ne_zero _, hAarg ▸ hη⟩, Complex.norm_exp_ofReal_mul_I η, ?_⟩
  have haMul : a * (-z) = -(‖z‖ : ℂ) * Complex.exp (((γ + η : ℝ) : ℂ) * Complex.I) := calc
    _ = a * (-((‖z‖ : ℂ) * Complex.exp ((γ : ℂ) * Complex.I))) :=
      congrArg (fun w : ℂ ↦ a * (-w)) (Complex.norm_mul_exp_arg_mul_I z).symm
    _ = _ := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      dsimp only [a]
      ring
  have hRe : (a * (-z)).re = -‖z‖ * Real.cos α := by
    rw [haMul, Complex.mul_re]
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      neg_zero, zero_mul, sub_zero, Complex.exp_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, Real.exp_zero, one_mul]
    rw [← Real.cos_abs (γ + η), he]
  have hcos : Real.cos α ≤ Real.cos β :=
    Real.cos_le_cos_of_nonneg_of_le_pi hβ.le hαπ (le_max_left _ _)
  rw [hRe]
  calc
    _ ≤ -Real.cos α * ‖z‖ := mul_le_mul_of_nonneg_right (neg_le_neg hcos) (norm_nonneg z)
    _ = _ := by ring

/-- The negative generator of a bounded analytic semigroup is sectorial of an angle strictly
below `π / 2`. -/
theorem HasBoundedAnalyticSemigroupExtension.exists_isSectorialOperator
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear} {θ : ℝ}
    (h : HasBoundedAnalyticSemigroupExtension S hS θ) {B : X →ₗ.[ℂ] X}
    (hgen : S.complexGenerator hS = -B) :
    ∃ φ : ℝ, φ < Real.pi / 2 ∧ IsSectorialOperator B φ := by
  obtain ⟨hθ, hθπ, F, hdiff, ⟨M, hM⟩, heq, hmul, hlim⟩ :=
    hasBoundedAnalyticSemigroupExtension_iff.mp h
  let φ := Real.pi / 2 - θ / 4
  let c := -Real.cos (Real.pi / 2 + θ / 4)
  have hc : 0 < c := by
    dsimp only [c]
    rw [add_comm, Real.cos_add_pi_div_two, neg_neg]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hφ : φ < Real.pi / 2 := by dsimp [φ]; linarith
  have hbound (z : ℂ) (hz : z ∉ closedOperatorSector φ) :
      z ∈ B.resolventSet ∧ ‖z • B.resolvent z‖ ≤ max M 1 / c := by
    have hz₀ : z ≠ 0 := fun h ↦ hz (mem_closedOperatorSector.mpr (Or.inl h))
    have hzarg : φ < |z.arg| :=
      lt_of_not_ge (fun h ↦ hz (mem_closedOperatorSector.mpr (Or.inr h)))
    obtain ⟨a, ha, ha_norm, haz⟩ := exists_ray_mul_neg_re_ge hθ hθπ hzarg
    have hpos : 0 < (a * -z).re := (mul_pos hc (norm_pos_iff.mpr hz₀)).trans_le haz
    have hR := analyticExtension_resolvent_bound hS hθ hθπ hdiff heq hmul hlim hM ha hpos
    rw [hgen] at hR
    have hzB : z ∈ B.resolventSet := LinearPMap.mem_resolventSet_neg_iff.mp hR.1
    refine ⟨hzB, ?_⟩
    calc
      ‖z • B.resolvent z‖ = ‖(-z) • (-B).resolvent (-z)‖ := by
        rw [LinearPMap.resolvent_neg hzB, neg_smul, smul_neg, neg_neg]
      _ ≤ ‖a * -z‖ * (max M 1 / (a * -z).re) := hR.2
      _ = (max M 1 * ‖z‖) / (a * -z).re := by
        rw [norm_mul, ha_norm, one_mul, norm_neg, ← mul_div_assoc, mul_comm ‖z‖]
      _ ≤ max M 1 / c := by
        apply (div_le_div_iff₀ hpos hc).mpr
        have hK := mul_le_mul_of_nonneg_left haz (zero_le_one.trans (le_max_right M 1))
        rw [mul_assoc, mul_comm ‖z‖ c]
        exact hK
  have hBclosed : B.IsClosed := by
    have hn : (-1 : ℂ) ∉ closedOperatorSector φ := by
      rw [mem_closedOperatorSector, Complex.arg_neg_one, abs_of_pos Real.pi_pos]
      push Not
      exact ⟨neg_ne_zero.mpr one_ne_zero, hφ.trans (by linarith [Real.pi_pos])⟩
    exact LinearPMap.isClosed_of_mem_resolventSet (hbound _ hn).1
  have hDense : Dense (B.domain : Set X) := by
    change Dense ((-B).domain : Set X)
    rw [← hgen, S.complexGenerator_domain hS]
    exact S.dense_complexDomain hS
  refine ⟨φ, hφ, ?_⟩
  apply isSectorialOperator_iff.mpr
  refine ⟨by dsimp [φ]; linarith [Real.pi_pos], hφ.trans (by linarith [Real.pi_pos]),
    hBclosed, hDense, ?_, ?_⟩
  · intro z hz
    by_contra hn
    exact (LinearPMap.mem_spectrum_iff B z).mp hz (hbound z hn).1
  · intro ψ hψ _
    refine ⟨max M 1 / c, fun z hz ↦ hbound z fun hmem ↦ hz ?_⟩
    rcases mem_closedOperatorSector.mp hmem with he | he
    · exact mem_closedOperatorSector.mpr (Or.inl he)
    · exact mem_closedOperatorSector.mpr (Or.inr (he.trans hψ.le))

end CKMA
