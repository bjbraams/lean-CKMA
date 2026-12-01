/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Analysis.Semigroups.GrowthBound
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Sectorial operators and analytic semigroups

Definitions of sectoriality and bounded analytic semigroup extensions, and the construction of
a strongly continuous semigroup by restricting an extension to a ray. The generator test
`CKMA.le_complexGenerator_of_hasDerivAt_realOperator` uses TauCeti's characterization of the
generator by the right derivative at zero.
-/

public section

noncomputable section

namespace CKMA

open Filter Set Topology TauCeti.Semigroups
open scoped NNReal Interval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The open punctured sector around the positive real axis. -/
@[expose]
def operatorSector (θ : ℝ) : Set ℂ := {z | z ≠ 0 ∧ |Complex.arg z| < θ}

/-- Membership in the open punctured sector. -/
theorem mem_operatorSector {θ : ℝ} {z : ℂ} : z ∈ operatorSector θ ↔ z ≠ 0 ∧ |Complex.arg z| < θ :=
  Iff.rfl

/-- Closed sectors include their vertex; this matters for the spectrum of a noninvertible operator.
  -/
@[expose]
def closedOperatorSector (θ : ℝ) : Set ℂ := insert 0 {z | |Complex.arg z| ≤ θ}

/-- Membership in the closed sector. -/
theorem mem_closedOperatorSector {θ : ℝ} {z : ℂ} :
    z ∈ closedOperatorSector θ ↔ z = 0 ∨ |Complex.arg z| ≤ θ :=
  Iff.rfl

/-- Sectoriality for a closed densely defined complex partial linear operator.
The resolvent estimate is required outside each strictly larger closed sector. -/
@[expose]
def IsSectorialOperator (B : X →ₗ.[ℂ] X) (θ : ℝ) : Prop :=
  0 ≤ θ ∧ θ < Real.pi ∧ B.IsClosed ∧ Dense (B.domain : Set X) ∧
    B.spectrum ⊆ closedOperatorSector θ ∧
    ∀ φ : ℝ, θ < φ → φ < Real.pi → ∃ C : ℝ, ∀ z : ℂ,
      z ∉ closedOperatorSector φ → z ∈ B.resolventSet ∧ ‖z • B.resolvent z‖ ≤ C

omit [CompleteSpace X] in
/-- Unfolding sectoriality. -/
theorem isSectorialOperator_iff {B : X →ₗ.[ℂ] X} {θ : ℝ} :
    IsSectorialOperator B θ ↔ 0 ≤ θ ∧ θ < Real.pi ∧ B.IsClosed ∧ Dense (B.domain : Set X) ∧
      B.spectrum ⊆ closedOperatorSector θ ∧
      ∀ φ : ℝ, θ < φ → φ < Real.pi → ∃ C : ℝ, ∀ z : ℂ,
        z ∉ closedOperatorSector φ → z ∈ B.resolventSet ∧ ‖z • B.resolvent z‖ ≤ C :=
  Iff.rfl

/-- `S` has a bounded holomorphic extension to the sector of angle `θ ∈ (0, π/2]`: a holomorphic
`F : ℂ → X →L[ℂ] X`, bounded on the sector, equal to `S` on the positive axis, multiplicative
on the sector, and strongly continuous at `0` within every strictly smaller sector. -/
@[expose]
def HasBoundedAnalyticSemigroupExtension (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (θ : ℝ) : Prop :=
  0 < θ ∧ θ ≤ Real.pi / 2 ∧ ∃ F : ℂ → X →L[ℂ] X,
    DifferentiableOn ℂ F (operatorSector θ) ∧
    (∃ M : ℝ, ∀ z ∈ operatorSector θ, ‖F z‖ ≤ M) ∧
    (∀ t : ℝ≥0, t ≠ 0 → F t = S.complexLinearOperator hS t) ∧
    (∀ z w, z ∈ operatorSector θ → w ∈ operatorSector θ →
      z + w ∈ operatorSector θ → F (z + w) = F z * F w) ∧
    ∀ φ : ℝ, 0 < φ → φ < θ → ∀ x : X,
      Tendsto (fun z ↦ F z x) (𝓝[operatorSector φ] 0) (𝓝 x)

omit [CompleteSpace X] in
/-- Unfolding the bounded holomorphic extension property. -/
theorem hasBoundedAnalyticSemigroupExtension_iff {S : StronglyContinuousSemigroup X}
    {hS : S.IsComplexLinear} {θ : ℝ} :
    HasBoundedAnalyticSemigroupExtension S hS θ ↔ 0 < θ ∧ θ ≤ Real.pi / 2 ∧
      ∃ F : ℂ → X →L[ℂ] X, DifferentiableOn ℂ F (operatorSector θ) ∧
        (∃ M : ℝ, ∀ z ∈ operatorSector θ, ‖F z‖ ≤ M) ∧
        (∀ t : ℝ≥0, t ≠ 0 → F t = S.complexLinearOperator hS t) ∧
        (∀ z w, z ∈ operatorSector θ → w ∈ operatorSector θ →
          z + w ∈ operatorSector θ → F (z + w) = F z * F w) ∧
        ∀ φ : ℝ, 0 < φ → φ < θ → ∀ x : X,
          Tendsto (fun z ↦ F z x) (𝓝[operatorSector φ] 0) (𝓝 x) :=
  Iff.rfl

/-- The punctured sector is open for angles at most `π`. -/
theorem isOpen_operatorSector {θ : ℝ} (hθ : θ ≤ Real.pi) :
    IsOpen (operatorSector θ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨hz₀, hzθ⟩ := mem_operatorSector.mp hz
  have hArg : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.mpr
    ⟨fun h ↦ by rw [h, abs_of_pos Real.pi_pos] at hzθ; linarith, hz₀⟩
  have hN : ∀ᶠ w : ℂ in 𝓝 z, |w.arg| < θ :=
    ((Complex.continuousAt_arg hArg).abs.tendsto) (Iio_mem_nhds hzθ)
  filter_upwards [hN, isOpen_compl_singleton.mem_nhds
    (show z ∈ ({0} : Set ℂ)ᶜ from hz₀)] with w hw hw₀
  exact ⟨hw₀, hw⟩

/-- A positive real dilation preserves the open punctured sector. -/
theorem ofReal_mul_mem_operatorSector {θ r : ℝ} (hr : 0 < r) {a : ℂ}
    (ha : a ∈ operatorSector θ) : (r : ℂ) * a ∈ operatorSector θ :=
  ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') ha.1, by
    rw [Complex.arg_real_mul a hr]
    exact ha.2⟩

/-- Positive reals belong to every open punctured sector of positive angle. -/
theorem ofReal_mem_operatorSector {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) :
    (t : ℂ) ∈ operatorSector θ :=
  ⟨Complex.ofReal_ne_zero.mpr ht.ne', by
    rw [Complex.arg_ofReal_of_nonneg ht.le, abs_zero]
    exact hθ⟩

omit [CompleteSpace X] in
/-- The extension evaluated along a fixed ray, with the identity at time zero. -/
private def analyticRayOperator (F : ℂ → X →L[ℂ] X) (a : ℂ) (t : ℝ≥0) : X →L[ℂ] X :=
  if t = 0 then 1 else F ((t : ℂ) * a)

omit [CompleteSpace X] in
/-- The extension law along a ray gives the additive semigroup law in real time. -/
private theorem analyticRayOperator_add {F : ℂ → X →L[ℂ] X} {θ : ℝ} {a : ℂ}
    (ha : a ∈ operatorSector θ)
    (hF : ∀ z w, z ∈ operatorSector θ → w ∈ operatorSector θ → z + w ∈ operatorSector θ →
      F (z + w) = F z * F w) (t u : ℝ≥0) :
    analyticRayOperator F a (t + u) = analyticRayOperator F a t * analyticRayOperator F a u := by
  by_cases ht : t = 0
  · simp [ht, analyticRayOperator]
  by_cases hu : u = 0
  · simp [hu, analyticRayOperator]
  have htu : t + u ≠ 0 := (add_pos_of_pos_of_nonneg (pos_iff_ne_zero.mpr ht) u.2).ne'
  simp only [analyticRayOperator, ite_eq_right ht, ite_eq_right hu, ite_eq_right htu]
  have he : (((t + u : ℝ≥0) : ℂ)) * a = (t : ℂ) * a + (u : ℂ) * a := by
    push_cast
    ring
  have ht' : (0 : ℝ) < t := show (0 : ℝ≥0) < t from pos_iff_ne_zero.mpr ht
  have hu' : (0 : ℝ) < u := show (0 : ℝ≥0) < u from pos_iff_ne_zero.mpr hu
  have htu' : (0 : ℝ) < (t + u : ℝ≥0) :=
    show (0 : ℝ≥0) < t + u from pos_iff_ne_zero.mpr htu
  rw [he]
  refine hF _ _ (ofReal_mul_mem_operatorSector ht' ha) (ofReal_mul_mem_operatorSector hu' ha) ?_
  rw [← he]
  exact ofReal_mul_mem_operatorSector htu' ha

omit [CompleteSpace X] in
/-- A ray in the open sector defines a strongly continuous semigroup. -/
def analyticRaySemigroup (F : ℂ → X →L[ℂ] X) {θ : ℝ} {a : ℂ}
    (ha : a ∈ operatorSector θ)
    (hF : ∀ z w, z ∈ operatorSector θ → w ∈ operatorSector θ → z + w ∈ operatorSector θ →
      F (z + w) = F z * F w)
    (hlim : ∀ φ : ℝ, 0 < φ → φ < θ → ∀ x : X,
      Tendsto (fun z ↦ F z x) (𝓝[operatorSector φ] 0) (𝓝 x)) :
    StronglyContinuousSemigroup X where
  toFun := fun t ↦ (analyticRayOperator F a t).restrictScalars ℝ
  map_zero' := by
    ext x : 1
    simp [analyticRayOperator, ContinuousLinearMap.one_def]
  map_add' t u := by
    rw [analyticRayOperator_add ha hF, ContinuousLinearMap.mul_def]
    rfl
  continuousAt_zero' x := by
    apply continuousAt_iff_punctured_nhds.mpr
    have hz : ((analyticRayOperator F a (0 : ℝ≥0)).restrictScalars ℝ) x = x := by
      simp [analyticRayOperator]
    rw [hz]
    let φ := (|a.arg| + θ) / 2
    have hφ : 0 < φ := by dsimp [φ]; linarith [abs_nonneg a.arg, ha.2]
    have hφθ : φ < θ := by dsimp [φ]; linarith [ha.2]
    have haφ : a ∈ operatorSector φ := ⟨ha.1, by dsimp [φ]; linarith [ha.2]⟩
    let j (t : ℝ≥0) : ℂ := (t : ℂ) * a
    have hcont : Continuous j := by unfold j; fun_prop
    have hj : Tendsto j (𝓝[≠] (0 : ℝ≥0)) (𝓝[operatorSector φ] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa only [j, NNReal.coe_zero, Complex.ofReal_zero, zero_mul] using
          (hcont.tendsto (0 : ℝ≥0)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : 0 < t := pos_iff_ne_zero.mpr (show t ≠ 0 from ht)
        exact ofReal_mul_mem_operatorSector ht' haφ
    refine ((hlim φ hφ hφθ x).comp hj).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change F ((t : ℂ) * a) x = analyticRayOperator F a t x
    rw [analyticRayOperator, ite_eq_right (show t ≠ 0 from ht)]

omit [CompleteSpace X] in
/-- The semigroup along a ray acts by complex-linear maps. -/
theorem analyticRaySemigroup_isComplexLinear (F : ℂ → X →L[ℂ] X) {θ : ℝ} {a : ℂ}
    (ha : a ∈ operatorSector θ)
    (hF : ∀ z w, z ∈ operatorSector θ → w ∈ operatorSector θ → z + w ∈ operatorSector θ →
      F (z + w) = F z * F w)
    (hlim : ∀ φ : ℝ, 0 < φ → φ < θ → ∀ x : X,
      Tendsto (fun z ↦ F z x) (𝓝[operatorSector φ] 0) (𝓝 x)) :
    (analyticRaySemigroup F ha hF hlim).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  exact fun t c x ↦ (analyticRayOperator F a t).map_smul c x

omit [CompleteSpace X] in
/-- At positive times the ray semigroup evaluates the extension along its ray. -/
theorem analyticRaySemigroup_realOperator_apply {F : ℂ → X →L[ℂ] X} {θ : ℝ} {a : ℂ}
    (ha : a ∈ operatorSector θ)
    (hF : ∀ z w, z ∈ operatorSector θ → w ∈ operatorSector θ → z + w ∈ operatorSector θ →
      F (z + w) = F z * F w)
    (hlim : ∀ φ : ℝ, 0 < φ → φ < θ → ∀ x : X,
      Tendsto (fun z ↦ F z x) (𝓝[operatorSector φ] 0) (𝓝 x))
    {t : ℝ} (ht : 0 < t) (x : X) :
    (analyticRaySemigroup F ha hF hlim).realOperator t x = F ((t : ℂ) * a) x := by
  rw [StronglyContinuousSemigroup.realOperator_def]
  change analyticRayOperator F a t.toNNReal x = _
  rw [analyticRayOperator, ite_eq_right (Real.toNNReal_pos.mpr ht).ne',
    show ((t.toNNReal : ℝ≥0) : ℂ) = t from congrArg Complex.ofReal (Real.coe_toNNReal t ht.le)]

omit [CompleteSpace X] in
/-- A uniform bound on the extension gives a uniform bound along each ray. -/
theorem analyticRaySemigroup_hasGrowthBound {F : ℂ → X →L[ℂ] X} {θ M : ℝ} {a : ℂ}
    (ha : a ∈ operatorSector θ)
    (hF : ∀ z w, z ∈ operatorSector θ → w ∈ operatorSector θ → z + w ∈ operatorSector θ →
      F (z + w) = F z * F w)
    (hlim : ∀ φ : ℝ, 0 < φ → φ < θ → ∀ x : X,
      Tendsto (fun z ↦ F z x) (𝓝[operatorSector φ] 0) (𝓝 x))
    (hM : ∀ z ∈ operatorSector θ, ‖F z‖ ≤ M) :
    (analyticRaySemigroup F ha hF hlim).HasGrowthBound 0 (max M 1) := by
  refine StronglyContinuousSemigroup.hasGrowthBound_of_bound (le_max_right M 1) fun t ht ↦ ?_
  simp only [zero_mul, Real.exp_zero, mul_one]
  obtain rfl | ht' := eq_or_lt_of_le ht
  · rw [StronglyContinuousSemigroup.realOperator_zero]
    exact ContinuousLinearMap.norm_id_le.trans (le_max_right M 1)
  · refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (le_max_right M 1)) fun x ↦ ?_
    rw [analyticRaySemigroup_realOperator_apply ha hF hlim ht']
    exact ((F _).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ((hM _ (ofReal_mul_mem_operatorSector ht' ha)).trans
        (le_max_left M 1)) (norm_nonneg _))

/-- A partial operator satisfying the positive-time orbit equation is contained in the complex
generator. Integrating the orbit derivative gives the right derivative at time zero. -/
theorem le_complexGenerator_of_hasDerivAt_realOperator (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (A : X →ₗ.[ℂ] X)
    (h : ∀ (x : A.domain) (t : ℝ), 0 < t →
      HasDerivAt (fun s : ℝ ↦ S.realOperator s (x : X)) (S.realOperator t (A x)) t) :
    A ≤ S.complexGenerator hS := by
  have hg (x : A.domain) : ∃ hx : (x : X) ∈ (S.complexGenerator hS).domain,
      S.complexGenerator hS ⟨x, hx⟩ = A x := by
    let f (t : ℝ) := S.realOperator t (x : X)
    let g (t : ℝ) := S.realOperator t (A x)
    have hc : Continuous f := S.continuous_realOperator_apply x
    have hgc : Continuous g := S.continuous_realOperator_apply (A x)
    have hi (t : ℝ) (ht : 0 ≤ t) : (∫ s in 0..t, g s) = f t - x := by
      have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hc.continuousOn
        (fun s hs ↦ (h x s hs.1).hasDerivWithinAt) (hgc.intervalIntegrable 0 t)
      simpa only [f, S.realOperator_zero_apply] using he
    have hd₀ := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := 0)
      (hgc.intervalIntegrable 0 0) hgc.stronglyMeasurable.stronglyMeasurableAtFilter
      hgc.continuousAt
    have hD := ((hasDerivAt_const (0 : ℝ) (x : X)).add hd₀).hasDerivWithinAt (s := Ici 0)
    have hDf : HasDerivWithinAt f (A x) (Ici 0) 0 := by
      simp only [zero_add, g, S.realOperator_zero_apply] at hD
      refine hD.congr_of_eventuallyEq_of_mem ?_ (mem_Ici.mpr le_rfl)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_eq_iff_eq_add'.1 (hi t ht).symm
    obtain ⟨hx, hgen⟩ := (S.realOperator_hasDerivWithinAt_zero_iff x _).mp hDf
    have hdom : (x : X) ∈ (S.complexGenerator hS).domain := by
      rw [S.complexGenerator_domain hS]
      exact (S.mem_complexDomain_iff hS _).mpr hx
    refine ⟨hdom, ?_⟩
    rw [S.complexGenerator_apply hS]
    exact hgen
  refine ⟨fun x hx ↦ (hg ⟨x, hx⟩).choose, ?_⟩
  intro x y he
  have hy : (⟨(x : X), (hg x).choose⟩ : (S.complexGenerator hS).domain) = y := Subtype.ext he
  rw [← hy]
  exact (hg x).choose_spec.symm

end CKMA
