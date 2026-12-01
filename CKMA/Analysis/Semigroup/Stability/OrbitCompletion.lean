/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import TauCeti.Analysis.Semigroups.Resolvent.Complex
import CKMA.Analysis.Semigroup.Stability.AxisResolvent
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Intertwining
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# Orbit completion and strong stability

The eventual upper norm of each orbit is a seminorm. Completing for it gives
an isometric semigroup whose generator spectrum is contained in the original spectrum.
Dense shifted ranges pass to the completion, so countability of the spectrum on the
imaginary axis forces the completion to be zero.
-/

noncomputable section

namespace CKMA

open Filter MeasureTheory Metric Set Topology TauCeti.Semigroups UniformSpace
open scoped NNReal Interval

section OrbitSeminorm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {S : StronglyContinuousSemigroup X} {M : ℝ}

/-- The eventual upper radius of an orbit of a bounded semigroup. -/
private def orbitRadius (S : StronglyContinuousSemigroup X) (x : X) : ℝ :=
  limsup (fun t : ℝ ↦ ‖S.realOperator t x‖) atTop

/-- Each orbit norm is eventually bounded by the uniform operator bound times the input norm. -/
private theorem eventually_norm_realOperator_le (hM : S.HasGrowthBound 0 M) (x : X) :
    ∀ᶠ t : ℝ in atTop, ‖S.realOperator t x‖ ≤ M * ‖x‖ := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (S.realOperator t).le_of_opNorm_le
    (by simpa only [zero_mul, Real.exp_zero, mul_one] using hM.bound t ht) x

/-- The eventual upper orbit radius is bounded by the starting norm and the operator bound. -/
private theorem orbitRadius_le_norm (hM : S.HasGrowthBound 0 M) (x : X) :
    orbitRadius S x ≤ M * ‖x‖ :=
  limsup_le_of_le
    (isBoundedUnder_of_eventually_ge (.of_forall fun _ ↦ norm_nonneg _)).isCoboundedUnder_le
    (eventually_norm_realOperator_le hM x)

/-- A nonnegative constant can be taken out of a bounded real upper limit. -/
private theorem limsup_const_mul_of_nonneg {u : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hu : IsBoundedUnder (· ≤ ·) atTop u) (hb : IsCoboundedUnder (· ≤ ·) atTop u) :
    limsup (fun t ↦ a * u t) atTop = a * limsup u atTop :=
  (Monotone.map_limsSup_of_continuousAt (F := atTop.map u) (f := fun z : ℝ ↦ a * z)
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h ha)
    (continuous_const.mul continuous_id).continuousAt hu hb).symm

/-- The eventual upper radii of the orbits satisfy the triangle inequality. -/
private theorem orbitRadius_add_le (hM : S.HasGrowthBound 0 M) (x y : X) :
    orbitRadius S (x + y) ≤ orbitRadius S x + orbitRadius S y := by
  let u (t : ℝ) := ‖S.realOperator t x‖
  let v (t : ℝ) := ‖S.realOperator t y‖
  have hu : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_of_eventually_le (eventually_norm_realOperator_le hM x)
  have hv : IsBoundedUnder (· ≤ ·) atTop v :=
    isBoundedUnder_of_eventually_le (eventually_norm_realOperator_le hM y)
  have h₀ : IsBoundedUnder (· ≥ ·) atTop u :=
    isBoundedUnder_of_eventually_ge (.of_forall fun _ ↦ norm_nonneg _)
  have h₁ : IsBoundedUnder (· ≥ ·) atTop v :=
    isBoundedUnder_of_eventually_ge (.of_forall fun _ ↦ norm_nonneg _)
  apply le_trans _ (limsup_add_le h₀ hu h₁.isCoboundedUnder_le hv)
  apply limsup_le_limsup _ _ (isBoundedUnder_le_add hu hv)
  · exact .of_forall fun t ↦ by
      simpa only [u, v, Pi.add_apply, map_add] using norm_add_le (S.realOperator t x) (S.realOperator t y)
  · exact (isBoundedUnder_of_eventually_ge (.of_forall fun _ ↦ norm_nonneg _)).isCoboundedUnder_le

/-- Complex linearity gives homogeneity of the eventual upper orbit radius. -/
private theorem orbitRadius_smul (hS : S.IsComplexLinear) (hM : S.HasGrowthBound 0 M)
    (a : ℂ) (x : X) :
    orbitRadius S (a • x) = ‖a‖ * orbitRadius S x := by
  unfold orbitRadius
  simp only [hS.realOperator_map_smul, norm_smul]
  exact limsup_const_mul_of_nonneg (norm_nonneg _)
    (isBoundedUnder_of_eventually_le (eventually_norm_realOperator_le hM x))
    (isBoundedUnder_of_eventually_ge (.of_forall fun _ ↦ norm_nonneg _)).isCoboundedUnder_le

/-- The seminorm obtained by taking the upper limit of the original orbit norms. -/
private abbrev orbitSeminorm (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (hM : S.HasGrowthBound 0 M) : Seminorm ℂ X :=
  Seminorm.of (orbitRadius S) (orbitRadius_add_le hM) (orbitRadius_smul hS hM)

/-- Advancing an orbit by any nonnegative time preserves its eventual upper radius. -/
private theorem orbitRadius_realOperator (x : X) (s : ℝ) (hs : 0 ≤ s) :
    orbitRadius S (S.realOperator s x) = orbitRadius S x := by
  unfold orbitRadius
  calc
    _ = limsup ((fun t : ℝ ↦ ‖S.realOperator t x‖) ∘ fun t : ℝ ↦ t + s) atTop := by
      apply limsup_congr
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simp only [Function.comp_apply, S.realOperator_add_apply _ _ ht hs]
    _ = _ := by rw [limsup_comp, map_add_atTop_eq]

/-- A bounded operator commuting with the semigroup remains bounded for the orbit seminorm. -/
private theorem orbitRadius_apply_le (hM : S.HasGrowthBound 0 M) (L : X →L[ℂ] X)
    (hComm : ∀ (t : ℝ), 0 ≤ t → ∀ x : X, S.realOperator t (L x) = L (S.realOperator t x))
    (x : X) :
    orbitRadius S (L x) ≤ ‖L‖ * orbitRadius S x := by
  let u (t : ℝ) := ‖S.realOperator t x‖
  have hu : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_of_eventually_le (eventually_norm_realOperator_le hM x)
  have h₀ : IsBoundedUnder (· ≥ ·) atTop u :=
    isBoundedUnder_of_eventually_ge (.of_forall fun _ ↦ norm_nonneg _)
  rw [orbitRadius, orbitRadius, ← limsup_const_mul_of_nonneg (norm_nonneg L) hu h₀.isCoboundedUnder_le]
  apply limsup_le_limsup
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hComm t ht]
    exact L.le_opNorm _
  · exact (isBoundedUnder_of_eventually_ge (.of_forall fun _ ↦ norm_nonneg _)).isCoboundedUnder_le
  · exact isBoundedUnder_of_eventually_le ((eventually_norm_realOperator_le hM x).mono
      fun t ht ↦ mul_le_mul_of_nonneg_left ht (norm_nonneg L))

/-- If the eventual upper radius vanishes, the orbit converges to zero. -/
private theorem tendsto_realOperator_zero_of_orbitRadius_eq_zero (hM : S.HasGrowthBound 0 M)
    {x : X} (hx : orbitRadius S x = 0) :
    Tendsto (fun t : ℝ ↦ S.realOperator t x) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ ‖S.realOperator t x‖) :=
    isBoundedUnder_of_eventually_le (eventually_norm_realOperator_le hM x)
  have h : ∀ᶠ t : ℝ in atTop, ‖S.realOperator t x‖ < ε :=
    eventually_lt_of_limsup_lt (by rwa [hx] : orbitRadius S x < ε) hu
  exact h.mono fun t ht ↦ by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using ht

end OrbitSeminorm

section Completion

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {S : StronglyContinuousSemigroup X} {M : ℝ}

/-- The original vector space with its seminorm distinguished from the Banach norm. -/
private def WithOrbitSeminorm (_p : Seminorm ℂ X) := X

/-- The seminormed copy uses the prescribed seminorm as its norm. -/
private instance (p : Seminorm ℂ X) : SeminormedAddCommGroup (WithOrbitSeminorm p) :=
  p.toAddGroupSeminorm.toSeminormedAddCommGroup

/-- The seminormed copy retains the original complex scalar action. -/
private instance (p : Seminorm ℂ X) : Module ℂ (WithOrbitSeminorm p) :=
  inferInstanceAs (Module ℂ X)

/-- The prescribed seminorm is compatible with complex scalar multiplication. -/
private instance (p : Seminorm ℂ X) : NormedSpace ℂ (WithOrbitSeminorm p) where
  toModule := inferInstanceAs (Module ℂ (WithOrbitSeminorm p))
  norm_smul_le a x := (map_smul_eq_mul p a x).le

/-- Completing the copy with the orbit seminorm separates its zero-seminorm directions. -/
private abbrev OrbitCompletion (p : Seminorm ℂ X) := Completion (WithOrbitSeminorm p)

/-- The canonical linear map from the original space to its seminormed copy. -/
private def toWithOrbitSeminorm (p : Seminorm ℂ X) : X →ₗ[ℂ] WithOrbitSeminorm p where
  toFun := fun x ↦ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The canonical continuous linear map to the completion associated with a dominated seminorm. -/
private def toOrbitCompletion (p : Seminorm ℂ X) (C : ℝ) (hC : ∀ x, p x ≤ C * ‖x‖) :
    X →L[ℂ] OrbitCompletion p :=
  (Completion.toComplL : WithOrbitSeminorm p →L[ℂ] OrbitCompletion p).comp
    ((toWithOrbitSeminorm p).mkContinuous C hC)

/-- The completion map evaluates the seminorm as the new norm. -/
private theorem norm_toOrbitCompletion (p : Seminorm ℂ X) {C : ℝ} (hC : ∀ x, p x ≤ C * ‖x‖) (x : X) :
    ‖toOrbitCompletion p C hC x‖ = p x := by
  change ‖((toWithOrbitSeminorm p x : WithOrbitSeminorm p) : OrbitCompletion p)‖ = p x
  exact Completion.norm_coe (toWithOrbitSeminorm p x)

/-- Every vector in the completion can be approximated by a vector from the original space. -/
private theorem denseRange_toOrbitCompletion (p : Seminorm ℂ X) {C : ℝ} (hC : ∀ x, p x ≤ C * ‖x‖) :
    DenseRange (toOrbitCompletion p C hC) := by
  apply (Completion.denseRange_coe (α := WithOrbitSeminorm p)).mono
  rintro z ⟨x, rfl⟩
  exact ⟨(x : X), rfl⟩

/-- An operator bounded for the chosen seminorm extends to the new completion. -/
private def operatorOnOrbitCompletion (p : Seminorm ℂ X) (L : X →L[ℂ] X) (C : ℝ)
    (hC : ∀ x, p (L x) ≤ C * p x) : OrbitCompletion p →L[ℂ] OrbitCompletion p :=
  let L' : WithOrbitSeminorm p →ₗ[ℂ] WithOrbitSeminorm p :=
    { toFun := fun x ↦ L x
      map_add' := L.map_add
      map_smul' := L.map_smul }
  (L'.mkContinuous C hC).completion

/-- The extension acts on the image of the original space as the original operator. -/
private theorem operatorOnOrbitCompletion_apply (p : Seminorm ℂ X) (L : X →L[ℂ] X)
    {C D : ℝ} (hC : ∀ x, p (L x) ≤ C * p x) (hD : ∀ x, p x ≤ D * ‖x‖) (x : X) :
    operatorOnOrbitCompletion p L C hC (toOrbitCompletion p D hD x) =
      toOrbitCompletion p D hD (L x) := by
  apply ContinuousLinearMap.completion_apply_coe

/-- Equality of operators on the original dense image extends to the completion. -/
private theorem orbitCompletion_ext (p : Seminorm ℂ X) {C : ℝ} (hC : ∀ x, p x ≤ C * ‖x‖)
    {L R : OrbitCompletion p →L[ℂ] OrbitCompletion p}
    (h : ∀ x, L (toOrbitCompletion p C hC x) = R (toOrbitCompletion p C hC x)) : L = R := by
  apply DFunLike.ext'
  apply Continuous.ext_on (denseRange_toOrbitCompletion p hC) L.continuous R.continuous
  rintro _ ⟨x, rfl⟩
  exact h x

/-- Each complex time operator is densely defined on the image of the original space. -/
private def timeOperatorOnOrbitCompletion (hS : S.IsComplexLinear) (hM : S.HasGrowthBound 0 M)
    (t : ℝ≥0) : OrbitCompletion (orbitSeminorm S hS hM) →L[ℂ]
      OrbitCompletion (orbitSeminorm S hS hM) :=
  operatorOnOrbitCompletion (orbitSeminorm S hS hM) (S.complexLinearOperator hS t) 1
    (fun x ↦ by
      change orbitRadius S (S.complexLinearOperator hS t x) ≤ 1 * orbitRadius S x
      rw [one_mul, S.complexLinearOperator_apply, ← S.realOperator_coe]
      exact (orbitRadius_realOperator x t t.2).le)

/-- The orbit seminorm is dominated by the uniform bound times the original norm. -/
private theorem orbitSeminorm_le (hS : S.IsComplexLinear) (hM : S.HasGrowthBound 0 M) (x : X) :
    orbitSeminorm S hS hM x ≤ M * ‖x‖ :=
  orbitRadius_le_norm hM x

/-- The completion time operators intertwine the original action. -/
private theorem timeOperatorOnOrbitCompletion_apply (hS : S.IsComplexLinear)
    (hM : S.HasGrowthBound 0 M) (t : ℝ≥0) (x : X) :
    let p := orbitSeminorm S hS hM
    let J := toOrbitCompletion p M (orbitSeminorm_le hS hM)
    timeOperatorOnOrbitCompletion hS hM t (J x) = J (S t x) :=
by
  dsimp only
  rw [timeOperatorOnOrbitCompletion, operatorOnOrbitCompletion_apply, S.complexLinearOperator_apply]

/-- The completion time operators are isometries, since the seminorm is invariant under time. -/
private theorem norm_timeOperatorOnOrbitCompletion (hS : S.IsComplexLinear)
    (hM : S.HasGrowthBound 0 M) (t : ℝ≥0) (y : OrbitCompletion (orbitSeminorm S hS hM)) :
    ‖timeOperatorOnOrbitCompletion hS hM t y‖ = ‖y‖ := by
  let p := orbitSeminorm S hS hM
  let J := toOrbitCompletion p M (orbitSeminorm_le hS hM)
  let U := timeOperatorOnOrbitCompletion hS hM t
  have he : EqOn (fun y ↦ ‖U y‖) (fun y ↦ ‖y‖) (range J) := by
    rintro _ ⟨x, rfl⟩
    change ‖U (J x)‖ = ‖J x‖
    rw [show U (J x) = J (S t x) from timeOperatorOnOrbitCompletion_apply hS hM t x]
    dsimp only [J]
    rw [norm_toOrbitCompletion, norm_toOrbitCompletion, ← S.realOperator_coe]
    exact orbitRadius_realOperator x t t.2
  exact congrFun (Continuous.ext_on (denseRange_toOrbitCompletion p (orbitSeminorm_le hS hM))
    U.continuous.norm continuous_norm he) y

/-- Strong continuity on the dense image extends to all vectors using the isometry bound. -/
private theorem tendsto_timeOperatorOnOrbitCompletion_at_zero (hS : S.IsComplexLinear)
    (hM : S.HasGrowthBound 0 M) (y : OrbitCompletion (orbitSeminorm S hS hM)) :
    Tendsto (fun t : ℝ≥0 ↦ timeOperatorOnOrbitCompletion hS hM t y) (𝓝 0) (𝓝 y) := by
  let p := orbitSeminorm S hS hM
  let J := toOrbitCompletion p M (orbitSeminorm_le hS hM)
  let U := timeOperatorOnOrbitCompletion hS hM
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨x, hx⟩ := (denseRange_toOrbitCompletion p (orbitSeminorm_le hS hM)).exists_dist_lt
    y (show 0 < ε / 4 by positivity)
  have hc : Tendsto (fun t : ℝ≥0 ↦ U t (J x)) (𝓝 0) (𝓝 (J x)) := by
    refine ((J.continuous.tendsto x).comp (S.continuousAt_zero_tendsto x)).congr ?_
    exact fun t ↦ (timeOperatorOnOrbitCompletion_apply hS hM t x).symm
  filter_upwards [Metric.tendsto_nhds.mp hc (ε / 2) (half_pos hε)] with t ht
  have hdist : dist (U t y) (U t (J x)) = dist y (J x) := by
    rw [dist_eq_norm, ← map_sub, norm_timeOperatorOnOrbitCompletion, dist_eq_norm]
  exact (dist_triangle4 _ _ _ _).trans_lt (by rw [hdist, dist_comm (J x) y]; linarith)

/-- The time operators on the completion form a strongly continuous semigroup. -/
private def semigroupOnOrbitCompletion (hS : S.IsComplexLinear) (hM : S.HasGrowthBound 0 M) :
    StronglyContinuousSemigroup (OrbitCompletion (orbitSeminorm S hS hM)) := by
  let p := orbitSeminorm S hS hM
  let hC := orbitSeminorm_le hS hM
  let J := toOrbitCompletion p M hC
  let U := timeOperatorOnOrbitCompletion hS hM
  have h0 : U 0 = 1 := by
    apply orbitCompletion_ext p hC
    intro x
    rw [timeOperatorOnOrbitCompletion_apply hS hM, S.map_zero]
    rfl
  have hadd (s t : ℝ≥0) : U (s + t) = U s * U t := by
    apply orbitCompletion_ext p hC
    intro x
    change U (s + t) (J x) = U s (U t (J x))
    rw [timeOperatorOnOrbitCompletion_apply hS hM,
      timeOperatorOnOrbitCompletion_apply hS hM t,
      timeOperatorOnOrbitCompletion_apply hS hM s, S.map_add]
    rfl
  refine
    { toFun := fun t ↦ (U t).restrictScalars ℝ
      map_zero' := by rw [h0]; rfl
      map_add' := fun s t ↦ by rw [hadd]; rfl
      continuousAt_zero' := fun y ↦ ?_ }
  change Tendsto (fun t : ℝ≥0 ↦ U t y) (𝓝 0) (𝓝 (U 0 y))
  rw [h0, one_apply_eq_self]
  exact tendsto_timeOperatorOnOrbitCompletion_at_zero hS hM y

/-- The induced semigroup remains complex linear. -/
private theorem semigroupOnOrbitCompletion_isComplexLinear (hS : S.IsComplexLinear)
    (hM : S.HasGrowthBound 0 M) : (semigroupOnOrbitCompletion hS hM).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  exact fun t a y ↦ (timeOperatorOnOrbitCompletion hS hM t).map_smul a y

/-- The induced real-time maps have the same norms as the input vectors. -/
private theorem norm_realOperator_semigroupOnOrbitCompletion (hS : S.IsComplexLinear)
    (hM : S.HasGrowthBound 0 M) (t : ℝ) (y : OrbitCompletion (orbitSeminorm S hS hM)) :
    ‖(semigroupOnOrbitCompletion hS hM).realOperator t y‖ = ‖y‖ := by
  rw [(semigroupOnOrbitCompletion hS hM).realOperator_def t]
  exact norm_timeOperatorOnOrbitCompletion hS hM t.toNNReal y

/-- Real-time operators intertwine the canonical map to the orbit completion. -/
private theorem realOperator_semigroupOnOrbitCompletion_apply (hS : S.IsComplexLinear)
    (hM : S.HasGrowthBound 0 M) (t : ℝ) (x : X) :
    let p := orbitSeminorm S hS hM
    let J := toOrbitCompletion p M (orbitSeminorm_le hS hM)
    (semigroupOnOrbitCompletion hS hM).realOperator t (J x) = J (S.realOperator t x) := by
  dsimp only
  rw [StronglyContinuousSemigroup.realOperator_def, S.realOperator_def]
  exact timeOperatorOnOrbitCompletion_apply hS hM t.toNNReal x

/-- Differentiating the orbit intertwining relation gives generator intertwining. -/
private theorem complexGenerator_intertwines_orbitCompletion (hS : S.IsComplexLinear)
    (hM : S.HasGrowthBound 0 M) :
    let p := orbitSeminorm S hS hM
    let J := toOrbitCompletion p M (orbitSeminorm_le hS hM)
    let U := semigroupOnOrbitCompletion hS hM
    (S.complexGenerator hS).Intertwines
      (U.complexGenerator (semigroupOnOrbitCompletion_isComplexLinear hS hM)) J := by
  let p := orbitSeminorm S hS hM
  let J := toOrbitCompletion p M (orbitSeminorm_le hS hM)
  let U := semigroupOnOrbitCompletion hS hM
  let hU := semigroupOnOrbitCompletion_isComplexLinear hS hM
  let A := S.complexGenerator hS
  let B := U.complexGenerator hU
  have h (x : A.domain) : ∃ hy : J (x : X) ∈ B.domain,
      B ⟨J (x : X), hy⟩ = J (A x) := by
    have hx : (x : X) ∈ S.domain := by
      rw [← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS]
      exact x.property
    have hO : HasDerivWithinAt (fun t : ℝ ↦ S.realOperator t (x : X)) (A x) (Ici 0) 0 := by
      dsimp only [A]
      rw [S.complexGenerator_apply hS]
      exact S.realOperator_hasDerivWithinAt_zero ⟨x, hx⟩
    have hJ : HasDerivWithinAt (fun t : ℝ ↦ J (S.realOperator t (x : X))) (J (A x)) (Ici 0) 0 :=
      (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hO
    have hUJ : HasDerivWithinAt (fun t : ℝ ↦ U.realOperator t (J (x : X))) (J (A x)) (Ici 0) 0 :=
      hJ.congr (fun t _ ↦ realOperator_semigroupOnOrbitCompletion_apply hS hM t x) (by
        exact realOperator_semigroupOnOrbitCompletion_apply hS hM 0 x)
    obtain ⟨hy, hgen⟩ := (U.realOperator_hasDerivWithinAt_zero_iff _ _).mp hUJ
    have hy' : J (x : X) ∈ B.domain := by
      dsimp only [B]
      rw [U.complexGenerator_domain hU, U.mem_complexDomain_iff hU]
      exact hy
    refine ⟨hy', ?_⟩
    dsimp only [B]
    rw [U.complexGenerator_apply hU]
    exact hgen
  exact ⟨fun x ↦ (h x).choose, fun x ↦ (h x).choose_spec.symm⟩

/-- A time operator commutes with the resolvent since it intertwines the generator. -/
private theorem resolvent_complexGenerator_commute_realOperator (hS : S.IsComplexLinear) {z : ℂ}
    (hz : z ∈ (S.complexGenerator hS).resolventSet) (t : ℝ) (x : X) :
    S.realOperator t ((S.complexGenerator hS).resolvent z x) =
      (S.complexGenerator hS).resolvent z (S.realOperator t x) := by
  let L := S.complexLinearOperator hS t.toNNReal
  have hcomm (s : ℝ≥0) (y : X) : S s (L y) = L (S s y) := by
    dsimp only [L]
    simp only [S.complexLinearOperator_apply]
    calc
      S s (S t.toNNReal y) = S (s + t.toNNReal) y := DFunLike.congr_fun (S.map_add _ _).symm y
      _ = S (t.toNNReal + s) y := by rw [add_comm]
      _ = S t.toNNReal (S s y) := DFunLike.congr_fun (S.map_add _ _) y
  have h (x : (S.complexGenerator hS).domain) := S.complexGenerator_commute hS L hcomm x
  have hR := (LinearPMap.intertwines_iff_comp_resolvent_eq hz hz).mp
    ⟨fun x ↦ (h x).choose, fun x ↦ (h x).choose_spec.symm⟩
  simpa only [ContinuousLinearMap.comp_apply, L, S.complexLinearOperator_apply, S.realOperator_def] using
    DFunLike.congr_fun hR x

/-- The resolvent on the original space acts on the orbit completion. -/
private def resolventOperatorOnOrbitCompletion (hS : S.IsComplexLinear) (hM : S.HasGrowthBound 0 M)
    {z : ℂ} (hz : z ∈ (S.complexGenerator hS).resolventSet) :
    OrbitCompletion (orbitSeminorm S hS hM) →L[ℂ] OrbitCompletion (orbitSeminorm S hS hM) :=
  operatorOnOrbitCompletion (orbitSeminorm S hS hM) ((S.complexGenerator hS).resolvent z)
    ‖(S.complexGenerator hS).resolvent z‖
    (orbitRadius_apply_le hM _ (fun t _ x ↦ resolvent_complexGenerator_commute_realOperator hS hz t x))

/-- The extended resolvent agrees with the original resolvent on the dense image. -/
private theorem resolventOperatorOnOrbitCompletion_apply (hS : S.IsComplexLinear)
    (hM : S.HasGrowthBound 0 M) {z : ℂ} (hz : z ∈ (S.complexGenerator hS).resolventSet) (x : X) :
    let J := toOrbitCompletion (orbitSeminorm S hS hM) M (orbitSeminorm_le hS hM)
    resolventOperatorOnOrbitCompletion hS hM hz (J x) = J ((S.complexGenerator hS).resolvent z x) :=
  operatorOnOrbitCompletion_apply _ _ _ _ _

/-- The orbit completion has isometric time maps and hence a uniform growth bound of one. -/
private theorem semigroupOnOrbitCompletion_hasGrowthBound (hS : S.IsComplexLinear)
    (hM : S.HasGrowthBound 0 M) : (semigroupOnOrbitCompletion hS hM).HasGrowthBound 0 1 :=
  (semigroupOnOrbitCompletion hS hM).hasGrowthBound_of_bound le_rfl (fun t _ ↦ by
    rw [zero_mul, Real.exp_zero, mul_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [norm_realOperator_semigroupOnOrbitCompletion hS hM, one_mul])

/-- The generator on the orbit completion has spectrum contained in the original spectrum.
Transfer the inverse of the bounded resolvent perturbation through the dense intertwiner. -/
private theorem spectrum_complexGenerator_orbitCompletion_subset [CompleteSpace X]
    (hS : S.IsComplexLinear) (hM : S.HasGrowthBound 0 M) :
    let U := semigroupOnOrbitCompletion hS hM
    (U.complexGenerator (semigroupOnOrbitCompletion_isComplexLinear hS hM)).spectrum ⊆
      (S.complexGenerator hS).spectrum := by
  let p := orbitSeminorm S hS hM
  let J := toOrbitCompletion p M (orbitSeminorm_le hS hM)
  let U := semigroupOnOrbitCompletion hS hM
  let hU := semigroupOnOrbitCompletion_isComplexLinear hS hM
  let A := S.complexGenerator hS
  let B := U.complexGenerator hU
  let w : ℂ := 1
  have hw : 0 < w.re := by simp [w]
  have hwA : w ∈ A.resolventSet := S.mem_resolventSet_complexGenerator hS hM hw
  have hwB : w ∈ B.resolventSet :=
    U.mem_resolventSet_complexGenerator hU (semigroupOnOrbitCompletion_hasGrowthBound hS hM) hw
  have hAB : A.Intertwines B J := complexGenerator_intertwines_orbitCompletion hS hM
  have hR (x : X) : B.resolvent w (J x) = J (A.resolvent w x) := by
    have h := (LinearPMap.intertwines_iff_comp_resolvent_eq hwA hwB).mp hAB
    exact (DFunLike.congr_fun h x).symm
  change B.spectrum ⊆ A.spectrum
  intro z hz
  apply (LinearPMap.mem_spectrum_iff A z).mpr
  intro hzA
  have hzB : z ∈ B.resolventSet := by
    apply (TauCeti.LinearPMap.mem_resolventSet_iff_isUnit_one_sub_smul_resolvent hwB).mpr
    let L := 1 - (w - z) • B.resolvent w
    let R := 1 + (w - z) • resolventOperatorOnOrbitCompletion hS hM hzA
    have hL (x : X) : L (J x) = J ((1 - (w - z) • A.resolvent w) x) := by
      simp only [L, sub_apply, smul_apply, one_apply_eq_self, hR, map_sub, map_smul]
    have hR' (x : X) : R (J x) = J ((1 + (w - z) • A.resolvent z) x) := by
      have hRJ : resolventOperatorOnOrbitCompletion hS hM hzA (J x) = J (A.resolvent z x) :=
        resolventOperatorOnOrbitCompletion_apply hS hM hzA x
      simp only [R, add_apply, smul_apply, one_apply_eq_self, hRJ, map_add, map_smul]
    have hunit := (TauCeti.LinearPMap.mem_resolventSet_iff_isUnit_one_sub_smul_resolvent hwA).mp hzA
    have hleft := Ring.mul_inverse_cancel _ hunit
    have hright := Ring.inverse_mul_cancel _ hunit
    rw [TauCeti.LinearPMap.inverse_one_sub_smul_resolvent hwA hzA] at hleft hright
    refine isUnit_iff_exists.mpr ⟨R, ?_, ?_⟩
    · change L * R = 1
      apply orbitCompletion_ext p (orbitSeminorm_le hS hM)
      intro x
      change L (R (J x)) = J x
      rw [hR', hL, ← mul_apply_eq_comp, hleft, one_apply_eq_self]
    · change R * L = 1
      apply orbitCompletion_ext p (orbitSeminorm_le hS hM)
      intro x
      change R (L (J x)) = J x
      rw [hL, hR', ← mul_apply_eq_comp, hright, one_apply_eq_self]
  exact (LinearPMap.mem_spectrum_iff B z).mp hz hzB

/-- A dense shifted generator range remains dense on the orbit completion. -/
private theorem dense_range_complexGenerator_orbitCompletion (hS : S.IsComplexLinear)
    (hM : S.HasGrowthBound 0 M) (z : ℂ)
    (h : Dense (range fun x : (S.complexGenerator hS).domain ↦
      z • (x : X) - S.complexGenerator hS x)) :
    let U := semigroupOnOrbitCompletion hS hM
    let B := U.complexGenerator (semigroupOnOrbitCompletion_isComplexLinear hS hM)
    Dense (range fun y : B.domain ↦ z • (y : OrbitCompletion (orbitSeminorm S hS hM)) - B y) := by
  let p := orbitSeminorm S hS hM
  let J := toOrbitCompletion p M (orbitSeminorm_le hS hM)
  let A := S.complexGenerator hS
  let B := (semigroupOnOrbitCompletion hS hM).complexGenerator
    (semigroupOnOrbitCompletion_isComplexLinear hS hM)
  have hAB : A.Intertwines B J := complexGenerator_intertwines_orbitCompletion hS hM
  change Dense (range fun y : B.domain ↦ z • (y : OrbitCompletion p) - B y)
  apply (denseRange_toOrbitCompletion p (orbitSeminorm_le hS hM)).dense_of_mapsTo J.continuous h
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨J (x : X), hAB.mem_domain x⟩, ?_⟩
  simpa only [map_sub, map_smul] using
    congrArg (fun y ↦ z • J (x : X) - y) (hAB.apply_eq x).symm

public section

/-- A bounded complex strongly continuous semigroup is strongly stable if its generator
spectrum meets the imaginary axis countably and all those shifts have dense range. The
orbit completion would otherwise provide a nonzero isometric semigroup with the same
two spectral properties. -/
theorem tendsto_orbit_atTop_zero_of_countable_axis_spectrum_of_denseRange [CompleteSpace X]
    (hS : S.IsComplexLinear) (hM : S.HasGrowthBound 0 M)
    (hc : ((S.complexGenerator hS).spectrum ∩ {z | z.re = 0}).Countable)
    (hd : ∀ z : ℂ, z.re = 0 → Dense (range fun x : (S.complexGenerator hS).domain ↦
      z • (x : X) - S.complexGenerator hS x)) (x : X) :
    Tendsto (fun t : ℝ≥0 ↦ S t x) atTop (𝓝 0) := by
  let p := orbitSeminorm S hS hM
  let U := semigroupOnOrbitCompletion hS hM
  let hU := semigroupOnOrbitCompletion_isComplexLinear hS hM
  let B := U.complexGenerator hU
  have hp : orbitRadius S x = 0 := by
    rcases subsingleton_or_nontrivial (OrbitCompletion p) with hY | hY
    · change p x = 0
      rw [← norm_toOrbitCompletion p (orbitSeminorm_le hS hM)]
      rw [Subsingleton.elim (toOrbitCompletion p M (orbitSeminorm_le hS hM) x) 0, norm_zero]
    · exfalso
      have hB : (B.spectrum ∩ {z | z.re = 0}).Countable := hc.mono
        (inter_subset_inter_left _ (spectrum_complexGenerator_orbitCompletion_subset hS hM))
      obtain ⟨z, hz, hnd⟩ := exists_not_dense_range_complexGenerator_of_isometric_countable hU
        (fun t _ y ↦ norm_realOperator_semigroupOnOrbitCompletion hS hM t y) hB
      exact hnd (dense_range_complexGenerator_orbitCompletion hS hM z (hd z hz))
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  exact ((tendsto_realOperator_zero_of_orbitRadius_eq_zero hM hp).comp hcoe).congr
    fun t ↦ DFunLike.congr_fun (S.realOperator_coe t) x

end

end Completion

end CKMA
