/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# The Bourgain–Brezis–Mironescu limit

The extended fractional Gagliardo energy and its asymptotic limit at order one, including
the endpoint `p = 1`. The constant is expressed using the moment of the Euclidean unit ball.

The proof uses TauCeti's whole-space Sobolev density, translation estimate and polar
integration. Mathlib's one-dimensional change of variables turns the rescaled
integral near the origin into an integral on a fixed unit interval.

## Main definitions

* `CKMA.fractionalPEnergy` is the extended Gagliardo energy.
* `CKMA.bbmConstant` is the unit-ball moment with radial normalization.

## Main result

* `CKMA.tendsto_fractionalPEnergy_bbm` proves the BBM limit (**26.42**).
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

/-- Fractional Gagliardo `p`-energy, allowing infinite values. -/
@[expose]
def fractionalPEnergy {d : ℕ} (s p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|u x - u y| ^ p) /
    ENNReal.ofReal (‖x - y‖ ^ ((d : ℝ) + s * p))

/-- Defining equation of `fractionalPEnergy`. -/
theorem fractionalPEnergy_def {d : ℕ} (s p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    fractionalPEnergy s p u = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|u x - u y| ^ p) /
      ENNReal.ofReal (‖x - y‖ ^ ((d : ℝ) + s * p)) := rfl

/-- The BBM constant written with a unit-ball moment rather than an ambiguously normalized
surface measure: radial integration gives `(d+p)/p` times this ball moment. -/
@[expose]
def bbmConstant {d : ℕ} (j : Fin d) (p : ℝ) : ℝ :=
  ((d : ℝ) + p) / p * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, |x j| ^ p

/-- Defining equation of `bbmConstant`. -/
theorem bbmConstant_def {d : ℕ} (j : Fin d) (p : ℝ) :
    bbmConstant j p =
      ((d : ℝ) + p) / p * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, |x j| ^ p := rfl

section DifferenceQuotient

open ContinuousLinearMap TauCeti

variable {d : ℕ} {P : ℝ≥0∞} [Fact (1 ≤ P)]

local notation "Space" => EuclideanSpace ℝ (Fin d)
local notation "vol" => (volume : Measure Space)
local notation "full" => (⊤ : Opens Space)
local notation "restricted" => Measure.restrict vol (full : Set Space)
local notation "Sobolev" => W1p vol full P
local notation "Values" => Lp ℝ P restricted
local notation "Test" => TestFunction full ℝ (⊤ : ℕ∞)

private lemma bbm_restrict_top : restricted = vol := by
  rw [Opens.coe_top, Measure.restrict_univ]

local instance : (restricted).IsAddHaarMeasure := by
  rw [bbm_restrict_top]
  infer_instance

/-- The directional difference quotient as a continuous linear map on the Sobolev space. -/
private def bbmDifferenceValueL (v : Space) (t : ℝ) : Sobolev →L[ℝ] Values :=
  t⁻¹ • ((Measure.translateLp restricted P (t • v)).toLinearIsometry.toContinuousLinearMap -
    ContinuousLinearMap.id ℝ Values) ∘L W1p.valueL

/-- The directional weak derivative as a continuous linear map on the Sobolev space. -/
private def bbmDirectionalDerivativeL (v : Space) : Sobolev →L[ℝ] Values :=
  (innerSL ℝ v).compLpL P restricted ∘L W1p.gradientL

private lemma bbmDifferenceValueL_ae (v : Space) (t : ℝ) (w : Sobolev) :
    bbmDifferenceValueL v t w =ᵐ[restricted]
      fun x ↦ t⁻¹ * (W1p.value w (x + t • v) - W1p.value w x) := by
  simp only [bbmDifferenceValueL, smul_apply, comp_apply, sub_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    id_apply, W1p.valueL_apply]
  filter_upwards [Lp.coeFn_smul t⁻¹ (Measure.translateLp restricted P (t • v) (W1p.value w) -
    W1p.value w),
    Lp.coeFn_sub (Measure.translateLp restricted P (t • v) (W1p.value w)) (W1p.value w),
    Measure.coeFn_translateLp (mu := restricted) (t • v) (W1p.value w)] with x h₁ h₂ h₃
  rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, Function.comp_apply, smul_eq_mul]

private lemma bbmDirectionalDerivativeL_ae (v : Space) (w : Sobolev) :
    bbmDirectionalDerivativeL v w =ᵐ[restricted] fun x ↦ ⟪v, W1p.gradient w x⟫_ℝ := by
  simpa only [bbmDirectionalDerivativeL, comp_apply, W1p.gradientL_apply, innerSL_apply_apply]
    using (innerSL ℝ v).coeFn_compLpL (W1p.gradient w)

/-- The bundled translation estimate holds uniformly in the step. -/
private lemma norm_bbmDifferenceValueL_le (hP : P ≠ ⊤) (v : Space) (t : ℝ) (w : Sobolev) :
    ‖bbmDifferenceValueL v t w‖ ≤ ‖v‖ * ‖w‖ := by
  let q := W1p.differenceQuotient (mu := vol) (V := full) (Omega := full) le_rfl v t
    (mapsTo_univ (· + t • v) _) w
  have hq : bbmDifferenceValueL v t w = W1p.value q :=
    Lp.ext ((bbmDifferenceValueL_ae v t w).trans
      (W1p.value_differenceQuotient_ae le_rfl v t (mapsTo_univ (· + t • v) _) w).symm)
  rw [hq]
  exact (W1p.norm_value_differenceQuotient_le hP v t w).trans
    (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le w) (norm_nonneg _))

private lemma norm_bbmDirectionalDerivativeL_le (v : Space) (w : Sobolev) :
    ‖bbmDirectionalDerivativeL v w‖ ≤ ‖v‖ * ‖w‖ := by
  rw [bbmDirectionalDerivativeL, comp_apply, W1p.gradientL_apply]
  calc
    _ ≤ ‖(innerSL ℝ v).compLpL P restricted‖ * ‖W1p.gradient w‖ := le_opNorm _ _
    _ ≤ ‖innerSL ℝ v‖ * ‖W1p.gradient w‖ :=
      mul_le_mul_of_nonneg_right (norm_compLpL_le _) (norm_nonneg _)
    _ ≤ _ := by
      rw [innerSL_apply_norm]
      exact mul_le_mul_of_nonneg_left (W1p.norm_gradient_le w) (norm_nonneg _)

/-- Test function derivatives and directional quotients are uniformly bounded. -/
private lemma exists_bbmTestDerivative_bound (v : Space) (φ : Test) :
    ∃ M : ℝ≥0, (∀ x : Space, ‖fderiv ℝ (φ : Space → ℝ) x‖ ≤ M) ∧
      ∀ (t : ℝ) (x : Space), ‖t⁻¹ * (φ (x + t • v) - φ x)‖ ≤ M * ‖v‖ := by
  let q := fun (t : ℝ) (x : Space) ↦ t⁻¹ * (φ (x + t • v) - φ x)
  have hφ : ContDiff ℝ 1 (φ : Space → ℝ) := φ.contDiff.of_le (by simp)
  have hfd := hφ.continuous_fderiv (by simp)
  have hd := hφ.differentiable (by simp)
  obtain ⟨B, hB⟩ := hfd.norm.bddAbove_range_of_hasCompactSupport
    ((φ.hasCompactSupport.fderiv ℝ).comp_left (g := norm) norm_zero)
  let M : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have hM (x : Space) : ‖fderiv ℝ (φ : Space → ℝ) x‖ ≤ M :=
    (hB ⟨x, rfl⟩).trans (le_max_left _ _)
  have hLip := lipschitzWith_of_nnNorm_fderiv_le hd hM
  have hq (t : ℝ) (x : Space) : ‖q t x‖ ≤ M * ‖v‖ := by
    by_cases ht : t = 0
    · subst t
      simp only [q, inv_zero, zero_mul, norm_zero]
      positivity
    dsimp only [q]
    rw [norm_mul, norm_inv, Real.norm_eq_abs]
    calc
      _ ≤ |t|⁻¹ * ((M : ℝ) * ‖(x + t • v) - x‖) :=
        mul_le_mul_of_nonneg_left (hLip.norm_sub_le _ _) (by positivity)
      _ = _ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        field_simp [abs_ne_zero.mpr ht]
  exact ⟨M, hM, hq⟩

omit [Fact (1 ≤ P)] in
/-- The test function quotient errors have a common compactly supported majorant. -/
private lemma exists_bbmTestDifference_majorant (v : Space) (φ : Test) :
    ∃ (b : Space → ℝ) (C : ℝ≥0), MemLp b P restricted ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ x ∂restricted,
        ‖t⁻¹ * (φ (x + t • v) - φ x) - fderiv ℝ (φ : Space → ℝ) x v‖ₑ ≤ C * ‖b x‖ₑ := by
  let q := fun (t : ℝ) (x : Space) ↦ t⁻¹ * (φ (x + t • v) - φ x)
  let g := fun x : Space ↦ fderiv ℝ (φ : Space → ℝ) x v
  let K := cthickening 1 (tsupport (φ : Space → ℝ))
  have hK : IsCompact K := φ.hasCompactSupport.cthickening
  obtain ⟨M, hM, hq⟩ := exists_bbmTestDerivative_bound v φ
  have hg (x : Space) : ‖g x‖ ≤ M * ‖v‖ :=
    ((fderiv ℝ (φ : Space → ℝ) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t • v‖ ≤ 1 := by
    have hh : Continuous (fun t : ℝ ↦ ‖t • v‖) := (continuous_id.smul continuous_const).norm
    have ht : Tendsto (fun t : ℝ ↦ ‖t • v‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hh.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (ht.eventually_lt_const zero_lt_one).mono fun _ ht ↦ ht.le
  let C : ℝ≥0 := 2 * M * ‖v‖₊
  have hdom : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ x ∂restricted,
      ‖q t x - g x‖ₑ ≤ C * ‖K.indicator (fun _ : Space ↦ (1 : ℝ)) x‖ₑ := by
    filter_upwards [hsmall] with t ht
    refine .of_forall fun x ↦ ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, eNorm_one, mul_one, ← ENNReal.ofReal_coe_nnreal, ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      refine (norm_sub_le _ _).trans ?_
      have h := add_le_add (hq t x) (hg x)
      dsimp only [C]
      push_cast
      linarith
    · have hx₀ : x ∉ tsupport (φ : Space → ℝ) :=
        fun h ↦ hx (self_subset_cthickening _ h)
      have hx₁ : x + t • v ∉ tsupport (φ : Space → ℝ) := by
        intro h
        refine hx (closedBall_subset_cthickening h _ (mem_closedBall.mpr ?_))
        rwa [dist_comm, dist_eq_norm, add_sub_cancel_left]
      simp [q, g, image_eq_zero_of_notMem_tsupport hx₀, image_eq_zero_of_notMem_tsupport hx₁,
        fderiv_of_notMem_tsupport ℝ hx₀]
  have hbound : MemLp (K.indicator (fun _ : Space ↦ (1 : ℝ))) P restricted := by
    apply memLp_indicator_const P hK.measurableSet.nullMeasurableSet (1 : ℝ)
    right
    rw [bbm_restrict_top]
    exact hK.measure_lt_top.ne
  exact ⟨_, C, hbound, hdom⟩

/-- For a smooth compactly supported function, its difference quotients converge in `Lp`. -/
private lemma tendsto_bbmDifferenceValueL_ofTestFunction (hP : P ≠ ⊤) (v : Space) (φ : Test) :
    Tendsto (fun t : ℝ ↦ bbmDifferenceValueL v t (W1p.ofTestFunctionₗ vol full P φ))
      (𝓝[>] 0) (𝓝 (bbmDirectionalDerivativeL v (W1p.ofTestFunctionₗ vol full P φ))) := by
  let q := fun (t : ℝ) (x : Space) ↦ t⁻¹ * (φ (x + t • v) - φ x)
  let g := fun x : Space ↦ fderiv ℝ (φ : Space → ℝ) x v
  obtain ⟨b, C, hb, hdom⟩ := exists_bbmTestDifference_majorant (P := P) v φ
  have hd := φ.contDiff.differentiable (by simp)
  have hpoint (x : Space) : Tendsto (fun t : ℝ ↦ q t x) (𝓝[>] 0) (𝓝 (g x)) := by
    have hlin : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hd' := (hd x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hlin (by simp only [zero_smul, add_zero])
    simpa only [q, g, Function.comp_apply, zero_smul, add_zero, zero_add, smul_eq_mul] using
      hd'.tendsto_slope_zero_right
  have hlim := tendsto_eLpNorm_sub_of_ae_tendsto hP (f := q) (g := g)
    (.of_forall fun t ↦ (by fun_prop : Continuous (q t)).aestronglyMeasurable)
    hb hdom (.of_forall hpoint)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine hlim.congr fun t ↦ eLpNorm_congr_ae ?_
  have hvalue : W1p.value (W1p.ofTestFunctionₗ vol full P φ) =ᵐ[restricted] φ :=
    W1p.value_ofTestFunctionₗ_ae φ
  have hshift := (measurePreserving_add_right restricted (t • v)).quasiMeasurePreserving
    |>.tendsto_ae.eventually hvalue
  have hgrad : W1p.gradient (W1p.ofTestFunctionₗ vol full P φ) =ᵐ[restricted]
      gradient (φ : Space → ℝ) := by
    exact (W1p.gradient_ofTestFunctionₗ_top_ae φ).filter_mono (ae_mono bbm_restrict_top.le)
  have h₁ : bbmDifferenceValueL v t (W1p.ofTestFunctionₗ vol full P φ) =ᵐ[restricted] q t := by
    filter_upwards [bbmDifferenceValueL_ae v t (W1p.ofTestFunctionₗ vol full P φ),
      hvalue, hshift] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  have h₂ : bbmDirectionalDerivativeL v (W1p.ofTestFunctionₗ vol full P φ) =ᵐ[restricted] g := by
    filter_upwards [bbmDirectionalDerivativeL_ae v (W1p.ofTestFunctionₗ vol full P φ),
      hgrad] with x h₁ h₂
    rw [h₁, h₂, real_inner_comm, inner_gradient_left]
  exact (h₁.sub h₂).symm

/-- Whole-space Sobolev directional difference quotients converge in `Lp`. -/
private lemma tendsto_bbmDifferenceValueL (hP : P ≠ ⊤) (v : Space) (w : Sobolev) :
    Tendsto (fun t : ℝ ↦ bbmDifferenceValueL v t w) (𝓝[>] 0)
      (𝓝 (bbmDirectionalDerivativeL v w)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (4 * (‖v‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdense : DenseRange (W1p.ofTestFunctionₗ vol full P : Test → Sobolev) :=
    W1p.denseRange_ofTestFunctionₗ_top hP
  obtain ⟨φ, hφ⟩ := Metric.denseRange_iff.mp hdense w δ hδ
  let z := W1p.ofTestFunctionₗ vol full P φ
  have hz : ‖w - z‖ < δ := by
    simpa only [dist_eq_norm, z] using hφ
  have hδ' : ‖v‖ * ‖w - z‖ < ε / 4 := by
    calc
      _ ≤ (‖v‖ + 1) * ‖w - z‖ := by gcongr; linarith
      _ < (‖v‖ + 1) * δ := mul_lt_mul_of_pos_left hz (by positivity)
      _ = _ := by dsimp only [δ]; field_simp
  have hlim := Metric.tendsto_nhds.mp (tendsto_bbmDifferenceValueL_ofTestFunction hP v φ)
    (ε / 2) (by positivity)
  filter_upwards [hlim] with t ht
  rw [dist_eq_norm] at ht ⊢
  have hL := (norm_bbmDifferenceValueL_le hP v t (w - z)).trans_lt hδ'
  have hR := (norm_bbmDirectionalDerivativeL_le v (w - z)).trans_lt hδ'
  rw [map_sub] at hL hR
  have he : bbmDifferenceValueL v t w - bbmDirectionalDerivativeL v w =
      (bbmDifferenceValueL v t w - bbmDifferenceValueL v t z) +
      (bbmDifferenceValueL v t z - bbmDirectionalDerivativeL v z) -
      (bbmDirectionalDerivativeL v w - bbmDirectionalDerivativeL v z) := by abel
  rw [he]
  exact (norm_sub_le _ _).trans_lt (by
    have hsum := norm_add_le (bbmDifferenceValueL v t w - bbmDifferenceValueL v t z)
      (bbmDifferenceValueL v t z - bbmDirectionalDerivativeL v z)
    linarith)

end DifferenceQuotient

section PolarCoordinates

open scoped Pointwise
open TauCeti

variable {d : ℕ}

local notation "Space" => EuclideanSpace ℝ (Fin d)
local notation "vol" => (volume : Measure Space)
local notation "Sphere" => sphere (0 : Space) 1
local notation "surface" => Measure.toSphere vol

/-- A coordinate has a continuous positive power of its absolute value. -/
private lemma continuous_bbmCoordinateMoment (j : Fin d) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun x : Space ↦ |x j| ^ p) :=
  ((PiLp.continuous_apply 2 _ j).abs).rpow_const (fun _ ↦ Or.inr hp)

/-- The spherical coordinate moment is the radial normalization of the volume moment. -/
private lemma bbmSphereCoordinateMoment_eq (j : Fin d) {p : ℝ} (hp : 1 ≤ p) :
    (∫ θ : Sphere, |(θ : Space) j| ^ p ∂surface) = p * bbmConstant j p := by
  let : Nonempty (Fin d) := ⟨j⟩
  have hd : 0 < d := j.isLt.pos
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hdim : (↑(d - 1) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_of_lt hd), Nat.cast_one]
  have hint : IntegrableOn (fun x : Space ↦ |x j| ^ p) (ball 0 1) vol :=
    ((continuous_bbmCoordinateMoment j hp₀.le).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Space) 1)).mono_set ball_subset_closedBall
  have hi := setIntegral_ball_zero_eq_integral_Ioo hint
  rw [finrank_euclideanSpace_fin] at hi
  let M := ∫ θ : Sphere, |(θ : Space) j| ^ p ∂surface
  have hradial :
      (∫ r in Ioo (0 : ℝ) 1, r ^ (d - 1) • ∫ θ : Sphere, |(r • (θ : Space)) j| ^ p ∂surface) =
        (∫ r in Ioo (0 : ℝ) 1, r ^ ((d : ℝ) + p - 1)) * M := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr₀ : 0 < r := hr.1
    have he (θ : Sphere) : |(r • (θ : Space)) j| ^ p = r ^ p * |(θ : Space) j| ^ p := by
      change |r * (θ : Space) j| ^ p = _
      rw [abs_mul, abs_of_nonneg hr₀.le, Real.mul_rpow hr₀.le (abs_nonneg _)]
    simp_rw [he, integral_const_mul, smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast,
      ← Real.rpow_add hr₀, hdim, show (d : ℝ) - 1 + p = (d : ℝ) + p - 1 by ring]
    rfl
  have hpow : -1 < (d : ℝ) + p - 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hrd : (∫ r in Ioo (0 : ℝ) 1, r ^ ((d : ℝ) + p - 1)) = (↑d + p)⁻¹ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl hpow), sub_add_cancel,
      Real.one_rpow, Real.zero_rpow (by positivity : (d : ℝ) + p ≠ 0), sub_zero, one_div]
  rw [hradial, hrd] at hi
  rw [bbmConstant_def, hi]
  change M = p * (((d : ℝ) + p) / p * (((d : ℝ) + p)⁻¹ * M))
  field_simp

/-- Rotational invariance expresses the directional spherical moment using a fixed coordinate. -/
private lemma lintegral_bbmSphere_inner_eq (j : Fin d) {p : ℝ} (hp : 1 ≤ p) (v : Space) :
    (∫⁻ θ : Sphere, ENNReal.ofReal (|⟪v, (θ : Space)⟫_ℝ| ^ p) ∂surface) =
      ENNReal.ofReal (p * bbmConstant j p) * ENNReal.ofReal (‖v‖ ^ p) := by
  let w := ‖v‖ • EuclideanSpace.single j (1 : ℝ)
  let e := (ℝ ∙ (v - w))ᗮ.reflection
  have hw : ‖v‖ = ‖w‖ := by simp [w, norm_smul]
  have hev : e v = w := Submodule.reflection_sub hw
  have heθ (x : Space) (hx : x ∈ Sphere) : e x ∈ Sphere := by
    rwa [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, ← mem_sphere_zero_iff_norm]
  let eS : Sphere → Sphere := Subtype.map e heθ
  have hmap : Measure.map eS surface = surface := by
    rw [LinearIsometryEquiv.map_toSphere e vol, e.measurePreserving.map_eq]
  have hme : Measurable eS := e.continuous.measurable.subtype_map _
  let f := fun θ : Sphere ↦ ENNReal.ofReal (|(θ : Space) j| ^ p)
  have hf : Measurable f :=
    (continuous_bbmCoordinateMoment j (zero_le_one.trans hp)).measurable.comp
      measurable_subtype_coe |>.ennreal_ofReal
  have hL :
      (∫⁻ θ : Sphere, ENNReal.ofReal (|⟪v, (θ : Space)⟫_ℝ| ^ p) ∂surface) =
        ENNReal.ofReal (‖v‖ ^ p) * ∫⁻ θ : Sphere, f (eS θ) ∂surface := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun θ ↦ ?_
    have hi : ⟪v, (θ : Space)⟫_ℝ = ‖v‖ * ((eS θ : Sphere) : Space) j := by
      rw [← e.inner_map_map, hev]
      simp [w, eS, real_inner_smul_left, EuclideanSpace.inner_single_left]
    dsimp only [f]
    rw [hi, abs_mul, abs_norm, Real.mul_rpow (norm_nonneg _) (abs_nonneg _),
      ENNReal.ofReal_mul (by positivity)]
  rw [hL, ← lintegral_map hf hme, hmap, mul_comm]
  have hcont : Continuous (fun θ : Sphere ↦ |(θ : Space) j| ^ p) :=
    (continuous_bbmCoordinateMoment j (zero_le_one.trans hp)).comp continuous_subtype_val
  have hInt := hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := surface)
  dsimp only [f]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall fun _ ↦ by positivity),
    bbmSphereCoordinateMoment_eq j hp]

end PolarCoordinates

section RadialLimit

/-- The power substitution turns the rescaled radial integral into an integral against
Lebesgue measure on the fixed interval `(0, 1)`. -/
private lemma bbm_integral_rpow_substitution (F : ℝ → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    (∫⁻ r in Ioo 0 1, ENNReal.ofReal (r ^ (a - 1)) * F r) =
      ENNReal.ofReal a⁻¹ * ∫⁻ t in Ioo 0 1, F (t ^ a⁻¹) := by
  let b := a⁻¹
  have hb : 0 < b := inv_pos.mpr ha
  have hab : b * a = 1 := inv_mul_cancel₀ ha.ne'
  have himage : (fun t : ℝ ↦ t ^ b) '' Ioo 0 1 = Ioo 0 1 := by
    ext r
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.rpow_pos_of_pos ht.1 _, Real.rpow_lt_one ht.1.le ht.2 hb⟩
    · intro hr
      refine ⟨r ^ a, ⟨Real.rpow_pos_of_pos hr.1 _, Real.rpow_lt_one hr.1.le hr.2 ha⟩, ?_⟩
      change (r ^ a) ^ b = r
      rw [← Real.rpow_mul hr.1.le, mul_comm a, hab, Real.rpow_one]
  have hinj : InjOn (fun t : ℝ ↦ t ^ b) (Ioo 0 1) := by
    intro t ht u hu htu
    have h := congrArg (fun r : ℝ ↦ r ^ a) htu
    simpa only [← Real.rpow_mul ht.1.le, ← Real.rpow_mul hu.1.le, hab, Real.rpow_one] using h
  have hd (t : ℝ) (ht : t ∈ Ioo 0 1) :
      HasDerivWithinAt (fun y : ℝ ↦ y ^ b) (b * t ^ (b - 1)) (Ioo 0 1) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).hasDerivWithinAt
  conv_lhs => rw [← himage]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hinj,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht₀ : 0 < t := ht.1
  have hsum : (b - 1) + b * (a - 1) = 0 := by linarith [hab]
  rw [abs_of_nonneg (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_assoc b, ← Real.rpow_mul ht₀.le, ← Real.rpow_add ht₀, hsum, Real.rpow_zero, mul_one]

/-- The rescaled near-zero radial integral tends to the directional limit divided by `p`. -/
private lemma tendsto_bbm_radial_small {F : ℝ → ℝ≥0∞} (hFm : Measurable F)
    {L M : ℝ≥0∞} (hM : M ≠ ⊤) (hFle : ∀ r : ℝ, F r ≤ M)
    (hFlim : Tendsto F (𝓝[>] 0) (𝓝 L)) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun s : ℝ ↦ ENNReal.ofReal (1 - s) *
      ∫⁻ r in Ioo 0 1, ENNReal.ofReal (r ^ (p * (1 - s) - 1)) * F r)
      (𝓝[<] 1) (𝓝 ((ENNReal.ofReal p)⁻¹ * L)) := by
  let a := fun s : ℝ ↦ p * (1 - s)
  have ha : Tendsto a (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [a, sub_self, mul_zero] using
        ((by fun_prop : Continuous a).tendsto 1).mono_left nhdsWithin_le_nhds
    · exact Filter.Eventually.mono self_mem_nhdsWithin fun _ hs ↦ mul_pos hp (sub_pos.mpr hs)
  have hr (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      Tendsto (fun s : ℝ ↦ t ^ (a s)⁻¹) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun s ↦ Real.rpow_pos_of_pos ht.1 _⟩
    exact (tendsto_rpow_atTop_of_base_lt_one t (by linarith [ht.1]) ht.2).comp
      (tendsto_inv_nhdsGT_zero.comp ha)
  let μ := (volume : Measure ℝ).restrict (Ioo 0 1)
  have hmass : μ univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  have hInt : Tendsto (fun s : ℝ ↦ ∫⁻ t, F (t ^ (a s)⁻¹) ∂μ) (𝓝[<] 1) (𝓝 L) := by
    have hlim := tendsto_lintegral_filter_of_dominated_convergence (μ := μ)
      (F := fun s t ↦ F (t ^ (a s)⁻¹)) (f := fun _ ↦ L)
      (fun _ ↦ M) (.of_forall fun s ↦ hFm.comp (measurable_id.pow_const _))
      (.of_forall fun s ↦ .of_forall fun t ↦ hFle _)
      (by rw [lintegral_const, hmass, mul_one]; exact hM)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht ↦ hFlim.comp (hr t ht)))
    simpa only [lintegral_const, hmass, mul_one] using hlim
  have hlim := ENNReal.Tendsto.const_mul hInt
    (a := (ENNReal.ofReal p)⁻¹) (.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp).ne'))
  refine hlim.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun s hs ↦ ?_)
  have hs₀ : 0 < 1 - s := sub_pos.mpr hs
  have has : 0 < a s := mul_pos hp hs₀
  have hc : ENNReal.ofReal (1 - s) * ENNReal.ofReal (a s)⁻¹ = (ENNReal.ofReal p)⁻¹ := by
    rw [← ENNReal.ofReal_mul hs₀.le, ← ENNReal.ofReal_inv_of_pos hp]
    congr 1
    dsimp only [a]
    field_simp
  change (ENNReal.ofReal p)⁻¹ * (∫⁻ t, F (t ^ (a s)⁻¹) ∂μ) =
    ENNReal.ofReal (1 - s) * ∫⁻ r in Ioo 0 1, ENNReal.ofReal (r ^ (a s - 1)) * F r
  rw [bbm_integral_rpow_substitution F has, ← mul_assoc, hc]

end RadialLimit

section Energies

open ContinuousLinearMap TauCeti

variable {d : ℕ}

local notation "Space" => EuclideanSpace ℝ (Fin d)
local notation "vol" => (volume : Measure Space)
local notation "Sphere" => sphere (0 : Space) 1
local notation "surface" => Measure.toSphere vol

/-- Gagliardo energy depends only on the almost-everywhere class of its argument. -/
private lemma fractionalPEnergy_congr_ae {u v : Space → ℝ} (h : u =ᵐ[vol] v) (s p : ℝ) :
    fractionalPEnergy s p u = fractionalPEnergy s p v := by
  rw [fractionalPEnergy_def, fractionalPEnergy_def]
  exact lintegral_congr_ae (h.mono fun x hx ↦ lintegral_congr_ae
    (h.mono fun y hy ↦ by simp only [hx, hy]))

/-- To the power `p`, the extended `Lᵖ` norm is the lower integral of the powered absolute value. -/
private lemma bbm_eLpNorm_rpow {p : ℝ} (hp : 0 < p) {u : Space → ℝ}
    (hu : AEStronglyMeasurable u vol) :
    eLpNorm u (ENNReal.ofReal p) vol ^ p = ∫⁻ x, ENNReal.ofReal (|u x| ^ p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hu, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  simp_rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

/-- Translation invariance of volume bounds all increment energies by the same `Lᵖ` norm. -/
private lemma bbm_increment_le {p : ℝ} (hp : 1 ≤ p) {u : Space → ℝ} (hmu : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) vol) (h : Space) :
    (∫⁻ x, ENNReal.ofReal (|u (x + h) - u x| ^ p)) ≤
      (2 * eLpNorm u (ENNReal.ofReal p) vol) ^ p := by
  let P := ENNReal.ofReal p
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hp₁ : 1 ≤ P := ENNReal.one_le_ofReal.mpr hp
  have hmeas : Measurable (fun x ↦ u (x + h) - u x) := by fun_prop
  rw [← bbm_eLpNorm_rpow hp₀ hmeas.aestronglyMeasurable]
  refine ENNReal.rpow_le_rpow ((eLpNorm_sub_le hp₁ (f := fun x ↦ u (x + h)) (g := u)).trans ?_)
    hp₀.le
  have he := eLpNorm_comp_measurePreserving (p := P) hu.aestronglyMeasurable
    (measurePreserving_add_right vol h)
  change eLpNorm (fun x ↦ u (x + h)) P vol = _ at he
  rw [he, two_mul]

/-- Small translation quotients of a Sobolev function have a uniform energy bound and
converge to its directional weak derivative. Large increments have a separate uniform bound. -/
private lemma exists_bbm_directional_bounds {p : ℝ} (hp : 1 ≤ p) {u : Space → ℝ}
    (hmu : Measurable u) (hu : MemLp u (ENNReal.ofReal p) vol)
    {U : Space → Space →L[ℝ] ℝ} (hU : MemLp U (ENNReal.ofReal p) vol)
    (hw : HasWeakFDerivOn vol ⊤ u U) :
    ∃ D A : ℝ≥0∞, D ≠ ⊤ ∧ A ≠ ⊤ ∧
      (∀ (v : Space) (r : ℝ), ‖v‖ = 1 →
        (∫⁻ x, ENNReal.ofReal (|r⁻¹ * (u (x + r • v) - u x)| ^ p)) ≤ D) ∧
      (∀ h : Space, (∫⁻ x, ENNReal.ofReal (|u (x + h) - u x| ^ p)) ≤ A) ∧
      (∀ v : Space, Tendsto (fun r : ℝ ↦
        ∫⁻ x, ENNReal.ofReal (|r⁻¹ * (u (x + r • v) - u x)| ^ p))
        (𝓝[>] 0) (𝓝 (∫⁻ x, ENNReal.ofReal (|U x v| ^ p)))) := by
  let P := ENNReal.ofReal p
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hp₁ : 1 ≤ P := ENNReal.one_le_ofReal.mpr hp
  let : Fact (1 ≤ P) := ⟨hp₁⟩
  obtain ⟨w, hv, hg⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    ((bbm_restrict_top.symm) ▸ hu) ((bbm_restrict_top.symm) ▸ hU) hw
  have hLp (f : Space → ℝ) :
      eLpNorm f P (Measure.restrict vol (↑(⊤ : Opens Space))) = eLpNorm f P vol := by
    rw [bbm_restrict_top]
  have hv := hv.filter_mono (ae_mono bbm_restrict_top.ge)
  have hg := hg.filter_mono (ae_mono bbm_restrict_top.ge)
  have hdiff (v : Space) (r : ℝ) :
      ‖bbmDifferenceValueL v r w‖ₑ ^ p =
        ∫⁻ x, ENNReal.ofReal (|r⁻¹ * (u (x + r • v) - u x)| ^ p) := by
    let q := fun x : Space ↦ r⁻¹ * (u (x + r • v) - u x)
    have hq : Measurable q := by dsimp only [q]; fun_prop
    have h := (bbmDifferenceValueL_ae v r w).filter_mono (ae_mono bbm_restrict_top.ge)
    have ht := (measurePreserving_add_right vol (r • v)).quasiMeasurePreserving.tendsto_ae
      |>.eventually hv
    have hAE : bbmDifferenceValueL v r w =ᵐ[vol] q := by
      filter_upwards [h, hv, ht] with x hx hx₁ hx₂
      rw [hx, hx₁, hx₂]
    rw [Lp.eNorm_def, hLp, eLpNorm_congr_ae hAE, bbm_eLpNorm_rpow hp₀
      hq.aestronglyMeasurable]
  have hgrad (v : Space) :
      ‖bbmDirectionalDerivativeL v w‖ₑ ^ p =
        ∫⁻ x, ENNReal.ofReal (|U x v| ^ p) := by
    have h := (bbmDirectionalDerivativeL_ae v w).filter_mono (ae_mono bbm_restrict_top.ge)
    have hAE : bbmDirectionalDerivativeL v w =ᵐ[vol] fun x ↦ U x v := by
      filter_upwards [h, hg] with x hx hy
      rw [hx, hy, real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rw [Lp.eNorm_def, hLp, eLpNorm_congr_ae hAE, bbm_eLpNorm_rpow hp₀
      (hU.aestronglyMeasurable.apply_continuousLinearMap v)]
  refine ⟨‖w‖ₑ ^ p, (2 * eLpNorm u P vol) ^ p,
    ENNReal.rpow_ne_top_of_nonneg hp₀.le (eNorm_ne_top : ‖w‖ₑ ≠ ⊤),
    ENNReal.rpow_ne_top_of_nonneg hp₀.le
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hu.eLpNorm_ne_top),
    ?_, ?_, ?_⟩
  · intro v r hv
    rw [← hdiff]
    refine ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.mpr ?_) hp₀.le
    simpa only [hv, one_mul] using norm_bbmDifferenceValueL_le ENNReal.ofReal_ne_top v r w
  · exact bbm_increment_le hp hmu hu
  · intro v
    simpa only [hdiff, hgrad] using
      (tendsto_bbmDifferenceValueL ENNReal.ofReal_ne_top v w).eNorm.ennrpow_const p

end Energies

section FractionalLimit

open TauCeti

variable {d : ℕ}

local notation "Space" => EuclideanSpace ℝ (Fin d)
local notation "vol" => (volume : Measure Space)
local notation "Sphere" => sphere (0 : Space) 1
local notation "surface" => Measure.toSphere vol

/-- The translation increment energy at a fixed displacement. -/
private def bbmIncrement (p : ℝ) (u : Space → ℝ) (h : Space) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (|u (x + h) - u x| ^ p)

private lemma measurable_bbmIncrement (p : ℝ) {u : Space → ℝ} (hu : Measurable u) :
    Measurable (bbmIncrement p u) := by
  have h : Measurable (fun z : Space × Space ↦ ENNReal.ofReal (|u (z.2 + z.1) - u z.2| ^ p)) := by
    fun_prop
  exact h.lintegral_prod_right'

/-- Average over directions of the difference quotient energy at step size `r`. -/
private def bbmDirectionalAverage (p : ℝ) (u : Space → ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ : Sphere, ∫⁻ x, ENNReal.ofReal (|r⁻¹ * (u (x + r • (θ : Space)) - u x)| ^ p) ∂vol ∂surface

private lemma measurable_bbmDirectionalEnergy (p : ℝ) {u : Space → ℝ} (hu : Measurable u) :
    Measurable (fun z : ℝ × Sphere ↦ ∫⁻ x,
      ENNReal.ofReal (|z.1⁻¹ * (u (x + z.1 • (z.2 : Space)) - u x)| ^ p)) := by
  have h : Measurable (fun z : (ℝ × Sphere) × Space ↦
      ENNReal.ofReal (|z.1.1⁻¹ * (u (z.2 + z.1.1 • (z.1.2 : Space)) - u z.2)| ^ p)) := by
    fun_prop
  exact h.lintegral_prod_right'

private lemma measurable_bbmDirectionalAverage (p : ℝ) {u : Space → ℝ} (hu : Measurable u) :
    Measurable (bbmDirectionalAverage p u) :=
  (measurable_bbmDirectionalEnergy p hu).lintegral_prod_right'

/-- Multiplication by the radial power recovers the increment from the quotient. -/
private lemma bbm_lintegral_increment_eq (p : ℝ) (u : Space → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫⁻ θ : Sphere, bbmIncrement p u (r • (θ : Space)) ∂surface) =
      ENNReal.ofReal (r ^ p) * bbmDirectionalAverage p u r := by
  rw [bbmDirectionalAverage, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ ↦ ?_
  rw [bbmIncrement, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  rw [abs_mul, abs_of_pos (inv_pos.mpr hr), Real.mul_rpow (inv_nonneg.mpr hr.le) (abs_nonneg _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← mul_assoc, ← Real.mul_rpow hr.le
      (inv_nonneg.mpr hr.le), mul_inv_cancel₀ hr.ne', Real.one_rpow, one_mul]

/-- The Gagliardo integral in polar coordinates centered at its first spatial variable. -/
private lemma fractionalPEnergy_eq_radial (j : Fin d) (s p : ℝ) {u : Space → ℝ}
    (hu : Measurable u) :
    fractionalPEnergy s p u = ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (-s * p - 1)) * ∫⁻ θ : Sphere,
      bbmIncrement p u (r • (θ : Space)) ∂surface := by
  let : Nonempty (Fin d) := ⟨j⟩
  have hdim : (↑(d - 1) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_of_lt j.isLt.pos), Nat.cast_one]
  let k := fun h : Space ↦ ENNReal.ofReal (‖h‖ ^ ((d : ℝ) + s * p))
  have hk : Measurable k := by dsimp only [k]; fun_prop
  have hfun : Measurable (Function.uncurry fun x h : Space ↦
      ENNReal.ofReal (|u (x + h) - u x| ^ p) / k h) := by fun_prop
  calc
    fractionalPEnergy s p u = ∫⁻ x, ∫⁻ h,
          ENNReal.ofReal (|u (x + h) - u x| ^ p) / k h := by
      rw [fractionalPEnergy_def]
      refine lintegral_congr fun x ↦ ?_
      rw [← lintegral_add_left_eq_self
        (fun y ↦ ENNReal.ofReal (|u x - u y| ^ p) / ENNReal.ofReal (‖x - y‖ ^ ((d : ℝ) + s * p))) x]
      refine lintegral_congr fun h ↦ ?_
      dsimp only [k]
      rw [abs_sub_comm (u x), norm_sub_rev x (x + h), add_sub_cancel_left]
    _ = ∫⁻ h, bbmIncrement p u h / k h := by
      rw [lintegral_lintegral_swap hfun.aemeasurable]
      refine lintegral_congr fun h ↦ ?_
      simp only [bbmIncrement, div_eq_mul_inv]
      exact lintegral_mul_const _ (by fun_prop)
    _ = ∫⁻ θ : Sphere, (∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (-s * p - 1)) * bbmIncrement p u (r • (θ : Space))) ∂surface := by
      have hquot : Measurable (fun h ↦ bbmIncrement p u h / k h) :=
        (measurable_bbmIncrement p hu).div hk
      rw [lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := vol) hquot,
        finrank_euclideanSpace_fin]
      refine lintegral_congr fun θ ↦ setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr₀ : 0 < r := hr
      have hnorm : ‖r • (θ : Space)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr₀.le, norm_eq_of_mem_sphere θ, mul_one]
      dsimp only [k]
      rw [hnorm, div_eq_mul_inv, mul_comm (a := bbmIncrement p u _), ← mul_assoc,
        ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr₀ _),
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, hdim,
        ← Real.rpow_neg hr₀.le, ← Real.rpow_add hr₀]
      ring_nf
    _ = _ := by
      have hmeas : Measurable (Function.uncurry fun (θ : Sphere) (r : ℝ) ↦
          ENNReal.ofReal (r ^ (-s * p - 1)) * bbmIncrement p u (r • (θ : Space))) := by
        have := measurable_bbmIncrement p hu
        fun_prop
      rw [lintegral_lintegral_swap hmeas.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The normalized tail of the radial integral tends to zero for bounded increments. -/
private lemma tendsto_bbm_radial_tail {T : ℝ → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hT : ∀ r, T r ≤ M) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun s : ℝ ↦ ENNReal.ofReal (1 - s) * ∫⁻ r in Ioi (1 : ℝ),
      ENNReal.ofReal (r ^ (-s * p - 1)) * T r) (𝓝[<] 1) (𝓝 0) := by
  let C := M * ENNReal.ofReal (2 / p)
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top
  have hlim : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (1 - s) * C) (𝓝[<] 1) (𝓝 0) := by
    have hcont : Continuous (fun s : ℝ ↦ ENNReal.ofReal (1 - s)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)
    have h₀ : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (1 - s)) (𝓝[<] 1) (𝓝 0) := by
      simpa only [sub_self, ENNReal.ofReal_zero] using
        (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const h₀ (.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ bot_le) ?_
  have hs₀ : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ), 1 / 2 < s :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [hs₀] with s hs
  gcongr
  calc
    (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (-s * p - 1)) * T r) ≤
        ∫⁻ r in Ioi (1 : ℝ), M * ENNReal.ofReal (r ^ (-s * p - 1)) :=
      lintegral_mono fun r ↦ by rw [mul_comm]; gcongr; exact hT r
    _ ≤ C := by
      rw [lintegral_const_mul' _ _ hM, lintegral_ofReal_rpow_Ioi_of_lt (by nlinarith) zero_lt_one,
        sub_add_cancel, Real.one_rpow]
      have hsp : 0 < s * p := mul_pos (by linarith) hp
      have he : (-1 : ℝ) / (-s * p) = (s * p)⁻¹ := by
        rw [neg_mul, div_neg, neg_div, neg_neg, one_div]
      rw [he]
      apply mul_le_mul_of_nonneg_left _ bot_le
      exact ENNReal.ofReal_le_ofReal (by
        rw [inv_eq_one_div, div_le_div_iff₀ hsp hp]
        nlinarith)

/-- The angular limit of the difference quotients is the Sobolev gradient energy,
with the exact spherical coordinate moment. -/
private lemma bbm_lintegral_directionalDerivative_eq (j : Fin d) {p : ℝ} (hp : 1 ≤ p)
    {U : Space → Space →L[ℝ] ℝ} (hU : Measurable U) :
    (∫⁻ θ : Sphere, ∫⁻ x, ENNReal.ofReal (|U x (θ : Space)| ^ p) ∂vol ∂surface) =
      ENNReal.ofReal (p * bbmConstant j p) * ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ p) := by
  have heval : Measurable (fun z : Sphere × Space ↦ U z.2 (z.1 : Space)) := by
    have hcont : Continuous (fun z : (Space →L[ℝ] ℝ) × Space ↦ z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hcont.measurable.comp ((hU.comp measurable_snd).prodMk
      (measurable_subtype_coe.comp measurable_fst))
  have heq : (Function.uncurry fun (θ : Sphere) (x : Space) ↦
      ENNReal.ofReal (|U x (θ : Space)| ^ p)) =
      fun z : Sphere × Space ↦ ENNReal.ofReal (‖U z.2 (z.1 : Space)‖ ^ p) := by
    funext ⟨θ, x⟩
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs]
  have h : Measurable (Function.uncurry fun (θ : Sphere) (x : Space) ↦
      ENNReal.ofReal (|U x (θ : Space)| ^ p)) :=
    heq.symm ▸ (heval.norm.pow_const p).ennreal_ofReal
  rw [lintegral_lintegral_swap h.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  let v := (InnerProductSpace.toDual ℝ Space).symm (U x)
  have hv (θ : Sphere) : U x (θ : Space) = ⟪v, (θ : Space)⟫_ℝ :=
    InnerProductSpace.toDual_symm_apply.symm
  simp only [hv]
  rw [lintegral_bbmSphere_inner_eq j hp, LinearIsometryEquiv.norm_map]

private lemma tendsto_fractionalPEnergy_bbm_of_measurable (j : Fin d) {p : ℝ} (hp : 1 ≤ p)
    {u : Space → ℝ} (hmu : Measurable u) (hu : MemLp u (ENNReal.ofReal p) vol)
    {U : Space → Space →L[ℝ] ℝ} (hmU : Measurable U) (hU : MemLp U (ENNReal.ofReal p) vol)
    (hw : HasWeakFDerivOn vol ⊤ u U) :
    Tendsto (fun s : ℝ ↦ ENNReal.ofReal (1 - s) * fractionalPEnergy s p u)
      (𝓝[<] 1) (𝓝 (ENNReal.ofReal (bbmConstant j p) * ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ p))) := by
  let L := ∫⁻ θ : Sphere, ∫⁻ x, ENNReal.ofReal (|U x (θ : Space)| ^ p) ∂vol ∂surface
  let F := bbmDirectionalAverage p u
  let T := fun r : ℝ ↦ ∫⁻ θ : Sphere, bbmIncrement p u (r • (θ : Space)) ∂surface
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨D, A, hD, hA, hq, hinc, hd⟩ := exists_bbm_directional_bounds hp hmu hu hU hw
  have hmass : surface univ ≠ ⊤ := measure_ne_top _ _
  have hF : ∀ r : ℝ, F r ≤ D * surface univ := fun r ↦ by
    rw [← lintegral_const]
    exact lintegral_mono fun θ ↦ hq θ r (norm_eq_of_mem_sphere θ)
  have hT : ∀ r : ℝ, T r ≤ A * surface univ := fun r ↦ by
    rw [← lintegral_const]
    exact lintegral_mono fun θ ↦ hinc (r • (θ : Space))
  have hFlim : Tendsto F (𝓝[>] 0) (𝓝 L) := by
    have hmeas (r : ℝ) : Measurable (fun θ : Sphere ↦
        ∫⁻ x, ENNReal.ofReal (|r⁻¹ * (u (x + r • (θ : Space)) - u x)| ^ p)) :=
      (measurable_bbmDirectionalEnergy p hmu).comp (measurable_const.prodMk measurable_id)
    exact tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ D) (.of_forall hmeas)
      (.of_forall fun r ↦ .of_forall fun θ ↦ hq θ r (norm_eq_of_mem_sphere θ))
      (by rw [lintegral_const]; exact ENNReal.mul_ne_top hD hmass) (.of_forall fun θ ↦ hd θ)
  have hsmall := tendsto_bbm_radial_small (measurable_bbmDirectionalAverage p hmu)
    (ENNReal.mul_ne_top hD hmass) hF hFlim hp₀
  have htail := tendsto_bbm_radial_tail (ENNReal.mul_ne_top hA hmass) hT hp₀
  have hlim := hsmall.add htail
  rw [add_zero] at hlim
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
    disjoint_left.mpr fun _ hr h ↦ hr.2.not_ge h
  have hcoeff : (ENNReal.ofReal p)⁻¹ * L =
      ENNReal.ofReal (bbmConstant j p) * ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ p) := by
    dsimp only [L]
    rw [bbm_lintegral_directionalDerivative_eq j hp hmU, ENNReal.ofReal_mul hp₀.le,
      ← mul_assoc, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top, one_mul]
  rw [← hcoeff]
  refine hlim.congr fun s ↦ ?_
  rw [fractionalPEnergy_eq_radial j s p hmu, ← Ioo_union_Ici_eq_Ioi zero_lt_one,
    lintegral_union measurableSet_Ici hdisj,
    ← setLIntegral_congr Ioi_ae_eq_Ici, mul_add]
  congr 1
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  rw [bbm_lintegral_increment_eq p u hr.1, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), ← Real.rpow_add hr.1]
  congr 3
  ring

end FractionalLimit

/-- **26.42**: the Bourgain–Brezis–Mironescu limit for real scalar weak Sobolev functions,
including `p=1`, with the exact Fourier-independent geometric normalization. -/
theorem tendsto_fractionalPEnergy_bbm {d : ℕ} (j : Fin d) {p : ℝ} (hp : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLp u (ENNReal.ofReal p) volume)
    {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hU : MemLp U (ENNReal.ofReal p) volume) (hw : TauCeti.HasWeakFDerivOn volume ⊤ u U) :
    Tendsto (fun s : ℝ ↦ ENNReal.ofReal (1 - s) * fractionalPEnergy s p u)
      (𝓝[<] 1) (𝓝 (ENNReal.ofReal (bbmConstant j p) *
        ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ p))) := by
  let v := hu.aestronglyMeasurable.mk u
  let V := hU.aestronglyMeasurable.mk U
  have hv : u =ᵐ[volume] v := hu.aestronglyMeasurable.ae_eq_mk
  have hV : U =ᵐ[volume] V := hU.aestronglyMeasurable.ae_eq_mk
  have hw' : TauCeti.HasWeakFDerivOn volume ⊤ v V :=
    (hw.congr_ae (ae_restrict_of_ae hv)).congr_ae_deriv (ae_restrict_of_ae hV)
  have h := tendsto_fractionalPEnergy_bbm_of_measurable j hp
    hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable (hu.ae_eq hv)
    hU.aestronglyMeasurable.stronglyMeasurable_mk.measurable (hU.ae_eq hV) hw'
  have he : (∫⁻ x, ENNReal.ofReal (‖V x‖ ^ p)) = ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ p) :=
    lintegral_congr_ae (hV.symm.mono fun _ hx ↦ by simp only [hx])
  rw [he] at h
  exact h.congr (fun s ↦ by rw [fractionalPEnergy_congr_ae hv s p])

end CKMA
