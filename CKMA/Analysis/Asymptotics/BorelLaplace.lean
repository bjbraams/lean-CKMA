/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Asymptotics.Expansions

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Directional Borel–Laplace summation

The Borel transform starts with the coefficient of the first power and divides by
factorials. An analytic continuation of exponential growth to a sector of opening `β` determines
the directional Laplace integral along its central ray, using the complex line element. Near the
origin this integral agrees, on each closed proper subsector of the sector of opening `π`, with
a sum holomorphic on a sufficiently small sector of any opening strictly between `π` and
`π + β`. The Gevrey-one remainder estimates are uniform on closed proper subsectors.

Sources: GAPS 50.45 and Loday-Richaud, *Divergent Series, Summability and Resurgence II*,
Proposition 5.3.7 and Definition 5.3.8 (pp. 152–154). The raywise decay domains in
Proposition 5.3.7 give fixed-radius sectors after a strict reduction of the opening.

## Main definitions

* `CKMA.borelTransformSeries`: formal Borel transform of a power series.
* `CKMA.directionalBorelLaplaceSum`: directional Laplace sum along a ray.
* `CKMA.HasSectorialGevreyOneExpansion`: uniform Gevrey-one asymptotic expansion on subsectors.
* `CKMA.HasBorelContinuation`: analytic continuation of the Borel transform with exponential growth.

## Main results

* `CKMA.HasBorelContinuation.eventually_eq_borelTransformSeries`: a Borel continuation agrees
  with the formal Borel transform near the origin.
* `CKMA.directionalBorelLaplaceSum_differentiableOn_of_growth`: absolute convergence and
  holomorphy where the real Laplace decay exceeds the growth rate.
* `CKMA.HasBorelContinuation.exists_norm_directionalBorelLaplaceSum_sub_le`: a uniform
  first-order remainder bound on closed proper subsectors of the central ray's half-plane.
* `CKMA.exists_borelLaplace_sum`: Borel–Laplace summation on sectors of opening between `π`
  and `π + β`.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Set Filter Topology
open scoped BigOperators

/-- The formal Borel transform as a scalar series, indexed from the coefficient of `z¹`. -/
@[expose]
def borelTransformSeries (a : ℕ → ℂ) (ξ : ℂ) : ℂ :=
  ∑' n : ℕ, a (n + 1) * ξ ^ n / (n.factorial : ℂ)

/-- The defining formula of `CKMA.borelTransformSeries`. -/
theorem borelTransformSeries_def (a : ℕ → ℂ) (ξ : ℂ) :
    borelTransformSeries a ξ = ∑' n : ℕ, a (n + 1) * ξ ^ n / (n.factorial : ℂ) :=
  rfl

/-- Directional Laplace summation along the ray of angle `θ`, with its complex line element. -/
@[expose]
def directionalBorelLaplaceSum (a₀ : ℂ) (b : ℂ → ℂ) (θ : ℝ) (z : ℂ) : ℂ :=
  a₀ + Complex.exp ((θ : ℂ) * Complex.I) *
    ∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-(Complex.exp ((θ : ℂ) * Complex.I) * t) / z) *
        b (Complex.exp ((θ : ℂ) * Complex.I) * t)

/-- The defining formula of `CKMA.directionalBorelLaplaceSum`. -/
theorem directionalBorelLaplaceSum_def (a₀ : ℂ) (b : ℂ → ℂ) (θ : ℝ) (z : ℂ) :
    directionalBorelLaplaceSum a₀ b θ z = a₀ + Complex.exp ((θ : ℂ) * Complex.I) *
      ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-(Complex.exp ((θ : ℂ) * Complex.I) * t) / z) *
          b (Complex.exp ((θ : ℂ) * Complex.I) * t) :=
  rfl

/-- Gevrey-one remainder estimates, uniform on every closed proper subsector. -/
@[expose]
def HasSectorialGevreyOneExpansion (f : ℂ → ℂ) (a : ℕ → ℂ) (θ ω : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η < ω → ∃ C A r : ℝ, 0 < C ∧ 0 < A ∧ 0 < r ∧
    ∀ (N : ℕ) (z : ℂ), z ∈ closedComplexSector θ η → ‖z‖ < r →
      ‖f z - ∑ n ∈ Finset.range N, a n * z ^ n‖ ≤
        C * A ^ N * (N.factorial : ℝ) * ‖z‖ ^ N

/-- The defining property of `CKMA.HasSectorialGevreyOneExpansion`. -/
theorem hasSectorialGevreyOneExpansion_iff {f : ℂ → ℂ} {a : ℕ → ℂ} {θ ω : ℝ} :
    HasSectorialGevreyOneExpansion f a θ ω ↔
      ∀ η : ℝ, 0 < η → η < ω → ∃ C A r : ℝ, 0 < C ∧ 0 < A ∧ 0 < r ∧
        ∀ (N : ℕ) (z : ℂ), z ∈ closedComplexSector θ η → ‖z‖ < r →
          ‖f z - ∑ n ∈ Finset.range N, a n * z ^ n‖ ≤
            C * A ^ N * (N.factorial : ℝ) * ‖z‖ ^ N :=
  Iff.rfl

/-- Analytic Borel continuation with exponential growth and the prescribed convergent germ. -/
@[expose]
def HasBorelContinuation (a : ℕ → ℂ) (b : ℂ → ℂ) (θ β : ℝ) : Prop :=
  (∃ r : ℝ, 0 < r ∧ DifferentiableOn ℂ b (complexSector θ β ∪ Metric.ball 0 r) ∧
    ∀ ξ : ℂ, ‖ξ‖ < r → HasSum (fun n : ℕ ↦ a (n + 1) * ξ ^ n / (n.factorial : ℂ)) (b ξ)) ∧
  ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ ξ ∈ complexSector θ β, ‖b ξ‖ ≤ C * Real.exp (A * ‖ξ‖)

/-- The defining property of `CKMA.HasBorelContinuation`. -/
theorem hasBorelContinuation_iff {a : ℕ → ℂ} {b : ℂ → ℂ} {θ β : ℝ} :
    HasBorelContinuation a b θ β ↔
      (∃ r : ℝ, 0 < r ∧ DifferentiableOn ℂ b (complexSector θ β ∪ Metric.ball 0 r) ∧
        ∀ ξ : ℂ, ‖ξ‖ < r →
          HasSum (fun n : ℕ ↦ a (n + 1) * ξ ^ n / (n.factorial : ℂ)) (b ξ)) ∧
      ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ ξ ∈ complexSector θ β, ‖b ξ‖ ≤ C * Real.exp (A * ‖ξ‖) :=
  Iff.rfl

/-- A Borel continuation agrees with the formal Borel transform near the origin. -/
theorem HasBorelContinuation.eventually_eq_borelTransformSeries {a : ℕ → ℂ} {b : ℂ → ℂ}
    {θ β : ℝ} (hb : HasBorelContinuation a b θ β) :
    ∀ᶠ ξ in 𝓝 0, b ξ = borelTransformSeries a ξ := by
  obtain ⟨⟨r, hr, -, hsum⟩, -⟩ := hb
  refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun ξ hξ ↦ (hsum ξ ?_).tsum_eq.symm⟩
  rwa [dist_zero_right] at hξ

/-! ### Directional convergence and holomorphy -/

private def rayLaplaceIntegrand (g : ℝ → ℂ) (w : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-w * (t : ℂ)) * g t

private lemma norm_rayLaplaceIntegrand_le {g : ℝ → ℂ} {A C : ℝ} {w : ℂ} {t : ℝ}
    (hg : ‖g t‖ ≤ C * Real.exp (A * t)) :
    ‖rayLaplaceIntegrand g w t‖ ≤ C * Real.exp ((A - w.re) * t) := by
  rw [rayLaplaceIntegrand, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc
    _ ≤ Real.exp (-w.re * t) * (C * Real.exp (A * t)) :=
      mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

private lemma integrableOn_rayLaplaceIntegrand {g : ℝ → ℂ} {A C : ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hGrowth : ∀ t > 0, ‖g t‖ ≤ C * Real.exp (A * t)) {w : ℂ} (hw : A < w.re) :
    IntegrableOn (rayLaplaceIntegrand g w) (Ioi 0) := by
  have hc : Continuous (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ))) := by fun_prop
  refine ((integrableOn_exp_mul_Ioi (sub_neg.mpr hw) 0).const_mul C).mono'
    (hc.aestronglyMeasurable.mul hg) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_rayLaplaceIntegrand_le (hGrowth t ht)

set_option maxHeartbeats 600000 in
private lemma hasDerivAt_integral_rayLaplaceIntegrand {g : ℝ → ℂ} {A C : ℝ}
    (hC : 0 ≤ C) (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hGrowth : ∀ t > 0, ‖g t‖ ≤ C * Real.exp (A * t)) {w : ℂ} (hw : A < w.re) :
    HasDerivAt (fun v : ℂ ↦ ∫ t in Ioi (0 : ℝ), rayLaplaceIntegrand g v t)
      (∫ t in Ioi (0 : ℝ), -(t : ℂ) * rayLaplaceIntegrand g w t) w := by
  let ε := (w.re - A) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let s : Set ℂ := {v | A + ε < v.re}
  have hs : s ∈ 𝓝 w := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (by change A + ε < w.re; dsimp [ε]; linarith)
  have hc (v : ℂ) : Continuous (fun t : ℝ ↦ Complex.exp (-v * (t : ℂ))) := by fun_prop
  have hm (v : ℂ) : AEStronglyMeasurable (rayLaplaceIntegrand g v)
      (volume.restrict (Ioi 0)) := (hc v).aestronglyMeasurable.mul hg
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v t ↦ rayLaplaceIntegrand g v t)
    (F' := fun v t ↦ -(t : ℂ) * rayLaplaceIntegrand g v t)
    (bound := fun t ↦ (C * (2 / ε)) * Real.exp (-(ε / 2) * t))
    hs (Filter.Eventually.of_forall hm) (integrableOn_rayLaplaceIntegrand hg hGrowth hw)
    (Complex.continuous_ofReal.neg.aestronglyMeasurable.mul (hm w)) ?_ ?_ ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    intro v hv
    have hv' : A + ε < v.re := hv
    have hEx : Real.exp ((A - v.re) * t) ≤ Real.exp (-ε * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht0.le)
    have hT : t ≤ (2 / ε) * Real.exp (ε / 2 * t) := by
      calc
        _ = (2 / ε) * (ε / 2 * t) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (ε / 2 * t)]) (by positivity)
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    calc
      _ ≤ t * (C * Real.exp ((A - v.re) * t)) :=
        mul_le_mul_of_nonneg_left (norm_rayLaplaceIntegrand_le (hGrowth t ht)) ht0.le
      _ ≤ t * (C * Real.exp (-ε * t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEx hC) ht0.le
      _ ≤ ((2 / ε) * Real.exp (ε / 2 * t)) * (C * Real.exp (-ε * t)) :=
        mul_le_mul_of_nonneg_right hT (by positivity)
      _ = _ := by
        calc
          _ = C * (2 / ε) * (Real.exp (ε / 2 * t) * Real.exp (-ε * t)) := by ring
          _ = _ := by
            rw [← Real.exp_add]
            congr 2
            ring
  · exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos (half_pos hε)) 0).const_mul _
  · apply Filter.Eventually.of_forall
    intro t v hv
    have H := ((hasDerivAt_id v).mul_const (t : ℂ)).neg.cexp.mul_const (g t)
    have hreorder : Complex.exp (-(v * (t : ℂ))) * -((t : ℂ) * g t) =
        -((t : ℂ) * (Complex.exp (-(v * (t : ℂ))) * g t)) := by ring
    simpa only [rayLaplaceIntegrand, id_eq, Pi.neg_apply, neg_mul, one_mul, mul_assoc, hreorder]
      using H

/-- A directional Borel–Laplace integral converges absolutely and is holomorphic where the
real part of its Laplace parameter is greater than the exponential growth rate. -/
theorem directionalBorelLaplaceSum_differentiableOn_of_growth {a₀ : ℂ} {b : ℂ → ℂ}
    {θ A C : ℝ} (hC : 0 ≤ C)
    (hb : ContinuousOn (fun t : ℝ ↦ b (Complex.exp ((θ : ℂ) * Complex.I) * t)) (Ioi 0))
    (hGrowth : ∀ t : ℝ, 0 < t → ‖b (Complex.exp ((θ : ℂ) * Complex.I) * t)‖ ≤ C * Real.exp (A * t)) :
    DifferentiableOn ℂ (directionalBorelLaplaceSum a₀ b θ)
      {z : ℂ | z ≠ 0 ∧ A < (Complex.exp ((θ : ℂ) * Complex.I) / z).re} ∧
    ∀ z ≠ 0, A < (Complex.exp ((θ : ℂ) * Complex.I) / z).re →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(Complex.exp ((θ : ℂ) * Complex.I) * t) / z) *
        b (Complex.exp ((θ : ℂ) * Complex.I) * t)) (Ioi 0) := by
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  let g (t : ℝ) := b (u * t)
  have hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    hb.aestronglyMeasurable measurableSet_Ioi
  have hEq (z : ℂ) (t : ℝ) :
      Complex.exp (-(u * (t : ℂ)) / z) * g t = rayLaplaceIntegrand g (u / z) t := by
    unfold rayLaplaceIntegrand
    rw [show -(u * (t : ℂ)) / z = -(u / z) * (t : ℂ) by simp only [div_eq_mul_inv]; ring]
  constructor
  · intro z hz
    obtain ⟨hz0, hzA⟩ := hz
    have hL : DifferentiableAt ℂ (fun w : ℂ ↦ ∫ t in Ioi (0 : ℝ), rayLaplaceIntegrand g w t)
        (u / z) := (hasDerivAt_integral_rayLaplaceIntegrand hC hg hGrowth hzA).differentiableAt
    have hD : DifferentiableAt ℂ (fun z : ℂ ↦ u / z) z :=
      (differentiableAt_const (c := u)).div differentiableAt_id hz0
    have H := (differentiableAt_const (c := a₀)).add ((hL.comp z hD).const_mul u)
    apply DifferentiableAt.differentiableWithinAt
    convert H using 1
    funext w
    simp only [directionalBorelLaplaceSum, Function.comp_apply, Pi.add_apply, ← hEq, u, g]
  · intro z hz hzA
    change IntegrableOn (fun t : ℝ ↦ Complex.exp (-(u * (t : ℂ)) / z) * g t) (Ioi 0)
    simp_rw [hEq]
    exact integrableOn_rayLaplaceIntegrand hg hGrowth hzA

private lemma HasBorelContinuation.exists_ray_growth {a : ℕ → ℂ} {b : ℂ → ℂ}
    {θ β : ℝ} (hβ : 0 < β) (hb : HasBorelContinuation a b θ β) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ContinuousOn (fun t : ℝ ↦ b (Complex.exp ((θ : ℂ) * Complex.I) * t)) (Ioi 0) ∧
      ∀ t : ℝ, 0 < t → ‖b (Complex.exp ((θ : ℂ) * Complex.I) * t)‖ ≤ C * Real.exp (A * t) := by
  obtain ⟨⟨r, hr, hdiff, hsum⟩, C, A, hC, hA, hgrow⟩ := hb
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := by simp [u, Complex.norm_exp, Complex.mul_re]
  have hRay (t : ℝ) (ht : 0 < t) : u * t ∈ complexSector θ β := by
    apply mem_complexSector_iff.mpr
    refine ⟨mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr ht.ne'), ?_⟩
    have hcancel : Complex.exp (-(θ : ℂ) * Complex.I) * u = 1 := by
      dsimp only [u]
      rw [← Complex.exp_add, show -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by ring,
        Complex.exp_zero]
    rw [← mul_assoc, hcancel, one_mul, Complex.arg_ofReal_of_nonneg ht.le, abs_zero]
    positivity
  have hcont : ContinuousOn (fun t : ℝ ↦ b (u * t)) (Ioi 0) :=
    hdiff.continuousOn.comp (continuous_const.mul Complex.continuous_ofReal).continuousOn
      (fun t ht ↦ Or.inl (hRay t ht))
  have hGrowth (t : ℝ) (ht : 0 < t) : ‖b (u * t)‖ ≤ C * Real.exp (A * t) := by
    simpa only [norm_mul, hu, one_mul, Complex.norm_real, Real.norm_of_nonneg ht.le] using
      hgrow (u * t) (hRay t ht)
  exact ⟨C, A, hC, hA, hcont, hGrowth⟩

/-- The central ray of a Borel continuation defines a holomorphic directional Laplace sum on
the region of strict exponential decay. -/
theorem HasBorelContinuation.exists_differentiableOn_directionalBorelLaplaceSum
    {a : ℕ → ℂ} {b : ℂ → ℂ} {θ β : ℝ} (hβ : 0 < β) (hb : HasBorelContinuation a b θ β) :
    ∃ A : ℝ, 0 < A ∧ DifferentiableOn ℂ (directionalBorelLaplaceSum (a 0) b θ)
      {z : ℂ | z ≠ 0 ∧ A < (Complex.exp ((θ : ℂ) * Complex.I) / z).re} := by
  obtain ⟨C, A, hC, hA, hcont, hGrowth⟩ := hb.exists_ray_growth hβ
  exact ⟨A, hA, (directionalBorelLaplaceSum_differentiableOn_of_growth hC.le hcont hGrowth).1⟩

private lemma norm_directionalBorelLaplaceSum_sub_le_of_growth {a₀ : ℂ} {b : ℂ → ℂ}
    {θ A C : ℝ} {z : ℂ}
    (hb : ContinuousOn (fun t : ℝ ↦ b (Complex.exp ((θ : ℂ) * Complex.I) * t)) (Ioi 0))
    (hGrowth : ∀ t : ℝ, 0 < t →
      ‖b (Complex.exp ((θ : ℂ) * Complex.I) * t)‖ ≤ C * Real.exp (A * t))
    (hzA : A < (Complex.exp ((θ : ℂ) * Complex.I) / z).re) :
    ‖directionalBorelLaplaceSum a₀ b θ z - a₀‖ ≤
      C / ((Complex.exp ((θ : ℂ) * Complex.I) / z).re - A) := by
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  let g (t : ℝ) := b (u * t)
  let w := u / z
  have hu : ‖u‖ = 1 := by simp [u, Complex.norm_exp, Complex.mul_re]
  have hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    hb.aestronglyMeasurable measurableSet_Ioi
  have hEq (t : ℝ) :
      Complex.exp (-(u * (t : ℂ)) / z) * g t = rayLaplaceIntegrand g w t := by
    unfold rayLaplaceIntegrand
    rw [show -(u * (t : ℂ)) / z = -w * (t : ℂ) by simp only [w, div_eq_mul_inv]; ring]
  change ‖a₀ + u * (∫ t in Ioi (0 : ℝ), Complex.exp (-(u * (t : ℂ)) / z) * g t) - a₀‖ ≤
    C / (w.re - A)
  simp_rw [hEq]
  rw [add_sub_cancel_left, norm_mul, hu, one_mul]
  have hI : IntegrableOn (rayLaplaceIntegrand g w) (Ioi 0) :=
    integrableOn_rayLaplaceIntegrand hg hGrowth hzA
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), ‖rayLaplaceIntegrand g w t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), C * Real.exp ((A - w.re) * t) := by
      apply integral_mono_ae hI.norm ((integrableOn_exp_mul_Ioi (sub_neg.mpr hzA) 0).const_mul C)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact norm_rayLaplaceIntegrand_le (hGrowth t ht)
    _ = _ := by
      have hdecay : A - w.re < 0 := sub_neg.mpr hzA
      rw [integral_const_mul, integral_exp_mul_Ioi hdecay 0]
      simp only [mul_zero, Real.exp_zero]
      rw [show A - w.re = -(w.re - A) by ring, neg_div_neg_eq, one_div, div_eq_mul_inv]

private lemma cos_div_norm_le_re_directionalLaplaceParameter {θ η : ℝ} {z : ℂ}
    (hz : z ∈ closedComplexSector θ η) (hηπ : η < Real.pi) :
    Real.cos (η / 2) / ‖z‖ ≤ (Complex.exp ((θ : ℂ) * Complex.I) / z).re := by
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  let v := Complex.exp (-(θ : ℂ) * Complex.I) * z
  have hArg : |v.arg| ≤ η / 2 := hz.2
  have hCos : Real.cos (η / 2) ≤ Real.cos (v⁻¹).arg := by
    rw [← Real.cos_abs (v⁻¹).arg, Complex.abs_arg_inv]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hArg
  have hV : ‖v‖ = ‖z‖ := by
    simp [v, Complex.norm_exp, Complex.mul_re]
  have hInv : u / z = v⁻¹ := by
    dsimp [u, v]
    rw [neg_mul, Complex.exp_neg, mul_inv_rev, inv_inv, div_eq_mul_inv, mul_comm]
  change _ ≤ (u / z).re
  rw [hInv, ← Complex.norm_mul_cos_arg, norm_inv, hV, div_eq_mul_inv, mul_comm (Real.cos (η / 2))]
  exact mul_le_mul_of_nonneg_left hCos (by positivity)

/-- On closed proper subsectors of the central ray's half-plane, the directional Laplace sum
has a uniform first-order remainder bound at zero. -/
theorem HasBorelContinuation.exists_norm_directionalBorelLaplaceSum_sub_le
    {a : ℕ → ℂ} {b : ℂ → ℂ} {θ β : ℝ} (hβ : 0 < β) (hb : HasBorelContinuation a b θ β)
    {η : ℝ} (hη : 0 < η) (hηπ : η < Real.pi) :
    ∃ M r : ℝ, 0 < M ∧ 0 < r ∧ ∀ z ∈ closedComplexSector θ η, ‖z‖ < r →
      ‖directionalBorelLaplaceSum (a 0) b θ z - a 0‖ ≤ M * ‖z‖ := by
  obtain ⟨C, A, hC, hA, hcont, hGrowth⟩ := hb.exists_ray_growth hβ
  let c := Real.cos (η / 2)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  refine ⟨2 * C / c, c / (2 * A), by positivity, by positivity, ?_⟩
  intro z hz hsmall
  let w := Complex.exp ((θ : ℂ) * Complex.I) / z
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz.1
  have hRe : c / ‖z‖ ≤ w.re := cos_div_norm_le_re_directionalLaplaceParameter hz hηπ
  have hsmall' : (2 * A) * ‖z‖ < c := by
    have H := (lt_div_iff₀ (by positivity : 0 < 2 * A)).mp hsmall
    rwa [mul_comm] at H
  have hD : c / (2 * ‖z‖) ≤ w.re - A := by
    have H : A ≤ c / (2 * ‖z‖) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith
    have hCeq : c / ‖z‖ = 2 * (c / (2 * ‖z‖)) := by field_simp
    linarith
  have hw : A < w.re := by
    have HD : 0 < c / (2 * ‖z‖) := by positivity
    linarith
  refine (norm_directionalBorelLaplaceSum_sub_le_of_growth hcont hGrowth hw).trans ?_
  calc
    _ ≤ C / (c / (2 * ‖z‖)) := div_le_div_of_nonneg_left hC.le (by positivity) hD
    _ = _ := by field_simp

/-- **50.45**: for every `0 < β' < β`, a Borel continuation of opening `β` sums to a function
holomorphic in a sufficiently small sector of opening `π + β'`, with uniform Gevrey-one
remainders on its proper subsectors. On each closed proper subsector of the central sector of
opening `π`, the sum agrees near zero with the directional Laplace integral. The radius in
this agreement depends on the subsector through the strict Laplace decay condition. -/
theorem exists_borelLaplace_sum (a : ℕ → ℂ) (b : ℂ → ℂ) (θ : ℝ) {β : ℝ}
    (hβ : 0 < β) (hβπ : β < Real.pi) (hb : HasBorelContinuation a b θ β) :
    ∀ β' : ℝ, 0 < β' → β' < β →
      ∃ (f : ℂ → ℂ) (r : ℝ), 0 < r ∧
        DifferentiableOn ℂ f (complexSector θ (Real.pi + β') ∩ Metric.ball 0 r) ∧
        HasSectorialGevreyOneExpansion f a θ (Real.pi + β') ∧
        ∀ η : ℝ, 0 < η → η < Real.pi → ∃ r' : ℝ, 0 < r' ∧
          ∀ z ∈ closedComplexSector θ η, ‖z‖ < r' →
            f z = directionalBorelLaplaceSum (a 0) b θ z := by
  sorry

end CKMA
