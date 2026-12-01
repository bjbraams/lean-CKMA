/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Semigroup.Sectorial.AnalyticToSectorial
public import CKMA.Analysis.Semigroup.Sectorial.SectorialToAnalytic
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Resolvent.Complex
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Intertwining
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# Sectorial operators, fractional powers and spectral mapping

Closed densely defined sectorial operators and bounded holomorphic semigroup extensions,
with the sign convention that `-B` generates the semigroup. Balakrishnan integrals on
`D(B)` define fractional powers through graph closure. Eventual operator-norm continuity
gives spectral mapping after removing zero. Partial operators, generators and complex
resolvents reuse TauCeti. Integrability and closability of the Balakrishnan formula use
TauCeti's resolvent identities, analyticity and commutation, together with Mathlib's
improper-integral and linear-operator closure theory.
Sources: GAPS 24.20, 24.23 and 24.35.

## Main definitions

* `CKMA.operatorSector`, `CKMA.closedOperatorSector`: open punctured and closed sectors in `ℂ`.
* `CKMA.IsSectorialOperator`: sectoriality of a closed densely defined complex partial linear
  operator.
* `CKMA.HasBoundedAnalyticSemigroupExtension`: bounded holomorphic semigroup extension on a sector.
* `CKMA.balakrishnanIntegrand`, `CKMA.balakrishnanIntegral`: the Balakrishnan integrand and its
  normalized integral on the operator domain.
* `CKMA.IsEventuallyNormContinuousSemigroup`: operator-norm continuity after some time.

## Main results

* `CKMA.exists_isSectorialOperator_iff_exists_hasBoundedAnalyticSemigroupExtension`: equivalence
  between bounded holomorphic semigroup generation and sectoriality of the negative generator
  (**24.20**).
* `CKMA.IsSectorialOperator.integrableOn_balakrishnanIntegrand_and_closable`: integrability of the
  Balakrishnan integrand and closability of the Balakrishnan fractional power (**24.23**).
* `CKMA.IsEventuallyNormContinuousSemigroup.spectrum_diff_zero_eq_image_exp`: spectral mapping
  theorem away from zero for eventually norm-continuous semigroups (**24.35**).
* `CKMA.spectrum_diff_zero_eq_image_exp_of_differentiableOn`: spectral mapping for
  semigroups with holomorphic sectorial extensions.

## Implementation notes

The holomorphic extension in `CKMA.HasBoundedAnalyticSemigroupExtension` is an operator-valued map
`F : ℂ → X →L[ℂ] X`. The Balakrishnan integrand is written with the bounded resolvent
`(-t - B)⁻¹`, so that its definition needs no domain membership.

For spectral mapping, the bicommutant of the time operators is a commutative Banach
algebra with the same spectra as in the full operator algebra. Multiplication by a
generator resolvent gives a norm-differentiable family after the time of norm
continuity. Applying a character reduces the generator equation to a scalar
ordinary differential equation, which identifies both spectra through resolvent
spectral mapping.

The generation theorem constructs the extension by a logarithmic Dunford contour.
The converse uses the Laplace resolvent of a rotated semigroup to obtain the
sectorial resolvent bound.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Filter Topology TauCeti.Semigroups
open scoped NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **24.20**: the negative of a sectorial operator of angle below `π / 2` generates a bounded
analytic semigroup, and every such generator has this sectorial characterization. -/
theorem exists_isSectorialOperator_iff_exists_hasBoundedAnalyticSemigroupExtension
    (B : X →ₗ.[ℂ] X) :
    (∃ θ : ℝ, θ < Real.pi / 2 ∧ IsSectorialOperator B θ) ↔
      ∃ (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear),
        S.complexGenerator hS = -B ∧ ∃ θ : ℝ, HasBoundedAnalyticSemigroupExtension S hS θ := by
  constructor
  · rintro ⟨θ, hθ, hB⟩
    exact hB.exists_hasBoundedAnalyticSemigroupExtension hθ
  · rintro ⟨S, hS, hgen, θ, hθ⟩
    exact hθ.exists_isSectorialOperator hgen

/-- The Balakrishnan integrand `t ^ (α - 1) • (x + t R(-t, B) x)`, where
`R(-t, B) = (-t - B)⁻¹ = -(t + B)⁻¹`, so that it equals `t ^ (α - 1) • B (t + B)⁻¹ x`. -/
@[expose]
def balakrishnanIntegrand (B : X →ₗ.[ℂ] X) (α : ℝ) (x : X) (t : ℝ) : X :=
  t ^ (α - 1) • (x + (t : ℂ) • B.resolvent (-(t : ℂ)) x)

omit [CompleteSpace X] in
/-- Unfolding the Balakrishnan integrand. -/
theorem balakrishnanIntegrand_def (B : X →ₗ.[ℂ] X) (α : ℝ) (x : X) (t : ℝ) :
    balakrishnanIntegrand B α x t = t ^ (α - 1) • (x + (t : ℂ) • B.resolvent (-(t : ℂ)) x) :=
  rfl

/-- The Balakrishnan integral `(sin (π α) / π) ∫₀^∞ t ^ (α - 1) B (t + B)⁻¹ x dt`. -/
@[expose]
def balakrishnanIntegral (B : X →ₗ.[ℂ] X) (α : ℝ) (x : X) : X :=
  (Real.sin (Real.pi * α) / Real.pi) • ∫ t in Set.Ioi (0 : ℝ), balakrishnanIntegrand B α x t

omit [CompleteSpace X] in
/-- Unfolding the Balakrishnan integral. -/
theorem balakrishnanIntegral_def (B : X →ₗ.[ℂ] X) (α : ℝ) (x : X) :
    balakrishnanIntegral B α x = (Real.sin (Real.pi * α) / Real.pi) •
      ∫ t in Set.Ioi (0 : ℝ), balakrishnanIntegrand B α x t :=
  rfl

omit [CompleteSpace X] in
/-- The negative real ray lies in the resolvent set of a sectorial operator, with a
uniform bound on `t ‖R(-t, B)‖`. -/
private theorem exists_norm_resolvent_neg_le {B : X →ₗ.[ℂ] X} {θ : ℝ}
    (hB : IsSectorialOperator B θ) :
    ∃ M ≥ (0 : ℝ), ∀ t : ℝ, 0 < t →
      -(t : ℂ) ∈ B.resolventSet ∧ t * ‖B.resolvent (-(t : ℂ))‖ ≤ M := by
  obtain ⟨_, hθ, _, _, _, hresolvent⟩ := hB
  let φ := (θ + Real.pi) / 2
  have hφ : θ < φ := by dsimp only [φ]; linarith only [hθ]
  have hφ' : φ < Real.pi := by dsimp only [φ]; linarith only [hθ]
  obtain ⟨M, hM⟩ := hresolvent φ hφ hφ'
  have hneg (t : ℝ) (ht : 0 < t) : -(t : ℂ) ∉ closedOperatorSector φ := by
    simp only [mem_closedOperatorSector, neg_eq_zero, Complex.ofReal_eq_zero, ht.ne',
      false_or, ← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (neg_lt_zero.mpr ht),
      abs_of_pos Real.pi_pos, not_le, hφ']
  refine ⟨M, (norm_nonneg _).trans (hM _ (hneg 1 zero_lt_one)).2, fun t ht ↦ ?_⟩
  obtain ⟨hre, hbound⟩ := hM _ (hneg t ht)
  refine ⟨hre, ?_⟩
  simpa only [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using hbound

omit [CompleteSpace X] in
/-- A uniform bound on the scaled resolvent gives a bound at the origin for the
Balakrishnan integrand, after removing its power weight. -/
private theorem norm_add_smul_resolvent_neg_le {B : X →ₗ.[ℂ] X} {t M : ℝ}
    (ht : 0 < t) (hM : t * ‖B.resolvent (-(t : ℂ))‖ ≤ M) (x : X) :
    ‖x + (t : ℂ) • B.resolvent (-(t : ℂ)) x‖ ≤ (1 + M) * ‖x‖ := calc
  ‖x + (t : ℂ) • B.resolvent (-(t : ℂ)) x‖ ≤ ‖x‖ + t * ‖B.resolvent (-(t : ℂ)) x‖ := by
    simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using
      norm_add_le x ((t : ℂ) • B.resolvent (-(t : ℂ)) x)
  _ ≤ ‖x‖ + (t * ‖B.resolvent (-(t : ℂ))‖) * ‖x‖ := by
    rw [mul_assoc]
    gcongr
    exact (B.resolvent (-(t : ℂ))).le_opNorm x
  _ ≤ ‖x‖ + M * ‖x‖ := by gcongr
  _ = (1 + M) * ‖x‖ := by ring

omit [CompleteSpace X] in
/-- On the domain of the operator the unweighted integrand is `-R(-t, B) Bx`,
which gives its decay at infinity. -/
private theorem norm_add_smul_resolvent_neg_le_div {B : X →ₗ.[ℂ] X} {t M : ℝ}
    (ht : 0 < t) (hr : -(t : ℂ) ∈ B.resolventSet)
    (hM : t * ‖B.resolvent (-(t : ℂ))‖ ≤ M) (x : B.domain) :
    ‖(x : X) + (t : ℂ) • B.resolvent (-(t : ℂ)) x‖ ≤ M * ‖B x‖ / t := by
  let R := B.resolvent (-(t : ℂ))
  have he := LinearPMap.resolvent_smul_sub_apply hr x
  rw [map_sub, map_smul, neg_smul] at he
  have hsum : (x : X) + (t : ℂ) • R x = -R (B x) := calc
    (x : X) + (t : ℂ) • R x = -((t : ℂ) • R x) - R (B x) + (t : ℂ) • R x :=
      congrArg (· + (t : ℂ) • R x) he.symm
    _ = -R (B x) := by abel
  have hop : ‖R‖ ≤ M / t := (le_div_iff₀ ht).mpr (by simpa only [mul_comm])
  calc
    ‖(x : X) + (t : ℂ) • R x‖ = ‖R (B x)‖ := by rw [hsum, norm_neg]
    _ ≤ ‖R‖ * ‖B x‖ := R.le_opNorm _
    _ ≤ (M / t) * ‖B x‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
    _ = M * ‖B x‖ / t := by ring

/-- An integrable power weight for the Balakrishnan integrand, with the exponent reduced by one
on the tail beyond `1`. -/
private def balakrishnanPowerWeight (α : ℝ) (t : ℝ) : ℝ :=
  (Set.Ioc 0 1).indicator (fun t : ℝ ↦ t ^ (α - 1)) t +
    (Set.Ioi 1).indicator (fun t : ℝ ↦ t ^ (α - 2)) t

/-- Both pieces of the Balakrishnan power weight are integrable when `0 < α < 1`. -/
private theorem integrable_balakrishnanPowerWeight {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    Integrable (balakrishnanPowerWeight α) := by
  have hw₀ : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1)) (Set.Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)
      (a := 0) (b := 1)).1
  have hw₁ : IntegrableOn (fun t : ℝ ↦ t ^ (α - 2)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : α - 2 < -1) zero_lt_one
  exact (hw₀.integrable_indicator measurableSet_Ioc).add
    (hw₁.integrable_indicator measurableSet_Ioi)

/-- The Balakrishnan power weight is nonnegative on each piece. -/
private theorem balakrishnanPowerWeight_nonneg (α t : ℝ) : 0 ≤ balakrishnanPowerWeight α t :=
  add_nonneg ((Set.indicator_nonneg fun x (hx : x ∈ Set.Ioc (0 : ℝ) 1) ↦
    Real.rpow_nonneg hx.1.le (α - 1)) t)
    ((Set.indicator_nonneg fun x (hx : x ∈ Set.Ioi (1 : ℝ)) ↦
      Real.rpow_nonneg (zero_lt_one.trans hx).le (α - 2)) t)

omit [CompleteSpace X] in
/-- The power weight majorizes the integrand up to a constant times the graph norm of `x`. -/
private theorem norm_balakrishnanIntegrand_le {B : X →ₗ.[ℂ] X} {M α t : ℝ}
    (hM : 0 ≤ M) (ht : 0 < t) (hre : -(t : ℂ) ∈ B.resolventSet)
    (hbound : t * ‖B.resolvent (-(t : ℂ))‖ ≤ M) (x : B.domain) :
    ‖balakrishnanIntegrand B α x t‖ ≤
      (1 + M) * (‖(x : X)‖ + ‖B x‖) * balakrishnanPowerWeight α t := by
  rw [balakrishnanIntegrand_def, norm_smul_of_nonneg (Real.rpow_nonneg ht.le _)]
  by_cases h₁ : t ≤ 1
  · have hs : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, h₁⟩
    have hl : t ∉ Set.Ioi (1 : ℝ) := not_lt.mpr h₁
    simp only [balakrishnanPowerWeight, Set.indicator_of_mem hs, Set.indicator_of_notMem hl,
      add_zero]
    rw [mul_comm ((1 + M) * (‖(x : X)‖ + ‖B x‖))]
    gcongr
    exact (norm_add_smul_resolvent_neg_le ht hbound (x : X)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity))
  · have h₁' : t ∈ Set.Ioi (1 : ℝ) := lt_of_not_ge h₁
    have hrpow : t ^ (α - 1) / t = t ^ (α - 2) := by
      have hpow : α - 2 = (α - 1) - 1 := by ring
      rw [hpow, Real.rpow_sub ht (α - 1) 1, Real.rpow_one]
    simp only [balakrishnanPowerWeight, Set.indicator_of_notMem (fun h : t ∈ Set.Ioc 0 1 ↦ h₁ h.2),
      Set.indicator_of_mem h₁', zero_add]
    calc
      t ^ (α - 1) * ‖(x : X) + (t : ℂ) • B.resolvent (-(t : ℂ)) x‖ ≤
          t ^ (α - 1) * (M * ‖B x‖ / t) :=
        mul_le_mul_of_nonneg_left (norm_add_smul_resolvent_neg_le_div ht hre
          hbound x) (Real.rpow_nonneg ht.le _)
      _ = (M * ‖B x‖) * t ^ (α - 2) := by rw [← hrpow]; ring
      _ ≤ ((1 + M) * (‖(x : X)‖ + ‖B x‖)) * t ^ (α - 2) := by
        gcongr
        · linarith
        · exact le_add_of_nonneg_left (norm_nonneg _)

/-- The integrable majorant gives a bound for the integral by the graph norm. -/
private theorem exists_integrableOn_balakrishnanIntegrand_norm_le {B : X →ₗ.[ℂ] X} {M α : ℝ}
    (hM : 0 ≤ M) (hR : ∀ t : ℝ, 0 < t →
      -(t : ℂ) ∈ B.resolventSet ∧ t * ‖B.resolvent (-(t : ℂ))‖ ≤ M)
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C ≥ (0 : ℝ), ∀ x : B.domain,
      IntegrableOn (balakrishnanIntegrand B α x) (Set.Ioi 0) ∧
        ‖balakrishnanIntegral B α x‖ ≤ C * (‖(x : X)‖ + ‖B x‖) := by
  let w := balakrishnanPowerWeight α
  have hw : Integrable w := integrable_balakrishnanPowerWeight hα hα1
  have hwn : ∀ t : ℝ, 0 ≤ w t := balakrishnanPowerWeight_nonneg α
  have hI : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), w t := integral_nonneg hwn
  let k := Real.sin (Real.pi * α) / Real.pi
  refine ⟨‖k‖ * (1 + M) * (∫ t in Set.Ioi 0, w t),
    by positivity, fun x ↦ ?_⟩
  let L := (1 + M) * (‖(x : X)‖ + ‖B x‖)
  have hcontR : ContinuousOn (fun t : ℝ ↦ B.resolvent (-(t : ℂ))) (Set.Ioi 0) :=
    (LinearPMap.analyticOnNhd_resolvent B).continuousOn.comp
      Complex.continuous_ofReal.neg.continuousOn (fun t ht ↦ (hR t ht).1)
  have hcont : ContinuousOn (balakrishnanIntegrand B α x) (Set.Ioi 0) :=
    (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)).smul
      (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.smul
        (hcontR.clm_apply continuousOn_const)))
  have hwL : IntegrableOn (fun t ↦ L * w t) (Set.Ioi 0) :=
    (hw.const_mul L).integrableOn
  have hm : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), ‖balakrishnanIntegrand B α x t‖ ≤ L * w t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      norm_balakrishnanIntegrand_le hM ht (hR t ht).1 (hR t ht).2 x
  have hInt : IntegrableOn (balakrishnanIntegrand B α x) (Set.Ioi 0) :=
    hwL.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) hm
  refine ⟨hInt, ?_⟩
  rw [balakrishnanIntegral_def, norm_smul]
  calc
    ‖k‖ * ‖∫ t in Set.Ioi 0, balakrishnanIntegrand B α x t‖ ≤
        ‖k‖ * (∫ t in Set.Ioi 0, L * w t) := mul_le_mul_of_nonneg_left
      ((norm_integral_le_integral_norm _).trans (integral_mono_ae hInt.norm hwL hm)) (norm_nonneg _)
    _ = _ := by rw [integral_const_mul]; dsimp only [L]; ring

/-- The integrable Balakrishnan formula is complex-linear on the operator domain. -/
private def balakrishnanLinearMap {B : X →ₗ.[ℂ] X} {α : ℝ}
    (hInt : ∀ x : B.domain, IntegrableOn (balakrishnanIntegrand B α x) (Set.Ioi 0)) :
    B.domain →ₗ[ℂ] X where
  toFun x := balakrishnanIntegral B α x
  map_add' x y := by
    have hAdd (t : ℝ) : balakrishnanIntegrand B α ((x + y : B.domain) : X) t =
        balakrishnanIntegrand B α x t + balakrishnanIntegrand B α y t := by
      simp only [balakrishnanIntegrand_def, Submodule.coe_add, map_add, smul_add,
        add_add_add_comm]
    simp only [balakrishnanIntegral_def, hAdd]
    rw [integral_add (hInt x) (hInt y), smul_add]
  map_smul' r x := by
    have hSmul (t : ℝ) : balakrishnanIntegrand B α ((r • x : B.domain) : X) t =
        r • balakrishnanIntegrand B α x t := by
      rw [balakrishnanIntegrand_def, balakrishnanIntegrand_def, Submodule.coe_smul, map_smul,
        smul_comm (t : ℂ) r, ← smul_add, smul_comm (t ^ (α - 1) : ℝ) r]
    simp only [RingHom.id_apply, balakrishnanIntegral_def, hSmul, integral_smul]
    exact smul_comm _ _ _

omit [CompleteSpace X] in
/-- If the graph of a partial operator satisfies an equation `R y = Q x` with bounded `R, Q`
and injective `R`, this remains true on its closure. This gives closability. -/
private theorem isClosable_of_forall_eq {L : X →ₗ.[ℂ] X} (R Q : X →L[ℂ] X)
    (hRi : Function.Injective R) (h : ∀ x : L.domain, R (L x) = Q x) :
    L.IsClosable := by
  let G := L.graph.topologicalClosure
  have hG : (G : Set (X × X)) ⊆ {p | R p.2 = Q p.1} := closure_minimal (by
    intro p hp
    obtain ⟨x, rfl⟩ := (LinearPMap.mem_graph_iff' L).mp hp
    exact h x) (isClosed_eq (R.continuous.comp continuous_snd) (Q.continuous.comp continuous_fst))
  refine ⟨G.toLinearPMap, (G.toLinearPMap_graph_eq fun p hp hp₀ ↦ hRi ?_).symm⟩
  have heq : R p.2 = Q p.1 := hG hp
  rw [heq, hp₀, map_zero, map_zero]

/-- Commutation of resolvents passes to the Balakrishnan integral on the operator domain. -/
private theorem resolvent_balakrishnanIntegral {B : X →ₗ.[ℂ] X} {α : ℝ} {z : ℂ}
    (hz : z ∈ B.resolventSet) (hR : ∀ t : ℝ, 0 < t → -(t : ℂ) ∈ B.resolventSet)
    (hInt : ∀ x : B.domain, IntegrableOn (balakrishnanIntegrand B α x) (Set.Ioi 0))
    (x : B.domain) :
    B.resolvent z (balakrishnanIntegral B α x) = balakrishnanIntegral B α (B.resolvent z x) := by
  rw [balakrishnanIntegral_def, balakrishnanIntegral_def, ContinuousLinearMap.map_smul_of_tower,
    ← (B.resolvent z).integral_comp_comm (hInt x)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [balakrishnanIntegrand_def, ContinuousLinearMap.map_smul_of_tower, map_add]
  have heq := congrArg (fun f : X →L[ℂ] X ↦ f x) (LinearPMap.resolvent_comm hz (hR t ht))
  simpa only [ContinuousLinearMap.comp_apply] using
    congrArg (fun y : X ↦ t ^ (α - 1) • (B.resolvent z x + (t : ℂ) • y)) heq

/-- The Balakrishnan operator is closable because its composition with a fixed resolvent is
bounded and it commutes with that resolvent. -/
private theorem isClosable_balakrishnanLinearMap {B : X →ₗ.[ℂ] X} {α C : ℝ}
    (hR : ∀ t : ℝ, 0 < t → -(t : ℂ) ∈ B.resolventSet) (hC : 0 ≤ C)
    (hInt : ∀ x : B.domain, IntegrableOn (balakrishnanIntegrand B α x) (Set.Ioi 0))
    (hbound : ∀ x : B.domain, ‖balakrishnanIntegral B α x‖ ≤ C * (‖(x : X)‖ + ‖B x‖)) :
    (⟨B.domain, balakrishnanLinearMap hInt⟩ : X →ₗ.[ℂ] X).IsClosable := by
  let L := balakrishnanLinearMap hInt
  have hz : (-1 : ℂ) ∈ B.resolventSet := by simpa only [Complex.ofReal_one] using hR 1 zero_lt_one
  let R := B.resolvent (-1)
  let J := R.toLinearMap.codRestrict B.domain (LinearPMap.resolvent_mem_domain hz)
  have hRi : Function.Injective R := fun x y h ↦
    (Function.LeftInverse.injective
      (g := fun u : B.domain ↦ (-1 : ℂ) • (u : X) - B u)
      (f := J) (LinearPMap.smul_sub_apply_resolvent hz)) (Subtype.ext h)
  have hNorm (x : X) : ‖(L.comp J) x‖ ≤ C * (2 * ‖R‖ + 1) * ‖x‖ := calc
    ‖(L.comp J) x‖ ≤ C * (‖R x‖ + ‖B (J x)‖) := hbound (J x)
    _ ≤ C * (‖R x‖ + (‖R x‖ + ‖x‖)) := by
      gcongr
      have hB : B (J x) = (-1 : ℂ) • R x - x := LinearPMap.apply_resolvent hz x
      rw [hB, neg_one_smul]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_neg])
    _ ≤ C * (‖R‖ * ‖x‖ + (‖R‖ * ‖x‖ + ‖x‖)) := by
      gcongr <;> exact R.le_opNorm _
    _ = C * (2 * ‖R‖ + 1) * ‖x‖ := by ring
  let Q := (L.comp J).mkContinuous _ hNorm
  exact isClosable_of_forall_eq R Q hRi fun x ↦ resolvent_balakrishnanIntegral hz hR hInt x

/-- **24.23**: for a sectorial `B` and `0 < α < 1`, the Balakrishnan integrand is integrable on
`(0, ∞)` for `x ∈ D(B)`, and the closure of the graph of `x ↦ balakrishnanIntegral B α x` on
`D(B)` is the graph of a closed partial operator, the fractional power `B ^ α`. -/
theorem IsSectorialOperator.integrableOn_balakrishnanIntegrand_and_closable
    {B : X →ₗ.[ℂ] X} {θ α : ℝ}
    (hB : IsSectorialOperator B θ) (hα : 0 < α) (hα1 : α < 1) :
    (∀ x : B.domain, IntegrableOn (balakrishnanIntegrand B α x) (Set.Ioi 0)) ∧
      ∃ C : X →ₗ.[ℂ] X, C.IsClosed ∧ (C.graph : Set (X × X)) =
        closure {p | ∃ x : B.domain, p = ((x : X), balakrishnanIntegral B α x)} := by
  obtain ⟨M, hM, hR⟩ := exists_norm_resolvent_neg_le hB
  obtain ⟨C, hC, hbound⟩ := exists_integrableOn_balakrishnanIntegrand_norm_le hM hR hα hα1
  have hInt (x : B.domain) := (hbound x).1
  let L : X →ₗ.[ℂ] X := ⟨B.domain, balakrishnanLinearMap hInt⟩
  have hclos : L.IsClosable :=
    isClosable_balakrishnanLinearMap (fun t ht ↦ (hR t ht).1) hC hInt (fun x ↦ (hbound x).2)
  refine ⟨hInt, L.closure, hclos.closure_isClosed, ?_⟩
  have hgraph : (L.graph : Set (X × X)) =
      {p | ∃ x : B.domain, p = ((x : X), balakrishnanIntegral B α x)} := by
    ext p
    exact (LinearPMap.mem_graph_iff' L).trans (exists_congr fun x ↦ eq_comm)
  rw [← hclos.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe, hgraph]

/-- Eventual norm continuity: `t ↦ S t` is continuous in operator norm on `(t₀, ∞)` for some
`t₀ ≥ 0`. -/
@[expose]
def IsEventuallyNormContinuousSemigroup (S : StronglyContinuousSemigroup X) : Prop :=
  ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ContinuousOn S.realOperator (Set.Ioi t₀)

omit [CompleteSpace X] in
/-- Unfolding eventual norm continuity. -/
theorem isEventuallyNormContinuousSemigroup_iff {S : StronglyContinuousSemigroup X} :
    IsEventuallyNormContinuousSemigroup S ↔
      ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ContinuousOn S.realOperator (Set.Ioi t₀) :=
  Iff.rfl

section SpectralMapping

open Set
open scoped Interval

omit [CompleteSpace X] in
/-- The bicommutant of the time operators is a closed subalgebra of the bounded operators. -/
private def semigroupBicommutant (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    Subalgebra ℂ (X →L[ℂ] X) :=
  Subalgebra.centralizer ℂ (range (S.complexLinearOperator hS)).centralizer

omit [CompleteSpace X] in
/-- The bicommutant of the commuting time operators is commutative. -/
private instance (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    NormedCommRing (semigroupBicommutant S hS) where
  __ := (inferInstance : NormedRing (semigroupBicommutant S hS))
  mul_comm A B := by
    let U := range (S.complexLinearOperator hS)
    have hU : U ⊆ U.centralizer := by
      rintro _ ⟨t, rfl⟩
      rintro _ ⟨s, rfl⟩
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ← S.complexLinearOperator_add hS, ← S.complexLinearOperator_add hS, add_comm]
    exact Subtype.ext (B.2 A (Set.centralizer_subset hU A.2))

/-- The bicommutant is complete because it is a centralizer. -/
private instance (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    CompleteSpace (semigroupBicommutant S hS) :=
  (Set.isClosed_centralizer _).completeSpace_coe

omit [CompleteSpace X] in
/-- The time operators belong to their bicommutant. -/
private def semigroupBicommutantOperator (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (t : ℝ≥0) : semigroupBicommutant S hS :=
  ⟨S.complexLinearOperator hS t, Set.subset_centralizer_centralizer ⟨t, rfl⟩⟩

omit [CompleteSpace X] in
/-- The time operators satisfy the semigroup law in the bicommutant. -/
private theorem semigroupBicommutantOperator_add (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (s t : ℝ≥0) :
    semigroupBicommutantOperator S hS (s + t) =
      semigroupBicommutantOperator S hS s * semigroupBicommutantOperator S hS t :=
  Subtype.ext (S.complexLinearOperator_add hS s t)

omit [CompleteSpace X] in
/-- An invertible member of the bicommutant has its inverse in the bicommutant,
since commuting with a unit implies commuting with its inverse. -/
private theorem isUnit_coe_semigroupBicommutant_iff
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear} (A : semigroupBicommutant S hS) :
    IsUnit ((A : semigroupBicommutant S hS) : X →L[ℂ] X) ↔ IsUnit A := by
  refine ⟨?_, fun h ↦ h.map (semigroupBicommutant S hS).val⟩
  rintro ⟨u, hu⟩
  have hu' : ((↑u⁻¹ : X →L[ℂ] X)) ∈ semigroupBicommutant S hS := by
    intro B hB
    have hcomm : Commute B (u : X →L[ℂ] X) := by rw [hu]; exact A.2 B hB
    exact hcomm.units_inv_right
  refine isUnit_iff_exists.mpr ⟨⟨(↑u⁻¹ : X →L[ℂ] X), hu'⟩, ?_, ?_⟩
  · apply Subtype.ext
    simpa only [Subalgebra.coe_mul, Subalgebra.coe_one, ← hu] using u.mul_inv
  · apply Subtype.ext
    simpa only [Subalgebra.coe_mul, Subalgebra.coe_one, ← hu] using u.inv_mul

omit [CompleteSpace X] in
/-- Passing to the bicommutant leaves the spectrum unchanged. -/
private theorem spectrum_coe_semigroupBicommutant
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear} (A : semigroupBicommutant S hS) :
    spectrum ℂ (A : X →L[ℂ] X) = spectrum ℂ A := by
  ext z
  rw [spectrum.mem_iff, spectrum.mem_iff]
  exact not_congr (isUnit_coe_semigroupBicommutant_iff (algebraMap ℂ _ z - A))

omit [CompleteSpace X] in
/-- Commutation with the time operators intertwines the generator, hence also its resolvent. -/
private def semigroupBicommutantResolvent
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {ζ : ℂ}
    (hζ : ζ ∈ (S.complexGenerator hS).resolventSet) : semigroupBicommutant S hS := by
  refine ⟨(S.complexGenerator hS).resolvent ζ, ?_⟩
  intro T hT
  have hcomm (s : ℝ≥0) (x : X) : S s (T x) = T (S s x) := by
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      S.complexLinearOperator_apply hS] using
      DFunLike.congr_fun (hT _ ⟨s, rfl⟩) x
  have h (x : (S.complexGenerator hS).domain) := S.complexGenerator_commute hS T hcomm x
  exact (LinearPMap.intertwines_iff_comp_resolvent_eq hζ hζ).mp
    ⟨fun x ↦ (h x).choose, fun x ↦ (h x).choose_spec.symm⟩

/-- Resolvent images are differentiable orbits, with bounded initial derivative
`(ζ R(ζ) - 1) x`. -/
private theorem intervalIntegral_realOperator_apply_resolvent
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {ζ : ℂ}
    (hζ : ζ ∈ (S.complexGenerator hS).resolventSet) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (x : X) :
    (∫ u in a..b, S.realOperator u ((ζ • (S.complexGenerator hS).resolvent ζ - 1) x)) =
      S.realOperator b ((S.complexGenerator hS).resolvent ζ x) -
        S.realOperator a ((S.complexGenerator hS).resolvent ζ x) := by
  let A := S.complexGenerator hS
  let R := A.resolvent ζ
  have hx : R x ∈ A.domain := LinearPMap.resolvent_mem_domain hζ x
  have hdom : R x ∈ S.complexDomain hS := by
    simpa only [A, S.complexGenerator_domain hS] using hx
  let y : S.domain := ⟨R x, (S.mem_complexDomain_iff hS _).mp hdom⟩
  have hAx : S.generator ⟨y, by rw [S.generator_domain]; exact y.2⟩ = (ζ • R - 1) x := by
    have h := LinearPMap.apply_resolvent hζ x
    rw [S.complexGenerator_apply hS] at h
    exact h
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (S.continuous_realOperator_apply y).continuousOn (fun u hu ↦ ?_) ?_
  · have h := (S.realOperator_hasDerivWithinAt_map_generator y (ha.trans hu.1.le)).mono
      Set.Ioi_subset_Ici_self
    simpa only [hAx] using h
  · exact (S.continuous_realOperator_apply ((ζ • R - 1) x)).intervalIntegrable a b

/-- After multiplying by the resolvent, the semigroup converges to the resolvent in norm
as time goes to zero. -/
private theorem tendsto_semigroupBicommutantOperator_mul_resolvent_zero
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {ζ : ℂ}
    (hζ : ζ ∈ (S.complexGenerator hS).resolventSet) :
    Tendsto (fun t : ℝ ↦ semigroupBicommutantOperator S hS t.toNNReal *
      semigroupBicommutantResolvent S hS hζ) (𝓝[>] 0) (𝓝 (semigroupBicommutantResolvent S hS hζ)) := by
  let R := (S.complexGenerator hS).resolvent ζ
  let B : X →L[ℂ] X := ζ • R - 1
  obtain ⟨M, hM, hMbound⟩ := S.exists_norm_realOperator_le_on_unitInterval
  have hC : 0 ≤ M * ‖B‖ := mul_nonneg (zero_le_one.trans hM) (norm_nonneg _)
  have hnorm (t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
      ‖S.complexLinearOperator hS t.toNNReal * R - R‖ ≤ (M * ‖B‖) * t := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC ht) fun x ↦ ?_
    have heq :
        (S.complexLinearOperator hS t.toNNReal * R - R) x =
          ∫ u in (0 : ℝ)..t, S.realOperator u (B x) := by
      have h := intervalIntegral_realOperator_apply_resolvent S hS hζ le_rfl ht x
      simpa only [R, B, sub_apply, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, S.complexLinearOperator_apply hS, ← S.realOperator_def,
        S.realOperator_zero_apply] using h.symm
    rw [heq]
    have hbound {u : ℝ} (hu : u ∈ Ι 0 t) :
        ‖S.realOperator u (B x)‖ ≤ M * ‖B‖ * ‖x‖ := by
      rw [uIoc_of_le ht] at hu
      refine ((S.realOperator u).le_opNorm _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul (hMbound u hu.1.le (hu.2.trans ht₁)) (B.le_opNorm x)
        (norm_nonneg _) (zero_le_one.trans hM)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (fun _ hu ↦ hbound hu)
    rw [sub_zero, abs_of_nonneg ht] at h
    exact h.trans_eq (by ring)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (g := fun t ↦ (M * ‖B‖) * t)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · have hlt : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t < 1 := Iio_mem_nhds zero_lt_one
    filter_upwards [self_mem_nhdsWithin, hlt.filter_mono nhdsWithin_le_nhds] with t ht ht₁
    exact hnorm t (le_of_lt ht) ht₁.le
  · simpa only [mul_zero, id_eq] using
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0)).const_mul
        (M * ‖B‖)

omit [CompleteSpace X] in
/-- Norm continuity of the real-time operators also holds in the bicommutant. -/
private theorem continuousOn_semigroupBicommutantOperator_toNNReal
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) {s : Set ℝ}
    (hc : ContinuousOn S.realOperator s) :
    ContinuousOn (fun t : ℝ ↦ semigroupBicommutantOperator S hS t.toNNReal) s := by
  let P := ContinuousLinearMap.restrictScalarsIsometry ℂ X X ℝ ℝ
  have hP : (fun t : ℝ ↦ P (S.complexLinearOperator hS t.toNNReal)) = S.realOperator := by
    funext t
    rw [ContinuousLinearMap.coe_restrictScalarsIsometry, S.complexLinearOperator_restrictScalars,
      S.realOperator_def]
  have hc' : ContinuousOn (fun t : ℝ ↦ S.complexLinearOperator hS t.toNNReal) s :=
    P.isometry.isUniformInducing.isInducing.continuousOn_iff.mpr (by
      simpa only [Function.comp_def, hP] using hc)
  exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hc'

/-- Beyond the time of norm continuity, multiplication by the resolvent makes the
semigroup norm differentiable, with derivative `T(t) (ζR(ζ) - 1)`. -/
private theorem hasDerivAt_semigroupBicommutantOperator_mul_resolvent
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) {ζ : ℂ}
    (hζ : ζ ∈ (S.complexGenerator hS).resolventSet)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hc : ContinuousOn S.realOperator (Ioi t₀))
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun u : ℝ ↦ semigroupBicommutantOperator S hS u.toNNReal *
      semigroupBicommutantResolvent S hS hζ)
      (semigroupBicommutantOperator S hS t.toNNReal *
        (ζ • semigroupBicommutantResolvent S hS hζ - 1)) t := by
  let C := semigroupBicommutant S hS
  let T (u : ℝ) : C := semigroupBicommutantOperator S hS u.toNNReal
  let R : C := semigroupBicommutantResolvent S hS hζ
  let B : C := ζ • R - 1
  let F (u : ℝ) := T u * B
  have hcont : ContinuousOn F (Ioi t₀) :=
    (continuousOn_semigroupBicommutantOperator_toNNReal hS hc).mul continuousOn_const
  let a := (t₀ + t) / 2
  have ha : t₀ < a := by dsimp only [a]; linarith
  have hat : a < t := by dsimp only [a]; linarith
  have hInt {u : ℝ} (hu : a ≤ u) : IntervalIntegrable F volume a u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu]
    exact hcont.mono fun _ hz ↦ ha.trans_le hz.1
  have hder := intervalIntegral.integral_hasDerivAt_right (hInt hat.le)
    (ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioi hcont t ht)
    (hcont.continuousAt (Ioi_mem_nhds ht))
  have hD := (hasDerivAt_const t (T a * R)).add hder
  simp only [zero_add] at hD
  refine hD.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hat] with u hu
  apply Subtype.ext
  ext x
  let e : C →L[ℂ] X := (ContinuousLinearMap.apply ℂ X x).comp C.toSubmodule.subtypeL
  have hEval (Q : C) : e Q = (Q : X →L[ℂ] X) x := rfl
  have hTime (s : ℝ) : (T s : X →L[ℂ] X) = S.complexLinearOperator hS s.toNNReal := rfl
  have he (s : ℝ) (Q : C) : e (T s * Q) = S.realOperator s ((Q : X →L[ℂ] X) x) := by
    rw [hEval, Subalgebra.coe_mul, hTime, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, S.complexLinearOperator_apply hS, S.realOperator_def]
  have H : (fun s ↦ e (F s)) = fun s ↦ S.realOperator s ((ζ •
      (S.complexGenerator hS).resolvent ζ - 1) x) := funext fun s ↦ he s B
  have hi : (∫ s in a..u, S.realOperator s ((ζ •
      (S.complexGenerator hS).resolvent ζ - 1) x)) =
      S.realOperator u ((R : X →L[ℂ] X) x) - S.realOperator a ((R : X →L[ℂ] X) x) :=
    intervalIntegral_realOperator_apply_resolvent S hS hζ (ht₀.trans ha.le) hu.le x
  rw [← H, e.intervalIntegral_comp_comm (hInt hu.le), ← he u R, ← he a R] at hi
  exact (sub_eq_iff_eq_add'.mp hi.symm).trans (map_add e _ _).symm

/-- A character detecting a time operator at a positive time or detecting the resolvent
is exponential on the semigroup, with rate determined by its resolvent value. -/
private theorem semigroupBicommutant_character_exp
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) {ζ : ℂ}
    (hζ : ζ ∈ (S.complexGenerator hS).resolventSet)
    (hc : IsEventuallyNormContinuousSemigroup S)
    (φ : WeakDual.characterSpace ℂ (semigroupBicommutant S hS))
    (hφ : φ (semigroupBicommutantResolvent S hS hζ) ≠ 0 ∨
      ∃ t : ℝ≥0, 0 < t ∧ φ (semigroupBicommutantOperator S hS t) ≠ 0) :
    φ (semigroupBicommutantResolvent S hS hζ) ≠ 0 ∧
      ∀ t : ℝ≥0, φ (semigroupBicommutantOperator S hS t) =
        Complex.exp ((t : ℂ) * (ζ - (φ (semigroupBicommutantResolvent S hS hζ))⁻¹)) := by
  let R := semigroupBicommutantResolvent S hS hζ
  let ρ := φ R
  let f (t : ℝ) := φ (semigroupBicommutantOperator S hS t.toNNReal)
  obtain ⟨t₀, ht₀, hcont⟩ := hc
  have hf_mul {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : f (u + v) = f u * f v := by
    simp only [f, Real.toNNReal_add hu hv, semigroupBicommutantOperator_add, map_mul]
  have hfg {u : ℝ} (hu : t₀ < u) :
      HasDerivAt (fun s ↦ f s * ρ) (f u * (ζ * ρ - 1)) u := by
    have h := ((WeakDual.CharacterSpace.toCLM φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u
      (hasDerivAt_semigroupBicommutantOperator_mul_resolvent hS hζ ht₀ hcont hu)
    change HasDerivAt (fun q : ℝ ↦ φ (semigroupBicommutantOperator S hS q.toNNReal * R))
      (φ (semigroupBicommutantOperator S hS u.toNNReal * (ζ • R - 1))) u at h
    simpa only [map_mul, map_sub, map_smul, map_one, smul_eq_mul, ρ, f] using h
  have hsome : ∃ t : ℝ≥0, 0 < t ∧ φ (semigroupBicommutantOperator S hS t) ≠ 0 := by
    by_contra hnone
    have hρ := hφ.resolve_right hnone
    push Not at hnone
    have hvanish : (fun u : ℝ ↦ φ (semigroupBicommutantOperator S hS u.toNNReal * R))
        =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [map_mul, hnone _ (Real.toNNReal_pos.mpr hu), zero_mul]
    have hlim := (map_continuous φ).continuousAt.tendsto.comp
      (tendsto_semigroupBicommutantOperator_mul_resolvent_zero S hS hζ)
    exact hρ (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hvanish.symm))
  obtain ⟨t, ht, hft⟩ := hsome
  have ht' : (0 : ℝ) < t := ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t₀ / (t : ℝ))
  let u : ℝ := n * (t : ℝ)
  have hu : t₀ < u := (div_lt_iff₀ ht').mp hn
  have hpow (m : ℕ) : f (m * (t : ℝ)) = (φ (semigroupBicommutantOperator S hS t)) ^ m := by
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, pow_zero, f, Real.toNNReal_zero]
      have hzero : semigroupBicommutantOperator S hS 0 = 1 :=
        Subtype.ext (S.complexLinearOperator_zero hS)
      rw [hzero, map_one]
    | succ m hm =>
      rw [Nat.cast_succ, add_mul, one_mul,
        hf_mul (mul_nonneg (Nat.cast_nonneg _) ht'.le) ht'.le, hm, pow_succ]
      simp only [f, Real.toNNReal_coe]
  have hfu : f u ≠ 0 := (hpow n).trans_ne (pow_ne_zero n hft)
  have hρ : ρ ≠ 0 := by
    intro hzero
    have h := hfg hu
    simp only [hzero, mul_zero, zero_sub, mul_neg, mul_one] at h
    exact hfu (neg_eq_zero.mp (h.unique (hasDerivAt_const u 0)))
  refine ⟨hρ, fun v ↦ ?_⟩
  let z := ζ - ρ⁻¹
  have hdf {s : ℝ} (hs : t₀ < s) : HasDerivAt f (f s * z) s := by
    convert (hfg hs).div_const ρ using 1
    · funext q
      exact (mul_div_cancel_right₀ (f q) hρ).symm
    · dsimp only [z]
      field_simp
  let g (s : ℝ) := f s * Complex.exp (-(s : ℂ) * z)
  have hgd {s : ℝ} (hs : t₀ < s) : HasDerivAt g 0 s := by
    have hd : HasDerivAt (fun q : ℝ ↦ (q : ℂ)) (1 : ℂ) s := by
      simpa only [Complex.ofReal_one, id_eq] using (hasDerivAt_id s).ofReal_comp
    convert (hdf hs).mul (hd.neg.mul_const z).cexp using 1
    ring_nf
  have huv : u + (v : ℝ) ∈ Ioi t₀ := hu.trans_le (le_add_of_nonneg_right v.2)
  have heq := IsOpen.is_const_of_deriv_eq_zero (f := g) isOpen_Ioi
    (convex_Ioi t₀).isPreconnected (fun s hs ↦ (hgd hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hgd hs).deriv) huv (show u ∈ Ioi t₀ from hu)
  have hmul : -(↑(u + (v : ℝ)) : ℂ) * z =
      -(u : ℂ) * z + -((v : ℝ) : ℂ) * z := by push_cast; ring
  dsimp only [g] at heq
  rw [hf_mul (v := (v : ℝ)) (ht₀.trans hu.le) v.2, hmul, Complex.exp_add] at heq
  have hCancel : f (v : ℝ) * Complex.exp (-((v : ℝ) : ℂ) * z) = 1 := by
    apply mul_left_cancel₀ (mul_ne_zero hfu (Complex.exp_ne_zero _))
    calc
      _ = (f u * f (v : ℝ)) * (Complex.exp (-(u : ℂ) * z) *
          Complex.exp (-((v : ℝ) : ℂ) * z)) := by ring
      _ = _ := heq.trans (mul_one _).symm
  have hExp : Complex.exp (-((v : ℝ) : ℂ) * z) * Complex.exp ((v : ℂ) * z) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 1
    ring_nf
  have hFinal : f (v : ℝ) = Complex.exp ((v : ℂ) * z) := calc
    _ = f (v : ℝ) * (Complex.exp (-((v : ℝ) : ℂ) * z) *
        Complex.exp ((v : ℂ) * z)) := by rw [hExp, mul_one]
    _ = Complex.exp ((v : ℂ) * z) := by rw [← mul_assoc, hCancel, one_mul]
  simpa only [f, Real.toNNReal_coe, z, ρ, R] using hFinal

/-- **24.35**: spectral mapping for eventually norm-continuous semigroups,
`σ(S t) \ {0} = exp (t σ(A))` for `t > 0`. Bounded analytic semigroups are a special case. -/
theorem IsEventuallyNormContinuousSemigroup.spectrum_diff_zero_eq_image_exp
    {S : StronglyContinuousSemigroup X} (hc : IsEventuallyNormContinuousSemigroup S)
    (hS : S.IsComplexLinear)
    {t : ℝ≥0} (ht : 0 < t) :
    spectrum ℂ (S.complexLinearOperator hS t) \ {0} =
      (fun z : ℂ ↦ Complex.exp ((t : ℂ) * z)) '' (S.complexGenerator hS).spectrum := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let ζ : ℂ := (ω + 1 : ℝ)
  have hζ : ζ ∈ (S.complexGenerator hS).resolventSet :=
    S.mem_resolventSet_complexGenerator hS hb (by dsimp [ζ]; linarith)
  let R := semigroupBicommutantResolvent S hS hζ
  let T := semigroupBicommutantOperator S hS t
  have hspec {θ : ℂ} (hθ : θ ≠ 0) :
      θ ∈ spectrum ℂ R ↔ ζ - θ⁻¹ ∈ (S.complexGenerator hS).spectrum := by
    rw [← spectrum_coe_semigroupBicommutant R]
    change θ ∈ spectrum ℂ ((S.complexGenerator hS).resolvent ζ) ↔ _
    simpa only [LinearPMap.mem_spectrum_iff, not_not] using
      not_congr (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hζ hθ)
  change spectrum ℂ (T : X →L[ℂ] X) \ {0} = _
  rw [spectrum_coe_semigroupBicommutant]
  ext w
  constructor
  · rintro ⟨hw, hw₀⟩
    obtain ⟨φ, hφ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hw
    have hφT : φ T ≠ 0 := hφ.trans_ne hw₀
    obtain ⟨hφR, hExp⟩ := semigroupBicommutant_character_exp hS hζ hc φ
      (Or.inr ⟨t, ht, hφT⟩)
    refine ⟨ζ - (φ R)⁻¹, (hspec hφR).mp ?_, (hExp t).symm.trans hφ⟩
    exact WeakDual.CharacterSpace.mem_spectrum_iff_exists.mpr ⟨φ, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hz₀ : ζ - z ≠ 0 :=
      sub_ne_zero.mpr fun he ↦ (LinearPMap.mem_spectrum_iff _ _).mp hz (he ▸ hζ)
    have hθ : (ζ - z)⁻¹ ≠ 0 := inv_ne_zero hz₀
    have he : ζ - ((ζ - z)⁻¹)⁻¹ = z := by rw [inv_inv, sub_sub_cancel]
    have hθmem : (ζ - z)⁻¹ ∈ spectrum ℂ R := (hspec hθ).mpr (he.symm ▸ hz)
    obtain ⟨φ, hφ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hθmem
    obtain ⟨_, hExp⟩ := semigroupBicommutant_character_exp hS hζ hc φ
      (Or.inl (hφ.trans_ne hθ))
    refine ⟨WeakDual.CharacterSpace.mem_spectrum_iff_exists.mpr ⟨φ, ?_⟩, Complex.exp_ne_zero _⟩
    rw [hExp t, show φ (semigroupBicommutantResolvent S hS hζ) = (ζ - z)⁻¹ from hφ, he]

omit [CompleteSpace X] in
/-- A holomorphic extension gives operator-norm continuity at every positive real time. -/
theorem isEventuallyNormContinuousSemigroup_of_differentiableOn
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {θ : ℝ} (hθ : 0 < θ) {F : ℂ → X →L[ℂ] X}
    (hF : DifferentiableOn ℂ F (operatorSector θ))
    (heq : ∀ t : ℝ≥0, t ≠ 0 → F t = S.complexLinearOperator hS t) :
    IsEventuallyNormContinuousSemigroup S := by
  have hmem : Set.MapsTo (fun t : ℝ ↦ (t : ℂ)) (Set.Ioi 0) (operatorSector θ) := by
    intro t ht
    have ht' : 0 < t := ht
    exact ⟨Complex.ofReal_ne_zero.mpr ht'.ne',
      by rwa [Complex.arg_ofReal_of_nonneg ht'.le, abs_zero]⟩
  have hcont := hF.continuousOn.comp Complex.continuous_ofReal.continuousOn hmem
  let P := ContinuousLinearMap.restrictScalarsIsometry ℂ X X ℝ ℝ
  refine ⟨0, le_rfl, (P.isometry.continuous.comp_continuousOn hcont).congr ?_⟩
  intro t ht
  have ht' : 0 < t := ht
  have htcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht'.le
  have ht0 : t.toNNReal ≠ 0 := by
    intro h
    exact ht'.ne' (htcoe.symm.trans (by rw [h, NNReal.coe_zero]))
  have htc : (t : ℂ) = (t.toNNReal : ℂ) := congrArg Complex.ofReal htcoe.symm
  rw [Function.comp_apply, Function.comp_apply, htc, heq _ ht0,
    ContinuousLinearMap.coe_restrictScalarsIsometry, S.complexLinearOperator_restrictScalars,
    S.realOperator_def]

/-- **24.35**. Spectral mapping away from zero for a semigroup with a holomorphic sectorial
extension. -/
theorem spectrum_diff_zero_eq_image_exp_of_differentiableOn
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {θ : ℝ} (hθ : 0 < θ) {F : ℂ → X →L[ℂ] X}
    (hF : DifferentiableOn ℂ F (operatorSector θ))
    (heq : ∀ s : ℝ≥0, s ≠ 0 → F s = S.complexLinearOperator hS s)
    {t : ℝ≥0} (ht : 0 < t) :
    spectrum ℂ (S.complexLinearOperator hS t) \ {0} =
      (fun z : ℂ ↦ Complex.exp ((t : ℂ) * z)) '' (S.complexGenerator hS).spectrum :=
  IsEventuallyNormContinuousSemigroup.spectrum_diff_zero_eq_image_exp
    (isEventuallyNormContinuousSemigroup_of_differentiableOn hθ hF heq) hS ht

end SpectralMapping

end CKMA
