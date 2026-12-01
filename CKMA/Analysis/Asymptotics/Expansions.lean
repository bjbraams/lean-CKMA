/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Asymptotics.Expansions.RegularVariation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Sectorial expansions, Watson's lemma, Laplace's method

Complex sectors support Borel–Ritt realization of formal power series by holomorphic functions
with uniform sectorial expansions, by summing monomials with exponential cutoffs whose
scales give factorial majorants. Watson's lemma controls the remainders of Laplace integrals
`∫_0^∞ e^{-x t} a(t) dt` of amplitudes `a` with values in a real Banach space, and gives their
full expansion in the scale `x ^ (-(n + α))` in the sense of TauCeti's
`Asymptotics.HasAsymptoticExpansion`; by `Asymptotics.HasAsymptoticExpansion.unique` and
`CKMA.isAsymptoticScale_rpow_neg` its coefficients are unique. An interior strict
nondegenerate minimum of the phase gives the leading Laplace term. The Watson proofs use
Mathlib's Gamma integral and its exponential-decay integrability criterion. The
interior-minimum proof uses Mathlib's Taylor theorem, dominated convergence, and the Gaussian
integral.

Sources: GAPS 50.6, 50.9 and 50.11. Asymptotic scales and Poincaré expansions are
TauCeti's `Asymptotics.IsAsymptoticScale` and `Asymptotics.HasAsymptoticExpansion`.

## Main definitions

* `CKMA.complexSector`, `CKMA.closedComplexSector`: open and closed complex sectors.
* `CKMA.HasSectorialPowerExpansion`: uniform asymptotic power expansion on subsectors.
* `CKMA.asymptoticLaplaceIntegral`: Laplace integral on `(0, ∞)`.
* `CKMA.HasExponentialTailBound`: exponential growth bound at infinity.

## Main results

* `CKMA.borel_ritt`: Borel–Ritt realization of formal power series on sectors.
* `CKMA.isAsymptoticScale_rpow_neg`: the powers `x ^ (-(n + α))` form an asymptotic scale.
* `CKMA.watson_laplace_remainder`, `CKMA.watson_laplace_expansion`: Watson's lemma.
* `CKMA.laplace_interior_minimum`: Laplace's method at an interior minimum.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Filter Topology Asymptotics
open scoped BigOperators

/-- The open complex sector centered on angle `θ` with opening `ω`, excluding its vertex. -/
@[expose]
def complexSector (θ ω : ℝ) : Set ℂ :=
  {z | z ≠ 0 ∧ |Complex.arg (Complex.exp (-(θ : ℂ) * Complex.I) * z)| < ω / 2}

/-- Membership in `CKMA.complexSector`. -/
theorem mem_complexSector_iff {θ ω : ℝ} {z : ℂ} :
    z ∈ complexSector θ ω ↔
      z ≠ 0 ∧ |Complex.arg (Complex.exp (-(θ : ℂ) * Complex.I) * z)| < ω / 2 :=
  Iff.rfl

/-- A closed proper subsector, with vertex still omitted. -/
@[expose]
def closedComplexSector (θ ω : ℝ) : Set ℂ :=
  {z | z ≠ 0 ∧ |Complex.arg (Complex.exp (-(θ : ℂ) * Complex.I) * z)| ≤ ω / 2}

/-- Membership in `CKMA.closedComplexSector`. -/
theorem mem_closedComplexSector_iff {θ ω : ℝ} {z : ℂ} :
    z ∈ closedComplexSector θ ω ↔
      z ≠ 0 ∧ |Complex.arg (Complex.exp (-(θ : ℂ) * Complex.I) * z)| ≤ ω / 2 :=
  Iff.rfl

/-- The open sector lies in the closed sector of the same opening. -/
theorem complexSector_subset_closedComplexSector (θ ω : ℝ) :
    complexSector θ ω ⊆ closedComplexSector θ ω :=
  fun _ hz ↦ ⟨hz.1, hz.2.le⟩

/-- Sectorial power expansion with estimates uniform on every closed proper subsector.
The conventional `O(z^N)` remainder is required at every order. -/
@[expose]
def HasSectorialPowerExpansion (f : ℂ → ℂ) (a : ℕ → ℂ) (θ ω : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η < ω → ∀ N : ℕ, ∃ C r : ℝ, 0 < C ∧ 0 < r ∧
    ∀ z ∈ closedComplexSector θ η, ‖z‖ < r →
      ‖f z - ∑ n ∈ Finset.range N, a n * z ^ n‖ ≤ C * ‖z‖ ^ N

/-- The defining property of `CKMA.HasSectorialPowerExpansion`. -/
theorem hasSectorialPowerExpansion_iff {f : ℂ → ℂ} {a : ℕ → ℂ} {θ ω : ℝ} :
    HasSectorialPowerExpansion f a θ ω ↔
      ∀ η : ℝ, 0 < η → η < ω → ∀ N : ℕ, ∃ C r : ℝ, 0 < C ∧ 0 < r ∧
        ∀ z ∈ closedComplexSector θ η, ‖z‖ < r →
          ‖f z - ∑ n ∈ Finset.range N, a n * z ^ n‖ ≤ C * ‖z‖ ^ N :=
  Iff.rfl

section BorelRitt

open scoped Real

/-- Rotate the sector so that its angular bisector is the positive axis. -/
private def borelRittRotate (θ : ℝ) (z : ℂ) : ℂ := Complex.exp (-(θ : ℂ) * Complex.I) * z

/-- Rotation preserves the complex norm. -/
private theorem norm_borelRittRotate (θ : ℝ) (z : ℂ) : ‖borelRittRotate θ z‖ = ‖z‖ := by
  simp [borelRittRotate, Complex.norm_exp, Complex.mul_re]

/-- A sector of opening less than two pi rotates into the slit plane. -/
private theorem borelRittRotate_mem_slitPlane_of_mem_sector {θ ω : ℝ} (hω : ω < 2 * π) {z : ℂ}
    (hz : z ∈ complexSector θ ω) : borelRittRotate θ z ∈ Complex.slitPlane := by
  obtain ⟨hz0, harg⟩ := mem_complexSector_iff.mp hz
  apply Complex.mem_slitPlane_iff_arg.mpr
  refine ⟨?_, mul_ne_zero (Complex.exp_ne_zero _) hz0⟩
  have harg' : (borelRittRotate θ z).arg < π := by
    exact (le_abs_self _).trans_lt (harg.trans (by linarith))
  exact harg'.ne

/-- The reciprocal of the principal square root in the rotated coordinate. -/
private def borelRittInverseRoot (θ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(Complex.log (borelRittRotate θ z) / 2))

/-- The norm of the reciprocal square root is the inverse square root of the radius. -/
private theorem norm_borelRittInverseRoot (θ : ℝ) (z : ℂ) (hz : z ≠ 0) :
    ‖borelRittInverseRoot θ z‖ = (Real.sqrt ‖z‖)⁻¹ := by
  rw [borelRittInverseRoot, Complex.norm_exp]
  have heq : (-(Complex.log (borelRittRotate θ z) / 2)).re = -Real.log ‖z‖ / 2 := by
    simp [Complex.log_re, norm_borelRittRotate, ← neg_div]
  rw [heq, neg_div, Real.exp_neg]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  congr 1
  ring

/-- The real part is the inverse radial square root times the cosine of half the angle. -/
private theorem re_borelRittInverseRoot (θ : ℝ) (z : ℂ) (hz : z ≠ 0) :
    (borelRittInverseRoot θ z).re =
      (Real.sqrt ‖z‖)⁻¹ * Real.cos ((borelRittRotate θ z).arg / 2) := by
  rw [borelRittInverseRoot, Complex.exp_re]
  have hcos : Real.cos (-(Complex.log (borelRittRotate θ z) / 2)).im =
      Real.cos ((borelRittRotate θ z).arg / 2) := by
    simp [Complex.log_im]
  rw [hcos]
  exact congrArg (· * Real.cos ((borelRittRotate θ z).arg / 2))
    ((Complex.norm_exp _).symm.trans (norm_borelRittInverseRoot θ z hz))

/-- The principal reciprocal square root has nonnegative real part. -/
private theorem borelRittInverseRoot_re_nonneg {θ : ℝ} {z : ℂ}
    (hz : borelRittRotate θ z ∈ Complex.slitPlane) :
    0 ≤ (borelRittInverseRoot θ z).re := by
  have hz0 : z ≠ 0 := fun h ↦ (Complex.mem_slitPlane_iff_arg.mp hz).2
    (by simp [borelRittRotate, h])
  rw [re_borelRittInverseRoot θ z hz0]
  apply mul_nonneg (by positivity)
  apply Real.cos_nonneg_of_mem_Icc
  exact ⟨by linarith [Complex.neg_pi_lt_arg (borelRittRotate θ z)],
    by linarith [Complex.arg_le_pi (borelRittRotate θ z)]⟩

/-- On a proper subsector the real part bounds a positive multiple of the inverse radial
square root. -/
private theorem le_re_borelRittInverseRoot {θ η : ℝ} (hη : 0 < η) (hηπ : η < 2 * π)
    {z : ℂ} (hz : z ∈ closedComplexSector θ η) :
    Real.cos (η / 4) / Real.sqrt ‖z‖ ≤ (borelRittInverseRoot θ z).re := by
  obtain ⟨hz0, harg⟩ := mem_closedComplexSector_iff.mp hz
  have habs : |(borelRittRotate θ z).arg| ≤ η / 2 := harg
  have harg' : |(borelRittRotate θ z).arg / 2| ≤ η / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [habs]
  have hcos : Real.cos (η / 4) ≤ Real.cos ((borelRittRotate θ z).arg / 2) := by
    calc
      _ ≤ Real.cos |(borelRittRotate θ z).arg / 2| :=
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) harg'
      _ = _ := Real.cos_abs _
  rw [re_borelRittInverseRoot θ z hz0, div_eq_mul_inv, mul_comm (Real.cos (η / 4))]
  exact mul_le_mul_of_nonneg_left hcos (by positivity)

/-- The positive exponential cutoff scales, normalized by the coefficients and factorials. -/
private def borelRittParameter (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  (2 * (1 + ‖a n‖) * (n.factorial : ℝ))⁻¹

/-- Every exponential cutoff scale is positive. -/
private theorem borelRittParameter_pos (a : ℕ → ℂ) (n : ℕ) : 0 < borelRittParameter a n := by
  unfold borelRittParameter
  positivity

/-- The scales give a factorial bound for the product with the coefficient. -/
private theorem borelRittParameter_spec (a : ℕ → ℂ) (n : ℕ) :
    2 * ‖a n‖ * borelRittParameter a n ≤ (n.factorial : ℝ)⁻¹ := by
  unfold borelRittParameter
  have hn : 0 < (n.factorial : ℝ) := by positivity
  have ha : 0 < (1 + ‖a n‖) := by positivity
  rw [← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ (by positivity : 0 < 2 * (1 + ‖a n‖) * (n.factorial : ℝ)) hn).mpr
  nlinarith

/-- A monomial multiplied by a holomorphic exponential cutoff that tends to one near the vertex. -/
private def borelRittTerm (a : ℕ → ℂ) (θ : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  a n * z ^ n * (1 - Complex.exp (-(borelRittParameter a n : ℂ) * borelRittInverseRoot θ z))

/-- The cutoff scales give a summable factorial majorant at each point of the rotated slit plane. -/
private theorem norm_borelRittTerm_le (a : ℕ → ℂ) (θ : ℝ) (n : ℕ) {z : ℂ}
    (hz : borelRittRotate θ z ∈ Complex.slitPlane) :
    ‖borelRittTerm a θ n z‖ ≤ (‖z‖ ^ n / n.factorial) * ‖borelRittInverseRoot θ z‖ := by
  let ε := borelRittParameter a n
  let w := borelRittInverseRoot θ z
  have hε := borelRittParameter_pos a n
  have hw : 0 ≤ ((ε : ℂ) * w).re := by
    rw [Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hε.le (borelRittInverseRoot_re_nonneg hz)
  have norm_one_sub_exp_neg_le {w : ℂ} (hw : 0 ≤ w.re) :
      ‖1 - Complex.exp (-w)‖ ≤ 2 * ‖w‖ := by
    by_cases h : ‖w‖ ≤ 1
    · rw [norm_sub_rev]
      simpa only [norm_neg] using Complex.norm_exp_sub_one_le (x := -w) (by simpa only [norm_neg])
    · have hnorm : ‖Complex.exp (-w)‖ ≤ 1 := by
        rw [Complex.norm_exp, Complex.neg_re]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
      exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hnorm := norm_one_sub_exp_neg_le hw
  have hspec := borelRittParameter_spec a n
  rw [borelRittTerm, norm_mul, norm_mul, norm_pow, neg_mul]
  calc
    _ ≤ ‖a n‖ * ‖z‖ ^ n * (2 * ‖(ε : ℂ) * w‖) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = ((2 * ‖a n‖ * ε) * ‖z‖ ^ n) * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      ring
    _ ≤ _ := by
      rw [div_eq_mul_inv, mul_comm (‖z‖ ^ n)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hspec (by positivity)) (norm_nonneg _)


/-- The cutoff series converges absolutely at each point of the rotated slit plane. -/
private theorem borelRittTerm_summable (a : ℕ → ℂ) (θ : ℝ) {z : ℂ}
    (hz : borelRittRotate θ z ∈ Complex.slitPlane) :
    Summable (fun n ↦ borelRittTerm a θ n z) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial ‖z‖).mul_right _)
    (fun n ↦ norm_borelRittTerm_le a θ n hz)

/-- Each cutoff term is holomorphic on the rotated slit plane. -/
private theorem borelRittTerm_differentiableAt (a : ℕ → ℂ) (θ : ℝ) (n : ℕ) {z : ℂ}
    (hz : borelRittRotate θ z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (borelRittTerm a θ n) z := by
  have hrot : DifferentiableAt ℂ (borelRittRotate θ) z := by unfold borelRittRotate; fun_prop
  have hlog : DifferentiableAt ℂ (fun x ↦ Complex.log (borelRittRotate θ x)) z :=
    (Complex.hasDerivAt_log hz).differentiableAt.comp z hrot
  have hroot : DifferentiableAt ℂ (borelRittInverseRoot θ) z := by
    unfold borelRittInverseRoot
    fun_prop
  unfold borelRittTerm
  fun_prop

/-- Local annuli give uniform summability and hence holomorphy of the cutoff series. -/
private theorem borelRittSum_differentiableOn (a : ℕ → ℂ) (θ : ℝ) :
    DifferentiableOn ℂ (fun z ↦ ∑' n, borelRittTerm a θ n z)
      ((borelRittRotate θ) ⁻¹' Complex.slitPlane) := by
  intro z hz
  have hz0 : z ≠ 0 := fun h ↦ (Complex.mem_slitPlane_iff_arg.mp hz).2
    (by simp [borelRittRotate, h])
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let l : ℝ := ‖z‖ / 2
  let R : ℝ := ‖z‖ + 1
  let Ω := ((borelRittRotate θ) ⁻¹' Complex.slitPlane) ∩ {w : ℂ | l < ‖w‖} ∩ {w : ℂ | ‖w‖ < R}
  have hrot : Continuous (borelRittRotate θ) := by unfold borelRittRotate; fun_prop
  have hΩ : IsOpen Ω :=
    ((Complex.isOpen_slitPlane.preimage hrot).inter (isOpen_lt continuous_const
      continuous_norm)).inter (isOpen_lt continuous_norm continuous_const)
  have hlz : l < ‖z‖ := by
    dsimp only [l]
    linarith
  have hRz : ‖z‖ < R := lt_add_one (‖z‖ : ℝ)
  have hzΩ : z ∈ Ω := ⟨⟨hz, hlz⟩, hRz⟩
  suffices h : DifferentiableOn ℂ (fun w ↦ ∑' n, borelRittTerm a θ n w) Ω from
    ((h z hzΩ).differentiableAt (hΩ.mem_nhds hzΩ)).differentiableWithinAt
  refine Complex.differentiableOn_tsum_of_summable_norm (U := Ω)
    ((Real.summable_pow_div_factorial R).mul_right (Real.sqrt l)⁻¹) ?_ hΩ ?_
  · intro n w hw
    exact (borelRittTerm_differentiableAt a θ n hw.1.1).differentiableWithinAt
  intro n w hw
  have hl : 0 < l := by dsimp only [l]; positivity
  have hwl : l < ‖w‖ := hw.1.2
  have hw0 : w ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hwl
    exact (not_lt_of_ge hl.le) hwl
  refine (norm_borelRittTerm_le a θ n hw.1.1).trans ?_
  rw [norm_borelRittInverseRoot θ w hw0]
  exact mul_le_mul
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw.2.le _) (by positivity))
    (inv_anti₀ (Real.sqrt_pos.2 hl) (Real.sqrt_le_sqrt hw.1.2.le))
    (by positivity) (by positivity)


/-- A fixed cutoff term differs from its monomial by a remainder of any higher order. -/
private theorem borelRitt_head_error_le (a : ℕ → ℂ) (θ : ℝ) {η : ℝ}
    (hη : 0 < η) (hηπ : η < 2 * π) {z : ℂ} (hz : z ∈ closedComplexSector θ η)
    {n N : ℕ} (hn : n ≤ N) :
    ‖borelRittTerm a θ n z - a n * z ^ n‖ ≤
      (‖a n‖ * (((2 * (N - n)).factorial : ℝ) /
        (borelRittParameter a n * Real.cos (η / 4)) ^ (2 * (N - n)))) * ‖z‖ ^ N := by
  have hηc : 0 < Real.cos (η / 4) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hε := borelRittParameter_pos a n
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz.1
  let w := borelRittInverseRoot θ z
  let ε := borelRittParameter a n
  let c := Real.cos (η / 4)
  have hRe : c / Real.sqrt ‖z‖ ≤ w.re := le_re_borelRittInverseRoot hη hηπ hz
  have hExp :
      ‖Complex.exp (-(ε : ℂ) * w)‖ ≤ Real.exp (-(ε * c / Real.sqrt ‖z‖)) := by
    rw [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    apply Real.exp_le_exp.mpr
    rw [mul_div_assoc]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hRe hε.le)
  have heq : borelRittTerm a θ n z - a n * z ^ n =
      -(a n * z ^ n * Complex.exp (-(ε : ℂ) * w)) := by
    unfold borelRittTerm
    dsimp only [ε, w]
    ring
  have exp_neg_div_sqrt_le_factorial {q t : ℝ} (hq : 0 < q) (ht : 0 < t) (k : ℕ) :
      Real.exp (-(q / Real.sqrt t)) ≤ ((2 * k).factorial : ℝ) / q ^ (2 * k) * t ^ k := by
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have hx : 0 < q / Real.sqrt t := div_pos hq hs
    have hpos : 0 < (q / Real.sqrt t) ^ (2 * k) / ((2 * k).factorial : ℝ) := by positivity
    rw [Real.exp_neg]
    refine ((inv_le_inv₀ (Real.exp_pos _) hpos).mpr (Real.pow_div_factorial_le_exp (q / Real.sqrt t) hx.le _)).trans_eq ?_
    rw [inv_div, div_pow, div_div_eq_mul_div, pow_mul (Real.sqrt t), Real.sq_sqrt ht.le]
    ring
  rw [heq, norm_neg, norm_mul, norm_mul, norm_pow]
  calc
    _ ≤ ‖a n‖ * ‖z‖ ^ n *
        ((((2 * (N - n)).factorial : ℝ) / (ε * c) ^ (2 * (N - n))) * ‖z‖ ^ (N - n)) :=
      mul_le_mul_of_nonneg_left
        (hExp.trans (exp_neg_div_sqrt_le_factorial (mul_pos hε hηc) hr _)) (by positivity)
    _ = (‖a n‖ * (((2 * (N - n)).factorial : ℝ) / (ε * c) ^ (2 * (N - n)))) *
          (‖z‖ ^ n * ‖z‖ ^ (N - n)) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hn]

/-- The cutoff has norm at most two throughout the rotated slit plane. -/
private theorem borelRittTerm_norm_le_two (a : ℕ → ℂ) (θ : ℝ) (n : ℕ) {z : ℂ}
    (hz : borelRittRotate θ z ∈ Complex.slitPlane) :
    ‖borelRittTerm a θ n z‖ ≤ (2 * ‖a n‖) * ‖z‖ ^ n := by
  have hre : 0 ≤ ((borelRittParameter a n : ℂ) * borelRittInverseRoot θ z).re := by
    rw [Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (borelRittParameter_pos a n).le (borelRittInverseRoot_re_nonneg hz)
  have hnorm : ‖Complex.exp (-(borelRittParameter a n : ℂ) * borelRittInverseRoot θ z)‖ ≤ 1 := by
    rw [neg_mul, Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
    exact neg_nonpos.mpr hre
  rw [borelRittTerm, norm_mul, norm_mul, norm_pow]
  calc
    _ ≤ (‖a n‖ * ‖z‖ ^ n) * 2 :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by rw [norm_one]; linarith))
        (by positivity)
    _ = _ := by ring

/-- The tail beginning after order `N` has a bound of order `N` inside the unit disk. -/
private theorem borelRittTail_norm_le (a : ℕ → ℂ) (θ : ℝ) (N : ℕ) {z : ℂ}
    (hz : borelRittRotate θ z ∈ Complex.slitPlane) (hρ : ‖z‖ ≤ 1) :
    ‖∑' m, borelRittTerm a θ (m + (N + 1)) z‖ ≤
      (∑' m : ℕ, (1 : ℝ) / m.factorial) * ‖z‖ ^ N := by
  have hz0 : z ≠ 0 := fun h ↦ (Complex.mem_slitPlane_iff_arg.mp hz).2
    (by simp [borelRittRotate, h])
  have hrootpos : 0 < Real.sqrt ‖z‖ := Real.sqrt_pos.2 (norm_pos_iff.mpr hz0)
  have hw : ‖z‖ * ‖borelRittInverseRoot θ z‖ ≤ 1 := by
    rw [norm_borelRittInverseRoot θ z hz0]
    have heq : ‖z‖ * (Real.sqrt ‖z‖)⁻¹ = Real.sqrt ‖z‖ := by
      rw [← div_eq_mul_inv, div_eq_iff hrootpos.ne', ← pow_two, Real.sq_sqrt (norm_nonneg _)]
    rw [heq]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hρ
  let F (m : ℕ) := borelRittTerm a θ (m + (N + 1)) z
  have hF (m : ℕ) : ‖F m‖ ≤ ((1 : ℝ) / m.factorial) * ‖z‖ ^ N := by
    refine (norm_borelRittTerm_le a θ _ hz).trans ?_
    calc
      _ = (1 / ((m + (N + 1)).factorial : ℝ)) * ‖z‖ ^ N *
          (‖z‖ ^ m * (‖z‖ * ‖borelRittInverseRoot θ z‖)) := by
        simp only [pow_add, pow_one]
        ring
      _ ≤ (1 / ((m + (N + 1)).factorial : ℝ)) * ‖z‖ ^ N :=
        mul_le_of_le_one_right (by positivity)
          ((mul_le_mul_of_nonneg_left hw (by positivity)).trans
            (by rw [mul_one]; exact pow_le_one₀ (norm_nonneg _) hρ))
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.factorial_le (Nat.le_add_right m (N + 1)))) (by positivity)
  have hs₁ : Summable (fun m : ℕ ↦ (1 : ℝ) / m.factorial) := by
    simpa only [one_pow] using Real.summable_pow_div_factorial 1
  have hs := hs₁.mul_right (‖z‖ ^ N)
  have hsF : Summable (fun m ↦ ‖F m‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hF hs
  exact (norm_tsum_le_tsum_norm hsF).trans
    ((hsF.tsum_le_tsum hF hs).trans_eq tsum_mul_right)

/-- **50.6**: Borel–Ritt realization on a sector of opening `ω < 2π`. For `ω ≤ 0` the
expansion condition is vacuous. -/
theorem borel_ritt (a : ℕ → ℂ) (θ : ℝ) {ω : ℝ} (hωπ : ω < 2 * Real.pi) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (complexSector θ ω) ∧
      HasSectorialPowerExpansion f a θ ω := by
  refine ⟨fun z ↦ ∑' n, borelRittTerm a θ n z, ?_, ?_⟩
  · exact (borelRittSum_differentiableOn a θ).mono
      (fun _ hz ↦ borelRittRotate_mem_slitPlane_of_mem_sector hωπ hz)
  intro η hη hηω N
  have hηπ := hηω.trans hωπ
  let D (n : ℕ) : ℝ := ‖a n‖ * (((2 * (N - n)).factorial : ℝ) /
    (borelRittParameter a n * Real.cos (η / 4)) ^ (2 * (N - n)))
  let S := ∑ n ∈ Finset.range N, D n
  let T := ∑' m : ℕ, (1 : ℝ) / m.factorial
  let C := S + (2 * ‖a N‖) + T + 1
  have hηc : 0 < Real.cos (η / 4) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hD (n : ℕ) : 0 ≤ D n := by
    dsimp only [D]
    exact mul_nonneg (norm_nonneg _) (div_nonneg (by positivity)
      (pow_nonneg (mul_nonneg (borelRittParameter_pos a n).le hηc.le) _))
  have hS : 0 ≤ S := Finset.sum_nonneg fun n _ ↦ hD n
  have hT : 0 ≤ T := tsum_nonneg fun _ ↦ by positivity
  have hC : 0 < C := by
    dsimp only [C]
    linarith [norm_nonneg (a N)]
  refine ⟨C, 1, hC, zero_lt_one, fun z hz hρ ↦ ?_⟩
  have hsector : z ∈ complexSector θ ω := ⟨hz.1, hz.2.trans_lt (by linarith)⟩
  have hslit := borelRittRotate_mem_slitPlane_of_mem_sector hωπ hsector
  let H := ∑ n ∈ Finset.range N, (borelRittTerm a θ n z - a n * z ^ n)
  let U := ∑' m, borelRittTerm a θ (m + (N + 1)) z
  have hhead : ‖H‖ ≤ S * ‖z‖ ^ N := by
    refine (norm_sum_le _ _).trans ?_
    dsimp only [S]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun n hn ↦
      borelRitt_head_error_le a θ hη hηπ hz (Finset.mem_range.mp hn).le
  have hsplit : (∑' n, borelRittTerm a θ n z) - ∑ n ∈ Finset.range N, a n * z ^ n =
      H + borelRittTerm a θ N z + U := by
    dsimp only [H, U]
    rw [← (borelRittTerm_summable a θ hslit).sum_add_tsum_nat_add (N + 1),
      Finset.sum_range_succ, Finset.sum_sub_distrib]
    abel
  calc
    _ = ‖H + borelRittTerm a θ N z + U‖ := congrArg norm hsplit
    _ ≤ (‖H‖ + ‖borelRittTerm a θ N z‖) + ‖U‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (S * ‖z‖ ^ N + (2 * ‖a N‖) * ‖z‖ ^ N) + T * ‖z‖ ^ N :=
      add_le_add (add_le_add hhead (borelRittTerm_norm_le_two a θ N hslit))
        (borelRittTail_norm_le a θ N hslit hρ.le)
    _ ≤ _ := by
      rw [← add_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end BorelRitt

/-- The inverse powers `x ^ (-(n + α))` form an asymptotic scale at infinity. -/
theorem isAsymptoticScale_rpow_neg (α : ℝ) :
    IsAsymptoticScale atTop (fun (n : ℕ) (x : ℝ) ↦ x ^ (-((n : ℝ) + α))) := by
  refine IsAsymptoticScale.of_isLittleO fun n ↦ ?_
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h
    exact ((Real.rpow_pos_of_pos hx _).ne' h).elim
  · refine tendsto_inv_atTop_zero.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hexponent : -(((n + 1 : ℕ) : ℝ) + α) - -((n : ℝ) + α) = -1 := by
      push_cast
      ring
    rw [← Real.rpow_sub hx, hexponent, Real.rpow_neg_one]

section Watson

variable {E : Type*} [NormedAddCommGroup E]

/-- Exponential growth in the tail, with constants that need not be sharp. -/
@[expose]
def HasExponentialTailBound (a : ℝ → E) : Prop :=
  ∃ C c T : ℝ, 0 < C ∧ 0 < T ∧ ∀ t : ℝ, T ≤ t → ‖a t‖ ≤ C * Real.exp (c * t)

/-- The defining property of `CKMA.HasExponentialTailBound`. -/
theorem hasExponentialTailBound_iff {a : ℝ → E} :
    HasExponentialTailBound a ↔
      ∃ C c T : ℝ, 0 < C ∧ 0 < T ∧ ∀ t : ℝ, T ≤ t → ‖a t‖ ≤ C * Real.exp (c * t) :=
  Iff.rfl

/-- An exponential tail bound is a big-O bound by an exponential at infinity. -/
theorem HasExponentialTailBound.exists_isBigO {a : ℝ → E} (h : HasExponentialTailBound a) :
    ∃ c : ℝ, a =O[atTop] fun t ↦ Real.exp (c * t) := by
  obtain ⟨C, c, T, _, _, htail⟩ := h
  refine ⟨c, isBigO_iff.mpr ⟨C, ?_⟩⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using htail t ht

variable [NormedSpace ℝ E]

/-- A real-axis Laplace integral `∫_0^∞ e^{-x t} a(t) dt` with amplitude in a real normed
space. -/
@[expose]
def asymptoticLaplaceIntegral (a : ℝ → E) (x : ℝ) : E :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(x * t)) • a t

/-- The defining formula of `CKMA.asymptoticLaplaceIntegral`. -/
theorem asymptoticLaplaceIntegral_def (a : ℝ → E) (x : ℝ) :
    asymptoticLaplaceIntegral a x = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(x * t)) • a t :=
  rfl

/-- The Gamma integrand remains integrable when its exponential rate is rescaled. -/
private lemma integrableOn_laplace_rpow {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(x * t)) * t ^ (b - 1)) (Set.Ioi 0) := by
  have hi : IntegrableOn (fun t : ℝ ↦ Real.exp (-(x * t)) * (x * t) ^ (b - 1))
      (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff _ 0 hx).mpr (by
      simpa only [mul_zero] using Real.GammaIntegral_convergent hb)
  refine IntegrableOn.congr_fun (hi.const_mul (x ^ (b - 1))⁻¹) (fun t ht ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow hx.le ht.le, mul_left_comm _ (Real.exp _),
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hx _).ne']

/-- The Gamma integral at a positive rate, written using the negative exponent. -/
private lemma integral_laplace_rpow {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    ∫ t : ℝ in Set.Ioi 0, Real.exp (-(x * t)) * t ^ (b - 1) =
      Real.Gamma b * x ^ (-b) := by
  simp only [mul_comm (Real.exp _), Real.integral_rpow_mul_exp_neg_mul_Ioi hb hx,
    one_div, Real.inv_rpow hx.le, Real.rpow_neg hx.le, mul_comm (Real.Gamma b)]

/-- A locally integrable amplitude of exponential growth admits a Laplace weight above its
growth rate. -/
private lemma integrableOn_laplace_weight {a : ℝ → E} {c x : ℝ}
    (hloc : ∀ R : ℝ, 0 < R → IntegrableOn a (Set.Ioo 0 R))
    (htail : a =O[atTop] (fun t ↦ Real.exp (c * t))) (hx : c < x) :
    IntegrableOn (fun t ↦ Real.exp (-(x * t)) • a t) (Set.Ioi 0) := by
  have hloc' : LocallyIntegrableOn a (Set.Ici 0) := by
    intro t ht
    have hR : t < t + 1 := lt_add_one t
    refine ⟨Set.Ici 0 ∩ Set.Iio (t + 1), inter_mem_nhdsWithin _ (Iio_mem_nhds hR), ?_⟩
    exact (integrableOn_Icc_iff_integrableOn_Ioo (a := 0) (b := t + 1)).mpr
      (hloc _ (by linarith [ht.out])) |>.mono_set
      (fun _ hu ↦ ⟨hu.1, hu.2.le⟩)
  have hi := (integrableOn_exp_neg_smul_of_isBigO_exp hloc' htail hx).mono_set
    Set.Ioi_subset_Ici_self
  simpa only [neg_mul] using hi

/-- A weighted power times a vector coefficient is integrable on the positive half-line. -/
private lemma integrableOn_laplace_monomial {b x : ℝ} (hb : 0 < b) (hx : 0 < x) (c : E) :
    IntegrableOn (fun t ↦ Real.exp (-(x * t)) • (t ^ (b - 1) • c)) (Set.Ioi 0) := by
  simp only [smul_smul]
  exact (integrableOn_laplace_rpow hb hx).smul_const c

/-- Integrating a weighted power produces its Gamma factor. -/
private lemma integral_laplace_monomial [CompleteSpace E] {b x : ℝ} (hb : 0 < b) (hx : 0 < x)
    (c : E) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(x * t)) • (t ^ (b - 1) • c) =
      (Real.Gamma b * x ^ (-b)) • c := by
  simp only [smul_smul]
  rw [integral_smul_const, integral_laplace_rpow hb hx]

/-- Beyond the cutoff, the difference between the two Laplace rates gives uniform decay. -/
private lemma laplace_exp_le_mul {x x₀ δ t : ℝ} (hx : 2 * x₀ ≤ x) (hx₀ : 0 < x₀)
    (hδ : 0 ≤ δ) (ht : δ ≤ t) :
    Real.exp (-(x * t)) ≤ Real.exp (-(δ / 2) * x) * Real.exp (-(x₀ * t)) := by
  have hrate : (δ / 2) * x ≤ (x - x₀) * t := calc
    (δ / 2) * x = (x / 2) * δ := by ring
    _ ≤ (x - x₀) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ
    _ ≤ (x - x₀) * t := mul_le_mul_of_nonneg_left ht (by linarith)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- A power bound near zero and one integrable Laplace weight control the full Laplace integral. -/
private lemma laplace_bigO_of_isBigO_rpow {b x₀ : ℝ} (hb : 0 < b) (hx₀ : 0 < x₀)
    {f : ℝ → E}
    (hint : IntegrableOn (fun t ↦ Real.exp (-(x₀ * t)) • f t) (Set.Ioi 0))
    (hzero : f =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ (b - 1)) :
    asymptoticLaplaceIntegral f =O[atTop] fun x : ℝ ↦ x ^ (-b) := by
  obtain ⟨C, hC, hbound⟩ := hzero.exists_pos
  obtain ⟨δ, hδ, hδbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hbound.bound
  let F : ℝ → ℝ := fun t ↦ ‖Real.exp (-(x₀ * t)) • f t‖
  obtain ⟨D, _, hexp⟩ :=
    (isLittleO_exp_neg_mul_rpow_atTop (half_pos hδ) (-b)).isBigO.exists_nonneg
  refine isBigO_iff.mpr ⟨C * Real.Gamma b + D * (∫ t in Set.Ioi 0, F t), ?_⟩
  filter_upwards [hexp.bound, eventually_ge_atTop (2 * x₀)] with x hxe hx
  have hxpos : 0 < x := by linarith
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(x * t)) * t ^ (b - 1)
  let e : ℝ := Real.exp (-(δ / 2) * x)
  have hgi : IntegrableOn g (Set.Ioi 0) := integrableOn_laplace_rpow hb hxpos
  have hF : IntegrableOn F (Set.Ioi 0) := hint.norm
  have hnonneg : 0 ≤ ∫ t in Set.Ioi 0, F t := integral_nonneg fun _ ↦ norm_nonneg _
  have hmajor :
      ‖asymptoticLaplaceIntegral f x‖ ≤ ∫ t in Set.Ioi 0, C * g t + e * F t := by
    apply norm_integral_le_of_norm_le ((hgi.const_mul C).add (hF.const_mul e))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hnonneg' : 0 ≤ C * g t :=
      mul_nonneg hC.le (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
    by_cases htδ : t < δ
    · have hsmall : ‖f t‖ ≤ C * ‖t ^ (b - 1)‖ :=
        hδbound (Set.mem_Ioo.mpr ⟨ht, htδ⟩)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] at hsmall
      calc
        Real.exp (-(x * t)) * ‖f t‖ ≤ C * g t := by
          dsimp only [g]
          rw [mul_left_comm C]
          exact mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le
        _ ≤ C * g t + e * F t := le_add_of_nonneg_right (by dsimp only [e, F]; positivity)
    · have hweight : Real.exp (-(x * t)) ≤ e * Real.exp (-(x₀ * t)) :=
        laplace_exp_le_mul hx hx₀ hδ.le (le_of_not_gt htδ)
      calc
        Real.exp (-(x * t)) * ‖f t‖ ≤ e * F t := by
          simp only [F, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
        _ ≤ C * g t + e * F t := le_add_of_nonneg_left hnonneg'
  calc
    ‖asymptoticLaplaceIntegral f x‖ ≤ C * (Real.Gamma b * x ^ (-b)) +
        e * (∫ t in Set.Ioi 0, F t) := by
      have hg : (∫ t in Set.Ioi 0, g t) = Real.Gamma b * x ^ (-b) :=
        integral_laplace_rpow hb hxpos
      simpa only [integral_add (hgi.const_mul C) (hF.const_mul e), integral_const_mul, hg]
        using hmajor
    _ ≤ (C * Real.Gamma b + D * (∫ t in Set.Ioi 0, F t)) * ‖x ^ (-b)‖ := by
      have he : e ≤ D * ‖x ^ (-b)‖ := by
        simpa only [e, Real.norm_of_nonneg (Real.exp_pos _).le] using hxe
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] at he ⊢
      nlinarith [mul_le_mul_of_nonneg_right he hnonneg]

variable [CompleteSpace E]

/-- **50.9**, finite-order Watson remainder: local power control gives the corresponding
Laplace remainder. The `L¹` condition at zero and exponential tail are explicit. -/
theorem watson_laplace_remainder {α : ℝ} (hα : 0 < α) (N : ℕ) (a : ℝ → E)
    (c : ℕ → E) (hloc : ∀ R : ℝ, 0 < R → IntegrableOn a (Set.Ioo 0 R))
    (htail : HasExponentialTailBound a)
    (hrem : (fun t ↦ a t - ∑ n ∈ Finset.range N, t ^ ((n : ℝ) + α - 1) • c n)
      =O[𝓝[>] (0 : ℝ)] (fun t ↦ t ^ ((N : ℝ) + α - 1))) :
    (fun x ↦ asymptoticLaplaceIntegral a x - ∑ n ∈ Finset.range N,
      x ^ (-((n : ℝ) + α)) • (Real.Gamma ((n : ℝ) + α) • c n))
      =O[atTop] (fun x : ℝ ↦ x ^ (-((N : ℝ) + α))) := by
  obtain ⟨d, htail'⟩ := htail.exists_isBigO
  let P : ℝ → E := fun t ↦ ∑ n ∈ Finset.range N, t ^ ((n : ℝ) + α - 1) • c n
  let f : ℝ → E := fun t ↦ a t - P t
  let x₀ : ℝ := max 1 (d + 1)
  have hx₀ : 0 < x₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hd : d < x₀ := (lt_add_one d).trans_le (le_max_right _ _)
  have hβ (n : ℕ) : 0 < (n : ℝ) + α := by positivity
  have hP {x : ℝ} (hx : 0 < x) :
      IntegrableOn (fun t ↦ Real.exp (-(x * t)) • P t) (Set.Ioi 0) := by
    simp only [P, Finset.smul_sum]
    exact integrable_finsetSum _ fun n _ ↦ integrableOn_laplace_monomial (hβ n) hx (c n)
  have hf : IntegrableOn (fun t ↦ Real.exp (-(x₀ * t)) • f t) (Set.Ioi 0) := by
    exact IntegrableOn.congr_fun ((integrableOn_laplace_weight hloc htail' hd).sub (hP hx₀))
      (fun _ _ ↦ (smul_sub _ _ _).symm) measurableSet_Ioi
  refine (laplace_bigO_of_isBigO_rpow (hβ N) hx₀ hf hrem).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop x₀] with x hx
  have hxpos := hx₀.trans_le hx
  unfold asymptoticLaplaceIntegral
  simp only [f, smul_sub]
  rw [integral_sub (integrableOn_laplace_weight hloc htail' (hd.trans_le hx)) (hP hxpos)]
  simp only [P, Finset.smul_sum]
  rw [integral_finsetSum _ (fun n _ ↦ integrableOn_laplace_monomial (hβ n) hxpos (c n))]
  refine congrArg _ (Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [integral_laplace_monomial (hβ n) hxpos, smul_smul, mul_comm]

/-- **50.9**, Watson's lemma: the full expansion of the Laplace integral in the scale
`x ^ (-(n + α))` at infinity, with coefficients `Γ(n + α) • c n`. -/
theorem watson_laplace_expansion {α : ℝ} (hα : 0 < α) (a : ℝ → E)
    (c : ℕ → E) (hloc : ∀ R : ℝ, 0 < R → IntegrableOn a (Set.Ioo 0 R))
    (htail : HasExponentialTailBound a)
    (hrem : ∀ N : ℕ,
      (fun t ↦ a t - ∑ n ∈ Finset.range N, t ^ ((n : ℝ) + α - 1) • c n)
      =O[𝓝[>] (0 : ℝ)] (fun t ↦ t ^ ((N : ℝ) + α - 1))) :
    HasAsymptoticExpansion atTop (fun (n : ℕ) (x : ℝ) ↦ x ^ (-((n : ℝ) + α)))
      (fun n ↦ Real.Gamma ((n : ℝ) + α) • c n) (asymptoticLaplaceIntegral a) :=
  HasAsymptoticExpansion.of_isBigO fun N ↦ watson_laplace_remainder hα N a c hloc htail (hrem N)

end Watson

section Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A twice differentiable phase at its strict nondegenerate minimum has a continuous,
uniformly positive quadratic factor on the entire compact integration interval. -/
private lemma exists_laplace_quadratic_factor {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Set.Icc a b)) (hcrit : deriv φ t₀ = 0)
    (hsecond : 0 < deriv (deriv φ) t₀)
    (hmin : ∀ t ∈ Set.Icc a b, t ≠ t₀ → φ t₀ < φ t) :
    ∃ (q : ℝ → ℝ) (m : ℝ), 0 < m ∧ ContinuousOn q (Set.Icc a b) ∧
      q t₀ = deriv (deriv φ) t₀ / 2 ∧ (∀ t ∈ Set.Icc a b, m ≤ q t) ∧
      (∀ t : ℝ, φ t - φ t₀ = q t * (t - t₀) ^ 2) := by
  have ht₀' : t₀ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht₀
  have hcont := hφ.contDiffAt (Icc_mem_nhds ht₀.1 ht₀.2)
  have huni : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc (ht₀.1.trans ht₀.2)
  have hd₁ : iteratedDerivWithin 1 φ (Set.Icc a b) t₀ = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv huni (hcont.of_le (by norm_num)) ht₀',
      iteratedDeriv_one, hcrit]
  have hd₂ : iteratedDerivWithin 2 φ (Set.Icc a b) t₀ = deriv (deriv φ) t₀ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv huni hcont ht₀', iteratedDeriv_succ,
      iteratedDeriv_one]
  let d := deriv (deriv φ) t₀ / 2
  have hpoly (t : ℝ) :
      taylorWithinEval φ 2 (Set.Icc a b) t₀ t = φ t₀ + d * (t - t₀) ^ 2 := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, hd₁, hd₂]
    norm_num [d, smul_eq_mul]
    ring
  let q : ℝ → ℝ := fun t ↦ d + (φ t - (φ t₀ + d * (t - t₀) ^ 2)) / (t - t₀) ^ 2
  have hqt : q t₀ = d := by simp [q]
  have hq : ContinuousOn q (Set.Icc a b) := by
    intro t ht
    by_cases htt : t = t₀
    · subst t
      have hlim := Real.taylor_tendsto (convex_Icc a b) ht₀'
        (n := 2) (by simpa using hφ)
      rw [ContinuousWithinAt, hqt]
      simpa only [hpoly, q, add_zero] using tendsto_const_nhds.add hlim
    · have hsq : ContinuousWithinAt (fun y : ℝ ↦ (y - t₀) ^ 2) (Set.Icc a b) t :=
        ((continuous_id.sub continuous_const).pow 2).continuousWithinAt
      exact continuousWithinAt_const.add (((hφ.continuousOn t ht).sub
        (continuousWithinAt_const.add (continuousWithinAt_const.mul hsq))).div hsq
          (pow_ne_zero _ (sub_ne_zero.mpr htt)))
  have hid (t : ℝ) : φ t - φ t₀ = q t * (t - t₀) ^ 2 := by
    by_cases htt : t = t₀
    · simp [htt]
    · dsimp only [q]
      field_simp [sub_ne_zero.mpr htt]
      ring
  obtain ⟨u, hu, humin⟩ := isCompact_Icc.exists_isMinOn ⟨t₀, ht₀'⟩ hq
  refine ⟨q, q u, ?_, hq, hqt, fun t ht ↦ humin ht, hid⟩
  by_cases hut : u = t₀
  · rw [hut, hqt]
    exact half_pos hsecond
  · exact pos_of_mul_pos_left (hid u ▸ sub_pos.mpr (hmin u hu hut)) (sq_nonneg _)

/-- The integration interval in the coordinate `y = √x * (t - t₀)`. -/
private def laplaceScaledInterval (a b t₀ x : ℝ) : Set ℝ :=
  Set.Icc (Real.sqrt x * (a - t₀)) (Real.sqrt x * (b - t₀))

/-- Membership in the rescaled interval is equivalent to membership in the original interval. -/
private lemma mem_laplaceScaledInterval_iff {a b t₀ x y : ℝ} (hx : 0 < x) :
    y ∈ laplaceScaledInterval a b t₀ x ↔ t₀ + y / Real.sqrt x ∈ Set.Icc a b := by
  have hs := Real.sqrt_pos_of_pos hx
  constructor
  · intro hy
    obtain ⟨ha, hb⟩ := hy
    have h₁ := (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using ha : (a - t₀) * _ ≤ y)
    have h₂ := (div_le_iff₀ hs).mpr (by simpa only [mul_comm] using hb : y ≤ (b - t₀) * _)
    exact ⟨by linarith, by linarith⟩
  · intro hy
    have h₁ : a - t₀ ≤ y / Real.sqrt x := by linarith [hy.1]
    have h₂ : y / Real.sqrt x ≤ b - t₀ := by linarith [hy.2]
    exact ⟨by simpa only [mul_comm] using (le_div_iff₀ hs).mp h₁,
      by simpa only [mul_comm] using (div_le_iff₀ hs).mp h₂⟩

/-- The Laplace integrand after rescaling, extended by zero off the integration interval. -/
private def laplaceScaledIntegrand (a b t₀ : ℝ) (q : ℝ → ℝ) (A : ℝ → E) (x : ℝ) : ℝ → E :=
  (laplaceScaledInterval a b t₀ x).indicator fun y ↦
    Real.exp (-q (t₀ + y / Real.sqrt x) * y ^ 2) • A (t₀ + y / Real.sqrt x)

/-- At a fixed rescaled coordinate, the phase and amplitude tend to their values at the minimum. -/
private lemma laplaceScaledIntegrand_tendsto {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    {q : ℝ → ℝ} {A : ℝ → E} (hq : ContinuousOn q (Set.Icc a b))
    (hA : ContinuousOn A (Set.Icc a b)) (y : ℝ) :
    Tendsto (fun x ↦ laplaceScaledIntegrand a b t₀ q A x y) atTop
      (𝓝 (Real.exp (-q t₀ * y ^ 2) • A t₀)) := by
  have hshift : Tendsto (fun x : ℝ ↦ t₀ + y / Real.sqrt x) atTop (𝓝 t₀) := by
    have hdiv := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul y
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero, add_zero] using
      tendsto_const_nhds.add hdiv
  have hmem : ∀ᶠ x in atTop, t₀ + y / Real.sqrt x ∈ Set.Icc a b :=
    hshift.eventually (Icc_mem_nhds ht₀.1 ht₀.2)
  have hw := tendsto_nhdsWithin_iff.mpr ⟨hshift, hmem⟩
  have ht := Set.Ioo_subset_Icc_self ht₀
  have hphase := (((hq t₀ ht).tendsto.comp hw).neg.mul_const (y ^ 2)).rexp
  have hlimit := hphase.smul ((hA t₀ ht).tendsto.comp hw)
  refine hlimit.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hmem] with x hx hxmem
  rw [laplaceScaledIntegrand, Set.indicator_of_mem ((mem_laplaceScaledInterval_iff hx).mpr hxmem)]
  rfl

/-- A positive lower bound on the rescaled phase yields an integrable Gaussian majorant. -/
private lemma integral_laplaceScaledIntegrand_tendsto [CompleteSpace E] {a b t₀ m : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo a b) {q : ℝ → ℝ} {A : ℝ → E} (hq : ContinuousOn q (Set.Icc a b))
    (hA : ContinuousOn A (Set.Icc a b)) (hm : 0 < m)
    (hmq : ∀ t ∈ Set.Icc a b, m ≤ q t) :
    Tendsto (fun x ↦ ∫ y, laplaceScaledIntegrand a b t₀ q A x y) atTop
      (𝓝 (Real.sqrt (Real.pi / q t₀) • A t₀)) := by
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩ hA.norm
  have hmass : (∫ y : ℝ, Real.exp (-q t₀ * y ^ 2) • A t₀) =
      Real.sqrt (Real.pi / q t₀) • A t₀ := by
    rw [integral_smul_const, integral_gaussian]
  rw [← hmass]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖A u‖ * Real.exp (-m * y ^ 2))
    ?_ ?_ ((integrable_exp_neg_mul_sq hm).const_mul _) (ae_of_all _ fun y ↦
      laplaceScaledIntegrand_tendsto ht₀ hq hA y)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hmaps : Set.MapsTo (fun y ↦ t₀ + y / Real.sqrt x)
        (laplaceScaledInterval a b t₀ x) (Set.Icc a b) :=
      fun _ hy ↦ (mem_laplaceScaledInterval_iff hx).mp hy
    have hshift : ContinuousOn (fun y ↦ t₀ + y / Real.sqrt x) (laplaceScaledInterval a b t₀ x) :=
      by fun_prop
    have hweight := ((hq.comp hshift hmaps).neg.mul (continuousOn_id.pow 2)).rexp
    have hs : MeasurableSet (laplaceScaledInterval a b t₀ x) := measurableSet_Icc
    exact (aestronglyMeasurable_indicator_iff hs).mpr <|
      (hweight.smul (hA.comp hshift hmaps)).aestronglyMeasurable hs
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    filter_upwards with y
    by_cases hy : y ∈ laplaceScaledInterval a b t₀ x
    · have ht := (mem_laplaceScaledInterval_iff hx).mp hy
      rw [laplaceScaledIntegrand, Set.indicator_of_mem hy, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (Real.exp _)]
      exact mul_le_mul (hu ht) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (hmq _ ht)) (sq_nonneg _))) (Real.exp_pos _).le (norm_nonneg _)
    · rw [laplaceScaledIntegrand, Set.indicator_of_notMem hy, norm_zero]
      positivity

/-- Rescaling converts the normalized Laplace integral into the integral of the scaled integrand. -/
private lemma integral_laplaceScaledIntegrand_eq {a b t₀ x : ℝ} (hab : a ≤ b) (hx : 0 < x)
    {φ q : ℝ → ℝ} (A : ℝ → E) (hq : ∀ t : ℝ, φ t - φ t₀ = q t * (t - t₀) ^ 2) :
    (∫ y, laplaceScaledIntegrand a b t₀ q A x y) =
      (Real.sqrt x * Real.exp (x * φ t₀)) • ∫ t in a..b, Real.exp (-(x * φ t)) • A t := by
  let s := Real.sqrt x
  have hs : 0 < s := Real.sqrt_pos_of_pos hx
  let p : ℝ → E := fun t ↦ Real.exp (-(x * (φ t - φ t₀))) • A t
  have hcomp (y : ℝ) : p (t₀ + y / s) =
      Real.exp (-q (t₀ + y / s) * y ^ 2) • A (t₀ + y / s) := by
    dsimp only [p]
    have hs₂ : s ^ 2 = x := Real.sq_sqrt hx.le
    have he : -(x * (φ (t₀ + y / s) - φ t₀)) = -q (t₀ + y / s) * y ^ 2 := by
      rw [hq, add_sub_cancel_left, div_pow, hs₂]
      field_simp
    rw [he]
  have ha : t₀ + s * (a - t₀) / s = a := by field_simp; ring
  have hb : t₀ + s * (b - t₀) / s = b := by field_simp; ring
  have hnorm (t : ℝ) : p t = Real.exp (x * φ t₀) • (Real.exp (-(x * φ t)) • A t) := by
    dsimp only [p]
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring
  rw [laplaceScaledIntegrand, laplaceScaledInterval, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hab t₀) hs.le)]
  calc
    _ = ∫ y in s * (a - t₀)..s * (b - t₀), p (t₀ + y / s) := by
      congr 1
      funext y
      exact (hcomp y).symm
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_div _ hs.ne' t₀, ha, hb]
      simp only [hnorm, intervalIntegral.integral_smul]
      rw [smul_smul]

/-- **50.11**, leading interior Laplace term, expressed as a scaled limit so that vanishing
amplitude at the minimum is permitted. Higher-order coefficients are not treated here. -/
theorem laplace_interior_minimum [CompleteSpace E] {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo a b) (φ : ℝ → ℝ) (A : ℝ → E)
    (hφ : ContDiffOn ℝ 2 φ (Set.Icc a b)) (hA : ContinuousOn A (Set.Icc a b))
    (hcrit : deriv φ t₀ = 0) (hsecond : 0 < deriv (deriv φ) t₀)
    (hmin : ∀ t ∈ Set.Icc a b, t ≠ t₀ → φ t₀ < φ t) :
    Tendsto (fun x : ℝ ↦ (Real.sqrt x * Real.exp (x * φ t₀)) •
      ∫ t in a..b, Real.exp (-(x * φ t)) • A t)
      atTop (𝓝 (Real.sqrt (2 * Real.pi / deriv (deriv φ) t₀) • A t₀)) := by
  obtain ⟨q, m, hm, hq, hq₀, hmq, hid⟩ :=
    exists_laplace_quadratic_factor ht₀ hφ hcrit hsecond hmin
  have hlim := integral_laplaceScaledIntegrand_tendsto ht₀ hq hA hm hmq
  rw [hq₀, div_div_eq_mul_div, mul_comm Real.pi] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact integral_laplaceScaledIntegrand_eq (ht₀.1.trans ht₀.2).le hx A hid

end Laplace

end CKMA
