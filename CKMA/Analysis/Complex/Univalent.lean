/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Univalent.Loewner.Transition
public import CKMA.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.Conformal.Schwarzian
public import TauCeti.Analysis.Complex.Laurent.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.CircleAverage

import CKMA.Analysis.Complex.Univalent.Loewner
import CKMA.Analysis.Complex.Univalent.Area
import CKMA.Analysis.Complex.Univalent.Koebe
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SquareRoots
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.AutomorphismIsometry
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Schlicht functions and radial Loewner evolution

The normalized schlicht class is governed by the exterior area theorem, Koebe's
quarter theorem, sharp derivative distortion and de Branges's coefficient rigidity.
The Koebe function gives explicit quarter-radius sharpness by omitting `-1/4`.
TauCeti's Schwarzian chain rule and the infinitesimal isometry of disk automorphisms
reduce Nehari's criterion to convexity of the squared norm of an ODE solution along a
real line in a horizontal strip.
Radial Loewner chains have nested univalent images and exponential derivative normalization;
their evolution is described by a measurable normalized Herglotz field. The exterior coefficient
energy uses TauCeti's circle Laurent coefficients `TauCeti.circleLaurentCoeff`.

Sources: GAPS 43.1, 43.3, 43.5, 43.8, 43.21 and 43.31.

## Main definitions

* `CKMA.IsSchlicht`: normalized univalent holomorphic functions on the unit disk.
* `CKMA.koebeFunction`, `CKMA.koebeRotation`: the Koebe function and its rotations.
* `CKMA.exteriorUnitDisk`, `CKMA.IsExteriorSchlicht`, `CKMA.exteriorCoefficientEnergy`: exterior
  schlicht class and Laurent area energy.
* `CKMA.IsRadialLoewnerChain`: radial Loewner subordination chains.

## Main results

* `CKMA.koebeFunction_zero`: the Koebe function vanishes at `0`.
* `CKMA.gronwall_area`: Grönwall's area theorem.
* `CKMA.koebe_quarter`, `CKMA.koebe_quarter_sharp`: Koebe's `1/4`-theorem and its sharpness.
* `CKMA.schlicht_derivative_distortion`: Koebe distortion theorem for derivatives.
* `CKMA.de_branges`: de Branges's theorem on the Bieberbach conjecture.
* `CKMA.nehari_univalent`: Nehari's univalence criterion via the Schwarzian derivative.
* `CKMA.loewner_kufarev`: Loewner–Kufarev differential equation for radial chains.
-/

public section

noncomputable section

namespace CKMA

open Filter Topology MeasureTheory
open scoped BigOperators ENNReal ComplexConjugate

/-- The normalized schlicht class on the unit disk. -/
@[expose]
def IsSchlicht (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f complexUnitDisk ∧ Set.InjOn f complexUnitDisk ∧ f 0 = 0 ∧ deriv f 0 = 1

/-- A schlicht function is holomorphic and injective on the disk with `f 0 = 0`, `f' 0 = 1`. -/
theorem isSchlicht_iff {f : ℂ → ℂ} : IsSchlicht f ↔
    DifferentiableOn ℂ f complexUnitDisk ∧ Set.InjOn f complexUnitDisk ∧ f 0 = 0 ∧
      deriv f 0 = 1 :=
  Iff.rfl

/-- The Koebe extremal function. -/
@[expose]
def koebeFunction (z : ℂ) : ℂ := z / (1 - z) ^ 2

/-- `ζ⁻¹` times the Koebe function at `ζ * z`.
`ζ` is arbitrary. If `ζ = 0`, then `ζ⁻¹ = 0`, so the value is `0`.
If `‖ζ‖ = 1`, this is a rotation of `koebeFunction`. -/
@[expose]
def koebeRotation (ζ z : ℂ) : ℂ := ζ⁻¹ * koebeFunction (ζ * z)

/-- The Koebe function is `z / (1 - z) ^ 2`. -/
theorem koebeFunction_def (z : ℂ) : koebeFunction z = z / (1 - z) ^ 2 :=
  rfl

/-- The rotated Koebe function is `ζ⁻¹ k(ζ z)`. -/
theorem koebeRotation_def (ζ z : ℂ) : koebeRotation ζ z = ζ⁻¹ * koebeFunction (ζ * z) :=
  rfl

/-- The Koebe function vanishes at the origin. -/
theorem koebeFunction_zero : koebeFunction 0 = 0 := by
  simp [koebeFunction]

/-- The exterior disk. -/
@[expose]
def exteriorUnitDisk : Set ℂ := {z | 1 < ‖z‖}

/-- A point lies in the exterior disk exactly when its norm exceeds one. -/
theorem mem_exteriorUnitDisk {z : ℂ} : z ∈ exteriorUnitDisk ↔ 1 < ‖z‖ :=
  Iff.rfl

/-- Exterior schlicht functions, normalized to derivative one at infinity. -/
@[expose]
def IsExteriorSchlicht (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g exteriorUnitDisk ∧ Set.InjOn g exteriorUnitDisk ∧
    ∃ b₀ : ℂ, Tendsto (fun z ↦ g z - z) (cocompact ℂ) (𝓝 b₀)

/-- An exterior schlicht function is holomorphic and injective on `1 < ‖z‖` with
`g z - z` convergent at infinity. -/
theorem isExteriorSchlicht_iff {g : ℂ → ℂ} : IsExteriorSchlicht g ↔
    DifferentiableOn ℂ g exteriorUnitDisk ∧ Set.InjOn g exteriorUnitDisk ∧
      ∃ b₀ : ℂ, Tendsto (fun z ↦ g z - z) (cocompact ℂ) (𝓝 b₀) :=
  Iff.rfl

/-- The nonnegative coefficient energy `∑ n |bₙ|²` in Grönwall's exterior area theorem, with the
Laurent coefficients `bₙ` of `g` at infinity taken on the circle of radius `2`. -/
@[expose]
def exteriorCoefficientEnergy (g : ℂ → ℂ) : ℝ≥0∞ :=
  ∑' n : ℕ, (n + 1 : ℝ≥0∞) *
    ENNReal.ofReal (‖TauCeti.circleLaurentCoeff g 0 2 (-((n + 1 : ℕ) : ℤ))‖ ^ 2)

/-- The coefficient energy is the weighted sum of the squared exterior Laurent coefficients. -/
theorem exteriorCoefficientEnergy_def (g : ℂ → ℂ) :
    exteriorCoefficientEnergy g = ∑' n : ℕ, (n + 1 : ℝ≥0∞) *
      ENNReal.ofReal (‖TauCeti.circleLaurentCoeff g 0 2 (-((n + 1 : ℕ) : ℤ))‖ ^ 2) :=
  rfl

section Exterior

open Complex Function Metric Set
open scoped Real

/-- The average after inversion uses inverse radius and unchanged integration orientation. -/
theorem circleAverage_inv_eq (f : ℂ → ℂ) (R : ℝ) :
    Real.circleAverage (fun z ↦ f z⁻¹) 0 R = Real.circleAverage f 0 R⁻¹ := by
  simp only [Real.circleAverage, circleMap_zero_inv]
  congr 1
  rw [intervalIntegral.integral_comp_neg (fun w ↦ f (circleMap 0 R⁻¹ w))]
  have hper : Periodic (fun w ↦ f (circleMap 0 R⁻¹ w)) (2 * π) :=
    fun w ↦ congrArg f (periodic_circleMap 0 R⁻¹ w)
  simpa using hper.intervalIntegral_add_eq (-(2 * π)) 0

/-- A Laurent coefficient around zero is a circle average after multiplication by a power. -/
theorem circleLaurentCoeff_zero_eq_circleAverage (f : ℂ → ℂ) {R : ℝ} (hR : 0 < R) (n : ℤ) :
    TauCeti.circleLaurentCoeff f 0 R n = Real.circleAverage (fun z ↦ z ^ (-n) • f z) 0 R := by
  rw [TauCeti.circleLaurentCoeff_def, Real.circleAverage_eq_circleIntegral hR.ne']
  congr 1
  refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
  have hz0 : z ≠ 0 := ne_of_mem_sphere hz hR.ne'
  simp only [sub_zero, smul_smul]
  rw [sub_eq_add_neg, add_comm, zpow_add₀ hz0, zpow_neg_one]

/-- Inversion reverses the Laurent coefficient index. -/
theorem circleLaurentCoeff_inv_eq (f : ℂ → ℂ) {R : ℝ} (hR : 0 < R) (n : ℤ) :
    TauCeti.circleLaurentCoeff (fun z ↦ f z⁻¹) 0 R n =
      TauCeti.circleLaurentCoeff f 0 R⁻¹ (-n) := by
  rw [circleLaurentCoeff_zero_eq_circleAverage _ hR,
    circleLaurentCoeff_zero_eq_circleAverage _ (inv_pos.mpr hR), ← circleAverage_inv_eq]
  congr 1
  funext z
  rw [neg_neg, inv_zpow, ← zpow_neg]

/-- Positive circle coefficients of a holomorphic function on a disk are Taylor coefficients. -/
theorem circleLaurentCoeff_natCast_eq_taylorCoefficient {h : ℂ → ℂ}
    {r : ℝ} (hr : 0 < r) (hh : DifferentiableOn ℂ h (closedBall 0 r)) (n : ℕ) :
    TauCeti.circleLaurentCoeff h 0 r (n : ℤ) = taylorCoefficient h n := by
  have hpow (z : ℂ) : (z - 0) ^ (-(n : ℤ) - 1) = 1 / (z - 0) ^ (n + 1) := by
    have hi : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hi, zpow_neg, zpow_natCast, one_div]
  simp_rw [TauCeti.circleLaurentCoeff_def, hpow,
    hh.circleIntegral_one_div_sub_center_pow_smul hr n, taylorCoefficient_def,
    smul_smul, smul_eq_mul]
  rw [div_eq_mul_inv, inv_mul_cancel_left₀ two_pi_I_ne_zero]

/-- Inverting a nonzero point of the open unit disk gives an exterior point. -/
private theorem inv_mem_exteriorUnitDisk {z : ℂ} (hz : z ∈ ball 0 1 \ {0}) :
    z⁻¹ ∈ exteriorUnitDisk := by
  rw [mem_exteriorUnitDisk, norm_inv, one_lt_inv_iff₀]
  exact ⟨norm_pos_iff.mpr hz.2, mem_ball_zero_iff.mp hz.1⟩

/-- Inverting an exterior point gives a nonzero point of the open unit disk. -/
private theorem inv_mem_puncturedUnitDisc {z : ℂ} (hz : z ∈ exteriorUnitDisk) :
    z⁻¹ ∈ ball 0 1 \ {0} := by
  have hnorm := mem_exteriorUnitDisk.mp hz
  have h0 : 0 < ‖z‖ := zero_lt_one.trans hnorm
  exact ⟨mem_ball_zero_iff.mpr (by rw [norm_inv, inv_lt_one_iff₀]; exact Or.inr hnorm),
    inv_ne_zero (norm_pos_iff.mp h0)⟩

/-- The regular part of an exterior schlicht map is holomorphic after inversion through zero. -/
private theorem exists_holomorphic_regular_part {g : ℂ → ℂ} (hg : IsExteriorSchlicht g) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧
      EqOn (fun z ↦ z⁻¹ + h z) (g ∘ Inv.inv) (ball 0 1 \ {0}) := by
  classical
  obtain ⟨hgd, _, b, hb⟩ := isExteriorSchlicht_iff.mp hg
  let q := fun z : ℂ ↦ g z⁻¹ - z⁻¹
  let h := update q 0 b
  have hq : DifferentiableOn ℂ q (ball 0 1 \ {0}) := by
    intro z hz
    have hz' := inv_mem_exteriorUnitDisk hz
    have hopen : IsOpen exteriorUnitDisk := isOpen_lt continuous_const continuous_norm
    have hinv := (hasDerivAt_inv hz.2).differentiableAt
    have hd := ((hgd.differentiableAt (hopen.mem_nhds hz')).comp z hinv).sub hinv
    exact hd.differentiableWithinAt
  have hb' : Tendsto q (𝓝[≠] (0 : ℂ)) (𝓝 b) :=
    hb.comp (Metric.cobounded_eq_cocompact (α := ℂ) ▸ tendsto_inv₀_nhdsNE_zero)
  have hcon : ContinuousAt h 0 := continuousAt_update_same.mpr hb'
  have heq : EqOn h q (ball 0 1 \ {0}) := fun z hz ↦ update_of_ne hz.2 _ _
  refine ⟨h, (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds 0 one_pos)).mp ⟨hq.congr heq, hcon⟩, fun z hz ↦ ?_⟩
  simp only [Function.comp_apply]
  rw [heq hz]
  dsimp only [q]
  abel

/-- The negative Laurent coefficients of a normalized exterior map are the positive Taylor
coefficients of its regular part in the inverse coordinate. -/
private theorem exteriorLaurentCoeff_eq_taylorCoefficient {g h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1))
    (heq : EqOn (fun z ↦ z⁻¹ + h z) (g ∘ Inv.inv) (ball 0 1 \ {0}))
    {n : ℕ} (hn : 0 < n) :
    TauCeti.circleLaurentCoeff g 0 2 (-(n : ℤ)) = taylorCoefficient h n := by
  have hr : (0 : ℝ) < 2 := by norm_num
  have hex : sphere (0 : ℂ) 2 ⊆ exteriorUnitDisk := fun z hz ↦ by
    rw [mem_exteriorUnitDisk, mem_sphere_zero_iff_norm.mp hz]
    norm_num
  have hEq : EqOn g (fun z ↦ z + h z⁻¹) (sphere 0 2) := fun z hz ↦ by
    simpa only [inv_inv, Function.comp_apply] using (heq (inv_mem_puncturedUnitDisc (hex hz))).symm
  have hcont : ContinuousOn (fun z : ℂ ↦ h z⁻¹) (sphere 0 2) := by
    apply hh.continuousOn.comp (continuousOn_id.inv₀ fun z hz ↦ ?_) fun z hz ↦
      (inv_mem_puncturedUnitDisc (hex hz)).1
    exact ne_of_mem_sphere hz hr.ne'
  have hzero : TauCeti.circleLaurentCoeff (fun z : ℂ ↦ z) 0 2 (-(n : ℤ)) = 0 := by
    have hne : -(n : ℤ) ≠ 1 := by omega
    simpa only [sub_zero, zpow_one, smul_eq_mul, mul_one, ite_eq_right hne] using
      TauCeti.circleLaurentCoeff_sub_zpow_smul (1 : ℂ) 0 hr 1 (-(n : ℤ))
  have hci : CircleIntegrable (fun z : ℂ ↦ z) 0 2 :=
    continuous_id.continuousOn.circleIntegrable hr.le
  rw [TauCeti.circleLaurentCoeff_congr hr.le hEq,
    TauCeti.circleLaurentCoeff_add hci
      (hcont.circleIntegrable hr.le), hzero, zero_add, circleLaurentCoeff_inv_eq _ hr,
    neg_neg]
  exact circleLaurentCoeff_natCast_eq_taylorCoefficient (by norm_num)
    (hh.mono (closedBall_subset_ball (by norm_num))) _

/-- The image of the exterior map agrees with that of its inverse-coordinate simple pole. -/
private theorem image_exteriorUnitDisk_eq_image_inv_add {g h : ℂ → ℂ}
    (heq : EqOn (fun z ↦ z⁻¹ + h z) (g ∘ Inv.inv) (ball 0 1 \ {0})) :
    g '' exteriorUnitDisk = (fun z ↦ z⁻¹ + h z) '' (ball 0 1 \ {0}) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hmem := inv_mem_puncturedUnitDisc hz
    exact ⟨z⁻¹, hmem, by simpa only [Function.comp_apply, inv_inv] using heq hmem⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z⁻¹, inv_mem_exteriorUnitDisk hz, (heq hz).symm⟩

/-- The nonnegative coefficient energy is the coerced real sum in the inverse coordinate. -/
private theorem exteriorCoefficientEnergy_eq_ofReal_tsum {g h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1))
    (heq : EqOn (fun z ↦ z⁻¹ + h z) (g ∘ Inv.inv) (ball 0 1 \ {0}))
    (hsum : Summable fun n : ℕ ↦ (n : ℝ) * ‖taylorCoefficient h n‖ ^ 2) :
    exteriorCoefficientEnergy g = ENNReal.ofReal (∑' n : ℕ, n * ‖taylorCoefficient h n‖ ^ 2) := by
  have hs : (∑' n : ℕ, ENNReal.ofReal (n * ‖taylorCoefficient h n‖ ^ 2)) =
      ∑' n : ℕ, ENNReal.ofReal ((n + 1 : ℕ) * ‖taylorCoefficient h (n + 1)‖ ^ 2) := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp
  rw [exteriorCoefficientEnergy_def, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum, hs]
  refine tsum_congr fun n ↦ ?_
  rw [exteriorLaurentCoeff_eq_taylorCoefficient hh heq n.succ_pos,
    ENNReal.ofReal_mul (by positivity)]
  norm_cast

/-- **43.1**: Grönwall's area theorem, with the actual omitted area. -/
theorem gronwall_area {g : ℂ → ℂ} (hg : IsExteriorSchlicht g) :
    exteriorCoefficientEnergy g ≤ 1 ∧
      volume (g '' exteriorUnitDisk)ᶜ = ENNReal.ofReal Real.pi * (1 - exteriorCoefficientEnergy g)
        := by
  obtain ⟨h, hh, heq⟩ := exists_holomorphic_regular_part hg
  have hinj : InjOn (fun z ↦ z⁻¹ + h z) (ball 0 1 \ {0}) := by
    intro z hz w hw he
    rw [heq hz, heq hw] at he
    exact inv_injective (hg.2.1 (inv_mem_exteriorUnitDisk hz) (inv_mem_exteriorUnitDisk hw) he)
  have hsum := summable_mul_norm_taylorCoefficient_sq hh hinj
  have hle := tsum_mul_norm_taylorCoefficient_sq_le hh hinj
  have hnonneg : 0 ≤ ∑' n : ℕ, n * ‖taylorCoefficient h n‖ ^ 2 := tsum_nonneg fun _ ↦ by positivity
  rw [exteriorCoefficientEnergy_eq_ofReal_tsum hh heq hsum]
  refine ⟨ENNReal.ofReal_le_one.mpr hle, ?_⟩
  have ha := measureReal_compl_image_inv_add_unitDisc hh hinj
  rw [image_exteriorUnitDisk_eq_image_inv_add heq]
  have hvol : ENNReal.ofReal (volume.real
      ((fun z : ℂ ↦ z⁻¹ + h z) '' (ball 0 1 \ {0}))ᶜ) =
        volume ((fun z : ℂ ↦ z⁻¹ + h z) '' (ball 0 1 \ {0}))ᶜ :=
    ENNReal.ofReal_toReal ha.1.ne
  rw [← hvol, ha.2, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_sub _ hnonneg,
    ENNReal.ofReal_one]

end Exterior

/-- **43.3**: every normalized schlicht image contains the quarter disk. -/
theorem koebe_quarter {f : ℂ → ℂ} (hf : IsSchlicht f) :
    Metric.ball (0 : ℂ) (1 / 4) ⊆ f '' complexUnitDisk := by
  exact ball_subset_image_of_injOn hf.1 hf.2.1 hf.2.2.1 hf.2.2.2

/-- Sharpness of the quarter radius, witnessed by the actual Koebe function. -/
theorem koebe_quarter_sharp : IsSchlicht koebeFunction ∧
    ∀ r : ℝ, 1 / 4 < r → ¬ Metric.ball (0 : ℂ) r ⊆ koebeFunction '' complexUnitDisk := by
  have hnorm : ∀ z ∈ complexUnitDisk, ‖z‖ < 1 := by
    intro z hz
    simpa only [complexUnitDisk, Metric.mem_ball, dist_zero_right] using hz
  have hden : ∀ z ∈ complexUnitDisk, 1 - z ≠ 0 := by
    intro z hz heq
    have hz1 : z = 1 := (sub_eq_zero.mp heq).symm
    have hh := hnorm z hz
    simp only [hz1, norm_one, lt_self_iff_false] at hh
  have hd : HasDerivAt koebeFunction 1 0 := by
    have hh := (hasDerivAt_id (0 : ℂ)).div
      (((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (0 : ℂ))).pow 2)
      (by norm_num)
    convert! hh using 1
    simp [Pi.sub_def]
  have hsch : IsSchlicht koebeFunction := by
    refine ⟨?_, ?_, koebeFunction_zero, hd.deriv⟩
    · intro z hz
      change DifferentiableWithinAt ℂ (fun w ↦ w / (1 - w) ^ 2) complexUnitDisk z
      have hh : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w) ^ 2) z := by fun_prop
      exact (differentiableAt_id.div hh (pow_ne_zero 2 (hden z hz))).differentiableWithinAt
    · intro z hz w hw heq
      change z / (1 - z) ^ 2 = w / (1 - w) ^ 2 at heq
      have hc := (div_eq_div_iff (pow_ne_zero 2 (hden z hz))
        (pow_ne_zero 2 (hden w hw))).mp heq
      have hp : (z - w) * (1 - z * w) = 0 := by
        calc (z - w) * (1 - z * w) = z * (1 - w) ^ 2 - w * (1 - z) ^ 2 := by ring
          _ = 0 := sub_eq_zero.mpr hc
      have hzw : 1 - z * w ≠ 0 := by
        intro h
        have he : z * w = 1 := (sub_eq_zero.mp h).symm
        have hn : ‖z * w‖ < 1 := by
          calc ‖z * w‖ = ‖z‖ * ‖w‖ := norm_mul _ _
            _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (hnorm z hz).le (norm_nonneg _)
            _ = ‖w‖ := one_mul _
            _ < 1 := hnorm w hw
        simp only [he, norm_one, lt_self_iff_false] at hn
      exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hzw)
  let y : ℂ := -(1 / 4)
  have hnot : y ∉ koebeFunction '' complexUnitDisk := by
    rintro ⟨z, hz, heq⟩
    have hc : z = y * (1 - z) ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 (hden z hz))).mp heq
    have hs : (z + 1) ^ 2 = 0 := by
      calc (z + 1) ^ 2 = 4 * (z - y * (1 - z) ^ 2) := by dsimp only [y]; ring
        _ = 0 := by rw [sub_eq_zero.mpr hc, mul_zero]
    have hzval : z = -1 := eq_neg_of_add_eq_zero_left ((sq_eq_zero_iff).mp hs)
    have hh := hnorm z hz
    simp only [hzval, norm_neg, norm_one, lt_self_iff_false] at hh
  refine ⟨hsch, fun r hr hball ↦ hnot (hball ?_)⟩
  simpa [y, Metric.mem_ball, dist_eq_norm, norm_div] using hr

/-- **43.5**: sharp two-sided derivative distortion at every disk point. -/
theorem schlicht_derivative_distortion {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ complexUnitDisk) :
    (1 - ‖z‖) / (1 + ‖z‖) ^ 3 ≤ ‖deriv f z‖ ∧
      ‖deriv f z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) ^ 3 := by
  exact distortion_le_of_class_S hf.1 hf.2.1 hf.2.2.2 hz

/-- Bieberbach's second coefficient bound, including the Koebe equality case. -/
theorem de_branges_two {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorCoefficient f 2‖ ≤ 2 ∧
      (‖taylorCoefficient f 2‖ = 2 → ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
        Set.EqOn f (koebeRotation ζ) complexUnitDisk) := by
  obtain ⟨hd, hi, h0, h1⟩ := hf
  refine ⟨norm_taylorCoefficient_two_le hd hi h0 h1, fun h2 ↦ ?_⟩
  obtain ⟨ζ, hζ, he⟩ := eqOn_of_norm_taylorCoefficient_two_eq_two hd hi h0 h1 h2
  have hn : ζ ≠ 0 := by
    intro h
    simp [h] at hζ
  refine ⟨ζ, hζ, fun z hz ↦ ?_⟩
  rw [he hz]
  simp only [koebeRotation_def, koebeFunction_def, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hn,
    one_mul]

/-- **43.8**: de Branges's coefficient theorem, including rigidity at one extremal coefficient.
The coefficients are the Taylor coefficients `CKMA.taylorCoefficient f n = f⁽ⁿ⁾(0) / n!`. -/
theorem de_branges {f : ℂ → ℂ} (hf : IsSchlicht f) (n : ℕ) (hn : 2 ≤ n) :
    ‖taylorCoefficient f n‖ ≤ n ∧
      (‖taylorCoefficient f n‖ = n → ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
        Set.EqOn f (koebeRotation ζ) complexUnitDisk) := by
  sorry

section Nehari

open Complex Function Metric Set TauCeti
open scoped InnerProductSpace

section Oscillation

variable {U : Set ℂ} {f r : ℂ → ℂ}

/-- When the derivative of a holomorphic function is a square, the reciprocal root times an
affine function of the original map solves the linear equation with half its Schwarzian. -/
theorem deriv_deriv_sub_div_of_sq_eq_deriv (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hr : AnalyticOnNhd ℂ r U)
    (hrsq : EqOn (fun z ↦ r z ^ 2) (deriv f) U)
    (hrne : ∀ z ∈ U, r z ≠ 0) (c : ℂ) {x : ℂ} (hx : x ∈ U) :
    deriv (deriv (fun z ↦ (f z - c) / r z)) x =
      -(schwarzian f x / 2) * ((f x - c) / r x) := by
  let v := fun z ↦ (f z - c) / r z
  let l := logDeriv r
  have hfv (z : ℂ) (hz : z ∈ U) :
      HasDerivAt v (r z - l z * v z) z := by
    refine (((hf z hz).differentiableAt.hasDerivAt.sub_const c).div
      (hr z hz).differentiableAt.hasDerivAt (hrne z hz)).congr_deriv ?_
    simp only [v, l, logDeriv_apply, ← hrsq hz]
    field_simp [hrne z hz]
  have hld (z : ℂ) (hz : z ∈ U) : DifferentiableAt ℂ l z :=
    (hr z hz).deriv.differentiableAt.div (hr z hz).differentiableAt (hrne z hz)
  have hvs : deriv v =ᶠ[𝓝 x] fun z ↦ r z - l z * v z :=
    eventuallyEq_of_mem (hU.mem_nhds hx) fun z hz ↦ (hfv z hz).deriv
  have hls : logDeriv (deriv f) =ᶠ[𝓝 x] fun z ↦ 2 * l z := by
    filter_upwards [hU.mem_nhds hx] with z hz
    have hd := hrsq.deriv hU hz
    rw [((hr z hz).differentiableAt.hasDerivAt.fun_pow 2).deriv] at hd
    simp only [l, logDeriv_apply, ← hrsq hz, ← hd, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hrne z hz]
  have hdne : deriv f x ≠ 0 := (hrsq hx) ▸ pow_ne_zero _ (hrne x hx)
  have heq : deriv r x = l x * r x := by
    simp only [l, logDeriv_apply, div_mul_cancel₀ _ (hrne x hx)]
  have hS := schwarzian_eq_deriv_logDeriv_deriv_sub (hf x hx) hdne
  rw [hls.deriv_eq, deriv_const_mul_field, hls.eq_of_nhds] at hS
  calc
    deriv (deriv v) x = deriv r x - (deriv l x * v x + l x * (r x - l x * v x)) := by
      rw [hvs.deriv_eq]
      exact ((hr x hx).differentiableAt.hasDerivAt.sub
        ((hld x hx).hasDerivAt.mul (hfv x hx))).deriv
    _ = -(schwarzian f x / 2) * v x := by rw [hS, heq]; ring

/-- Nonpositive real part of the Schwarzian forces injectivity on the real axis when
the derivative has a holomorphic square root on a neighborhood of the axis. -/
theorem injective_comp_ofReal_of_re_schwarzian_nonpos (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hr : AnalyticOnNhd ℂ r U)
    (hrsq : EqOn (fun z ↦ r z ^ 2) (deriv f) U) (hrne : ∀ z ∈ U, r z ≠ 0)
    (hmem : ∀ x : ℝ, (x : ℂ) ∈ U)
    (hS : ∀ x : ℝ, (schwarzian f (x : ℂ)).re ≤ 0) :
    Injective (fun x : ℝ ↦ f (x : ℂ)) := by
  apply Injective.of_lt_imp_ne
  intro a b hab heq
  let v : ℂ → ℂ := fun z ↦ (f z - f (a : ℂ)) / r z
  have hva : v (a : ℂ) = 0 := by simp [v]
  have hvb : v (b : ℂ) = 0 := by simp [v, ← heq]
  have hv : AnalyticOnNhd ℂ v U := fun z hz ↦
    ((hf z hz).sub analyticAt_const).div (hr z hz) (hrne z hz)
  let u : ℝ → ℂ := fun z ↦ v (z : ℂ)
  let u' : ℝ → ℂ := fun z ↦ deriv v (z : ℂ)
  let h : ℝ → ℝ := fun z ↦ ‖u z‖ ^ 2
  have hu (z : ℝ) : HasDerivAt u (u' z) z :=
    (hv _ (hmem z)).differentiableAt.hasDerivAt.comp_ofReal
  have hu' (z : ℝ) : HasDerivAt u' (-(schwarzian f (z : ℂ) / 2) * u z) z := by
    rw [← deriv_deriv_sub_div_of_sq_eq_deriv hU hf hr hrsq hrne _ (hmem z)]
    exact ((hv _ (hmem z)).deriv.differentiableAt.hasDerivAt.comp_ofReal)
  have hd : deriv h = fun z ↦ 2 * ⟪u z, u' z⟫_ℝ := funext fun z ↦ (hu z).norm_sq.deriv
  have hdd (z : ℝ) := ((hu z).inner ℝ (hu' z)).const_mul 2
  have hconv := convexOn_univ_of_deriv2_nonneg (f := h)
    (fun z ↦ (hu z).norm_sq.differentiableAt)
    (by rw [hd]; exact fun z ↦ (hdd z).differentiableAt) (fun z ↦ by
      have hinner : 0 ≤ ⟪u z, -(schwarzian f (z : ℂ) / 2) * u z⟫_ℝ := by
        rw [real_inner_eq_re_inner ℂ, ← smul_eq_mul, inner_smul_right,
          inner_self_eq_norm_sq_to_K, mul_comm, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul]
        apply mul_nonneg (sq_nonneg _)
        simpa [Complex.div_re, Complex.normSq_apply] using
          (show (schwarzian f (z : ℂ)).re / 2 ≤ 0 by linarith [hS z])
      rw [Function.iterate_succ_apply, Function.iterate_one, hd, (hdd z).deriv,
        real_inner_self_eq_norm_sq]
      exact mul_nonneg (by norm_num) (add_nonneg hinner (sq_nonneg _)))
  have hz (z : ℝ) (hz : z ∈ Icc a b) : u z = 0 := by
    apply norm_eq_zero.mp
    have hle := hconv.le_on_segment (mem_univ a) (mem_univ b) (by
      simpa only [segment_eq_Icc hab.le] using hz)
    have : ‖u z‖ ^ 2 ≤ 0 := by simpa [h, u, hva, hvb] using hle
    nlinarith
  have ha : u' a = 0 := by
    have hs : u =ᶠ[𝓝[Icc a b] a] fun _ ↦ 0 :=
      eventually_of_mem self_mem_nhdsWithin fun z hz' ↦ hz z hz'
    rw [← (hu a).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab a ⟨le_rfl, hab.le⟩),
      hs.derivWithin_eq (hz a ⟨le_rfl, hab.le⟩), derivWithin_fun_const, Pi.zero_apply]
  have h₁ : u' a = r (a : ℂ) := by
    have ht := ((hf _ (hmem a)).differentiableAt.hasDerivAt.sub_const (f (a : ℂ))).fun_div
      (hr _ (hmem a)).differentiableAt.hasDerivAt (hrne _ (hmem a))
    simp only [u', v, ht.deriv, ← hrsq (hmem a), sub_self, zero_mul, sub_zero]
    field_simp [hrne _ (hmem a)]
  exact hrne _ (hmem a) (h₁ ▸ ha)

end Oscillation


section Strip

/-- The horizontal strip on which the hyperbolic tangent maps into the unit disc. -/
private def tanhStrip : Set ℂ := {z | -(Real.pi / 4) < z.im ∧ z.im < Real.pi / 4}

/-- The strip is open. -/
private theorem isOpen_tanhStrip : IsOpen tanhStrip := by
  exact isOpen_Ioo.preimage Complex.continuous_im

/-- The strip contains the real axis. -/
private theorem ofReal_mem_tanhStrip (x : ℝ) : (x : ℂ) ∈ tanhStrip := by
  simp only [tanhStrip, mem_ofPred_eq, Complex.ofReal_im]
  constructor <;> linarith [Real.pi_pos]

/-- The strip is simply connected by convexity. -/
private theorem isSimplyConnected_tanhStrip : IsSimplyConnected tanhStrip := by
  have hc : Convex ℝ tanhStrip :=
    (convex_Ioo (-(Real.pi / 4)) (Real.pi / 4)).linear_preimage Complex.imCLM.toLinearMap
  exact hc.isSimplyConnected ⟨0, by simpa using ofReal_mem_tanhStrip 0⟩

/-- The exponential of twice a strip point lies in the right half-plane. -/
private theorem exp_two_mul_re_pos {z : ℂ} (hz : z ∈ tanhStrip) :
    0 < (Complex.exp (2 * z)).re := by
  rw [Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h₁ : -(Real.pi / 4) < z.im := hz.1
  have h₂ : z.im < Real.pi / 4 := hz.2
  have him : (2 * z).im = 2 * z.im := by norm_num [Complex.mul_im]
  rw [him, mem_Ioo]
  exact ⟨by linarith, by linarith⟩

/-- The Cayley formula for the hyperbolic tangent. -/
theorem tanh_eq_exp_two_mul (z : ℂ) :
    Complex.tanh z = (Complex.exp (2 * z) - 1) / (Complex.exp (2 * z) + 1) := by
  rw [Complex.tanh_eq_sinh_div_cosh, Complex.sinh, Complex.cosh,
    div_div_div_cancel_right₀ two_ne_zero, Complex.exp_neg, two_mul, Complex.exp_add]
  rw [← mul_div_mul_right _ _ (Complex.exp_ne_zero z)]
  rw [sub_mul, add_mul, inv_mul_cancel₀ (Complex.exp_ne_zero z)]

/-- The denominator of the Cayley formula is nonzero on the strip. -/
private theorem exp_two_mul_add_one_ne_zero {z : ℂ} (hz : z ∈ tanhStrip) :
    Complex.exp (2 * z) + 1 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  linarith [exp_two_mul_re_pos hz]

/-- The hyperbolic tangent maps the strip into the unit disc. -/
private theorem mapsTo_tanh_tanhStrip : MapsTo Complex.tanh tanhStrip complexUnitDisk := by
  intro z hz
  have hp := exp_two_mul_re_pos hz
  rw [complexUnitDisk, mem_ball_zero_iff, tanh_eq_exp_two_mul, norm_div,
    div_lt_one (norm_pos_iff.mpr (exp_two_mul_add_one_ne_zero hz))]
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, sub_zero, add_zero]
  nlinarith

/-- The derivative of the hyperbolic tangent on the strip is one minus the square of its value. -/
private theorem hasDerivAt_tanh_on_tanhStrip {z : ℂ} (hz : z ∈ tanhStrip) :
    HasDerivAt Complex.tanh (1 - Complex.tanh z ^ 2) z := by
  have he := (Complex.hasDerivAt_exp (2 * z)).comp z ((hasDerivAt_id z).const_mul 2)
  rw [funext tanh_eq_exp_two_mul]
  refine ((he.sub_const 1).div (he.add_const 1) (exp_two_mul_add_one_ne_zero hz)).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp [exp_two_mul_add_one_ne_zero hz]
  ring

/-- On the strip the hyperbolic tangent is holomorphic. -/
private theorem analyticOnNhd_tanh_tanhStrip : AnalyticOnNhd ℂ Complex.tanh tanhStrip :=
  (show DifferentiableOn ℂ Complex.tanh tanhStrip from fun _ hz ↦
    (hasDerivAt_tanh_on_tanhStrip hz).differentiableAt.differentiableWithinAt).analyticOnNhd
      isOpen_tanhStrip

/-- The derivative of the hyperbolic tangent is nonzero on the strip. -/
private theorem deriv_tanh_ne_zero {z : ℂ} (hz : z ∈ tanhStrip) : deriv Complex.tanh z ≠ 0 := by
  rw [(hasDerivAt_tanh_on_tanhStrip hz).deriv]
  intro h
  have hnorm := congrArg norm (sub_eq_zero.mp h)
  have hlt : ‖Complex.tanh z‖ < 1 := mem_ball_zero_iff.mp (mapsTo_tanh_tanhStrip hz)
  rw [norm_one, norm_pow] at hnorm
  nlinarith [norm_nonneg (Complex.tanh z)]

/-- On the real axis the norm of the derivative equals one minus the squared modulus of the
hyperbolic tangent. -/
private theorem norm_deriv_tanh_ofReal (t : ℝ) :
    ‖deriv Complex.tanh (t : ℂ)‖ = 1 - ‖Complex.tanh (t : ℂ)‖ ^ 2 := by
  have hmem := ofReal_mem_tanhStrip t
  rw [(hasDerivAt_tanh_on_tanhStrip hmem).deriv, ← Complex.ofReal_tanh,
    ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_of_nonneg]
  have hlt : ‖Complex.tanh (t : ℂ)‖ < 1 := mem_ball_zero_iff.mp (mapsTo_tanh_tanhStrip hmem)
  simpa only [← Complex.ofReal_tanh, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    (one_sub_sq_norm_pos_of_norm_lt_one hlt).le

/-- The Schwarzian of the complex exponential is the constant negative one half. -/
theorem schwarzian_exp (z : ℂ) : schwarzian Complex.exp z = -(1 / 2 : ℂ) := by
  have hd : deriv Complex.exp = Complex.exp := funext fun w ↦ (Complex.hasDerivAt_exp w).deriv
  have h₂ : iteratedDeriv 2 Complex.exp = Complex.exp := by
    rw [iteratedDeriv_succ', hd, iteratedDeriv_one, hd]
  have h₃ : iteratedDeriv 3 Complex.exp = Complex.exp := by
    rw [iteratedDeriv_succ', hd, h₂]
  rw [schwarzian_eq_div_sub_sq, h₂, h₃, hd, div_self (Complex.exp_ne_zero z)]
  ring

/-- The Schwarzian of the hyperbolic tangent is negative two on the strip. -/
private theorem schwarzian_tanh {z : ℂ} (hz : z ∈ tanhStrip) :
    schwarzian Complex.tanh z = -2 := by
  rw [funext tanh_eq_exp_two_mul]
  have he : AnalyticAt ℂ (fun w ↦ Complex.exp (2 * w)) z :=
    analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)
  have hC := schwarzian_moebius (a := 1) (b := -1) (c := 1) (d := 1)
    (by norm_num) he (by simpa only [one_mul] using exp_two_mul_add_one_ne_zero hz)
  simp only [one_mul, ← sub_eq_add_neg] at hC
  rw [hC]
  have haff : AnalyticAt ℂ (fun w : ℂ ↦ 2 * w + 0) z :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have h := schwarzian_comp (f := Complex.exp) analyticAt_cexp haff
    (by rw [Complex.deriv_exp]; exact Complex.exp_ne_zero _)
  rw [schwarzian_exp, schwarzian_affine] at h
  simpa only [Function.comp_def, add_zero, deriv_const_mul_id, zero_add] using
    h.trans (by rw [deriv_add_const, deriv_const_mul_id]; ring)

end Strip


section Coordinates

/-- The scalar Möbius map of the disc with the chosen point sent to zero. -/
private def discMoebius (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

/-- The Möbius map is a self-map of the open disc. -/
private theorem mapsTo_discMoebius {a : ℂ} (ha : ‖a‖ < 1) :
    MapsTo (discMoebius a) complexUnitDisk complexUnitDisk :=
  mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha

/-- The indicated Möbius denominator is nonzero in the disc. -/
private theorem discMoebius_den_ne_zero {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : z ∈ complexUnitDisk) : 1 - conj a * z ≠ 0 :=
  one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_ball_zero_iff.mp hz).le ha

/-- The Möbius map and its derivative are holomorphic, with the derivative nonzero in the disc. -/
private theorem analyticOnNhd_deriv_ne_zero_discMoebius {a : ℂ} (ha : ‖a‖ < 1) :
    AnalyticOnNhd ℂ (discMoebius a) complexUnitDisk ∧
      ∀ z ∈ complexUnitDisk, deriv (discMoebius a) z ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro z hz
    exact (analyticAt_id.sub analyticAt_const).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (discMoebius_den_ne_zero ha hz)
  · intro z hz
    have h := hasDerivAt_unitDiscMoebiusFormula a z (discMoebius_den_ne_zero ha hz)
    have hd : deriv (discMoebius a) z = _ := h.deriv
    rw [hd]
    exact div_ne_zero (discMoebius_den_ne_zero ha (mem_ball_zero_iff.mpr ha))
      (pow_ne_zero _ (discMoebius_den_ne_zero ha hz))

/-- The Schwarzian of the Möbius map vanishes in its regular domain. -/
private theorem schwarzian_discMoebius {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : z ∈ complexUnitDisk) : schwarzian (discMoebius a) z = 0 := by
  have hD : 1 * 1 - (-a) * (-conj a) ≠ 0 := by
    simpa only [one_mul, neg_mul_neg, mul_comm a (conj a)] using
      discMoebius_den_ne_zero ha (mem_ball_zero_iff.mpr ha)
  have h := schwarzian_moebius (f := id) hD (analyticAt_id (z := z))
    (by simpa only [id_eq, neg_mul, ← sub_eq_neg_add] using discMoebius_den_ne_zero ha hz)
  have hi : schwarzian (id : ℂ → ℂ) z = 0 := by
    simpa only [one_mul, add_zero, Function.id_def] using schwarzian_affine (1 : ℂ) 0 z
  unfold discMoebius
  simpa only [one_mul, id_eq, neg_mul, ← sub_eq_neg_add, ← sub_eq_add_neg, hi] using h

/-- A rotation of the hyperbolic tangent followed by a disc Möbius map. -/
private def stripDiscParam (a e : ℂ) : ℂ → ℂ :=
  discMoebius a ∘ (fun z ↦ e * Complex.tanh z)

/-- Multiplication by a unit scalar preserves the open disc. -/
private theorem mapsTo_rotated_tanh {e : ℂ} (he : ‖e‖ = 1) :
    MapsTo (fun z ↦ e * Complex.tanh z) tanhStrip complexUnitDisk := by
  intro z hz
  rw [complexUnitDisk, mem_ball_zero_iff, norm_mul, he, one_mul]
  exact mem_ball_zero_iff.mp (mapsTo_tanh_tanhStrip hz)

/-- The strip parametrization is holomorphic and has nonzero derivative. -/
private theorem analyticOnNhd_deriv_ne_zero_stripDiscParam {a e : ℂ}
    (ha : ‖a‖ < 1) (he : ‖e‖ = 1) :
    AnalyticOnNhd ℂ (stripDiscParam a e) tanhStrip ∧
      ∀ z ∈ tanhStrip, deriv (stripDiscParam a e) z ≠ 0 := by
  obtain ⟨hM, hM'⟩ := analyticOnNhd_deriv_ne_zero_discMoebius ha
  have hT : AnalyticOnNhd ℂ (fun z ↦ e * Complex.tanh z) tanhStrip :=
    fun z hz ↦ analyticAt_const.mul (analyticOnNhd_tanh_tanhStrip z hz)
  have hm := mapsTo_rotated_tanh he
  refine ⟨hM.comp hT hm, fun z hz ↦ ?_⟩
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  rw [stripDiscParam, deriv_comp z (hM _ (hm hz)).differentiableAt (hT _ hz).differentiableAt,
    deriv_const_mul_field]
  exact mul_ne_zero (hM' _ (hm hz)) (mul_ne_zero he0 (deriv_tanh_ne_zero hz))

/-- The parametrization has Schwarzian negative two and normalizes Poincaré speed on the axis. -/
private theorem schwarzian_norm_deriv_stripDiscParam {a e : ℂ}
    (ha : ‖a‖ < 1) (he : ‖e‖ = 1) (t : ℝ) :
    schwarzian (stripDiscParam a e) (t : ℂ) = -2 ∧
      ‖deriv (stripDiscParam a e) (t : ℂ)‖ = 1 - ‖stripDiscParam a e (t : ℂ)‖ ^ 2 := by
  let z : ℂ := t
  have hz := ofReal_mem_tanhStrip t
  have hmem := mapsTo_rotated_tanh he hz
  have hmem' : ‖e * Complex.tanh z‖ < 1 := mem_ball_zero_iff.mp hmem
  obtain ⟨hM, hM'⟩ := analyticOnNhd_deriv_ne_zero_discMoebius ha
  have hT : AnalyticAt ℂ (fun w ↦ e * Complex.tanh w) z :=
    analyticAt_const.mul (analyticOnNhd_tanh_tanhStrip _ hz)
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  constructor
  · have h := schwarzian_comp (f := discMoebius a) (g := fun w ↦ e * Complex.tanh w)
      (x := z) (hM _ hmem) hT (hM' _ hmem)
    rw [stripDiscParam, h,
      schwarzian_discMoebius ha hmem, zero_mul, zero_add]
    have ht : schwarzian Complex.tanh z = -2 := schwarzian_tanh hz
    simpa only [add_zero, ht] using
      schwarzian_const_mul_add (b := 0) (f := Complex.tanh) (x := z) he0
  · rw [stripDiscParam, deriv_comp z (hM _ hmem).differentiableAt hT.differentiableAt,
      deriv_const_mul_field, norm_mul, norm_mul, he, one_mul, norm_deriv_tanh_ofReal t]
    have h := norm_deriv_div_one_sub_norm_sq_unitDiscMoebiusFormula_of_norm_lt_one ha hmem'
    have hpos := one_sub_sq_norm_pos_of_norm_lt_one
      (mem_ball_zero_iff.mp (mapsTo_discMoebius ha hmem))
    have hpos' := one_sub_sq_norm_pos_of_norm_lt_one hmem'
    unfold discMoebius at hpos ⊢
    rw [div_eq_div_iff hpos.ne' hpos'.ne', one_mul, norm_mul, he, one_mul] at h
    exact h

/-- Distinct points in the disc lie at distinct real parameters of a strip parametrization. -/
private theorem exists_stripDiscParam {a b : ℂ} (ha : a ∈ complexUnitDisk)
    (hb : b ∈ complexUnitDisk) (hab : a ≠ b) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ∃ t : ℝ, t ≠ 0 ∧
      stripDiscParam (-a) e 0 = a ∧ stripDiscParam (-a) e (t : ℂ) = b := by
  have ha' := mem_ball_zero_iff.mp ha
  let w := discMoebius a b
  have hw := mem_ball_zero_iff.mp (mapsTo_discMoebius ha' hb)
  have hinv : discMoebius (-a) w = b := leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha' hb
  have hw0 : w ≠ 0 := by
    intro he
    apply hab
    simpa [he, discMoebius] using hinv
  have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hcast : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm.ne'
  let e := w / (‖w‖ : ℂ)
  have he : ‖e‖ = 1 := by
    rw [show ‖e‖ = ‖w / (‖w‖ : ℂ)‖ by rfl, norm_div, Complex.norm_of_nonneg hnorm.le,
      div_self hnorm.ne']
  let t := Real.artanh ‖w‖
  have ht : Real.tanh t = ‖w‖ :=
    Real.tanh_artanh ⟨by linarith, hw⟩
  refine ⟨e, he, t, fun hn ↦ ?_, by simp [stripDiscParam, discMoebius], ?_⟩
  · exact hnorm.ne' (by rw [hn, Real.tanh_zero] at ht; exact ht.symm)
  · simp only [stripDiscParam, Function.comp_apply, ← Complex.ofReal_tanh, ht, e,
      div_mul_cancel₀ _ hcast, hinv]

end Coordinates

/-- **43.31**, holomorphic Nehari criterion, with TauCeti's Schwarzian derivative
`TauCeti.schwarzian f = f''' / f' - (3 / 2) (f'' / f')²`. Stated for holomorphic `f`; the
meromorphic spherical version is not covered. -/
theorem nehari_univalent {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f complexUnitDisk)
    (hlocal : ∀ z ∈ complexUnitDisk, deriv f z ≠ 0)
    (hS : ∀ z ∈ complexUnitDisk, (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ 2) :
    Set.InjOn f complexUnitDisk := by
  intro a ha b hb heq
  by_contra hab
  obtain ⟨e, he, t, ht, h₀, ht₁⟩ := exists_stripDiscParam ha hb hab
  let φ := stripDiscParam (-a) e
  have ha' : ‖-a‖ < 1 := by rw [norm_neg]; exact mem_ball_zero_iff.mp ha
  have hmaps : MapsTo φ tanhStrip complexUnitDisk :=
    (mapsTo_discMoebius ha').comp (mapsTo_rotated_tanh he)
  obtain ⟨hφ, hφ'⟩ := analyticOnNhd_deriv_ne_zero_stripDiscParam ha' he
  let F := f ∘ φ
  have hfa := hf.analyticOnNhd isOpen_ball
  have hF : AnalyticOnNhd ℂ F tanhStrip := hfa.comp hφ hmaps
  have hFne : ∀ z ∈ tanhStrip, deriv F z ≠ 0 := by
    intro z hz
    dsimp only [F]
    rw [deriv_comp z (hfa _ (hmaps hz)).differentiableAt (hφ _ hz).differentiableAt]
    exact mul_ne_zero (hlocal _ (hmaps hz)) (hφ' _ hz)
  obtain ⟨r, hr, hrsq⟩ := (isSimplyConnected_tanhStrip.hasHolomorphicSquareRoots
    isOpen_tanhStrip).exists_differentiableOn_sq_eq hF.deriv.differentiableOn (by
      rintro ⟨z, hz, hz₀⟩
      exact hFne z hz hz₀)
  have hrne : ∀ z ∈ tanhStrip, r z ≠ 0 := by
    intro z hz he
    exact hFne z hz (by simpa [he] using (hrsq hz).symm)
  have hSF (x : ℝ) : (schwarzian F (x : ℂ)).re ≤ 0 := by
    have hx := ofReal_mem_tanhStrip x
    have hfx := hmaps hx
    have hmetric := schwarzian_norm_deriv_stripDiscParam ha' he x
    dsimp only [F]
    rw [schwarzian_comp (f := f) (g := φ) (hfa _ hfx) (hφ _ hx) (hlocal _ hfx), hmetric.1,
      add_re, neg_re]
    have hn := Complex.re_le_norm (schwarzian f (φ (x : ℂ)) * deriv φ (x : ℂ) ^ 2)
    have hmetric' : ‖deriv φ (x : ℂ)‖ = 1 - ‖φ (x : ℂ)‖ ^ 2 := hmetric.2
    rw [norm_mul, norm_pow, hmetric',
      mul_comm ‖schwarzian f (φ (x : ℂ))‖] at hn
    have hbound := hn.trans (hS _ hfx)
    have htwo : (2 : ℂ).re = 2 := by norm_num
    rw [htwo, ← sub_eq_add_neg]
    exact sub_nonpos.mpr hbound
  have hinj := injective_comp_ofReal_of_re_schwarzian_nonpos isOpen_tanhStrip
    hF (hr.analyticOnNhd isOpen_tanhStrip) hrsq hrne ofReal_mem_tanhStrip hSF
  apply ht
  apply hinj
  simp only [F, Function.comp_apply, Complex.ofReal_zero, φ, h₀, ht₁]
  exact heq.symm

end Nehari

/-- **43.21**: the Loewner–Kufarev equation with a measurable normalized Herglotz field.
The null set is common to all points of the disk. -/
theorem loewner_kufarev {f : ℝ → ℂ → ℂ} (hf : IsRadialLoewnerChain f) :
    ∃ p : ℂ → ℝ → ℂ,
      (∀ z ∈ complexUnitDisk, Measurable (p z)) ∧
      (∀ t : ℝ, 0 ≤ t → DifferentiableOn ℂ (fun z ↦ p z t) complexUnitDisk ∧
        p 0 t = 1 ∧ ∀ z ∈ complexUnitDisk, 0 ≤ (p z t).re) ∧
      ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ z ∈ complexUnitDisk,
        HasDerivAt (fun s ↦ f s z) (z * deriv (f t) z * p z t) t := by
  exact exists_measurable_loewnerField hf

end CKMA
