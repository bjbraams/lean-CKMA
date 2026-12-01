/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.Schrodinger.Basic
import CKMA.Analysis.PDE.Schrodinger.StrichartzNonendpoint
import CKMA.Analysis.PDE.Schrodinger.StrichartzEndpoint.Dyadic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.PDE.Schrodinger.Strichartz
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.MixedNorm
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# The homogeneous Schrödinger Strichartz endpoint

The spatial dual data are split into dyadic amplitude bands normalized by the
spatial norm at each time. The three dyadic pairing bounds give geometric decay
in the two amplitude-scale offsets. Schur's test combines the bounds across
scales with the square summation of the amplitude weights. Approximation by
time-simple data yields the dual estimate for general integrable data.

* `CKMA.homogeneous_strichartz_endpoint` (**34.24**) gives the global estimate
  for admissible pairs with time exponent two.
-/

public section

noncomputable section

open Set Metric MeasureTheory Filter Function TauCeti
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology ComplexConjugate BigOperators

namespace CKMA.SchrodingerEndpoint

section Endpoint

variable {d : ℕ}
local notation "Space" => EuclideanSpace ℝ (Fin d)
local notation "vol" => (volume : Measure Space)
local notation "timeVol" => (volume : Measure ℝ)
local notation "timeProdVol" => (Measure.prod (volume : Measure ℝ) (volume : Measure ℝ))
local notation "LTwo" => Lp ℂ 2 vol

/-- For the three noncollinear estimates around the endpoint, the smallest linear exponent
decays in both amplitude-scale offsets. -/
private lemma exists_geometric_decay_of_three_exponents {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ ε > 0, ∀ x y : ℝ,
      min (-a * (x + y)) (min (b * x + 2 * b * y) (2 * b * x + b * y)) ≤
        -ε * (|x| + |y|) := by
  let c := min a (3 * b / 2)
  let θ : ℝ := (3 * b / 2) / (a + 3 * b / 2)
  let e := (1 - θ) * b / 2
  have hc : 0 < c := lt_min ha (by positivity)
  have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hθEq : θ * (a + 3 * b / 2) = 3 * b / 2 := div_mul_cancel₀ _ (by positivity)
  have he : 0 < e := by dsimp only [e]; positivity
  let ε := min c e / 2
  refine ⟨ε, half_pos (lt_min hc he), fun x y ↦ ?_⟩
  let s := x + y
  let h := x - y
  let m := min (-a * s) (min (b * x + 2 * b * y) (2 * b * x + b * y))
  have hm₀ : m ≤ -a * s := min_le_left _ _
  have hm₁ : m ≤ b * x + 2 * b * y := (min_le_right _ _).trans (min_le_left _ _)
  have hm₂ : m ≤ 2 * b * x + b * y := (min_le_right _ _).trans (min_le_right _ _)
  have hmD : m ≤ (3 * b / 2) * s - (b / 2) * |h| := by
    rcases le_or_gt 0 h with hh | hh
    · rw [abs_of_nonneg hh]
      change m ≤ (3 * b / 2) * (x + y) - (b / 2) * (x - y)
      linarith
    · rw [abs_of_neg hh]
      change m ≤ (3 * b / 2) * (x + y) - (b / 2) * -(x - y)
      linarith
  have hmS : m ≤ -c * |s| := by
    rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs]
      exact hm₀.trans (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hs)
    · rw [abs_of_neg hs]
      have hB := mul_le_mul_of_nonneg_right (min_le_right a (3 * b / 2)) (neg_nonneg.mpr hs.le)
      linarith [mul_nonneg (show 0 ≤ b / 2 by positivity) (abs_nonneg h)]
  have hmH : m ≤ -e * |h| := by
    have h₁ := mul_le_mul_of_nonneg_left hm₀ hθ
    have h₂ := mul_le_mul_of_nonneg_left hmD (sub_nonneg.mpr hθ1.le)
    have hLin : -θ * a + (1 - θ) * (3 * b / 2) = 0 := by linarith
    have hSum := add_le_add h₁ h₂
    dsimp only [e]
    calc
      _ = θ * m + (1 - θ) * m := by ring
      _ ≤ _ := hSum
      _ = ((-θ * a + (1 - θ) * (3 * b / 2)) * s) - ((1 - θ) * b / 2) * |h| := by ring
      _ = _ := by rw [hLin, zero_mul, zero_sub, neg_mul]
  have hAbs : |x| + |y| ≤ |s| + |h| := by
    have h₁ := abs_add_le s h
    have h₂ := abs_sub_le s 0 h
    rw [show s + h = 2 * x by dsimp only [s, h]; ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h₁
    rw [show s - h = 2 * y by dsimp only [s, h]; ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      sub_zero, zero_sub, abs_neg] at h₂
    linarith
  have hεc : 2 * ε ≤ c := by dsimp only [ε]; linarith [min_le_left c e]
  have hεe : 2 * ε ≤ e := by dsimp only [ε]; linarith [min_le_right c e]
  have hS := mul_le_mul_of_nonneg_right hεc (abs_nonneg s)
  have hH := mul_le_mul_of_nonneg_right hεe (abs_nonneg h)
  have hXY := mul_le_mul_of_nonneg_left hAbs (half_pos (lt_min hc he)).le
  change ε * (|x| + |y|) ≤ ε * (|s| + |h|) at hXY
  change m ≤ _
  linarith only [hmS, hmH, hS, hH, hXY]

private def strichartzDecay (ε ρ : ℝ) (j k : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(k : ℝ) + ρ * (j : ℝ)|))

private lemma tsum_int_natAbs_pow_le (r : ℝ≥0∞) :
    ∑' n : ℤ, r ^ n.natAbs ≤ 2 * (1 - r)⁻¹ := by
  let j (n : ℤ) : Bool × ℕ := (decide (n < 0), n.natAbs)
  have hj : Injective j := by
    intro x y he
    have h₁ : decide (x < 0) = decide (y < 0) := congrArg Prod.fst he
    have h₂ : x.natAbs = y.natAbs := congrArg Prod.snd he
    have hS : x < 0 ↔ y < 0 := by simpa using h₁
    omega
  calc
    _ ≤ ∑' p : Bool × ℕ, r ^ p.2 := tsum_comp_le_tsum_of_injective hj _
    _ = _ := by
      rw [tsum_prod']
      simp only [ENNReal.tsum_geometric, tsum_fintype]
      simp

/-- An absolutely summable exponential weight remains uniformly summable after any
translation and positive rescaling of its integer argument. -/
private lemma exists_tsum_strichartzDecay_shift_le {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ x : ℝ,
      ∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-ε * |x + ρ * (j : ℝ)|)) ≤ D := by
  let b := ENNReal.ofReal ((2 : ℝ) ^ (-ε * ρ))
  have hb : b < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith [mul_pos hε hρ]))
  let A := ENNReal.ofReal ((2 : ℝ) ^ (ε * ρ))
  refine ⟨A * (2 * (1 - b)⁻¹), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hb).ne')), ?_⟩
  intro x
  let n : ℤ := ⌊x / ρ⌋
  let ζ := x / ρ - (n : ℝ)
  have hz₀ : 0 ≤ ζ := sub_nonneg.mpr (Int.floor_le _)
  have hz₁ : ζ ≤ 1 := by
    have h := Int.lt_floor_add_one (x / ρ)
    dsimp only [ζ, n]
    linarith
  have hB (j : ℤ) :
      ENNReal.ofReal ((2 : ℝ) ^ (-ε * |x + ρ * (j : ℝ)|)) ≤ A * b ^ (j + n).natAbs := by
    have he : x + ρ * (j : ℝ) = ρ * (↑(j + n) + ζ) := by
      push_cast
      dsimp only [ζ]
      field_simp
      ring
    have hi : |((j + n : ℤ) : ℝ)| ≤ |↑(j + n) + ζ| + 1 := by
      have := abs_sub_le (↑(j + n) + ζ : ℝ) 0 ζ
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hz₀, add_sub_cancel_right] at this
      linarith
    have hTri : ρ * (↑(j + n).natAbs - 1) ≤ |x + ρ * (j : ℝ)| := by
      rw [he, abs_mul, abs_of_pos hρ]
      apply mul_le_mul_of_nonneg_left _ hρ.le
      have heCast : ((j + n).natAbs : ℝ) = |((j + n : ℤ) : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [heCast]
      linarith
    have hExp : -ε * |x + ρ * (j : ℝ)| ≤ ε * ρ + (-ε * ρ) * ((j + n).natAbs : ℝ) := by
      nlinarith [mul_le_mul_of_nonpos_left hTri (neg_nonpos.mpr hε.le)]
    refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp)).trans_eq ?_
    have hExp' : (2 : ℝ) ^ ((-ε * ρ) * ((j + n).natAbs : ℝ)) =
        ((2 : ℝ) ^ (-ε * ρ)) ^ (j + n).natAbs := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), hExp',
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  calc
    _ ≤ ∑' j : ℤ, A * b ^ (j + n).natAbs := tsum_le_tsum hB
    _ = A * ∑' j : ℤ, b ^ (j + n).natAbs := ENNReal.tsum_mul_left
    _ = A * ∑' j : ℤ, b ^ j.natAbs := by
      rw [show ∑' j : ℤ, b ^ (j + n).natAbs = ∑' j : ℤ, b ^ j.natAbs from
        (Equiv.addRight n).tsum_eq (fun j : ℤ ↦ b ^ j.natAbs)]
    _ ≤ _ := mul_le_mul' le_rfl (tsum_int_natAbs_pow_le b)

private lemma exists_strichartzDecay_sums_le {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ (∀ j, ∑' k, strichartzDecay ε ρ j k ≤ D) ∧
      ∀ k, ∑' j, strichartzDecay ε ρ j k ≤ D := by
  obtain ⟨A, hA, hRows⟩ := exists_tsum_strichartzDecay_shift_le hε (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨B, hB, hCols⟩ := exists_tsum_strichartzDecay_shift_le hε hρ
  refine ⟨max A B, max_lt hA.lt_top hB.lt_top |>.ne, fun j ↦ ?_, fun k ↦ ?_⟩
  · have h := hRows (ρ * (j : ℝ))
    refine le_trans ?_ (le_max_left _ _)
    simpa only [strichartzDecay, one_mul, add_comm] using h
  · exact (hCols k).trans (le_max_right _ _)

/-- The portion of an L² vector in one normalized dyadic amplitude band. -/
private def schrodingerBandSet (p : ℝ) (u : LTwo) (k : ℤ) : Set Space :=
  {x | (eLpNorm u (ENNReal.ofReal p) vol).toReal * dyadicTimeLength k ≤ ‖u x‖ ∧
    ‖u x‖ < (eLpNorm u (ENNReal.ofReal p) vol).toReal * dyadicTimeLength (k + 1)}

private lemma measurableSet_schrodingerBandSet (p : ℝ) (u : LTwo) (k : ℤ) :
    MeasurableSet (schrodingerBandSet p u k) :=
  (measurableSet_le measurable_const (Lp.stronglyMeasurable u).measurable.norm).inter
    (measurableSet_lt (Lp.stronglyMeasurable u).measurable.norm measurable_const)

private def schrodingerBand (p : ℝ) (u : LTwo) (k : ℤ) : LTwo :=
  ((Lp.memLp u).indicator (measurableSet_schrodingerBandSet p u k).nullMeasurableSet).toLp
    ((schrodingerBandSet p u k).indicator u)

private lemma ae_schrodingerBand (p : ℝ) (u : LTwo) (k : ℤ) :
    (schrodingerBand p u k : Space → ℂ) =ᵐ[vol] (schrodingerBandSet p u k).indicator u :=
  (MemLp.coeFn_toLp _)

private lemma eLpNorm_schrodingerBand_eq (p r : ℝ) (u : LTwo) (k : ℤ) :
    eLpNorm (schrodingerBand p u k) (ENNReal.ofReal r) vol =
      eLpNorm u (ENNReal.ofReal r) ((vol).restrict (schrodingerBandSet p u k)) := by
  rw [eLpNorm_congr_ae (ae_schrodingerBand p u k), eLpNorm_indicator_eq_eLpNorm_restrict
    (measurableSet_schrodingerBandSet p u k).nullMeasurableSet]

private lemma schrodingerBandSet_pairwise_disjoint {p : ℝ} {u : LTwo}
    (hA : 0 < (eLpNorm u (ENNReal.ofReal p) vol).toReal) :
    Pairwise (fun i j : ℤ ↦ Disjoint (schrodingerBandSet p u i) (schrodingerBandSet p u j)) := by
  have hMon : Monotone dyadicTimeLength :=
    zpow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2)
  intro k l hkl
  refine disjoint_left.2 fun x hx hy ↦ ?_
  rcases lt_or_gt_of_ne hkl with h | h
  · have hK := mul_le_mul_of_nonneg_left (hMon (show k + 1 ≤ l by omega)) hA.le
    exact (not_lt_of_ge (hK.trans hy.1)) hx.2
  · have hL := mul_le_mul_of_nonneg_left (hMon (show l + 1 ≤ k by omega)) hA.le
    exact (not_lt_of_ge (hL.trans hx.1)) hy.2

private lemma iUnion_schrodingerBandSet_eq {p : ℝ} {u : LTwo}
    (hA : 0 < (eLpNorm u (ENNReal.ofReal p) vol).toReal) :
    (⋃ k : ℤ, schrodingerBandSet p u k) = {x | u x ≠ 0} := by
  let A := (eLpNorm u (ENNReal.ofReal p) vol).toReal
  ext x
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk⟩
    exact norm_pos_iff.mp ((mul_pos hA (dyadicTimeLength_pos k)).trans_le hk.1)
  · intro hx
    let r := ‖u x‖ / A
    have hr : 0 < r := div_pos (norm_pos_iff.mpr hx) hA
    let k := ⌊Real.logb 2 r⌋
    have hL := Int.floor_le (Real.logb 2 r)
    have hU := Int.lt_floor_add_one (Real.logb 2 r)
    refine ⟨k, ?_⟩
    change A * dyadicTimeLength k ≤ ‖u x‖ ∧ ‖u x‖ < A * dyadicTimeLength (k + 1)
    rw [mul_comm A, ← le_div_iff₀ hA, mul_comm A, ← div_lt_iff₀ hA]
    have hL' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hL
    have hU' := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hU
    rw [Real.rpow_logb (by norm_num) (by norm_num) hr, Real.rpow_intCast] at hL'
    rw [Real.rpow_logb (by norm_num) (by norm_num) hr] at hU'
    refine ⟨hL', ?_⟩
    change r < (2 : ℝ) ^ (k + 1)
    rw [← Real.rpow_intCast, Int.cast_add, Int.cast_one]
    exact hU'

private lemma eLpNorm_schrodingerBand_le {p r : ℝ} (u : LTwo) (k : ℤ) :
    eLpNorm (schrodingerBand p u k) (ENNReal.ofReal r) vol ≤ eLpNorm u (ENNReal.ofReal r) vol := by
  rw [eLpNorm_schrodingerBand_eq]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- The spatial Lᵖ mass splits exactly over the amplitude bands. -/
private lemma tsum_schrodingerBand_norm_pow {p : ℝ} (hp : 0 < p) (u : LTwo)
    (hTop : eLpNorm u (ENNReal.ofReal p) vol ≠ ∞) :
    ∑' k, eLpNorm (schrodingerBand p u k) (ENNReal.ofReal p) vol ^ p =
      eLpNorm u (ENNReal.ofReal p) vol ^ p := by
  let q := ENNReal.ofReal p
  let A := eLpNorm u q vol
  have hq : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  by_cases hA : A = 0
  · change ∑' k, eLpNorm (schrodingerBand p u k) q vol ^ p = A ^ p
    have hZ (k : ℤ) : eLpNorm (schrodingerBand p u k) q vol = 0 :=
      nonpos_iff_eq_zero.1 (hA ▸ eLpNorm_schrodingerBand_le u k)
    simp only [hZ, hA, ENNReal.zero_rpow_of_pos hp, tsum_zero]
  have hA' : 0 < A.toReal := ENNReal.toReal_pos hA hTop
  have hF (ν : Measure Space) (hν : ν ≤ vol) :
      eLpNorm u q ν ^ p = ∫⁻ x, ‖u x‖ₑ ^ p ∂ν := by
    symm
    simpa only [q, ENNReal.toReal_ofReal hp.le] using lintegral_rpow_enorm_eq_eLpNorm_rpow
      hq ENNReal.ofReal_ne_top ((Lp.aestronglyMeasurable u).mono_measure hν)
  calc
    _ = ∑' k, ∫⁻ x in schrodingerBandSet p u k, ‖u x‖ₑ ^ p := by
      congr 1
      funext k
      rw [eLpNorm_schrodingerBand_eq]
      exact hF _ Measure.restrict_le_self
    _ = _ := ?_

  rw [← lintegral_iUnion (measurableSet_schrodingerBandSet p u)
    (schrodingerBandSet_pairwise_disjoint hA'), iUnion_schrodingerBandSet_eq hA']
  rw [hF vol le_rfl]
  have hm : MeasurableSet {x | u x ≠ 0} :=
    (measurableSet_eq_fun (Lp.stronglyMeasurable u).measurable measurable_const).compl
  rw [← lintegral_indicator (f := fun x ↦ ‖u x‖ₑ ^ p) hm]
  congr 1
  funext x
  by_cases hx : u x = 0
  · simp [hx, ENNReal.zero_rpow_of_pos hp]
  · simp [hx]

private def schrodingerBandWeight (p : ℝ) (u : LTwo) (k : ℤ) : ℝ≥0∞ :=
  eLpNorm u (ENNReal.ofReal p) vol ^ (1 - p / 2) *
    eLpNorm (schrodingerBand p u k) (ENNReal.ofReal p) vol ^ (p / 2)

/-- A single amplitude-band norm estimate, uniform for spatial exponents at most two. -/
private lemma eLpNorm_schrodingerBand_le_bandWeight {p r : ℝ} (hp : 0 < p)
    (hr : 0 < r) (hr₂ : r ≤ 2) (u : LTwo)
    (hTop : eLpNorm u (ENNReal.ofReal p) vol ≠ ∞) (k : ℤ) :
    eLpNorm (schrodingerBand p u k) (ENNReal.ofReal r) vol ≤
      2 * ENNReal.ofReal (dyadicTimeLength k) ^ (1 - p / r) * schrodingerBandWeight p u k := by
  let A := eLpNorm u (ENNReal.ofReal p) vol
  let B := eLpNorm (schrodingerBand p u k) (ENNReal.ofReal p) vol
  let L := dyadicTimeLength k
  have hL : 0 < L := dyadicTimeLength_pos k
  have hBA : B ≤ A := eLpNorm_schrodingerBand_le u k
  by_cases hA : A = 0
  · have hSet : schrodingerBandSet p u k = ∅ := by
      ext x
      simp [schrodingerBandSet, show (eLpNorm u (ENNReal.ofReal p) vol) = 0 from hA]
    simp [eLpNorm_schrodingerBand_eq, hSet]
  have hA' : 0 < A.toReal := ENNReal.toReal_pos hA hTop
  have hC : 0 < A.toReal * L := mul_pos hA' hL
  let D := (2 : ℝ) ^ r * (A.toReal * L) ^ (r - p)
  have hPow (x : Space) (hx : x ∈ schrodingerBandSet p u k) : ‖u x‖ ^ r ≤ D * ‖u x‖ ^ p := by
    have hxL : A.toReal * L ≤ ‖u x‖ := hx.1
    have hxU : ‖u x‖ ≤ 2 * (A.toReal * L) := by
      have h := hx.2
      change ‖u x‖ < A.toReal * dyadicTimeLength (k + 1) at h
      rw [dyadicTimeLength_succ] at h
      linarith
    have hx₀ : 0 < ‖u x‖ := hC.trans_le hxL
    have hE : ‖u x‖ ^ r = ‖u x‖ ^ (r - p) * ‖u x‖ ^ p := by
      rw [← Real.rpow_add hx₀, sub_add_cancel]
    rw [hE]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    by_cases hpr : p ≤ r
    · calc
        _ ≤ (2 * (A.toReal * L)) ^ (r - p) := Real.rpow_le_rpow (norm_nonneg _) hxU (sub_nonneg.mpr hpr)
        _ = (2 : ℝ) ^ (r - p) * (A.toReal * L) ^ (r - p) := Real.mul_rpow (by norm_num) hC.le
        _ ≤ D := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
          (Real.rpow_nonneg hC.le _)
    · calc
        _ ≤ (A.toReal * L) ^ (r - p) := Real.rpow_le_rpow_of_nonpos hC hxL (by linarith)
        _ ≤ D := le_mul_of_one_le_left (Real.rpow_nonneg hC.le _)
          (Real.one_le_rpow (by norm_num) hr.le)
  let ν := (vol).restrict (schrodingerBandSet p u k)
  have hν := (Lp.aestronglyMeasurable u).restrict (s := schrodingerBandSet p u k)
  have hPowNorm : eLpNorm u (ENNReal.ofReal r) ν ^ r ≤ ENNReal.ofReal D * B ^ p := by
    have hpEq : (∫⁻ x, ‖u x‖ₑ ^ p ∂ν) = B ^ p := by
      simpa only [B, eLpNorm_schrodingerBand_eq, ENNReal.toReal_ofReal hp.le] using
        lintegral_rpow_enorm_eq_eLpNorm_rpow
          (p := ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hν
    have hrEq : (∫⁻ x, ‖u x‖ₑ ^ r ∂ν) = eLpNorm u (ENNReal.ofReal r) ν ^ r := by
      simpa only [ENNReal.toReal_ofReal hr.le] using lintegral_rpow_enorm_eq_eLpNorm_rpow
        (p := ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top hν
    rw [← hrEq, ← hpEq, ← lintegral_const_mul'' _ ((Lp.stronglyMeasurable u).measurable.eNorm.aemeasurable.pow_const p)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurableSet_schrodingerBandSet p u k)] with x hx
    simp only [← ofReal_norm]
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (u x)) hp.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (u x)) hr.le,
      ← ENNReal.ofReal_mul (show 0 ≤ D by positivity)]
    exact ENNReal.ofReal_le_ofReal (hPow x hx)
  have hLe := ENNReal.rpow_le_rpow hPowNorm (inv_nonneg.mpr hr.le)
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _
    (inv_nonneg.mpr hr.le), ← ENNReal.rpow_mul] at hLe
  have hD : ENNReal.ofReal D ^ r⁻¹ = 2 * ENNReal.ofReal L ^ (1 - p / r) * A ^ (1 - p / r) := by
    have hC' : 0 < D := by positivity
    rw [ENNReal.ofReal_rpow_of_pos hC']
    unfold D
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_inv_cancel₀ hr.ne', Real.rpow_one, ← Real.rpow_mul hC.le,
      show (r - p) * r⁻¹ = 1 - p / r by field_simp, Real.mul_rpow hA'.le hL.le,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_pos hA', ENNReal.ofReal_toReal hTop, ← ENNReal.ofReal_rpow_of_pos hL]
    norm_num
    change 2 * (A ^ (1 - p / r) * ENNReal.ofReal L ^ (1 - p / r)) = _
    ac_rfl
  rw [hD, ← eLpNorm_schrodingerBand_eq] at hLe
  refine hLe.trans ?_
  let η := p * r⁻¹ - p / 2
  have hη : 0 ≤ η := by
    have hh : (1 : ℝ) / 2 ≤ 1 / r := one_div_le_one_div_of_le hr hr₂
    dsimp only [η]
    simp only [one_div] at hh
    exact sub_nonneg.mpr (by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hh hp.le)
  have hB : B ^ (p * r⁻¹) = B ^ (p / 2) * B ^ η := by
    rw [← ENNReal.rpow_add_of_nonneg (p / 2) η (by positivity) hη]
    congr 1
    dsimp only [η]
    ring
  have hE : A ^ (1 - p / r) * B ^ (p * r⁻¹) ≤ A ^ (1 - p / 2) * B ^ (p / 2) := by
    rw [hB]
    calc
      _ = A ^ (1 - p / r) * B ^ η * B ^ (p / 2) := by ac_rfl
      _ ≤ A ^ (1 - p / r) * A ^ η * B ^ (p / 2) :=
        mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hBA hη)) le_rfl
      _ = _ := by
        rw [← ENNReal.rpow_add _ _ hA hTop]
        congr 2
        dsimp only [η]
        ring
  rw [mul_assoc]
  exact mul_le_mul' le_rfl hE

private lemma tsum_schrodingerBandWeight_sq {p : ℝ} (hp : 0 < p) (u : LTwo)
    (hTop : eLpNorm u (ENNReal.ofReal p) vol ≠ ∞) :
    ∑' k, schrodingerBandWeight p u k ^ (2 : ℝ) = eLpNorm u (ENNReal.ofReal p) vol ^ (2 : ℝ) := by
  let A := eLpNorm u (ENNReal.ofReal p) vol
  by_cases hA : A = 0
  · have hB (k : ℤ) : eLpNorm (schrodingerBand p u k) (ENNReal.ofReal p) vol = 0 :=
      nonpos_iff_eq_zero.1 (hA ▸ eLpNorm_schrodingerBand_le u k)
    simp [schrodingerBandWeight, hB, hA, A, ENNReal.zero_rpow_of_pos (half_pos hp)]
  have he (k : ℤ) : schrodingerBandWeight p u k ^ (2 : ℝ) =
      A ^ (2 - p) * eLpNorm (schrodingerBand p u k) (ENNReal.ofReal p) vol ^ p := by
    rw [schrodingerBandWeight, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (1 - p / 2) * 2 = 2 - p by ring,
      show p / 2 * 2 = p by ring]
  simp_rw [he]
  rw [ENNReal.tsum_mul_left, tsum_schrodingerBand_norm_pow hp u hTop,
    ← ENNReal.rpow_add _ _ hA hTop, sub_add_cancel]

private def schrodingerTimeBand (p : ℝ) (F : SimpleFunc ℝ LTwo) (k : ℤ) : SimpleFunc ℝ LTwo :=
  F.map (schrodingerBand p · k)

private def schrodingerTimeBandWeight (p : ℝ) (F : SimpleFunc ℝ LTwo) (k : ℤ) : ℝ≥0∞ :=
  eLpNorm (F.map (schrodingerBandWeight p · k) : ℝ → ℝ≥0∞) 2 timeVol

private lemma tsum_schrodingerTimeBandWeight_sq {p : ℝ} (hp : 0 < p)
    (F : SimpleFunc ℝ LTwo) (hF : ∀ t, eLpNorm (F t) (ENNReal.ofReal p) vol ≠ ∞) :
    ∑' k, schrodingerTimeBandWeight p F k ^ (2 : ℝ) =
      schrodingerMixedTwo (ENNReal.ofReal p) F univ ^ (2 : ℝ) := by
  have he (k : ℤ) : schrodingerTimeBandWeight p F k ^ (2 : ℝ) =
      ∫⁻ t, schrodingerBandWeight p (F t) k ^ (2 : ℝ) := by
    symm
    simpa only [schrodingerTimeBandWeight, eNorm_eq_self, ENNReal.toReal_ofNat, SimpleFunc.map_apply] using
      lintegral_rpow_enorm_eq_eLpNorm_rpow (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
        (F.map (schrodingerBandWeight p · k)).stronglyMeasurable.aestronglyMeasurable
  simp_rw [he]
  have hm (k : ℤ) : AEMeasurable (fun t ↦ schrodingerBandWeight p (F t) k ^ (2 : ℝ)) timeVol :=
    (F.map (schrodingerBandWeight p · k)).measurable.aemeasurable.pow_const 2
  rw [← lintegral_tsum hm,
    schrodingerMixedTwo_sq_eq_lintegral F.stronglyMeasurable.aestronglyMeasurable, Measure.restrict_univ]
  exact lintegral_congr fun t ↦ tsum_schrodingerBandWeight_sq hp (F t) (hF t)

private lemma norm_schrodingerBand_le (p : ℝ) (u : LTwo) (k : ℤ) :
    ‖schrodingerBand p u k‖ ≤ ‖u‖ := by
  have h := eLpNorm_schrodingerBand_le (p := p) (r := 2) u k
  rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, ← Lp.eNorm_def, ← Lp.eNorm_def] at h
  exact eNorm_le_iff_norm_le.mp h

private lemma integrable_schrodingerTimeBand {p : ℝ} {F : SimpleFunc ℝ LTwo} (hF : Integrable F)
    (k : ℤ) : Integrable (schrodingerTimeBand p F k) :=
  hF.mono (schrodingerTimeBand p F k).stronglyMeasurable.aestronglyMeasurable
    (.of_forall fun t ↦ norm_schrodingerBand_le p (F t) k)

private lemma schrodingerMixedTwo_schrodingerTimeBand_le {p r : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hr₂ : r ≤ 2) (F : SimpleFunc ℝ LTwo)
    (hF : ∀ t, eLpNorm (F t) (ENNReal.ofReal p) vol ≠ ∞) (k : ℤ) :
    schrodingerMixedTwo (ENNReal.ofReal r) (schrodingerTimeBand p F k) univ ≤
      (2 * ENNReal.ofReal (dyadicTimeLength k) ^ (1 - p / r)) * schrodingerTimeBandWeight p F k := by
  let c : ℝ≥0∞ := 2 * ENNReal.ofReal (dyadicTimeLength k) ^ (1 - p / r)
  rw [schrodingerMixedTwo, Measure.restrict_univ, schrodingerTimeBandWeight,
    ← eLpNorm_const_mul_ennreal (F.map (schrodingerBandWeight p · k)).stronglyMeasurable.aestronglyMeasurable]
  refine eLpNorm_mono_eNorm
    ((schrodingerTimeBand p F k).stronglyMeasurable.aestronglyMeasurable.aemeasurable_eLpNorm_Lp .rfl _).aestronglyMeasurable
    (fun t ↦ ?_)
  simpa only [eNorm_eq_self, schrodingerTimeBand, SimpleFunc.map_apply, c, mul_assoc] using
    eLpNorm_schrodingerBand_le_bandWeight hp hr hr₂ (F t) (hF t) k

private lemma integrable_schrodingerBand {p : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (u : LTwo) (hTop : eLpNorm u (ENNReal.ofReal p) vol ≠ ∞) (k : ℤ) :
    Integrable (schrodingerBand p u k : Space → ℂ) vol := by
  have hFin : eLpNorm (schrodingerBand p u k) 1 vol < ∞ := by
    have h := eLpNorm_schrodingerBand_le_bandWeight hp (show (0 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) ≤ 2 by norm_num) u hTop k
    rw [ENNReal.ofReal_one] at h
    refine h.trans_lt ?_
    unfold schrodingerBandWeight
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num)
      (ENNReal.rpow_ne_top_of_ne_zero
        (ENNReal.ofReal_pos.mpr (dyadicTimeLength_pos k)).ne' ENNReal.ofReal_ne_top).lt_top) <|
      ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) hTop)
        (ENNReal.rpow_lt_top_of_nonneg (half_pos hp).le ((eLpNorm_schrodingerBand_le u k).trans_lt hTop.lt_top).ne)
  exact memLp_one_iff_integrable.mp hFin

private lemma tsum_strichartzDecay_bilinear_le {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ a b : ℤ → ℝ≥0∞,
      (∑' j, ∑' k, ∑' l, a k * b l * (strichartzDecay ε ρ j k * strichartzDecay ε ρ j l)) ≤
        B * (∑' k, a k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∑' l, b l ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨D, hD, hRows, hCols⟩ := exists_strichartzDecay_sums_le hε hρ
  let R := strichartzDecay ε ρ
  let K (k l : ℤ) := ∑' j, R j k * R j l
  have hK (k : ℤ) : ∑' l, K k l ≤ D * D := calc
    _ = ∑' j, R j k * ∑' l, R j l := by
      unfold K
      rw [tsum_comm]
      simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' j, R j k * D := tsum_le_tsum fun j ↦ mul_le_mul' le_rfl (hRows j)
    _ ≤ _ := ENNReal.tsum_mul_right.trans_le (mul_le_mul' (hCols k) le_rfl)
  have hK' (l : ℤ) : ∑' k, K k l ≤ D * D := by simpa only [K, mul_comm] using hK l
  let v : Measure ℤ := Measure.count
  have : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 :=
    by simpa using (show (2 : ℝ).HolderConjugate 2 by
      rw [Real.holderConjugate_iff]; norm_num).ennrealOfReal
  refine ⟨D * D, ENNReal.mul_ne_top hD hD, fun a b ↦ ?_⟩
  have h := lintegral_lintegral_mul_mul_le (μ := v) (ν := v) (k := K)
    (measurable_of_countable (uncurry K)).aemeasurable
    (measurable_of_countable a).aemeasurable (measurable_of_countable b).aemeasurable
    (p := 2) (q := 2)
    (.of_forall fun k ↦ by simpa [v, lintegral_count] using hK k)
    (.of_forall fun l ↦ by simpa [v, lintegral_count] using hK' l)
  have hrw (f : ℤ → ℝ≥0∞) :
      eLpNorm f 2 v = (∑' k, f k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (measurable_of_countable f).aemeasurable.aestronglyMeasurable]
    simp [v, lintegral_count]
  simp only [v, lintegral_count] at h
  rw [hrw a, hrw b, ENNReal.toReal_ofNat, show (1 - (2 : ℝ)⁻¹) = 1 / 2 by norm_num,
    show ((2 : ℝ)⁻¹) = 1 / 2 by norm_num, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h
  refine le_trans ?_ h
  rw [tsum_comm]
  apply tsum_le_tsum
  intro k
  change (∑' j, ∑' l, a k * b l * (R j k * R j l)) ≤ _
  rw [tsum_comm]
  apply tsum_le_tsum
  intro l
  change (∑' j, a k * b l * (R j k * R j l)) ≤ a k * (K k l * b l)
  dsimp only [K]
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  refine le_of_eq (tsum_congr fun j ↦ ?_)
  ac_rfl

private def schrodingerBandPartial (p : ℝ) (u : LTwo) (n : ℕ) : LTwo :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n, schrodingerBand p u k

private def schrodingerBandPartialSet (p : ℝ) (u : LTwo) (n : ℕ) : Set Space :=
  ⋃ k ∈ Finset.Icc (-(n : ℤ)) n, schrodingerBandSet p u k

private lemma measurableSet_schrodingerBandPartialSet (p : ℝ) (u : LTwo) (n : ℕ) :
    MeasurableSet (schrodingerBandPartialSet p u n) :=
  MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_schrodingerBandSet _ _ _

private lemma ae_schrodingerBandPartial (p : ℝ) (u : LTwo) (n : ℕ)
    (hTop : eLpNorm u (ENNReal.ofReal p) vol ≠ ∞) :
    (schrodingerBandPartial p u n : Space → ℂ) =ᵐ[vol]
      (schrodingerBandPartialSet p u n).indicator u := by
  let A := eLpNorm u (ENNReal.ofReal p) vol
  let s := Finset.Icc (-(n : ℤ)) n
  refine (Lp.coeFn_finsetSum s (schrodingerBand p u)).trans ?_
  filter_upwards [ae_all_iff.2 (ae_schrodingerBand p u)] with x hx
  simp only [Finset.sum_apply, hx]
  by_cases hA : A = 0
  · have hb (k : ℤ) : schrodingerBandSet p u k = ∅ := by
      ext y
      simp [schrodingerBandSet, show (eLpNorm u (ENNReal.ofReal p) vol) = 0 from hA]
    simp [schrodingerBandPartialSet, hb]
  have hDisj := schrodingerBandSet_pairwise_disjoint (ENNReal.toReal_pos hA hTop)
  by_cases hh : x ∈ schrodingerBandPartialSet p u n
  · obtain ⟨k, hk, hkx⟩ : ∃ k ∈ s, x ∈ schrodingerBandSet p u k := by
      simpa only [schrodingerBandPartialSet, mem_iUnion, s, exists_prop] using hh
    rw [indicator_of_mem hh, Finset.sum_eq_single k (fun j _ hj ↦ ?_) (fun H ↦ (H hk).elim),
      indicator_of_mem hkx]
    exact indicator_of_notMem (disjoint_left.1 (hDisj hj) · hkx) _
  · rw [indicator_of_notMem hh]
    exact Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem
      (fun hx ↦ hh (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hk, hx⟩⟩)) _

private lemma norm_schrodingerBandPartial_le (p : ℝ) (u : LTwo) (n : ℕ)
    (hTop : eLpNorm u (ENNReal.ofReal p) vol ≠ ∞) :
    ‖schrodingerBandPartial p u n‖ ≤ ‖u‖ := by
  apply eNorm_le_iff_norm_le.mp
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae (ae_schrodingerBandPartial p u n hTop),
    eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_schrodingerBandPartialSet p u n).nullMeasurableSet]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

private lemma tendsto_schrodingerBandPartial {p : ℝ} (hp : 0 < p) (u : LTwo)
    (hTop : eLpNorm u (ENNReal.ofReal p) vol ≠ ∞) :
    Tendsto (schrodingerBandPartial p u) atTop (𝓝 u) := by
  let A := eLpNorm u (ENNReal.ofReal p) vol
  have hFun (n : ℕ) := ae_schrodingerBandPartial p u n hTop
  have hNo (n : ℕ) : ∀ᵐ x ∂vol, ‖schrodingerBandPartial p u n x‖ ≤ ‖u x‖ := by
    filter_upwards [hFun n] with x hx
    rw [hx]
    exact norm_indicator_le_norm_self _ _
  have hZero : ∀ᵐ x ∂vol, A = 0 → u x = 0 := by
    by_cases hA : A = 0
    · exact ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp).ne').1 hA).mono
        (fun x hx _ ↦ hx)
    · exact .of_forall fun _ h ↦ (hA h).elim
  have hConv : ∀ᵐ x ∂vol, Tendsto (fun n ↦ schrodingerBandPartial p u n x) atTop (𝓝 (u x)) := by
    filter_upwards [ae_all_iff.2 hFun, hZero] with x hx hZeroX
    by_cases hA : A = 0
    · have hSet (k : ℤ) : schrodingerBandSet p u k = ∅ := by
        ext y
        simp [schrodingerBandSet, show (eLpNorm u (ENNReal.ofReal p) vol) = 0 from hA]
      have hAll (n : ℕ) : schrodingerBandPartial p u n x = 0 := by
        simp [hx n, schrodingerBandPartialSet, hSet]
      simpa only [hAll, hZeroX hA] using (tendsto_const_nhds (x := (0 : ℂ)))
    by_cases hxu : u x = 0
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [hx n]
      by_cases h : x ∈ schrodingerBandPartialSet p u n <;> simp [h, hxu]
    obtain ⟨k, hk⟩ : ∃ k, x ∈ schrodingerBandSet p u k := by
      have hh := iUnion_schrodingerBandSet_eq (ENNReal.toReal_pos hA hTop)
      exact mem_iUnion.1 (hh ▸ hxu)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k.natAbs] with n hn
    rw [hx n, indicator_of_mem]
    refine mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨Finset.mem_Icc.2 ?_, hk⟩⟩
    have hh : (k.natAbs : ℤ) ≤ n := by exact_mod_cast hn
    rw [← Int.abs_eq_natAbs] at hh
    exact abs_le.mp hh
  have hLp (n : ℕ) : MemLp (schrodingerBandPartial p u n : Space → ℂ) 2 vol := Lp.memLp _
  have h := tendsto_toLp_of_ae_tendsto_of_norm_le (p := 2) (by norm_num)
    hLp (EventuallyEq.rfl : (u : Space → ℂ) =ᵐ[vol] u) hNo hConv
  exact h.congr fun n ↦ Lp.ext (MemLp.coeFn_toLp _)

/-- The sum of absolute pairings at one time scale for two amplitude bands. -/
private lemma exists_schrodingerScaleMass_timeBand_le (hd : 2 < d) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ ε > 0, ∃ ρ > 0,
      ∀ F G : SimpleFunc ℝ LTwo, Integrable F → Integrable G →
        (∀ t, eLpNorm (F t) (ENNReal.ofReal (schrodingerEndpointDualExponent d)) vol ≠ ∞) →
        (∀ t, eLpNorm (G t) (ENNReal.ofReal (schrodingerEndpointDualExponent d)) vol ≠ ∞) →
        ∀ j k l : ℤ,
          schrodingerScaleMass (schrodingerTimeBand (schrodingerEndpointDualExponent d) F k)
              (schrodingerTimeBand (schrodingerEndpointDualExponent d) G l) j ≤
            C * (schrodingerTimeBandWeight (schrodingerEndpointDualExponent d) F k *
              schrodingerTimeBandWeight (schrodingerEndpointDualExponent d) G l) *
              (strichartzDecay ε ρ j k * strichartzDecay ε ρ j l) := by
  let p := schrodingerEndpointDualExponent d
  let a := p - 1
  let b := (1 - p / 2) / 4
  let ρ := (d : ℝ) / (2 * p)
  have hp₁ : 1 < p := (schrodingerEndpointDualExponent_spec hd).1
  have hp₂ : p < 2 := (schrodingerEndpointDualExponent_spec hd).2
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hρ : 0 < ρ := div_pos hd' (by positivity)
  have ha : 0 < a := sub_pos.mpr hp₁
  have hb : 0 < b := by dsimp only [b]; linarith
  let P := p / (1 - b)
  let Q := p / (1 - 2 * b)
  have hB (i : ℝ) (hi₁ : 0 < i) (hi₂ : i ≤ 2) :
      p < p / (1 - i * b) ∧ p / (1 - i * b) < 2 ∧ p / (p / (1 - i * b)) - 1 = -(i * b) := by
    have hu : i * b ≤ 2 * b := mul_le_mul_of_nonneg_right hi₂ hb.le
    have hPos : 0 < 1 - i * b := by
      have hh : i * b ≤ 2 * ((1 - p / 2) / 4) := hu
      linarith
    refine ⟨(lt_div_iff₀ hPos).mpr ?_, (div_lt_iff₀ hPos).mpr ?_, ?_⟩
    · nlinarith [mul_pos (mul_pos hi₁ hb) hp₀]
    · have hh : i * b ≤ 2 * ((1 - p / 2) / 4) := hu
      linarith
    · field_simp
      ring
  obtain ⟨hP, hP₂, hPw⟩ : p < P ∧ P < 2 ∧ p / P - 1 = -b := by
    simpa only [one_mul, P] using hB 1 one_pos one_le_two
  obtain ⟨hQ, hQ₂, hQw⟩ := hB 2 (by norm_num) le_rfl
  change p < Q at hQ
  change Q < 2 at hQ₂
  change p / Q - 1 = -(2 * b) at hQw
  obtain ⟨C₁, hC₁t, hC₁⟩ := exists_schrodingerScaleMass_le_nonendpoint hd hP hP₂ hQ hQ₂
  obtain ⟨C₂, hC₂t, hC₂⟩ := exists_schrodingerScaleMass_le_nonendpoint hd hQ hQ₂ hP hP₂
  let C₀ := 2 * ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2))
  let C := 4 * max C₀ (max C₁ C₂)
  have hC₀t : C₀ ≠ ∞ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  obtain ⟨ε, hε, hDecay⟩ := exists_geometric_decay_of_three_exponents ha hb
  refine ⟨C, ENNReal.mul_ne_top (by norm_num) (max_lt hC₀t.lt_top
    (max_lt hC₁t.lt_top hC₂t.lt_top)).ne, ε, hε, ρ, hρ,
    fun F G hF hG hf hg j k l ↦ ?_⟩
  let U := schrodingerTimeBand p F k
  let V := schrodingerTimeBand p G l
  let A := schrodingerTimeBandWeight p F k
  let B := schrodingerTimeBandWeight p G l
  let x : ℝ := (k : ℝ) + ρ * (j : ℝ)
  let y : ℝ := (l : ℝ) + ρ * (j : ℝ)
  let W (z : ℝ) : ℝ≥0∞ := C * (A * B) * ENNReal.ofReal ((2 : ℝ) ^ z)
  have hW : Monotone W := fun x y h ↦ mul_le_mul' le_rfl
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) h))
  have hIp (r : ℝ) (hr : 0 < r) (hr₂ : r ≤ 2) :
      schrodingerMixedTwo (ENNReal.ofReal r) U univ ≤
        (2 * ENNReal.ofReal (dyadicTimeLength k) ^ (1 - p / r)) * A :=
    schrodingerMixedTwo_schrodingerTimeBand_le hp₀ hr hr₂ F hf k
  have hIq (s : ℝ) (hs : 0 < s) (hs₂ : s ≤ 2) :
      schrodingerMixedTwo (ENNReal.ofReal s) V univ ≤
        (2 * ENNReal.ofReal (dyadicTimeLength l) ^ (1 - p / s)) * B :=
    schrodingerMixedTwo_schrodingerTimeBand_le hp₀ hs hs₂ G hg l
  have hρp : ρ = (1 + (d : ℝ) / 2) / 2 := by
    dsimp only [ρ, p, schrodingerEndpointDualExponent]
    field_simp
  have hE (r : ℝ) (hr : 0 < r) : schrodingerScaleExponent d r = -ρ * (p / r - 1) := by
    unfold schrodingerScaleExponent
    rw [← hρp]
    dsimp only [ρ]
    field_simp
    ring
  have hD₀ : 1 - (d : ℝ) / 2 = -ρ * ((p / 1 - 1) + (p / 1 - 1)) := by
    simp only [div_one]
    rw [show -ρ * (p - 1 + (p - 1)) = -(2 * (ρ * p)) + 2 * ρ by ring, hρp]
    have hρp' : ρ * p = (d : ℝ) / 2 := by dsimp only [ρ]; field_simp
    nlinarith [hρp, hρp']
  have hScale (c : ℝ≥0∞) (hc : 4 * c ≤ C) (r s : ℝ)
      (hr : 0 < r) (hr₂ : r ≤ 2) (hs : 0 < s) (hs₂ : s ≤ 2)
      (h : schrodingerScaleMass U V j ≤ c * ENNReal.ofReal (dyadicTimeLength j) ^
        (-ρ * ((p / r - 1) + (p / s - 1))) *
        (schrodingerMixedTwo (ENNReal.ofReal r) U univ * schrodingerMixedTwo (ENNReal.ofReal s) V univ)) :
      schrodingerScaleMass U V j ≤ W (-(p / r - 1) * x - (p / s - 1) * y) := by
    let X := ENNReal.ofReal (dyadicTimeLength j) ^ (-ρ * ((p / r - 1) + (p / s - 1)))
    let Y := ENNReal.ofReal (dyadicTimeLength k) ^ (-(p / r - 1))
    let Z := ENNReal.ofReal (dyadicTimeLength l) ^ (-(p / s - 1))
    have hr' : 1 - p / r = -(p / r - 1) := by ring
    have hs' : 1 - p / s = -(p / s - 1) := by ring
    have hu : schrodingerMixedTwo (ENNReal.ofReal r) U univ ≤ (2 * Y) * A := by simpa only [Y, hr'] using hIp r hr hr₂
    have hv : schrodingerMixedTwo (ENNReal.ofReal s) V univ ≤ (2 * Z) * B := by simpa only [Z, hs'] using hIq s hs hs₂
    calc
      _ ≤ c * X * ((2 * Y * A) * (2 * Z * B)) := h.trans (mul_le_mul' le_rfl (mul_le_mul' hu hv))
      _ = (4 * c) * (A * B) * (X * (Y * Z)) := by rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]; ac_rfl
      _ ≤ C * (A * B) * (X * (Y * Z)) := mul_le_mul' (mul_le_mul' hc le_rfl) le_rfl
      _ = _ := by dsimp only [W, X, Y, Z, x, y]; rw [dyadicScale_amplitude_product]
  have hFU : Integrable U := integrable_schrodingerTimeBand hF k
  have hGV : Integrable V := integrable_schrodingerTimeBand hG l
  have h0 := hScale C₀ (mul_le_mul' le_rfl (le_max_left _ _)) 1 1 one_pos one_le_two one_pos one_le_two (by
    simp only [ENNReal.ofReal_one, ← hD₀]
    exact schrodingerScaleMass_le_dispersive hFU hGV
      (fun t ↦ integrable_schrodingerBand hp₀ hp₂.le (F t) (hf t) k) j)
  have h1 := hScale C₁ (mul_le_mul' le_rfl ((le_max_left C₁ C₂).trans (le_max_right _ _))) P Q
    (hp₀.trans hP) hP₂.le (hp₀.trans hQ) hQ₂.le (by
      have hh := hC₁ hFU hGV j
      rw [hE P (hp₀.trans hP), hE Q (hp₀.trans hQ), ← mul_add] at hh
      exact hh)
  have h2 := hScale C₂ (mul_le_mul' le_rfl ((le_max_right C₁ C₂).trans (le_max_right _ _))) Q P
    (hp₀.trans hQ) hQ₂.le (hp₀.trans hP) hP₂.le (by
      have hh := hC₂ hFU hGV j
      rw [hE Q (hp₀.trans hQ), hE P (hp₀.trans hP), ← mul_add] at hh
      exact hh)
  have h0' : schrodingerScaleMass U V j ≤ W (-a * (x + y)) := by
    rw [show -a * (x + y) = -(p / 1 - 1) * x - (p / 1 - 1) * y by dsimp only [a]; ring]
    exact h0
  have h1' : schrodingerScaleMass U V j ≤ W (b * x + 2 * b * y) := by
    rw [hPw, hQw, show -(-b) * x - -(2 * b) * y = b * x + 2 * b * y by ring] at h1
    exact h1
  have h2' : schrodingerScaleMass U V j ≤ W (2 * b * x + b * y) := by
    rw [hPw, hQw, show -(-(2 * b)) * x - -b * y = 2 * b * x + b * y by ring] at h2
    exact h2
  have hMin : schrodingerScaleMass U V j ≤ W (min (-a * (x + y))
      (min (b * x + 2 * b * y) (2 * b * x + b * y))) := by
    rw [hW.map_min, hW.map_min]
    exact le_min h0' (le_min h1' h2')
  refine hMin.trans ((hW (hDecay x y)).trans_eq ?_)
  dsimp only [W, strichartzDecay, x, y]
  rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]

/-- The endpoint dual estimate for time-simple data. -/
private lemma exists_eNorm_integral_schrodingerBackwards_simple_le (hd : 2 < d) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ F : SimpleFunc ℝ LTwo, Integrable F →
      (∀ t, eLpNorm (F t) (ENNReal.ofReal (schrodingerEndpointDualExponent d)) vol ≠ ∞) →
      ‖∫ t, schrodingerBackwards F t‖ₑ ≤ C * schrodingerMixedTwo
        (ENNReal.ofReal (schrodingerEndpointDualExponent d)) F univ := by
  let p := schrodingerEndpointDualExponent d
  let E := ENNReal.ofReal p
  have hp : 0 < p := zero_lt_one.trans (schrodingerEndpointDualExponent_spec hd).1
  obtain ⟨C, hC, ε, hε, ρ, hρ, hMass⟩ := exists_schrodingerScaleMass_timeBand_le hd
  obtain ⟨D, hD, hSum⟩ := tsum_strichartzDecay_bilinear_le hε hρ
  let M := (2 * C * D) ^ (1 / 2 : ℝ)
  have hM : M ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hC) hD)
  refine ⟨M, hM, fun F hF hf ↦ ?_⟩
  let A := schrodingerTimeBandWeight p F
  let R := strichartzDecay ε ρ
  let U (n : ℕ) (t : ℝ) := schrodingerBandPartial p (F t) n
  let V (k : ℤ) : ℝ → LTwo := schrodingerTimeBand p F k
  have hU (n : ℕ) : Integrable (U n) :=
    hF.mono (F.map (fun u ↦ schrodingerBandPartial p u n)).stronglyMeasurable.aestronglyMeasurable
      (.of_forall fun t ↦ norm_schrodingerBandPartial_le p (F t) n (hf t))
  have hV (k : ℤ) : Integrable (V k) := integrable_schrodingerTimeBand hF k
  have hPoint (n : ℕ) (j : ℤ) :
      schrodingerScaleMass (U n) (U n) j ≤ C * ∑' k, ∑' l, A k * A l * (R j k * R j l) := by
    let s := Finset.Icc (-(n : ℤ)) n
    have hExpand := schrodingerScaleMass_sum_le s s V V (fun k _ ↦ hV k) (fun k _ ↦ hV k) j
    refine hExpand.trans ?_
    simp only [← ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑ k ∈ s, ∑ l ∈ s, C * (A k * A l) * (R j k * R j l) :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hMass F F hF hF hf hf j k l
      _ ≤ _ := by
        simp_rw [mul_assoc]
        exact (Finset.sum_le_sum (fun k _ ↦ sum_le_tsum _)).trans (sum_le_tsum _)
  have hSq (n : ℕ) : ‖∫ t, schrodingerBackwards (U n) t‖ₑ ^ (2 : ℝ) ≤
      (M * schrodingerMixedTwo E F univ) ^ (2 : ℝ) := by
    have h := hSum A A
    rw [tsum_schrodingerTimeBandWeight_sq hp F hf, ← ENNReal.rpow_mul,
      show (2 * (1 / 2) : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h
    calc
      _ ≤ 2 * ∑' j, schrodingerScaleMass (U n) (U n) j :=
        eNorm_integral_schrodingerBackwards_sq_le (hU n)
      _ ≤ 2 * ∑' j, C * ∑' k, ∑' l, A k * A l * (R j k * R j l) :=
        mul_le_mul' le_rfl (tsum_le_tsum (hPoint n))
      _ = (2 * C) * ∑' j, ∑' k, ∑' l, A k * A l * (R j k * R j l) := by
        rw [ENNReal.tsum_mul_left, mul_assoc]
      _ ≤ (2 * C) * (D * schrodingerMixedTwo E F univ * schrodingerMixedTwo E F univ) :=
        mul_le_mul' le_rfl h
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), show M ^ (2 : ℝ) = 2 * C * D by
          dsimp only [M]; rw [← ENNReal.rpow_mul, show (1 / 2 * 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one],
          ENNReal.rpow_two, pow_two]
        ac_rfl
  have hLim : Tendsto (fun n ↦ ∫ t, schrodingerBackwards (U n) t) atTop
      (𝓝 (∫ t, schrodingerBackwards F t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖F t‖)
      (fun n ↦ (integrable_schrodingerBackwards (hU n)).aestronglyMeasurable) hF.norm
      (fun n ↦ .of_forall fun t ↦ ?_) (.of_forall fun t ↦ ?_)
    · exact (norm_phasePropagator_apply laplacianSymbol (-t) (U n t)).trans_le
        (norm_schrodingerBandPartial_le p (F t) n (hf t))
    · exact (schrodingerPropagator ℂ (-t)).continuous.continuousAt.tendsto.comp
        (tendsto_schrodingerBandPartial hp (F t) (hf t))
  exact le_of_tendsto hLim.eNorm (.of_forall fun n ↦
    (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp (hSq n))

private def schrodingerSpaceCut {s : Set Space} (hs : MeasurableSet s) : LTwo →L[ℂ] LTwo :=
  (castLpₗᵢ (𝕜 := ℂ) (Measure.restrict_univ (μ := vol))).toLinearIsometry.toContinuousLinearMap.comp
    ((extendByZeroLpₗᵢ ℂ vol hs.nullMeasurableSet (subset_univ s)).toContinuousLinearMap.comp
      (LpToLpRestrictCLM Space ℂ ℂ vol 2 s))

private lemma ae_schrodingerSpaceCut {s : Set Space} (hs : MeasurableSet s) (u : LTwo) :
    (schrodingerSpaceCut hs u : Space → ℂ) =ᵐ[vol] s.indicator u := by
  let f := LpToLpRestrictCLM Space ℂ ℂ vol 2 s u
  have he := coeFn_extendByZeroLpₗᵢ ℂ hs.nullMeasurableSet (subset_univ s) f
  have he' : (fun x ↦ (extendByZeroLpₗᵢ ℂ vol hs.nullMeasurableSet
      (subset_univ s) f : Space → ℂ) x) =ᵐ[vol] s.indicator f :=
    (ae_restrict_iff' MeasurableSet.univ).mp he |>.mono (fun _ hx ↦ hx trivial)
  have hr := (ae_eq_restrict_iff_indicator_ae_eq hs).mp (LpToLpRestrictCLM_coeFn ℂ s u)
  have hCast : (schrodingerSpaceCut hs u : Space → ℂ) =ᵐ[vol]
      (extendByZeroLpₗᵢ ℂ vol hs.nullMeasurableSet (subset_univ s) f : Space → ℂ) :=
    .of_forall fun x ↦ coeFn_castLpₗᵢ (𝕜 := ℂ) _ _ x
  exact hCast.trans (he'.trans hr)

private lemma eLpNorm_schrodingerSpaceCut_eq {s : Set Space} (hs : MeasurableSet s) (p : ℝ≥0∞)
    (u : LTwo) : eLpNorm (schrodingerSpaceCut hs u) p vol = eLpNorm u p ((vol).restrict s) := by
  rw [eLpNorm_congr_ae (ae_schrodingerSpaceCut hs u),
    eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]

private lemma norm_schrodingerSpaceCut_le {s : Set Space} (hs : MeasurableSet s) (u : LTwo) :
    ‖schrodingerSpaceCut hs u‖ ≤ ‖u‖ := by
  apply eNorm_le_iff_norm_le.mp
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_schrodingerSpaceCut_eq]
  exact eLpNorm_mono_measure u Measure.restrict_le_self

private lemma tendsto_schrodingerSpaceCut (u : LTwo) :
    Tendsto (fun n : ℕ ↦ schrodingerSpaceCut (measurableSet_closedBall (x := (0 : Space)) (ε := (n : ℝ))) u)
      atTop (𝓝 u) := by
  let v (n : ℕ) := schrodingerSpaceCut (measurableSet_closedBall (x := (0 : Space)) (ε := (n : ℝ))) u
  have hEq (n : ℕ) : (v n : Space → ℂ) =ᵐ[vol] (closedBall (0 : Space) (n : ℝ)).indicator u :=
    ae_schrodingerSpaceCut measurableSet_closedBall u
  have hBound (n : ℕ) : ∀ᵐ x ∂vol, ‖v n x‖ ≤ ‖u x‖ :=
    (hEq n).mono fun x hx ↦ hx ▸ norm_indicator_le_norm_self _ _
  have hConv : ∀ᵐ x ∂vol, Tendsto (fun n ↦ v n x) atTop (𝓝 (u x)) := by
    filter_upwards [ae_all_iff.2 hEq] with x hx
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (dist x 0)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hx n, indicator_of_mem (mem_closedBall.2 (hN.trans (by exact_mod_cast hn)))]
  have h := tendsto_toLp_of_ae_tendsto_of_norm_le (p := 2) (by norm_num)
    (fun n ↦ Lp.memLp (v n)) (EventuallyEq.rfl : (u : Space → ℂ) =ᵐ[vol] u) hBound hConv
  exact h.congr fun n ↦ Lp.ext (MemLp.coeFn_toLp _)

private lemma eLpNorm_schrodingerSpaceCut_le {s : Set Space} (hs : MeasurableSet s) (hFin : vol s ≠ ∞)
    {p : ℝ≥0∞} (hp : 0 < p) (hp₂ : p ≤ 2) (u : LTwo) :
    eLpNorm (schrodingerSpaceCut hs u) p vol ≤ vol s ^ (1 / p.toReal - 1 / 2) * ‖u‖ₑ := by
  let ν := (vol).restrict s
  let : IsFiniteMeasure ν :=
    ⟨by simpa only [ν, Measure.restrict_apply_univ] using hFin.lt_top⟩
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := ν) (f := u) hp₂ hp
  rw [ENNReal.toReal_ofNat, show ν univ = vol s from Measure.restrict_apply_univ s] at h
  rw [eLpNorm_schrodingerSpaceCut_eq, mul_comm, Lp.eNorm_def]
  exact h.trans (mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) le_rfl)

private lemma eLpNorm_schrodingerMixedTwo_add_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    {F G : ℝ → LTwo} (hF : AEStronglyMeasurable F) (hG : AEStronglyMeasurable G) :
    schrodingerMixedTwo p (F + G) univ ≤ schrodingerMixedTwo p F univ + schrodingerMixedTwo p G univ := by
  simp only [schrodingerMixedTwo, Measure.restrict_univ]
  refine (eLpNorm_mono_eNorm
    ((hF.add hG).aemeasurable_eLpNorm_Lp .rfl p).aestronglyMeasurable (fun t ↦ ?_)).trans
    (eLpNorm_add_le (p := 2) (by norm_num))
  simp only [eNorm_eq_self, Pi.add_apply]
  rw [eLpNorm_congr_ae (Lp.coeFn_add (F t) (G t))]
  exact eLpNorm_add_le hp

private lemma schrodingerMixedTwo_spaceCut_sub_le {s : Set Space} (hs : MeasurableSet s)
    (hFin : vol s ≠ ∞) {p : ℝ≥0∞} (hp : 0 < p) (hp₂ : p ≤ 2)
    {F G : ℝ → LTwo} (hF : AEStronglyMeasurable F) (hG : AEStronglyMeasurable G) :
    schrodingerMixedTwo p (fun t ↦ schrodingerSpaceCut hs (F t) - schrodingerSpaceCut hs (G t)) univ ≤
      vol s ^ (1 / p.toReal - 1 / 2) * eLpNorm (F - G) 2 timeVol := by
  have he : eLpNorm (fun t ↦ ‖(F - G) t‖ₑ) 2 timeVol = eLpNorm (F - G) 2 timeVol :=
    eLpNorm_eNorm _ (hF.sub hG)
  rw [schrodingerMixedTwo, Measure.restrict_univ,
    ← he, ← eLpNorm_const_mul_ennreal (hF.sub hG).eNorm.aestronglyMeasurable]
  refine eLpNorm_mono_eNorm
    ((schrodingerSpaceCut hs).continuous.comp_aestronglyMeasurable hF |>.sub
      ((schrodingerSpaceCut hs).continuous.comp_aestronglyMeasurable hG)
      |>.aemeasurable_eLpNorm_Lp .rfl p |>.aestronglyMeasurable) fun t ↦ ?_
  simp only [eNorm_eq_self, Pi.sub_apply, ← map_sub]
  exact eLpNorm_schrodingerSpaceCut_le hs hFin hp hp₂ _

private lemma eNorm_integral_schrodingerBackwards_spaceCut_le {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hSimple : ∀ F : SimpleFunc ℝ LTwo, Integrable F →
      (∀ t, eLpNorm (F t) (ENNReal.ofReal p) vol ≠ ∞) →
      ‖∫ t, schrodingerBackwards F t‖ₑ ≤ C * schrodingerMixedTwo (ENNReal.ofReal p) F univ)
    {s : Set Space} (hs : MeasurableSet s) (hFin : vol s ≠ ∞) {F : ℝ → LTwo}
    (hF : StronglyMeasurable F) (hFi : Integrable F) (hF₂ : MemLp F 2 timeVol) :
    ‖∫ t, schrodingerBackwards (schrodingerSpaceCut hs ∘ F) t‖ₑ ≤
      C * schrodingerMixedTwo (ENNReal.ofReal p) (schrodingerSpaceCut hs ∘ F) univ := by
  let P := ENNReal.ofReal p
  let c := vol s ^ (1 / P.toReal - 1 / 2)
  have hP₁ : 1 ≤ P := by simpa [P] using ENNReal.ofReal_le_ofReal hp
  have hP₂ : P ≤ 2 := by simpa [P] using ENNReal.ofReal_le_ofReal hp₂
  have hP₀ : 0 < P := zero_lt_one.trans_le hP₁
  have hc : c ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg _ hFin
    dsimp only [P]
    rw [ENNReal.toReal_ofReal (zero_le_one.trans hp)]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (zero_lt_one.trans_le hp) hp₂)
  let H := schrodingerSpaceCut hs
  let G := H ∘ F
  let S := range F ∪ {0}
  let : MeasurableSpace LTwo := borel LTwo
  let : BorelSpace LTwo := ⟨rfl⟩
  let : TopologicalSpace.SeparableSpace S :=
    (hF.separableSpace_range_union_singleton (b := 0))
  let V (n : ℕ) := SimpleFunc.approxOn F hF.measurable S 0 (by simp [S]) n
  let U (n : ℕ) := (V n).map H
  have hV (n : ℕ) : Integrable (V n) := SimpleFunc.integrable_approxOn_range hF.measurable hFi n
  have hU (n : ℕ) : Integrable (U n) :=
    (hV n).mono (U n).stronglyMeasurable.aestronglyMeasurable
      (.of_forall fun t ↦ norm_schrodingerSpaceCut_le hs (V n t))
  have hNorm (n : ℕ) (t : ℝ) : eLpNorm (U n t) P vol ≠ ∞ :=
    ((eLpNorm_schrodingerSpaceCut_le hs hFin hP₀ hP₂ (V n t)).trans_lt
      (ENNReal.mul_lt_top hc.lt_top (by finiteness))).ne
  have hG : AEStronglyMeasurable G := H.continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable
  have hApprox : Tendsto (fun n ↦ eLpNorm ((V n : ℝ → LTwo) - F) 2 timeVol) atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm (by norm_num) hF.measurable hF₂.eLpNorm_lt_top
  have hPoint (t : ℝ) : Tendsto (fun n ↦ V n t) atTop (𝓝 (F t)) :=
    SimpleFunc.tendsto_approxOn hF.measurable (by simp [S])
      (subset_closure (show F t ∈ S from Or.inl (mem_range_self t)))
  have hLim : Tendsto (fun n ↦ ∫ t, schrodingerBackwards (U n) t) atTop
      (𝓝 (∫ t, schrodingerBackwards G t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖F t‖ + ‖F t‖)
      (fun n ↦ (integrable_schrodingerBackwards (hU n)).aestronglyMeasurable) (hFi.norm.add hFi.norm)
      (fun n ↦ .of_forall fun t ↦ ?_) (.of_forall fun t ↦ ?_)
    · refine (norm_phasePropagator_apply laplacianSymbol (-t) _).trans_le ?_
      exact (norm_schrodingerSpaceCut_le hs (V n t)).trans (SimpleFunc.norm_approxOn_zero_le hF.measurable (by simp [S]) t n)
    · exact ((schrodingerPropagator ℂ (-t)).continuous.comp H.continuous).continuousAt.tendsto.comp (hPoint t)
  have hMix (n : ℕ) : schrodingerMixedTwo P (U n) univ ≤
      schrodingerMixedTwo P G univ + c * eLpNorm ((V n : ℝ → LTwo) - F) 2 timeVol := by
    let W := (U n : ℝ → LTwo) - G
    have he : (U n : ℝ → LTwo) = G + W := by dsimp only [W]; abel
    have hW := (hU n).aestronglyMeasurable.sub hG
    have h := eLpNorm_schrodingerMixedTwo_add_le hP₁ hG hW
    rw [← he] at h
    have hh := schrodingerMixedTwo_spaceCut_sub_le hs hFin hP₀ hP₂
      (hV n).aestronglyMeasurable hF.aestronglyMeasurable
    exact h.trans (add_le_add le_rfl hh)
  have hR : Tendsto (fun n ↦ C * (schrodingerMixedTwo P G univ +
      c * eLpNorm ((V n : ℝ → LTwo) - F) 2 timeVol)) atTop (𝓝 (C * schrodingerMixedTwo P G univ)) := by
    simpa only [mul_zero, add_zero] using ENNReal.Tendsto.const_mul
      (tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hApprox (Or.inr hc))) (Or.inr hC)
  exact le_of_tendsto_of_tendsto hLim.eNorm hR (.of_forall fun n ↦
    (hSimple (U n) (hU n) (hNorm n)).trans (mul_le_mul' le_rfl (hMix n)))

private lemma eNorm_integral_schrodingerBackwards_le_of_stronglyMeasurable {p : ℝ} (hp : 1 ≤ p)
    (hp₂ : p ≤ 2) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hSimple : ∀ F : SimpleFunc ℝ LTwo, Integrable F →
      (∀ t, eLpNorm (F t) (ENNReal.ofReal p) vol ≠ ∞) →
      ‖∫ t, schrodingerBackwards F t‖ₑ ≤ C * schrodingerMixedTwo (ENNReal.ofReal p) F univ)
    {F : ℝ → LTwo} (hF : StronglyMeasurable F) (hFi : Integrable F) :
    ‖∫ t, schrodingerBackwards F t‖ₑ ≤ C * schrodingerMixedTwo (ENNReal.ofReal p) F univ := by
  let P := ENNReal.ofReal p
  let : MeasurableSpace LTwo := borel LTwo
  let : BorelSpace LTwo := ⟨rfl⟩
  let J (n : ℕ) := Icc (-(n : ℝ)) (n : ℝ) ∩ {t | ‖F t‖ ≤ (n : ℝ)}
  have hJ (n : ℕ) : MeasurableSet (J n) :=
    measurableSet_Icc.inter (measurableSet_le hF.measurable.norm measurable_const)
  let V (n : ℕ) := (J n).indicator F
  let T (n : ℕ) := schrodingerSpaceCut (measurableSet_closedBall (x := (0 : Space)) (ε := (n : ℝ)))
  let U (n : ℕ) := T n ∘ V n
  have hVm (n : ℕ) : StronglyMeasurable (V n) := hF.indicator (hJ n)
  have hVi (n : ℕ) : Integrable (V n) := hFi.indicator (hJ n)
  have hV₂ (n : ℕ) : MemLp (V n) 2 timeVol := by
    let ν := (timeVol).restrict (J n)
    let : IsFiniteMeasure ν :=
      ⟨by
        rw [show ν univ = timeVol (J n) from Measure.restrict_apply_univ _]
        exact (measure_mono inter_subset_left).trans_lt isCompact_Icc.measure_lt_top⟩
    have hh : MemLp F 2 ν := MemLp.of_bound hF.aestronglyMeasurable (n : ℝ)
      ((ae_restrict_mem (hJ n)).mono (fun _ ht ↦ ht.2))
    rwa [memLp_iff, eLpNorm_indicator_eq_eLpNorm_restrict (hJ n).nullMeasurableSet]
  have hUi (n : ℕ) : Integrable (U n) :=
    hFi.mono ((T n).continuous.comp_aestronglyMeasurable (hVm n).aestronglyMeasurable) <|
      .of_forall fun t ↦ (norm_schrodingerSpaceCut_le _ (V n t)).trans (norm_indicator_le_norm_self _ _)
  have hLim : Tendsto (fun n ↦ ∫ t, schrodingerBackwards (U n) t) atTop
      (𝓝 (∫ t, schrodingerBackwards F t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖F t‖)
      (fun n ↦ (integrable_schrodingerBackwards (hUi n)).aestronglyMeasurable) hFi.norm
      (fun n ↦ .of_forall fun t ↦ ?_) (.of_forall fun t ↦ ?_)
    · exact (norm_phasePropagator_apply laplacianSymbol (-t) (U n t)).trans_le
        ((norm_schrodingerSpaceCut_le _ (V n t)).trans (norm_indicator_le_norm_self _ _))
    · apply (schrodingerPropagator ℂ (-t)).continuous.continuousAt.tendsto.comp
      refine (tendsto_schrodingerSpaceCut (F t)).congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (max |t| ‖F t‖)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hh := hN.trans (show (N : ℝ) ≤ n by exact_mod_cast hn)
      have ht : t ∈ J n := ⟨abs_le.mp ((le_max_left _ _).trans hh), (le_max_right _ _).trans hh⟩
      change T n (F t) = T n ((J n).indicator F t)
      rw [indicator_of_mem ht]
  have hMix (n : ℕ) : schrodingerMixedTwo P (U n) univ ≤ schrodingerMixedTwo P F univ := by
    simp only [schrodingerMixedTwo, Measure.restrict_univ]
    refine eLpNorm_mono_eNorm ((hUi n).aestronglyMeasurable.aemeasurable_eLpNorm_Lp .rfl P).aestronglyMeasurable
      (fun t ↦ ?_)
    simp only [eNorm_eq_self, U, comp_apply, T, eLpNorm_schrodingerSpaceCut_eq]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    by_cases ht : t ∈ J n
    · simp [V, indicator_of_mem ht]
    · have hZ : (V n t : Space → ℂ) =ᵐ[vol] 0 := by
        dsimp only [V]
        rw [indicator_of_notMem ht]
        exact Lp.coeFn_zero _ _ _
      rw [eLpNorm_congr_ae (p := P) hZ, eLpNorm_zero]
      exact zero_le
  exact le_of_tendsto hLim.eNorm (.of_forall fun n ↦
    (eNorm_integral_schrodingerBackwards_spaceCut_le hp hp₂ hC hSimple
      (measurableSet_closedBall (x := (0 : Space)) (ε := (n : ℝ)))
      (measure_closedBall_lt_top.ne) (hVm n) (hVi n) (hV₂ n)).trans (mul_le_mul' le_rfl (hMix n)))

private lemma exists_eNorm_integral_schrodingerBackwards_endpoint_le (hd : 2 < d) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {F : ℝ → LTwo}, Integrable F →
      ‖∫ t, schrodingerBackwards F t‖ₑ ≤ C *
        schrodingerMixedTwo (ENNReal.ofReal (schrodingerEndpointDualExponent d)) F univ := by
  obtain ⟨C, hC, hSimple⟩ := exists_eNorm_integral_schrodingerBackwards_simple_le hd
  refine ⟨C, hC, fun {F} hF ↦ ?_⟩
  let G := hF.aestronglyMeasurable.mk F
  have hG : StronglyMeasurable G := hF.aestronglyMeasurable.stronglyMeasurable_mk
  have hAE : F =ᵐ[timeVol] G := hF.aestronglyMeasurable.ae_eq_mk
  have h := eNorm_integral_schrodingerBackwards_le_of_stronglyMeasurable
    (schrodingerEndpointDualExponent_spec hd).1.le (schrodingerEndpointDualExponent_spec hd).2.le
    hC hSimple hG (hF.congr hAE)
  have hLeft : schrodingerBackwards F =ᵐ[timeVol] schrodingerBackwards G :=
    hAE.mono fun t ht ↦ congrArg (schrodingerPropagator ℂ (-t)) ht
  have hRight : schrodingerMixedTwo (ENNReal.ofReal (schrodingerEndpointDualExponent d)) F univ =
      schrodingerMixedTwo (ENNReal.ofReal (schrodingerEndpointDualExponent d)) G univ := by
    simp only [schrodingerMixedTwo, Measure.restrict_univ]
    exact eLpNorm_congr_ae (hAE.mono fun t ht ↦
      congrArg (fun u : LTwo ↦ eLpNorm u (ENNReal.ofReal (schrodingerEndpointDualExponent d)) vol) ht)
  rwa [integral_congr_ae hLeft, hRight]

private lemma endpoint_admissible_spec {r : ℝ≥0∞} (hqr : IsSchrodingerAdmissible d 2 r) :
    2 < d ∧ r ≠ ∞ ∧ (ENNReal.ofReal (schrodingerEndpointDualExponent d)).HolderConjugate r := by
  have he : 1 + (d : ℝ) * (r⁻¹).toReal = (d : ℝ) / 2 := by
    have h := hqr.2.2.1
    simpa [ENNReal.toReal_inv] using h
  have hd : 2 ≤ d := by
    have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (ENNReal.toReal_nonneg (a := r⁻¹))
    exact_mod_cast (show (2 : ℝ) ≤ d by linarith)
  have hr₀ := (zero_lt_two.trans_le hqr.2.1).ne'
  have hr : r ≠ ∞ := by
    intro ht
    have h := he
    rw [ht, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, add_zero] at h
    have hd' : d = 2 := by exact_mod_cast (show (d : ℝ) = 2 by linarith)
    exact hqr.2.2.2 ⟨rfl, ht, hd'⟩
  have hd₂ : 2 < d := by
    refine lt_of_le_of_ne hd fun hd' ↦ ?_
    have hPos : 0 < (r⁻¹).toReal := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hr) (ENNReal.inv_ne_top.mpr hr₀)
    rw [← hd', Nat.cast_ofNat] at he
    linarith
  let p := schrodingerEndpointDualExponent d
  have hp := (schrodingerEndpointDualExponent_spec hd₂).1
  have hrPos : 0 < r.toReal := ENNReal.toReal_pos hr₀ hr
  have hInv : p⁻¹ + r.toReal⁻¹ = 1 := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    rw [ENNReal.toReal_inv] at he
    dsimp only [p, schrodingerEndpointDualExponent]
    rw [inv_div, ← eq_sub_iff_add_eq, div_eq_iff hd'.ne']
    linarith
  have hReal : p.HolderConjugate r.toReal := ⟨by simpa only [inv_one] using hInv, zero_lt_one.trans hp, hrPos⟩
  exact ⟨hd₂, hr, ENNReal.ofReal_toReal hr ▸ hReal.ennrealOfReal⟩

private lemma exists_eLpNorm_eLpNorm_schrodingerPropagator_le_endpoint {r : ℝ≥0∞}
    (hqr : IsSchrodingerAdmissible d 2 r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : LTwo,
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) r vol) 2 timeVol ≤ C * ‖f‖ₑ := by
  obtain ⟨hd, hr, hConj⟩ := endpoint_admissible_spec hqr
  have hConj' := hConj.symm
  have : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 :=
    by simpa using (show (2 : ℝ).HolderConjugate 2 by
      rw [Real.holderConjugate_iff]; norm_num).ennrealOfReal
  obtain ⟨C, hC, hBound⟩ := exists_eNorm_integral_schrodingerBackwards_endpoint_le hd
  refine ⟨C, hC, fun f ↦ ?_⟩
  have hf : AEStronglyMeasurable (fun t ↦ schrodingerPropagator ℂ t f) timeVol :=
    (continuous_phasePropagator_apply laplacianSymbol f).aestronglyMeasurable
  refine hf.eLpNorm_eLpNorm_le_of_forall_enorm_integral_inner_le
    (𝕜 := ℂ) (q' := 2) (r' := ENNReal.ofReal (schrodingerEndpointDualExponent d)) (by norm_num)
    hr hqr.2.1 (M := C * ‖f‖ₑ) fun G hG _ ↦ ?_
  have he (t : ℝ) : ⟪schrodingerPropagator ℂ t f, G t⟫_ℂ = ⟪f, schrodingerBackwards G t⟫_ℂ := by
    simpa [schrodingerPropagator_def, schrodingerBackwards, adjoint_phasePropagator, ContinuousLinearMap.adjoint_id]
      using inner_phasePropagator_sub_apply laplacianSymbol 0 t f (G t)
  simp_rw [he]
  rw [integral_inner (𝕜 := ℂ) (integrable_schrodingerBackwards hG) f]
  refine (eNorm_inner_le_mul _ _).trans ((mul_le_mul' le_rfl (hBound hG)).trans_eq ?_)
  simp only [schrodingerMixedTwo, Measure.restrict_univ]
  ac_rfl


end Endpoint

end CKMA.SchrodingerEndpoint

namespace CKMA

open SchrodingerEndpoint

/-- The homogeneous Strichartz estimate at the admissible time exponent two. -/
theorem homogeneous_strichartz_endpoint {d : ℕ} {r : ℝ≥0∞}
    (hqr : IsSchrodingerAdmissible d 2 r) : ∃ C : ℝ, 0 < C ∧
      ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
        mixedLebesgueGauge 2 r Set.univ (freeSchrodinger f) ≤
          ENNReal.ofReal C * eLpNorm f 2 volume := by
  obtain ⟨C, hCt, hC⟩ := exists_eLpNorm_eLpNorm_schrodingerPropagator_le_endpoint hqr
  refine ⟨C.toReal + 1, by positivity, fun f ↦ ?_⟩
  have hC' : C ≤ ENNReal.ofReal (C.toReal + 1) := by
    calc
      C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hCt).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  exact (mixedLebesgueGauge_freeSchrodinger_le_of_propagator_le (q := 2) two_ne_zero hC f).trans
    (mul_le_mul' hC' le_rfl)

end CKMA
