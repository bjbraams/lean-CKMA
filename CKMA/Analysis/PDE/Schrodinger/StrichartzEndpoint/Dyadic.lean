/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.Schrodinger.Basic
public import TauCeti.Analysis.PDE.Schrodinger.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Int.LeastGreatest
import TauCeti.Analysis.PDE.Schrodinger.Strichartz
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Dyadic time pairings for the Schrödinger endpoint

The strictly ordered time pairs are partitioned by separated dyadic cells whose
parents are adjacent or equal. The Fourier propagator gives a dispersive bound
and two localized dual bounds for the pairings on these rectangles. Summation
at one scale uses the bounded number of partners of each time cell.
-/

public section

noncomputable section

open Set Metric MeasureTheory Filter Function TauCeti
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology ComplexConjugate BigOperators

namespace CKMA.SchrodingerEndpoint

/-- The length of a time interval at integer dyadic scale `j`. -/
@[expose]
def dyadicTimeLength (j : ℤ) : ℝ := (2 : ℝ) ^ j

/-- Every dyadic time length is positive. -/
lemma dyadicTimeLength_pos (j : ℤ) : 0 < dyadicTimeLength j := by
  unfold dyadicTimeLength
  positivity

/-- Increasing the dyadic time scale doubles the length. -/
lemma dyadicTimeLength_succ (j : ℤ) : dyadicTimeLength (j + 1) = dyadicTimeLength j * 2 := by
  rw [dyadicTimeLength, dyadicTimeLength, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Half-open time interval in the dyadic grid. -/
private def dyadicTimeCell (j k : ℤ) : Set ℝ :=
  Ico ((k : ℝ) * dyadicTimeLength j) ((k + 1 : ℝ) * dyadicTimeLength j)

private def dyadicTimeIndex (j : ℤ) (t : ℝ) : ℤ :=
  ⌊t / dyadicTimeLength j⌋

private lemma mem_dyadicTimeCell_iff (j k : ℤ) (t : ℝ) :
    t ∈ dyadicTimeCell j k ↔ dyadicTimeIndex j t = k := by
  rw [dyadicTimeCell, dyadicTimeIndex, Int.floor_eq_iff, mem_Ico,
    le_div_iff₀ (dyadicTimeLength_pos j), div_lt_iff₀ (dyadicTimeLength_pos j)]

private lemma dyadicTimeCell_measurable (j k : ℤ) :
    MeasurableSet (dyadicTimeCell j k) := measurableSet_Ico

private lemma volume_dyadicTimeCell (j k : ℤ) :
    volume (dyadicTimeCell j k) = ENNReal.ofReal (dyadicTimeLength j) := by
  rw [dyadicTimeCell, Real.volume_Ico]
  congr 1
  ring

private lemma dyadicTimeIndex_succ (j : ℤ) (t : ℝ) :
    dyadicTimeIndex (j + 1) t = dyadicTimeIndex j t / 2 := by
  rw [dyadicTimeIndex, dyadicTimeIndex, dyadicTimeLength_succ, ← div_div]
  exact Int.floor_div_cast_of_nonneg (n := 2) (by norm_num) _

/-- At coarser scales, two adjacent cells belong to cells that are still adjacent or equal. -/
private lemma dyadicTimeIndex_adjacent_mono {s t : ℝ} {j k : ℤ} (hjk : j ≤ k)
    (h : dyadicTimeIndex j t ≤ dyadicTimeIndex j s + 1) :
    dyadicTimeIndex k t ≤ dyadicTimeIndex k s + 1 := by
  let n := (k - j).toNat
  have hk : k = j + (n : ℤ) := by
    dsimp [n]
    omega
  rw [hk]
  clear hk
  induction n with
  | zero => simpa using h
  | succ n ih =>
      rw [Int.natCast_succ, ← add_assoc, dyadicTimeIndex_succ, dyadicTimeIndex_succ]
      omega

private lemma dyadicTimeLength_le_sub_of_separated {s t : ℝ} {j : ℤ}
    (h : dyadicTimeIndex j s + 2 ≤ dyadicTimeIndex j t) :
    dyadicTimeLength j ≤ t - s := by
  have hs := (mem_dyadicTimeCell_iff j (dyadicTimeIndex j s) s).mpr rfl
  have ht := (mem_dyadicTimeCell_iff j (dyadicTimeIndex j t) t).mpr rfl
  have h' : (dyadicTimeIndex j s : ℝ) + 2 ≤ dyadicTimeIndex j t := by exact_mod_cast h
  have hL := mul_le_mul_of_nonneg_right h' (dyadicTimeLength_pos j).le
  have hs' : s < ((dyadicTimeIndex j s : ℝ) + 1) * dyadicTimeLength j := hs.2
  have ht' : (dyadicTimeIndex j t : ℝ) * dyadicTimeLength j ≤ t := ht.1
  linarith

private lemma separated_of_two_mul_dyadicTimeLength_lt_sub {s t : ℝ} {j : ℤ}
    (h : 2 * dyadicTimeLength j < t - s) :
    dyadicTimeIndex j s + 2 ≤ dyadicTimeIndex j t := by
  by_contra! hC
  have hi : dyadicTimeIndex j t ≤ dyadicTimeIndex j s + 1 := by omega
  have hi' : (dyadicTimeIndex j t : ℝ) ≤ (dyadicTimeIndex j s : ℝ) + 1 := by exact_mod_cast hi
  have hs := (mem_dyadicTimeCell_iff j (dyadicTimeIndex j s) s).mpr rfl
  have ht := (mem_dyadicTimeCell_iff j (dyadicTimeIndex j t) t).mpr rfl
  have hL := mul_le_mul_of_nonneg_right hi' (dyadicTimeLength_pos j).le
  have hs' : (dyadicTimeIndex j s : ℝ) * dyadicTimeLength j ≤ s := hs.1
  have ht' : t < ((dyadicTimeIndex j t : ℝ) + 1) * dyadicTimeLength j := ht.2
  linarith

private lemma exists_greatest_separated_scale {s t : ℝ} (hst : s < t) :
    ∃ j : ℤ, dyadicTimeIndex j s + 2 ≤ dyadicTimeIndex j t ∧
      ∀ k : ℤ, dyadicTimeIndex k s + 2 ≤ dyadicTimeIndex k t → k ≤ j := by
  have hPow (z : ℝ) : ∃ n : ℕ, z < (2 : ℝ) ^ n := pow_unbounded_of_one_lt z (by norm_num)
  apply Int.exists_greatest_of_bdd
  · obtain ⟨n, hn⟩ := hPow (t - s)
    refine ⟨n, fun j hj ↦ ?_⟩
    by_contra! h
    have hc : dyadicTimeLength n ≤ dyadicTimeLength j :=
      (zpow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2)) h.le
    have hN : dyadicTimeLength n = (2 : ℝ) ^ n := by simp [dyadicTimeLength]
    rw [hN] at hc
    exact (not_lt_of_ge (hc.trans (dyadicTimeLength_le_sub_of_separated hj))) hn
  · obtain ⟨n, hn⟩ := hPow (2 / (t - s))
    refine ⟨-(n : ℤ), separated_of_two_mul_dyadicTimeLength_lt_sub ?_⟩
    have hp : 0 < (2 : ℝ) ^ n := by positivity
    rw [dyadicTimeLength, zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_lt_iff₀ hp]
    exact ((div_lt_iff₀ (sub_pos.mpr hst)).mp hn).trans_eq (mul_comm _ _)

/-- A pair of separated cells whose parents are adjacent at the next scale. -/
private def IsDyadicWhitneyPair (k l : ℤ) : Prop :=
  k + 2 ≤ l ∧ l / 2 ≤ k / 2 + 1

private lemma IsDyadicWhitneyPair.offset {k l : ℤ} (h : IsDyadicWhitneyPair k l) :
    l = k + 2 ∨ l = k + 3 := by
  rcases h with ⟨h₁, h₂⟩
  omega

private lemma dist_bounds_dyadicTimeCell {j k l : ℤ} {s t : ℝ}
    (hkl : IsDyadicWhitneyPair k l) (hs : s ∈ dyadicTimeCell j k) (ht : t ∈ dyadicTimeCell j l) :
    dyadicTimeLength j ≤ t - s ∧ t - s ≤ 4 * dyadicTimeLength j := by
  have hLow : (k : ℝ) + 2 ≤ l := by exact_mod_cast hkl.1
  have hHi : (l : ℝ) ≤ (k : ℝ) + 3 := by
    rcases hkl.offset with rfl | rfl <;> push_cast <;> linarith
  have h₁ := mul_le_mul_of_nonneg_right hLow (dyadicTimeLength_pos j).le
  have h₂ := mul_le_mul_of_nonneg_right hHi (dyadicTimeLength_pos j).le
  change (k : ℝ) * dyadicTimeLength j ≤ s ∧ s < ((k : ℝ) + 1) * dyadicTimeLength j at hs
  change (l : ℝ) * dyadicTimeLength j ≤ t ∧ t < ((l : ℝ) + 1) * dyadicTimeLength j at ht
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

private abbrev DyadicTimeRectangleIndex := {p : ℤ × ℤ × ℤ // IsDyadicWhitneyPair p.2.1 p.2.2}

private def dyadicTimeRectangle (p : DyadicTimeRectangleIndex) : Set (ℝ × ℝ) :=
  dyadicTimeCell p.1.1 p.1.2.1 ×ˢ dyadicTimeCell p.1.1 p.1.2.2

private lemma dyadicTimeRectangle_measurable (p : DyadicTimeRectangleIndex) :
    MeasurableSet (dyadicTimeRectangle p) :=
  (dyadicTimeCell_measurable _ _).prod (dyadicTimeCell_measurable _ _)

private lemma existsUnique_mem_dyadicTimeRectangle {s t : ℝ} (hst : s < t) :
    ∃! p : DyadicTimeRectangleIndex, (s, t) ∈ dyadicTimeRectangle p := by
  obtain ⟨j, hj, hjMax⟩ := exists_greatest_separated_scale hst
  let k := dyadicTimeIndex j s
  let l := dyadicTimeIndex j t
  have hParent : l / 2 ≤ k / 2 + 1 := by
    rw [show l / 2 = dyadicTimeIndex (j + 1) t from (dyadicTimeIndex_succ j t).symm,
      show k / 2 = dyadicTimeIndex (j + 1) s from (dyadicTimeIndex_succ j s).symm]
    by_contra! h
    have := hjMax (j + 1) (by omega)
    omega
  let p : DyadicTimeRectangleIndex := ⟨(j, k, l), ⟨hj, hParent⟩⟩
  refine ⟨p, ⟨(mem_dyadicTimeCell_iff _ _ _).mpr rfl, (mem_dyadicTimeCell_iff _ _ _).mpr rfl⟩, ?_⟩
  rintro ⟨⟨j', k', l'⟩, h'⟩ hm
  have hk' : dyadicTimeIndex j' s = k' := (mem_dyadicTimeCell_iff _ _ _).mp hm.1
  have hl' : dyadicTimeIndex j' t = l' := (mem_dyadicTimeCell_iff _ _ _).mp hm.2
  have hSep : dyadicTimeIndex j' s + 2 ≤ dyadicTimeIndex j' t := by simpa [hk', hl'] using h'.1
  have hj' : j' ≤ j := hjMax j' hSep
  have hAdj : dyadicTimeIndex (j' + 1) t ≤ dyadicTimeIndex (j' + 1) s + 1 := by
    rw [dyadicTimeIndex_succ, dyadicTimeIndex_succ, hk', hl']
    exact h'.2
  have he : j' = j := by
    by_contra hne
    have hAdj' := dyadicTimeIndex_adjacent_mono (k := j) (by omega) hAdj
    omega
  apply Subtype.ext
  exact Prod.ext he (Prod.ext (he ▸ hk'.symm) (he ▸ hl'.symm))

private lemma dyadicTimeRectangle_pairwise_disjoint :
    Pairwise (fun i j : DyadicTimeRectangleIndex ↦ Disjoint (dyadicTimeRectangle i) (dyadicTimeRectangle j)) := by
  intro i j hij
  refine disjoint_left.2 ?_
  rintro ⟨s, t⟩ hs ht
  have hL := (dist_bounds_dyadicTimeCell i.2 hs.1 hs.2).1
  have hst : s < t := by linarith [dyadicTimeLength_pos i.1.1]
  obtain ⟨p, _, hp⟩ := existsUnique_mem_dyadicTimeRectangle hst
  exact hij ((hp _ hs).trans (hp _ ht).symm)

private lemma iUnion_dyadicTimeRectangle :
    (⋃ p : DyadicTimeRectangleIndex, dyadicTimeRectangle p) = {z : ℝ × ℝ | z.1 < z.2} := by
  ext ⟨s, t⟩
  rw [mem_iUnion]
  constructor
  · rintro ⟨p, hp⟩
    have hL := (dist_bounds_dyadicTimeCell p.2 hp.1 hp.2).1
    change s < t
    linarith [dyadicTimeLength_pos p.1.1]
  · intro h
    exact (existsUnique_mem_dyadicTimeRectangle h).exists

section Pairing

variable {d : ℕ}
local notation "Space" => EuclideanSpace ℝ (Fin d)
local notation "vol" => (volume : Measure Space)
local notation "timeVol" => (volume : Measure ℝ)
local notation "timeProdVol" => (Measure.prod (volume : Measure ℝ) (volume : Measure ℝ))
local notation "LTwo" => Lp ℂ 2 vol

/-- Apply the backwards propagator to the spatial datum at each time. -/
@[expose]
def schrodingerBackwards (F : ℝ → LTwo) (t : ℝ) : LTwo :=
  schrodingerPropagator ℂ (-t) (F t)

/-- The backwards propagator preserves time integrability of spatial L² data. -/
lemma integrable_schrodingerBackwards {μ : Measure ℝ} {F : ℝ → LTwo} (hF : Integrable F μ) :
    Integrable (schrodingerBackwards F) μ :=
  integrable_phasePropagator_apply laplacianSymbol continuous_neg.aestronglyMeasurable hF

private def schrodingerPairingKernel (F G : ℝ → LTwo) (z : ℝ × ℝ) : ℂ :=
  ⟪schrodingerBackwards F z.1, schrodingerBackwards G z.2⟫_ℂ

private lemma integrable_schrodingerPairingKernel {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {F G : ℝ → LTwo} (hF : Integrable F μ) (hG : Integrable G ν) :
    Integrable (schrodingerPairingKernel F G) (μ.prod ν) := by
  have hf := integrable_schrodingerBackwards hF
  have hg := integrable_schrodingerBackwards hG
  refine (hf.norm.mul_prod hg.norm).mono
    (hf.aestronglyMeasurable.comp_fst.inner hg.aestronglyMeasurable.comp_snd) ?_
  exact .of_forall fun z ↦ (norm_inner_le_norm _ _).trans (le_abs_self _)

private lemma integral_schrodingerPairingKernel_prod {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {F G : ℝ → LTwo} (hF : Integrable F μ) (hG : Integrable G ν) :
    ∫ z, schrodingerPairingKernel F G z ∂(μ.prod ν) =
      ⟪∫ s, schrodingerBackwards F s ∂μ, ∫ t, schrodingerBackwards G t ∂ν⟫_ℂ := by
  rw [integral_prod (schrodingerPairingKernel F G) (integrable_schrodingerPairingKernel hF hG)]
  have he (s : ℝ) : ∫ t, schrodingerPairingKernel F G (s, t) ∂ν =
      ⟪schrodingerBackwards F s, ∫ t, schrodingerBackwards G t ∂ν⟫_ℂ :=
    integral_inner (𝕜 := ℂ) (integrable_schrodingerBackwards hG) (schrodingerBackwards F s)
  simp_rw [he]
  exact integral_inner_left (integrable_schrodingerBackwards hF) _

/-- The spatial norm on each time section, measured in time on a set. -/
@[expose]
def schrodingerMixedTwo (p : ℝ≥0∞) (F : ℝ → LTwo) (I : Set ℝ) : ℝ≥0∞ :=
  eLpNorm (fun t ↦ eLpNorm (F t) p vol) 2 ((timeVol).restrict I)

private lemma eLpNorm_schrodingerMixed_indicator {F : ℝ → LTwo} {I : Set ℝ}
    (hI : MeasurableSet I) (q p : ℝ≥0∞) :
    eLpNorm (fun t ↦ eLpNorm ((I.indicator F t : LTwo) : Space → ℂ) p vol) q timeVol =
      eLpNorm (fun t ↦ eLpNorm (F t) p vol) q ((timeVol).restrict I) := by
  have he : (fun t ↦ eLpNorm ((I.indicator F t : LTwo) : Space → ℂ) p vol) =
      I.indicator (fun t ↦ eLpNorm (F t) p vol) := by
    funext t
    by_cases h : t ∈ I
    · simp [indicator_of_mem h]
    · have hZ : ((I.indicator F t : LTwo) : Space → ℂ) =ᵐ[vol] 0 := by
        rw [indicator_of_notMem h]
        exact Lp.coeFn_zero _ _ _
      rw [eLpNorm_congr_ae (p := p) hZ, indicator_of_notMem h, eLpNorm_zero]
  rw [he, eLpNorm_indicator_eq_eLpNorm_restrict hI.nullMeasurableSet]

private lemma schrodingerBackwards_indicator_eq {F : ℝ → LTwo} (I : Set ℝ) :
    schrodingerBackwards (I.indicator F) = I.indicator (schrodingerBackwards F) := by
  funext t
  by_cases ht : t ∈ I
  · simp [schrodingerBackwards, indicator_of_mem ht]
  · simp [schrodingerBackwards, indicator_of_notMem ht]

/-- A nonendpoint dual estimate on the whole line bounds the dual integral localized to any
finite time interval. -/
private lemma exists_eNorm_integral_schrodingerBackwards_on_le {p q : ℝ≥0} {r r' : ℝ≥0∞}
    [r'.HolderConjugate r] (hq : 2 < q) (hpq : p.HolderConjugate q)
    (hAdm : 2 / (q : ℝ) + (Module.finrank ℝ Space : ℝ) * (r⁻¹).toReal =
      (Module.finrank ℝ Space : ℝ) / 2) :
    ∃ C : ℝ≥0, ∀ {I : Set ℝ} (hI : MeasurableSet I) (hIf : timeVol I ≠ ∞)
      {F : ℝ → LTwo}, Integrable F →
      ‖∫ t in I, schrodingerBackwards F t‖ₑ ≤
        (C : ℝ≥0∞) * (timeVol I) ^ (1 / (p : ℝ) - 1 / 2) * schrodingerMixedTwo r' F I := by
  obtain ⟨C, hC⟩ := exists_enorm_integral_schrodingerPropagator_neg_le (E := Space) (r' := r') hq hpq hAdm
  refine ⟨C, fun {I} hI hIf {F} hF ↦ ?_⟩
  let G := I.indicator F
  have hG : Integrable G := hF.indicator hI
  have hEq : (∫ t, schrodingerBackwards G t) = ∫ t in I, schrodingerBackwards F t := by
    rw [show G = I.indicator F from rfl, schrodingerBackwards_indicator_eq, integral_indicator hI]
  have hC' : ‖∫ t, schrodingerBackwards G t‖ₑ ≤
      (C : ℝ≥0∞) * eLpNorm (fun t ↦ eLpNorm (G t) r' vol) (p : ℝ≥0∞) timeVol :=
    hC G hG.aestronglyMeasurable (integrable_schrodingerBackwards hG)
  rw [hEq, show G = I.indicator F from rfl, eLpNorm_schrodingerMixed_indicator hI] at hC'
  have hp₂ : (p : ℝ≥0∞) ≤ 2 := by
    have hc := hpq.inv_add_inv_eq_inv
    have hQ : q⁻¹ < (2 : ℝ≥0)⁻¹ :=
      (inv_lt_inv₀ (lt_trans (by norm_num : (0 : ℝ≥0) < 2) hq) (by norm_num : (0 : ℝ≥0) < 2)).mpr hq
    have hc' : p⁻¹ + q⁻¹ = 1 := by simpa only [inv_one] using hc
    have hR : (p⁻¹ : ℝ) + (q⁻¹ : ℝ) = 1 := by exact_mod_cast hc'
    have hQ' : (q⁻¹ : ℝ) < (2 : ℝ)⁻¹ := by exact_mod_cast hQ
    have hP : (2 : ℝ≥0)⁻¹ ≤ p⁻¹ := by
      exact_mod_cast (show (2 : ℝ)⁻¹ ≤ (p⁻¹ : ℝ) by linarith)
    exact_mod_cast (inv_le_inv₀ (by norm_num : (0 : ℝ≥0) < 2) hpq.pos).mp hP
  let ν := (timeVol).restrict I
  let : IsFiniteMeasure ν := ⟨by simpa [ν] using hIf.lt_top⟩
  have hBound := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (f := fun t ↦ eLpNorm (F t) r' vol) (μ := ν) hp₂ (by exact_mod_cast hpq.pos)
  refine hC'.trans ?_
  change (C : ℝ≥0∞) * eLpNorm (fun t ↦ eLpNorm (F t) r' vol) (p : ℝ≥0∞) ν ≤ _
  rw [schrodingerMixedTwo, mul_assoc, mul_comm ((timeVol I) ^ (1 / (p : ℝ) - 1 / 2))]
  exact mul_le_mul' le_rfl (by simpa [ν] using hBound)

/-- The dispersive bound for a pair of well-separated times. -/
private lemma eNorm_schrodingerPairingKernel_le_of_time_distance {F G : ℝ → LTwo}
    (hf : ∀ t, Integrable (F t)) {L : ℝ} (hL : 0 < L)
    {s t : ℝ} (hst : L ≤ t - s) :
    ‖schrodingerPairingKernel F G (s, t)‖ₑ ≤
      ENNReal.ofReal ((4 * Real.pi * L) ^ (-(d : ℝ) / 2)) *
        eLpNorm (F s) 1 vol * eLpNorm (G t) 1 vol := by
  let U := schrodingerPropagator ℂ (t - s) (F s)
  have he : schrodingerPairingKernel F G (s, t) = ⟪U, G t⟫_ℂ := by
    symm
    simpa only [schrodingerPairingKernel, schrodingerBackwards, U, schrodingerPropagator_def, adjoint_phasePropagator]
      using inner_phasePropagator_sub_apply laplacianSymbol s t (F s) (G t)
  rw [he, L2.inner_def]
  let : (∞ : ℝ≥0∞).HolderConjugate 1 := ENNReal.HolderConjugate.top_one
  refine (enorm_integral_inner_le (μ := vol) (p := ∞) (q := 1) (u := U) (v := G t)).trans ?_
  refine mul_le_mul' ?_ le_rfl
  have ht : 0 < t - s := hL.trans_le hst
  refine (eLpNorm_schrodingerPropagator_le ht.ne' (F s) (hf s)).trans ?_
  simp only [finrank_euclideanSpace_fin, abs_of_pos ht]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity)
    (mul_le_mul_of_nonneg_left hst (by positivity)) (by linarith [Nat.cast_nonneg (α := ℝ) d]))) le_rfl

private def schrodingerPairingOnCells (F G : ℝ → LTwo) (j k l : ℤ) : ℂ :=
  ∫ z in dyadicTimeCell j k ×ˢ dyadicTimeCell j l, schrodingerPairingKernel F G z ∂timeProdVol

private lemma schrodingerPairingOnCells_eq_inner {F G : ℝ → LTwo} (hF : Integrable F) (hG : Integrable G)
    (j k l : ℤ) :
    schrodingerPairingOnCells F G j k l =
      ⟪∫ s in dyadicTimeCell j k, schrodingerBackwards F s,
        ∫ t in dyadicTimeCell j l, schrodingerBackwards G t⟫_ℂ := by
  rw [schrodingerPairingOnCells, ← Measure.prod_restrict]
  exact integral_schrodingerPairingKernel_prod hF.integrableOn hG.integrableOn

/-- Cauchy–Schwarz in the extended norm. -/
lemma eNorm_inner_le_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : ‖⟪x, y⟫_ℂ‖ₑ ≤ ‖x‖ₑ * ‖y‖ₑ := by
  simp only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm x y)

private lemma eNorm_schrodingerPairingOnCells_le_of_dual {F G : ℝ → LTwo} (hF : Integrable F) (hG : Integrable G)
    {r r' : ℝ≥0∞} {β β' : ℝ} {C₁ C₂ : ℝ≥0∞}
    (j k l : ℤ)
    (hLocal₁ : ‖∫ s in dyadicTimeCell j k, schrodingerBackwards F s‖ₑ ≤
      C₁ * ENNReal.ofReal (dyadicTimeLength j) ^ β * schrodingerMixedTwo r F (dyadicTimeCell j k))
    (hLocal₂ : ‖∫ t in dyadicTimeCell j l, schrodingerBackwards G t‖ₑ ≤
      C₂ * ENNReal.ofReal (dyadicTimeLength j) ^ β' * schrodingerMixedTwo r' G (dyadicTimeCell j l)) :
    ‖schrodingerPairingOnCells F G j k l‖ₑ ≤
      (C₁ * C₂) * ENNReal.ofReal (dyadicTimeLength j) ^ (β + β') *
        (schrodingerMixedTwo r F (dyadicTimeCell j k) * schrodingerMixedTwo r' G (dyadicTimeCell j l)) := by
  rw [schrodingerPairingOnCells_eq_inner hF hG]
  refine (eNorm_inner_le_mul _ _).trans ((mul_le_mul' hLocal₁ hLocal₂).trans_eq ?_)
  rw [ENNReal.rpow_add β β' ((ENNReal.ofReal_pos.mpr (dyadicTimeLength_pos _)).ne') ENNReal.ofReal_ne_top]
  ac_rfl

private lemma lintegral_schrodingerSpatial_le {F : ℝ → LTwo} (hF : Integrable F)
    (p : ℝ≥0∞) (j k : ℤ) :
    (∫⁻ t in dyadicTimeCell j k, eLpNorm (F t) p vol) ≤
      (ENNReal.ofReal (dyadicTimeLength j)) ^ (1 / 2 : ℝ) * schrodingerMixedTwo p F (dyadicTimeCell j k) := by
  let ν := (timeVol).restrict (dyadicTimeCell j k)
  let : IsFiniteMeasure ν :=
    ⟨by dsimp only [ν]; rw [Measure.restrict_apply_univ, volume_dyadicTimeCell]; exact ENNReal.ofReal_lt_top⟩
  have hm := (hF.aestronglyMeasurable.aemeasurable_eLpNorm_Lp .rfl p).aestronglyMeasurable.restrict (s := dyadicTimeCell j k)
  rw [← show eLpNorm (fun t ↦ eLpNorm (F t) p vol) 1 ν =
      ∫⁻ t, eLpNorm (F t) p vol ∂ν by rw [eLpNorm_one_eq_lintegral_eNorm hm]; rfl]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := ν) (f := fun t ↦ eLpNorm (F t) p vol)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) one_pos
  rwa [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    mul_comm, show ν univ = ENNReal.ofReal (dyadicTimeLength j) by
      dsimp only [ν]; rw [Measure.restrict_apply_univ, volume_dyadicTimeCell]] at h

private lemma eNorm_schrodingerPairingOnCells_le_dispersive {F G : ℝ → LTwo}
    (hF : Integrable F) (hG : Integrable G) (hf : ∀ t, Integrable (F t))
    (j k l : ℤ) (hkl : IsDyadicWhitneyPair k l) :
    ‖schrodingerPairingOnCells F G j k l‖ₑ ≤
      ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2)) *
        ENNReal.ofReal (dyadicTimeLength j) ^ (1 - (d : ℝ) / 2) *
        (schrodingerMixedTwo 1 F (dyadicTimeCell j k) * schrodingerMixedTwo 1 G (dyadicTimeCell j l)) := by
  let I := dyadicTimeCell j k
  let J := dyadicTimeCell j l
  let L := dyadicTimeLength j
  let D := ENNReal.ofReal ((4 * Real.pi * L) ^ (-(d : ℝ) / 2))
  have hBound : ∀ᵐ z ∂((timeProdVol).restrict (I ×ˢ J)),
      ‖schrodingerPairingKernel F G z‖ₑ ≤ D * eLpNorm (F z.1) 1 vol * eLpNorm (G z.2) 1 vol := by
    filter_upwards [ae_restrict_mem ((dyadicTimeCell_measurable j k).prod (dyadicTimeCell_measurable j l))]
      with z hz
    exact eNorm_schrodingerPairingKernel_le_of_time_distance hf (dyadicTimeLength_pos _)
      (dist_bounds_dyadicTimeCell hkl hz.1 hz.2).1
  have hI : ‖schrodingerPairingOnCells F G j k l‖ₑ ≤
      D * (∫⁻ s in I, eLpNorm (F s) 1 vol) * ∫⁻ t in J, eLpNorm (G t) 1 vol := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae hBound).trans_eq ?_)
    rw [← Measure.prod_restrict, lintegral_prod_mul
      ((hF.aestronglyMeasurable.aemeasurable_eLpNorm_Lp .rfl 1).restrict.const_mul D)
      ((hG.aestronglyMeasurable.aemeasurable_eLpNorm_Lp .rfl 1).restrict),
      lintegral_const_mul'' _ ((hF.aestronglyMeasurable.aemeasurable_eLpNorm_Lp .rfl 1).restrict)]
  refine hI.trans ((mul_le_mul' (mul_le_mul' le_rfl (lintegral_schrodingerSpatial_le hF 1 j k))
    (lintegral_schrodingerSpatial_le hG 1 j l)).trans_eq ?_)
  have hL₀ : 0 < L := dyadicTimeLength_pos j
  have H (b c : ℝ≥0∞) : D * (ENNReal.ofReal L ^ (1 / 2 : ℝ) * b) *
      (ENNReal.ofReal L ^ (1 / 2 : ℝ) * c) =
      ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2)) *
        ENNReal.ofReal L ^ (1 - (d : ℝ) / 2) * (b * c) := by
    have hD : D = ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2)) *
        ENNReal.ofReal L ^ (-(d : ℝ) / 2) := by
      unfold D
      rw [Real.mul_rpow (by positivity) hL₀.le, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_pos hL₀]
    rw [hD]
    have hr : ENNReal.ofReal L ^ (-(d : ℝ) / 2) * ENNReal.ofReal L ^ (1 / 2 : ℝ) *
        ENNReal.ofReal L ^ (1 / 2 : ℝ) = ENNReal.ofReal L ^ (1 - (d : ℝ) / 2) := by
      have hN : ENNReal.ofReal L ≠ 0 := (ENNReal.ofReal_pos.mpr hL₀).ne'
      rw [← ENNReal.rpow_add _ _ hN ENNReal.ofReal_ne_top,
        ← ENNReal.rpow_add _ _ hN ENNReal.ofReal_ne_top]
      congr 1
      ring
    calc
      _ = ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2)) *
          (ENNReal.ofReal L ^ (-(d : ℝ) / 2) * ENNReal.ofReal L ^ (1 / 2 : ℝ) *
            ENNReal.ofReal L ^ (1 / 2 : ℝ)) * (b * c) := by ac_rfl
      _ = _ := by rw [hr]
  exact H _ _

private lemma dyadicTimeCell_pairwise_disjoint (j : ℤ) :
    Pairwise (fun i k : ℤ ↦ Disjoint (dyadicTimeCell j i) (dyadicTimeCell j k)) := by
  intro i k h
  refine disjoint_left.2 fun t hi hk ↦ h ?_
  exact ((mem_dyadicTimeCell_iff _ _ _).mp hi).symm.trans ((mem_dyadicTimeCell_iff _ _ _).mp hk)

private lemma iUnion_dyadicTimeCell (j : ℤ) : (⋃ k : ℤ, dyadicTimeCell j k) = univ := by
  ext t
  exact iff_of_true (mem_iUnion.mpr ⟨dyadicTimeIndex j t, (mem_dyadicTimeCell_iff _ _ _).mpr rfl⟩) trivial

/-- The square of the mixed time norm is the integral of the squared spatial norms. -/
lemma schrodingerMixedTwo_sq_eq_lintegral {F : ℝ → LTwo} (hF : AEStronglyMeasurable F)
    (p : ℝ≥0∞) (I : Set ℝ) :
    schrodingerMixedTwo p F I ^ (2 : ℝ) = ∫⁻ t in I, eLpNorm (F t) p vol ^ (2 : ℝ) := by
  symm
  have hm := (hF.aemeasurable_eLpNorm_Lp .rfl p).aestronglyMeasurable.restrict (s := I)
  simpa only [schrodingerMixedTwo, eNorm_eq_self, ENNReal.toReal_ofNat] using
    lintegral_rpow_enorm_eq_eLpNorm_rpow (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hm

private lemma tsum_schrodingerMixedTwo_sq {F : ℝ → LTwo} (hF : AEStronglyMeasurable F)
    (p : ℝ≥0∞) (j : ℤ) :
    ∑' k : ℤ, schrodingerMixedTwo p F (dyadicTimeCell j k) ^ (2 : ℝ) =
      schrodingerMixedTwo p F univ ^ (2 : ℝ) := by
  simp_rw [schrodingerMixedTwo_sq_eq_lintegral hF p]
  rw [← lintegral_iUnion (dyadicTimeCell_measurable j) (dyadicTimeCell_pairwise_disjoint j), iUnion_dyadicTimeCell]

private lemma tsum_schrodingerMixedTwo_mul_le {F G : ℝ → LTwo}
    (hF : AEStronglyMeasurable F) (hG : AEStronglyMeasurable G) (p q : ℝ≥0∞) (j c : ℤ) :
    (∑' k : ℤ, schrodingerMixedTwo p F (dyadicTimeCell j k) *
        schrodingerMixedTwo q G (dyadicTimeCell j (k + c))) ≤
      schrodingerMixedTwo p F univ * schrodingerMixedTwo q G univ := by
  let a (k : ℤ) := schrodingerMixedTwo p F (dyadicTimeCell j k)
  let b (k : ℤ) := schrodingerMixedTwo q G (dyadicTimeCell j (k + c))
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℤ)
    (by rw [Real.holderConjugate_iff]; norm_num : (2 : ℝ).HolderConjugate 2)
    (measurable_of_countable a).aemeasurable (measurable_of_countable b).aemeasurable
  simp only [lintegral_count] at h
  have ha : ∑' k : ℤ, a k ^ (2 : ℝ) = schrodingerMixedTwo p F univ ^ (2 : ℝ) :=
    tsum_schrodingerMixedTwo_sq hF p j
  have hb : ∑' k : ℤ, b k ^ (2 : ℝ) = schrodingerMixedTwo q G univ ^ (2 : ℝ) := by
    refine ((Equiv.addRight c).tsum_eq _).trans (tsum_schrodingerMixedTwo_sq hG q j)
  rw [ha, hb, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 * (1 / 2) : ℝ) = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_one] at h
  exact h

private abbrev DyadicTimeCellPair := {p : ℤ × ℤ // IsDyadicWhitneyPair p.1 p.2}

/-- The sum of absolute pairings over Whitney rectangles at one time scale. -/
def schrodingerScaleMass (F G : ℝ → LTwo) (j : ℤ) : ℝ≥0∞ :=
  ∑' p : DyadicTimeCellPair, ‖schrodingerPairingOnCells F G j p.1.1 p.1.2‖ₑ

private def dyadicCellPairEmbedding (p : DyadicTimeCellPair) : Bool × ℤ :=
  (if p.1.2 = p.1.1 + 2 then false else true, p.1.1)

private lemma dyadicCellPairEmbedding_snd_eq (p : DyadicTimeCellPair) :
    p.1.2 = p.1.1 + (if (dyadicCellPairEmbedding p).1 then 3 else 2) := by
  rcases p.2.offset with h | h
  · simp [dyadicCellPairEmbedding, h]
  · simp [dyadicCellPairEmbedding, h]

private lemma dyadicCellPairEmbedding_injective : Injective dyadicCellPairEmbedding := by
  intro p q h
  have h₁ : p.1.1 = q.1.1 := congrArg Prod.snd h
  have h₂ := dyadicCellPairEmbedding_snd_eq p
  have h₃ := dyadicCellPairEmbedding_snd_eq q
  rw [h, h₁, ← h₃] at h₂
  exact Subtype.ext (Prod.ext h₁ h₂)

private lemma schrodingerScaleMass_le {F G : ℝ → LTwo}
    (hF : AEStronglyMeasurable F) (hG : AEStronglyMeasurable G) {p q : ℝ≥0∞} (j : ℤ) (A : ℝ≥0∞)
    (hCell : ∀ k l, IsDyadicWhitneyPair k l → ‖schrodingerPairingOnCells F G j k l‖ₑ ≤
      A * (schrodingerMixedTwo p F (dyadicTimeCell j k) * schrodingerMixedTwo q G (dyadicTimeCell j l))) :
    schrodingerScaleMass F G j ≤ 2 * A * (schrodingerMixedTwo p F univ * schrodingerMixedTwo q G univ) := by
  let a (k : ℤ) := schrodingerMixedTwo p F (dyadicTimeCell j k)
  let b (l : ℤ) := schrodingerMixedTwo q G (dyadicTimeCell j l)
  let B (p : Bool × ℤ) := A * (a p.2 * b (p.2 + (if p.1 then 3 else 2)))
  calc
    _ ≤ ∑' p : DyadicTimeCellPair, B (dyadicCellPairEmbedding p) := by
      unfold schrodingerScaleMass
      refine tsum_le_tsum fun i ↦ ?_
      change ‖schrodingerPairingOnCells F G j i.1.1 i.1.2‖ₑ ≤
        A * (a i.1.1 * b (i.1.1 + (if (dyadicCellPairEmbedding i).1 then 3 else 2)))
      rw [← dyadicCellPairEmbedding_snd_eq i]
      exact hCell _ _ i.2
    _ ≤ ∑' p : Bool × ℤ, B p := tsum_comp_le_tsum_of_injective dyadicCellPairEmbedding_injective B
    _ = ∑' e : Bool, ∑' k : ℤ, B (e, k) := tsum_prod'
    _ ≤ ∑' e : Bool, A * (schrodingerMixedTwo p F univ * schrodingerMixedTwo q G univ) := by
      refine tsum_le_tsum fun e ↦ ?_
      simp only [B, ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (tsum_schrodingerMixedTwo_mul_le hF hG p q j (if e then 3 else 2))
    _ = _ := by rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul]; simp [mul_assoc]

/-- The spatial dual exponent at the Schrödinger time endpoint. -/
@[expose]
def schrodingerEndpointDualExponent (d : ℕ) : ℝ :=
  (d : ℝ) / (1 + (d : ℝ) / 2)

/-- The endpoint spatial dual exponent lies strictly between one and two in dimension above two. -/
lemma schrodingerEndpointDualExponent_spec (hd : 2 < d) :
    1 < schrodingerEndpointDualExponent d ∧ schrodingerEndpointDualExponent d < 2 := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  have hDen : 0 < 1 + (d : ℝ) / 2 := by linarith
  unfold schrodingerEndpointDualExponent
  rw [lt_div_iff₀ hDen, div_lt_iff₀ hDen]
  constructor <;> linarith

/-- The length exponent for a localized nonendpoint dual estimate in the time L² norm. -/
@[expose]
def schrodingerScaleExponent (d : ℕ) (p : ℝ) : ℝ :=
  (1 + (d : ℝ) / 2) / 2 - (d : ℝ) / (2 * p)

private lemma exists_eNorm_integral_schrodingerBackwards_on_cell_le {p : ℝ} (hd : 2 < d)
    (hp : schrodingerEndpointDualExponent d < p) (hp₂ : p < 2) :
    ∃ C : ℝ≥0, ∀ {F : ℝ → LTwo}, Integrable F → ∀ j k : ℤ,
      ‖∫ t in dyadicTimeCell j k, schrodingerBackwards F t‖ₑ ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (dyadicTimeLength j) ^ schrodingerScaleExponent d p *
          schrodingerMixedTwo (ENNReal.ofReal p) F (dyadicTimeCell j k) := by
  have h₁ : 1 < p := (schrodingerEndpointDualExponent_spec hd).1.trans hp
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  let r := Real.conjExponent p
  have hpr : p.HolderConjugate r := Real.HolderConjugate.conjExponent h₁
  have hInv : r⁻¹ = 1 - p⁻¹ := by
    have := hpr.inv_add_inv_eq_inv
    rw [inv_one] at this
    linarith
  let δ : ℝ := (d : ℝ) / 2 - (d : ℝ) * r⁻¹
  have hδ₀ : 0 < δ := by
    have hp' : 1 / 2 < p⁻¹ := by simpa [one_div] using one_div_lt_one_div_of_lt (by linarith : 0 < p) hp₂
    dsimp only [δ]
    rw [hInv]
    nlinarith
  have hδ₁ : δ < 1 := by
    have h := (div_lt_iff₀ (by linarith : 0 < 1 + (d : ℝ) / 2)).mp hp
    have hh := (div_lt_iff₀ hpr.pos).mpr (show (d : ℝ) < (1 + (d : ℝ) / 2) * p by linarith)
    dsimp only [δ]
    rw [hInv]
    simp only [div_eq_mul_inv] at hh
    linarith
  let Q : ℝ≥0 := ⟨2 / δ, by positivity⟩
  have hQ₂ : 2 < Q := by
    change (2 : ℝ) < 2 / δ
    exact (lt_div_iff₀ hδ₀).mpr (by linarith)
  let P := NNReal.conjExponent Q
  have hPQ : P.HolderConjugate Q := (NNReal.HolderConjugate.conjExponent (one_lt_two.trans hQ₂)).symm
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal r) := hpr.ennrealOfReal
  have heQ : 2 / (Q : ℝ) = δ := by
    change (2 : ℝ) / (2 / δ) = δ
    field_simp
  have hAdm : 2 / (Q : ℝ) + (Module.finrank ℝ Space : ℝ) * ((ENNReal.ofReal r)⁻¹).toReal =
      (Module.finrank ℝ Space : ℝ) / 2 := by
    rw [finrank_euclideanSpace_fin, heQ, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpr.symm.pos.le]
    dsimp [δ]
    ring
  obtain ⟨C, hC⟩ := exists_eNorm_integral_schrodingerBackwards_on_le (r' := ENNReal.ofReal p) hQ₂ hPQ hAdm
  have hβ : 1 / (P : ℝ) - 1 / 2 = schrodingerScaleExponent d p := by
    have h := hPQ.coe.inv_add_inv_eq_inv
    rw [inv_one] at h
    dsimp only [δ] at heQ
    rw [hInv] at heQ
    unfold schrodingerScaleExponent
    simp only [div_eq_mul_inv, mul_inv] at heQ ⊢
    norm_num at heQ ⊢
    linarith
  refine ⟨C, fun {F} hF j k ↦ ?_⟩
  have h := hC (dyadicTimeCell_measurable j k) (by rw [volume_dyadicTimeCell]; exact ENNReal.ofReal_ne_top) hF
  rwa [volume_dyadicTimeCell, hβ] at h

/-- A scale bound from two localized nonendpoint dual estimates. -/
lemma exists_schrodingerScaleMass_le_nonendpoint {p q : ℝ} (hd : 2 < d)
    (hp : schrodingerEndpointDualExponent d < p) (hp₂ : p < 2)
    (hq : schrodingerEndpointDualExponent d < q) (hq₂ : q < 2) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {F G : ℝ → LTwo}, Integrable F → Integrable G → ∀ j,
      schrodingerScaleMass F G j ≤ C * ENNReal.ofReal (dyadicTimeLength j) ^
        (schrodingerScaleExponent d p + schrodingerScaleExponent d q) *
        (schrodingerMixedTwo (ENNReal.ofReal p) F univ * schrodingerMixedTwo (ENNReal.ofReal q) G univ) := by
  obtain ⟨C, hC⟩ := exists_eNorm_integral_schrodingerBackwards_on_cell_le hd hp hp₂
  obtain ⟨D, hD⟩ := exists_eNorm_integral_schrodingerBackwards_on_cell_le hd hq hq₂
  refine ⟨2 * ((C : ℝ≥0∞) * (D : ℝ≥0∞)), by finiteness, fun {F G} hF hG j ↦ ?_⟩
  rw [mul_assoc (2 : ℝ≥0∞) ((C : ℝ≥0∞) * (D : ℝ≥0∞))]
  exact schrodingerScaleMass_le hF.aestronglyMeasurable hG.aestronglyMeasurable j _
    (fun k l _ ↦ eNorm_schrodingerPairingOnCells_le_of_dual hF hG j k l (hC hF j k) (hD hG j l))

/-- A scale bound from the spatial L¹ to L∞ dispersive estimate. -/
lemma schrodingerScaleMass_le_dispersive {F G : ℝ → LTwo} (hF : Integrable F)
    (hG : Integrable G) (hf : ∀ t, Integrable (F t)) (j : ℤ) :
    schrodingerScaleMass F G j ≤ 2 * ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2)) *
      ENNReal.ofReal (dyadicTimeLength j) ^ (1 - (d : ℝ) / 2) *
      (schrodingerMixedTwo 1 F univ * schrodingerMixedTwo 1 G univ) := by
  rw [mul_assoc (2 : ℝ≥0∞)]
  exact schrodingerScaleMass_le hF.aestronglyMeasurable hG.aestronglyMeasurable j _
    (fun k l hkl ↦ eNorm_schrodingerPairingOnCells_le_dispersive hF hG hf j k l hkl)

/-- Combine the dyadic time and amplitude factors into two shifted exponents. -/
lemma dyadicScale_amplitude_product {ρ w v : ℝ} (j k l : ℤ) :
    ENNReal.ofReal (dyadicTimeLength j) ^ (-ρ * (w + v)) *
      (ENNReal.ofReal (dyadicTimeLength k) ^ (-w) * ENNReal.ofReal (dyadicTimeLength l) ^ (-v)) =
      ENNReal.ofReal ((2 : ℝ) ^ (-w * ((k : ℝ) + ρ * (j : ℝ)) - v * ((l : ℝ) + ρ * (j : ℝ)))) := by
  rw [ENNReal.ofReal_rpow_of_pos (dyadicTimeLength_pos j), ENNReal.ofReal_rpow_of_pos (dyadicTimeLength_pos k),
    ENNReal.ofReal_rpow_of_pos (dyadicTimeLength_pos l),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (dyadicTimeLength_pos k).le _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (dyadicTimeLength_pos j).le _)]
  congr 1
  simp only [dyadicTimeLength, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

private def schrodingerUpperTimes : Set (ℝ × ℝ) := {z | z.1 < z.2}

private lemma eNorm_setIntegral_schrodingerUpper_le {F G : ℝ → LTwo}
    (hF : Integrable F) (hG : Integrable G) :
    ‖∫ z in schrodingerUpperTimes, schrodingerPairingKernel F G z ∂timeProdVol‖ₑ ≤
      ∑' j, schrodingerScaleMass F G j := by
  let e : DyadicTimeRectangleIndex ≃ ℤ × DyadicTimeCellPair :=
    ⟨fun p ↦ (p.1.1, ⟨p.1.2, p.2⟩), fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩,
      by rintro ⟨⟨j, k, l⟩, h⟩; rfl, by rintro ⟨j, ⟨⟨k, l⟩, h⟩⟩; rfl⟩
  rw [schrodingerUpperTimes, ← iUnion_dyadicTimeRectangle]
  rw [integral_iUnion dyadicTimeRectangle_measurable dyadicTimeRectangle_pairwise_disjoint
    (integrable_schrodingerPairingKernel hF hG).integrableOn]
  refine eNorm_tsum_le_tsum_eNorm.trans_eq ?_
  have he (p : DyadicTimeRectangleIndex) :
      ‖∫ z in dyadicTimeRectangle p, schrodingerPairingKernel F G z ∂timeProdVol‖ₑ =
        ‖schrodingerPairingOnCells F G (e p).1 (e p).2.1.1 (e p).2.1.2‖ₑ := rfl
  simp_rw [he]
  rw [e.tsum_eq (fun p ↦ ‖schrodingerPairingOnCells F G p.1 p.2.1.1 p.2.1.2‖ₑ), tsum_prod']
  rfl

/-- Bound the squared norm of the dual integral by all absolute Whitney pairings. -/
lemma eNorm_integral_schrodingerBackwards_sq_le {F : ℝ → LTwo} (hF : Integrable F) :
    ‖∫ t, schrodingerBackwards F t‖ₑ ^ (2 : ℝ) ≤ 2 * ∑' j, schrodingerScaleMass F F j := by
  let B := schrodingerPairingKernel F F
  let U := schrodingerUpperTimes
  let L : Set (ℝ × ℝ) := {z | z.2 < z.1}
  let D : Set (ℝ × ℝ) := {z | z.1 = z.2}
  have hU : MeasurableSet U := measurableSet_lt measurable_fst measurable_snd
  have hL : MeasurableSet L := measurableSet_lt measurable_snd measurable_fst
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hNull : timeProdVol D = 0 := by
    rw [Measure.prod_apply hD]
    have he (x : ℝ) : Prod.mk x ⁻¹' D = {x} := by ext y; simp [D, eq_comm]
    simp [he]
  have hDisj : Disjoint U L := disjoint_left.2 fun z hz₁ hz₂ ↦
    (not_lt_of_ge (show z.1 ≤ z.2 from (show z.1 < z.2 from hz₁).le)) hz₂
  have hDisj' : Disjoint (U ∪ L) D := by
    refine disjoint_left.2 ?_
    rintro z (h | h) hz
    · exact (ne_of_lt h) hz
    · exact (ne_of_gt h) hz
  have hCover : (U ∪ L) ∪ D = univ := by
    apply eq_univ_of_forall
    intro z
    rcases lt_trichotomy z.1 z.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hInt : Integrable B timeProdVol := integrable_schrodingerPairingKernel hF hF
  have hConj : (∫ z in L, B z ∂timeProdVol) = conj (∫ z in U, B z ∂timeProdVol) := by
    rw [← integral_indicator hL, ← integral_indicator hU, ← integral_conj]
    rw [← integral_prod_swap (L.indicator B)]
    apply integral_congr_ae
    refine .of_forall fun z ↦ ?_
    change L.indicator B z.swap = conj (U.indicator B z)
    have he : B z.swap = conj (B z) := by
      exact (inner_conj_symm (𝕜 := ℂ) (schrodingerBackwards F z.2) (schrodingerBackwards F z.1)).symm
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz, indicator_of_mem (show z.swap ∈ L from hz), he]
    · rw [indicator_of_notMem hz, indicator_of_notMem (show z.swap ∉ L from hz), map_zero]
  have hSplit : (∫ z, B z ∂timeProdVol) = (∫ z in U, B z ∂timeProdVol) + ∫ z in L, B z ∂timeProdVol := by
    rw [← setIntegral_univ, ← hCover, setIntegral_union hDisj' hD hInt.integrableOn hInt.integrableOn,
      setIntegral_measure_zero _ hNull, add_zero, setIntegral_union hDisj hL hInt.integrableOn hInt.integrableOn]
  have hSq : ‖∫ t, schrodingerBackwards F t‖ₑ ^ (2 : ℝ) = ‖∫ z, B z ∂timeProdVol‖ₑ := by
    rw [show (∫ z, B z ∂timeProdVol) = _ from integral_schrodingerPairingKernel_prod hF hF,
      inner_self_eq_norm_sq_to_K, eNorm_pow, ENNReal.rpow_two]
    let u : LTwo := ∫ t, schrodingerBackwards F t
    change ‖u‖ₑ ^ (2 : ℕ) = ‖(‖u‖ : ℂ)‖ₑ ^ (2 : ℕ)
    have h : ‖(‖u‖ : ℂ)‖ = ‖u‖ := (Complex.norm_real ‖u‖).trans (Real.norm_of_nonneg (norm_nonneg _))
    exact congrArg (· ^ (2 : ℕ)) (eNorm_eq_iff_norm_eq.mpr h.symm)
  rw [hSq, hSplit, hConj, two_mul]
  refine (eNorm_add_le _ _).trans (add_le_add (eNorm_setIntegral_schrodingerUpper_le hF hF) ?_)
  simpa only [← ofReal_norm, Complex.norm_conj] using eNorm_setIntegral_schrodingerUpper_le hF hF

private lemma schrodingerBackwards_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → LTwo) (t : ℝ) :
    schrodingerBackwards (fun b ↦ ∑ i ∈ s, F i b) t = ∑ i ∈ s, schrodingerBackwards (F i) t := by
  simp only [schrodingerBackwards, map_sum]

/-- The scale mass is subadditive under finite sums in each of its two inputs. -/
lemma schrodingerScaleMass_sum_le {ι κ : Type*} (s : Finset ι) (v : Finset κ)
    (F : ι → ℝ → LTwo) (G : κ → ℝ → LTwo) (hF : ∀ i ∈ s, Integrable (F i))
    (hG : ∀ l ∈ v, Integrable (G l)) (j : ℤ) :
    schrodingerScaleMass (fun t ↦ ∑ i ∈ s, F i t) (fun t ↦ ∑ l ∈ v, G l t) j ≤
      ∑ i ∈ s, ∑ l ∈ v, schrodingerScaleMass (F i) (G l) j := by
  unfold schrodingerScaleMass
  have hfSum : Integrable (fun t ↦ ∑ i ∈ s, F i t) := integrable_finsetSum s hF
  have hgSum : Integrable (fun t ↦ ∑ l ∈ v, G l t) := integrable_finsetSum v hG
  have hPair (p : DyadicTimeCellPair) :
      schrodingerPairingOnCells (fun t ↦ ∑ i ∈ s, F i t) (fun t ↦ ∑ l ∈ v, G l t) j p.1.1 p.1.2 =
        ∑ i ∈ s, ∑ l ∈ v, schrodingerPairingOnCells (F i) (G l) j p.1.1 p.1.2 := by
    rw [schrodingerPairingOnCells_eq_inner hfSum hgSum]
    simp_rw [schrodingerBackwards_sum]
    rw [integral_finsetSum _ (fun i hi ↦ integrable_schrodingerBackwards (hF i hi).integrableOn),
      integral_finsetSum _ (fun l hl ↦ integrable_schrodingerBackwards (hG l hl).integrableOn), sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun l hl ↦ (schrodingerPairingOnCells_eq_inner (hF i hi) (hG l hl) _ _ _).symm
  simp_rw [hPair]
  calc
    _ ≤ ∑' p : DyadicTimeCellPair, ∑ i ∈ s, ∑ l ∈ v,
        ‖schrodingerPairingOnCells (F i) (G l) j p.1.1 p.1.2‖ₑ :=
      tsum_le_tsum fun p ↦ (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ eNorm_sum_le _ _)
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
      exact Finset.sum_congr rfl fun _ _ ↦ Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)


end Pairing

end CKMA.SchrodingerEndpoint
