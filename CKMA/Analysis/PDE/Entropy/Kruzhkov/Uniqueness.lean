/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.Entropy.Kruzhkov.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Measure.Haar.Prod
import TauCeti.MeasureTheory.Function.Lp.Translation
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Distribution.DuBoisReymond

/-!
# Uniqueness of Kružkov entropy solutions

Doubling the space and time variables gives a weighted positive interior entropy
inequality. Strong continuity of local `L¹` translations passes to the diagonal.
Testing with cutoffs moving at a Lipschitz speed of the flux yields a nonincreasing
local mass for the difference between the two solutions. The initial entropy
inequality gives local almost-everywhere measurability of the initial datum, and
its strong local traces give vanishing mass at the initial time.

* `CKMA.kruzhkov_unique` (**34.9**): uniqueness up to spacetime-null sets.
-/

public section

noncomputable section

namespace CKMA

open Metric Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace Function
open scoped Pointwise InnerProductSpace RealInnerProductSpace NNReal ENNReal ContDiff Topology

section Kruzhkov

variable {d : ℕ}
local notation "Space" => EuclideanSpace ℝ (Fin d)
local notation "Spacetime" => ℝ × Space
local notation "volST" => (volume : Measure Spacetime)
local notation "positiveTimes" => (Set.prod (Ioi (0 : ℝ)) (univ : Set Space))

/-- The entropy flux is symmetric in its two states, as seen by writing it with their extrema. -/
private lemma kruzhkovFlux_eq_max_min (f : ℝ → Space) (k u : ℝ) :
    kruzhkovFlux f k u = f (max k u) - f (min k u) := by
  rcases lt_trichotomy k u with h | rfl | h
  · rw [kruzhkovFlux_of_lt _ h, max_eq_right h.le, min_eq_left h.le]
  · simp
  · rw [kruzhkovFlux_of_gt _ h, max_eq_left h.le, min_eq_right h.le]

private lemma kruzhkovEntropyVector_symm (f : ℝ → Space) (k u : ℝ) :
    kruzhkovEntropyVector f k u = kruzhkovEntropyVector f u k := by
  rw [kruzhkovEntropyVector, kruzhkovEntropyVector, kruzhkovFlux_eq_max_min,
    kruzhkovFlux_eq_max_min, max_comm k u, min_comm k u, abs_sub_comm u k]

private lemma continuous_kruzhkovEntropyVector {f : ℝ → Space} (hf : Continuous f) :
    Continuous (fun z : ℝ × ℝ ↦ kruzhkovEntropyVector f z.1 z.2) := by
  simp_rw [kruzhkovEntropyVector, kruzhkovFlux_eq_max_min]
  exact (continuous_snd.sub continuous_fst).abs.prodMk
    ((hf.comp (continuous_fst.sup continuous_snd)).sub (hf.comp (continuous_fst.inf continuous_snd)))

private lemma exists_bound_kruzhkovEntropyVector {f : ℝ → Space} (hf : Continuous f) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k u, |k| ≤ M → |u| ≤ M → ‖kruzhkovEntropyVector f k u‖ ≤ B := by
  have hC : IsCompact ((Icc (-M) M) ×ˢ (Icc (-M) M)) := isCompact_Icc.prod isCompact_Icc
  have h := hC.bddAbove_image (continuous_kruzhkovEntropyVector hf).norm.continuousOn
  obtain ⟨B, hB⟩ := h
  refine ⟨max B 0, le_max_right _ _, fun k u hk hu ↦ ?_⟩
  exact (hB ⟨(k, u), ⟨abs_le.mp hk, abs_le.mp hu⟩, rfl⟩).trans (le_max_left _ _)

private lemma measurable_clm_apply {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [FiniteDimensional ℝ E] {A : X → E →L[ℝ] ℝ} {a : X → E}
    (hA : Measurable A) (ha : Measurable a) : Measurable (fun x ↦ A x (a x)) := by
  let eval : (E →L[ℝ] ℝ) × E → ℝ := fun p ↦ p.1 p.2
  have hc : Continuous eval := continuous_fst.clm_apply continuous_snd
  exact hc.measurable.comp (hA.prodMk ha)

/-- A measurable bounded function with compact support is integrable. -/
private lemma integrable_compact_of_bound {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {K : Set X} (hK : IsCompact K)
    (hzero : ∀ x ∉ K, f x = 0) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) : Integrable f μ := by
  have he : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hzero x hx]
  rw [← he]
  exact (integrable_indicator_iff hK.measurableSet).mpr
    (IntegrableOn.of_bound hK.measure_lt_top hf.restrict B (.of_forall hB))

/-- Clip a measurable representative to a prescribed bounded interval. -/
private def kruzhkovTruncate (M : ℝ) (u : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  max (-M) (min M (u z))

private lemma measurable_kruzhkovTruncate {u : Spacetime → ℝ} (hu : Measurable u) (M : ℝ) :
    Measurable (kruzhkovTruncate M u) := measurable_const.max (measurable_const.min hu)

private lemma abs_kruzhkovTruncate_le {M : ℝ} (hM : 0 ≤ M) (u : Spacetime → ℝ) (z : Spacetime) :
    |kruzhkovTruncate M u z| ≤ M := by
  rw [kruzhkovTruncate, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma kruzhkovTruncate_eq {M : ℝ} {u : Spacetime → ℝ} {z : Spacetime} (h : |u z| ≤ M) :
    kruzhkovTruncate M u z = u z := by
  rw [abs_le] at h
  simp [kruzhkovTruncate, min_eq_right h.2, max_eq_right h.1]

private abbrev IsPositiveTimeTest (φ : Spacetime → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ positiveTimes

private def HasInteriorKruzhkovInequality (f : ℝ → Space) (u : Spacetime → ℝ) : Prop :=
  ∀ k φ, IsPositiveTimeTest φ → (∀ z, 0 ≤ φ z) →
    0 ≤ ∫ z : Spacetime, fderiv ℝ φ z (kruzhkovEntropyVector f k (u z)) ∂volST

/-- Integrability of an entropy test against a bounded measurable representative. -/
private lemma integrable_kruzhkov_test {f : ℝ → Space} (hf : Continuous f) {u : Spacetime → ℝ}
    (hu : Measurable u) {M : ℝ} (hM : ∀ z, |u z| ≤ M) (k : ℝ)
    {φ : Spacetime → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun z ↦ fderiv ℝ φ z (kruzhkovEntropyVector f k (u z))) volST := by
  have hc := (hφ.continuous_fderiv (by simp))
  have hφB := hc.norm.bddAbove_range_of_hasCompactSupport ((hφc.fderiv ℝ).norm)
  obtain ⟨N, hN⟩ := hφB
  obtain ⟨B, hB, h⟩ := exists_bound_kruzhkovEntropyVector hf (max M |k|)
  have hmeas : Measurable (fun z ↦ kruzhkovEntropyVector f k (u z)) :=
    (continuous_kruzhkovEntropyVector hf).measurable.comp (measurable_const.prodMk hu)
  refine integrable_compact_of_bound (measurable_clm_apply hc.measurable hmeas).aestronglyMeasurable
    hφc ?_ (B := N * B) ?_
  · intro z hz
    have hdz : z ∉ tsupport (fderiv ℝ φ) := fun hm ↦ hz (tsupport_fderiv_subset ℝ (f := φ) hm)
    rw [image_eq_zero_of_notMem_tsupport hdz, zero_apply]
  · intro z
    exact ((fderiv ℝ φ z).le_opNorm _).trans
      (mul_le_mul (hN (mem_range_self z)) (h k (u z) (le_max_right _ _)
        ((hM z).trans (le_max_left _ _))) (norm_nonneg _) ((norm_nonneg _).trans (hN (mem_range_self z))))

private lemma fderiv_zero_off_positiveTimes {φ : Spacetime → ℝ}
    (hφ : tsupport φ ⊆ positiveTimes) {z : Spacetime} (hz : z ∉ positiveTimes) :
    fderiv ℝ φ z = 0 :=
  image_eq_zero_of_notMem_tsupport
    (fun hm ↦ hz (hφ (tsupport_fderiv_subset ℝ (f := φ) hm)))

/-- The initial term drops out for tests supported on positive times. Values clipped on a null
set give the same interior distribution. -/
private lemma hasInteriorKruzhkovInequality_truncate {f : ℝ → Space} (hf : Continuous f)
    {u₀ : Space → ℝ} {u : ℝ → Space → ℝ} (hu : IsKruzhkovSolution f u₀ u) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ z ∂((volST).restrict positiveTimes), |u z.1 z.2| ≤ M) :
    HasInteriorKruzhkovInequality f (kruzhkovTruncate M (Function.uncurry u)) := by
  intro k φ hφ hn
  let E : Spacetime → ℝ := fun z ↦ fderiv ℝ φ z (kruzhkovEntropyVector f k (u z.1 z.2))
  let U := kruzhkovTruncate M (Function.uncurry u)
  have he : E =ᵐ[volST] fun z ↦ fderiv ℝ φ z (kruzhkovEntropyVector f k (U z)) := by
    filter_upwards [(ae_restrict_iff' (isOpen_Ioi.prod isOpen_univ).measurableSet).mp hbound]
      with z hz
    change fderiv ℝ φ z (kruzhkovEntropyVector f k (u z.1 z.2)) =
      fderiv ℝ φ z (kruzhkovEntropyVector f k (U z))
    by_cases hz' : z ∈ positiveTimes
    · have hU : U z = u z.1 z.2 := kruzhkovTruncate_eq (hz hz')
      rw [hU]
    · rw [fderiv_zero_off_positiveTimes hφ.2.2 hz', zero_apply, zero_apply]
  have hi := (integrable_kruzhkov_test hf (measurable_kruzhkovTruncate hu.measurable M)
    (abs_kruzhkovTruncate_le hM _) k hφ.1 hφ.2.1).congr he.symm
  have hφU : IsCompactSmoothTestOn univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
  have h0 (x : Space) : φ (0, x) = 0 := image_eq_zero_of_notMem_tsupport (by
    intro hx
    exact (lt_irrefl (0 : ℝ)) (hφ.2.2 hx).1)
  have hEntropy := hu.2.2 k φ hφU hn
  simp only [h0, mul_zero, integral_zero, add_zero] at hEntropy
  rw [← integral_congr_ae he, show volST = (volume : Measure ℝ).prod (volume : Measure Space) from rfl,
    integral_prod E hi]
  rw [← integral_indicator measurableSet_Ioi] at hEntropy
  change 0 ≤ ∫ t : ℝ, ∫ x : Space, E (t, x)
  refine le_trans hEntropy (le_of_eq ?_)
  apply integral_congr_ae
  exact .of_forall fun t ↦ by
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht]
      apply integral_congr_ae
      exact .of_forall fun x ↦ (kruzhkov_test_integrand_eq (hφ.1.differentiable (by simp)) f k _ t x).symm
    · rw [indicator_of_notMem ht]
      have hz (x : Space) : E (t, x) = 0 := by
        dsimp only [E]
        rw [fderiv_zero_off_positiveTimes hφ.2.2 (fun h ↦ ht h.1), zero_apply]
      simp only [hz, integral_zero]

/-- The factor on the doubled test that comes from differentiating in its first variable. -/
private def kruzhkovDoubleDerivLeft (φ η : Spacetime → ℝ) (z w : Spacetime) : Spacetime →L[ℝ] ℝ :=
  η (z - w) • fderiv ℝ φ z + φ z • fderiv ℝ η (z - w)

/-- The derivative of the doubled test in its second variable. -/
private def kruzhkovDoubleDerivRight (φ η : Spacetime → ℝ) (z w : Spacetime) : Spacetime →L[ℝ] ℝ :=
  -(φ z • fderiv ℝ η (z - w))

private lemma kruzhkovDoubleDerivLeft_eq {φ η : Spacetime → ℝ}
    (hφ : Differentiable ℝ φ) (hη : Differentiable ℝ η) (z w : Spacetime) :
    fderiv ℝ (fun y ↦ φ y * η (y - w)) z = kruzhkovDoubleDerivLeft φ η z w := by
  have h := (hη (z - w)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const w)
  have hm := (hφ z).hasFDerivAt.mul h
  have hm' : HasFDerivAt (fun y ↦ φ y * η (y - w)) (kruzhkovDoubleDerivLeft φ η z w) z := by
    simpa [kruzhkovDoubleDerivLeft, Pi.mul_def, add_comm] using hm
  exact hm'.fderiv

private lemma kruzhkovDoubleDerivRight_eq {φ η : Spacetime → ℝ}
    (hη : Differentiable ℝ η) (z w : Spacetime) :
    fderiv ℝ (fun y ↦ φ z * η (z - y)) w = kruzhkovDoubleDerivRight φ η z w := by
  have h := (hη (z - w)).hasFDerivAt.comp w ((hasFDerivAt_id w).const_sub z)
  have hm := h.const_mul (φ z)
  have hm' : HasFDerivAt (fun y ↦ φ z * η (z - y)) (kruzhkovDoubleDerivRight φ η z w) w := by
    simpa [kruzhkovDoubleDerivRight] using hm
  exact hm'.fderiv

private lemma support_kruzhkovDoubleDeriv {φ η : Spacetime → ℝ} {z w : Spacetime}
    (h : z ∉ tsupport φ ∨ z - w ∉ tsupport η) :
    kruzhkovDoubleDerivLeft φ η z w = 0 ∧ kruzhkovDoubleDerivRight φ η z w = 0 := by
  rcases h with hz | hw
  · have hφ : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    have hDφ : fderiv ℝ φ z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm ↦ hz (tsupport_fderiv_subset ℝ (f := φ) hm))
    simp [kruzhkovDoubleDerivLeft, kruzhkovDoubleDerivRight, hφ, hDφ]
  · have hη : η (z - w) = 0 := image_eq_zero_of_notMem_tsupport hw
    have hDη : fderiv ℝ η (z - w) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm ↦ hw (tsupport_fderiv_subset ℝ (f := η) hm))
    simp [kruzhkovDoubleDerivLeft, kruzhkovDoubleDerivRight, hη, hDη]

private lemma continuous_kruzhkovDoubleDerivLeft {φ η : Spacetime → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hη : ContDiff ℝ ∞ η) :
    Continuous (fun p : Spacetime × Spacetime ↦ kruzhkovDoubleDerivLeft φ η p.1 p.2) := by
  have hDφ := hφ.continuous_fderiv (by simp)
  have hDη := hη.continuous_fderiv (by simp)
  unfold kruzhkovDoubleDerivLeft
  exact ((hη.continuous.comp (continuous_fst.sub continuous_snd)).smul
    (hDφ.comp continuous_fst)).add ((hφ.continuous.comp continuous_fst).smul
    (hDη.comp (continuous_fst.sub continuous_snd)))

private lemma continuous_kruzhkovDoubleDerivRight {φ η : Spacetime → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hη : ContDiff ℝ ∞ η) :
    Continuous (fun p : Spacetime × Spacetime ↦ kruzhkovDoubleDerivRight φ η p.1 p.2) := by
  have hDη := hη.continuous_fderiv (by simp)
  unfold kruzhkovDoubleDerivRight
  exact ((hφ.continuous.comp continuous_fst).smul (hDη.comp (continuous_fst.sub continuous_snd))).neg

/-- A doubled test in its first variable inherits the positive-time support of the given test. -/
private lemma isPositiveTimeTest_double_left {φ η : Spacetime → ℝ}
    (hφ : IsPositiveTimeTest φ) (hη : ContDiff ℝ ∞ η) (w : Spacetime) :
    IsPositiveTimeTest (fun z ↦ φ z * η (z - w)) := by
  have hs : tsupport (fun z ↦ φ z * η (z - w)) ⊆ tsupport φ := by
    apply closure_mono
    intro z hz h0
    exact hz (by change φ z * η (z - w) = 0; rw [h0, zero_mul])
  exact ⟨hφ.1.mul (hη.comp (contDiff_id.sub contDiff_const)),
    hφ.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hφ.2.2⟩

/-- The second variable stays in positive times when the translation lies in the prescribed
support of the small bump. -/
private lemma isPositiveTimeTest_double_right {φ η : Spacetime → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hGeom : ∀ z ∈ tsupport φ, ∀ h ∈ tsupport η, z - h ∈ positiveTimes) (z : Spacetime) :
    IsPositiveTimeTest (fun w ↦ φ z * η (z - w)) := by
  by_cases hz : z ∈ tsupport φ
  · let K := (fun h : Spacetime ↦ z - h) '' tsupport η
    have hc : IsCompact K := hηc.image (continuous_const.sub continuous_id)
    have hs : tsupport (fun w ↦ φ z * η (z - w)) ⊆ K := by
      apply closure_minimal _ hc.isClosed
      intro w hw
      have he : z - w ∈ Function.support η := by
        intro h0
        exact hw (by change φ z * η (z - w) = 0; rw [h0, mul_zero])
      exact ⟨z - w, subset_closure he, sub_sub_cancel _ _⟩
    refine ⟨contDiff_const.mul (hη.comp (contDiff_const.sub contDiff_id)),
      hc.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans ?_⟩
    rintro w ⟨h, hh, rfl⟩
    exact hGeom z hz h hh
  · simp only [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    exact ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

private lemma integrable_kruzhkovDouble {f : ℝ → Space} (hf : Continuous f)
    {u v : Spacetime → ℝ} (hu : Measurable u) (hv : Measurable v) {M : ℝ}
    (hU : ∀ z, |u z| ≤ M) (hV : ∀ z, |v z| ≤ M)
    {φ η : Spacetime → ℝ} (hφc : HasCompactSupport φ) (hηc : HasCompactSupport η)
    {A : Spacetime → Spacetime → Spacetime →L[ℝ] ℝ}
    (hA : Continuous (Function.uncurry A))
    (hzero : ∀ z w, z ∉ tsupport φ ∨ z - w ∉ tsupport η → A z w = 0) :
    Integrable (fun p : Spacetime × Spacetime ↦ A p.1 p.2
      (kruzhkovEntropyVector f (v p.2) (u p.1))) ((volST).prod volST) := by
  let K := tsupport φ ×ˢ (tsupport φ - tsupport η)
  have hsub : IsCompact (tsupport φ - tsupport η) := by
    have hc := (IsCompact.prod hφc hηc).image
      (continuous_fst.sub continuous_snd : Continuous (fun p : Spacetime × Spacetime ↦ p.1 - p.2))
    change IsCompact (Set.image2 (· - ·) (tsupport φ) (tsupport η))
    rwa [← Set.image_prod]
  have hK : IsCompact K := IsCompact.prod hφc hsub
  have hA0 (p : Spacetime × Spacetime) (hp : p ∉ K) : A p.1 p.2 = 0 := by
    apply hzero
    by_contra he
    push Not at he
    exact hp ⟨he.1, ⟨p.1, he.1, p.1 - p.2, he.2, sub_sub_cancel _ _⟩⟩
  obtain ⟨N, hN⟩ := hK.bddAbove_image hA.norm.continuousOn
  obtain ⟨B, hB, h⟩ := exists_bound_kruzhkovEntropyVector hf M
  have hvmeas : Measurable (fun p : Spacetime × Spacetime ↦
      kruzhkovEntropyVector f (v p.2) (u p.1)) :=
    (continuous_kruzhkovEntropyVector hf).measurable.comp
      ((hv.comp measurable_snd).prodMk (hu.comp measurable_fst))
  refine integrable_compact_of_bound (measurable_clm_apply hA.measurable hvmeas).aestronglyMeasurable hK
    (fun p hp ↦ by rw [hA0 p hp, zero_apply]) (B := max N 0 * B) ?_
  intro p
  by_cases hp : p ∈ K
  · exact ((A p.1 p.2).le_opNorm _).trans
      (mul_le_mul ((hN (mem_image_of_mem _ hp)).trans (le_max_left _ _))
        (h (v p.2) (u p.1) (hV _) (hU _)) (norm_nonneg _) (le_max_right _ _))
  · rw [hA0 p hp, zero_apply, norm_zero]
    exact mul_nonneg (le_max_right _ _) hB

/-- Double the variables using a nonnegative test and a narrow nonnegative diagonal kernel. -/
private lemma kruzhkov_integral_double_nonneg {f : ℝ → Space} (hf : Continuous f)
    {u v : Spacetime → ℝ} (hu : Measurable u) (hv : Measurable v) {M : ℝ}
    (hU : ∀ z, |u z| ≤ M) (hV : ∀ z, |v z| ≤ M)
    (hEntU : HasInteriorKruzhkovInequality f u) (hEntV : HasInteriorKruzhkovInequality f v)
    {φ η : Spacetime → ℝ} (hφ : IsPositiveTimeTest φ) (hφ₀ : ∀ z, 0 ≤ φ z)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη₀ : ∀ z, 0 ≤ η z)
    (hGeom : ∀ z ∈ tsupport φ, ∀ h ∈ tsupport η, z - h ∈ positiveTimes) :
    0 ≤ ∫ p : Spacetime × Spacetime,
      η (p.1 - p.2) * fderiv ℝ φ p.1 (kruzhkovEntropyVector f (v p.2) (u p.1)) ∂((volST).prod volST) := by
  let E := fun z w ↦ kruzhkovEntropyVector f (v w) (u z)
  let F := fun p : Spacetime × Spacetime ↦ kruzhkovDoubleDerivLeft φ η p.1 p.2 (E p.1 p.2)
  let G := fun p : Spacetime × Spacetime ↦ kruzhkovDoubleDerivRight φ η p.1 p.2 (E p.1 p.2)
  have i₁ : Integrable F ((volST).prod volST) :=
    integrable_kruzhkovDouble hf hu hv hU hV hφ.2.1 hηc
      (continuous_kruzhkovDoubleDerivLeft hφ.1 hη) (fun _ _ hp ↦ (support_kruzhkovDoubleDeriv hp).1)
  have i₂ : Integrable G ((volST).prod volST) :=
    integrable_kruzhkovDouble hf hu hv hU hV hφ.2.1 hηc
      (continuous_kruzhkovDoubleDerivRight hφ.1 hη) (fun _ _ hp ↦ (support_kruzhkovDoubleDeriv hp).2)
  have hL : 0 ≤ ∫ p, F p ∂((volST).prod volST) := by
    rw [integral_prod_symm F i₁]
    apply integral_nonneg
    intro w
    change 0 ≤ ∫ z : Spacetime, F (z, w)
    have h := hEntU (v w) (fun z ↦ φ z * η (z - w)) (isPositiveTimeTest_double_left hφ hη w)
      (fun z ↦ mul_nonneg (hφ₀ z) (hη₀ (z - w)))
    simpa only [kruzhkovDoubleDerivLeft_eq (hφ.1.differentiable (by simp))
      (hη.differentiable (by simp)), E, F] using h
  have hR : 0 ≤ ∫ p, G p ∂((volST).prod volST) := by
    rw [integral_prod G i₂]
    apply integral_nonneg
    intro z
    change 0 ≤ ∫ w : Spacetime, G (z, w)
    have h := hEntV (u z) (fun w ↦ φ z * η (z - w)) (isPositiveTimeTest_double_right hη hηc hGeom z)
      (fun w ↦ mul_nonneg (hφ₀ z) (hη₀ (z - w)))
    simpa only [kruzhkovDoubleDerivRight_eq (hη.differentiable (by simp)),
      kruzhkovEntropyVector_symm f (u z), E, G] using h
  have h := add_nonneg hL hR
  rw [← integral_add i₁ i₂] at h
  have he (p : Spacetime × Spacetime) : F p + G p = η (p.1 - p.2) * fderiv ℝ φ p.1 (E p.1 p.2) := by
    simp only [F, G, kruzhkovDoubleDerivLeft, kruzhkovDoubleDerivRight,
      add_apply, smul_apply, neg_apply, smul_eq_mul, add_neg_cancel_right]
  simpa only [he, E] using h

/-- A continuously differentiable flux is Lipschitz on the common bounded range of the states. -/
private lemma exists_lipschitzOnWith_flux {f : ℝ → Space} (hf : ContDiff ℝ 1 f) (M : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L f (Icc (-M) M) := by
  obtain ⟨L, hL⟩ := isCompact_Icc.bddAbove_image
    (continuous_nnNorm.comp (hf.continuous_fderiv (by simp))).continuousOn
  exact ⟨L, Convex.lipschitzOnWith_of_nnNorm_fderiv_le (fun x _ ↦ hf.differentiable (by simp) x)
    (fun x hx ↦ hL (mem_image_of_mem _ hx)) (convex_Icc _ _)⟩

private lemma norm_kruzhkovFlux_le {f : ℝ → Space} {M k u : ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Icc (-M) M)) (hk : |k| ≤ M) (hu : |u| ≤ M) :
    ‖kruzhkovFlux f k u‖ ≤ L * |u - k| := by
  have h := lipschitzOnWith_iff_dist_le_mul.mp hf u (abs_le.mp hu) k (abs_le.mp hk)
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at h
  rcases lt_trichotomy k u with hku | rfl | huk
  · simpa only [kruzhkovFlux_of_lt _ hku] using h
  · simp
  · simpa only [kruzhkovFlux_of_gt _ huk, norm_sub_rev (f k) (f u)] using h

/-- The entropy vector varies at most linearly with its first state on the bounded range. -/
private lemma norm_kruzhkovEntropyVector_sub_le {f : ℝ → Space} {M k l u : ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Icc (-M) M)) (hk : |k| ≤ M) (hl : |l| ≤ M) (hu : |u| ≤ M) :
    ‖kruzhkovEntropyVector f k u - kruzhkovEntropyVector f l u‖ ≤
      (1 + 2 * L) * |k - l| := by
  have hmax (a : ℝ) (ha : |a| ≤ M) : max a u ∈ Icc (-M) M :=
    ⟨(abs_le.mp ha).1.trans (le_max_left _ _), max_le (abs_le.mp ha).2 (abs_le.mp hu).2⟩
  have hmin (a : ℝ) (ha : |a| ≤ M) : min a u ∈ Icc (-M) M :=
    ⟨le_min (abs_le.mp ha).1 (abs_le.mp hu).1, (min_le_left _ _).trans (abs_le.mp ha).2⟩
  have hA := lipschitzOnWith_iff_dist_le_mul.mp hf _ (hmax k hk) _ (hmax l hl)
  have hB := lipschitzOnWith_iff_dist_le_mul.mp hf _ (hmin k hk) _ (hmin l hl)
  simp only [dist_eq_norm, Real.norm_eq_abs] at hA hB
  have h₁ : abs (abs (u - k) - abs (u - l)) ≤ |k - l| :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [show u - k - (u - l) = l - k by ring, abs_sub_comm])
  have h₂ : ‖kruzhkovFlux f k u - kruzhkovFlux f l u‖ ≤ 2 * L * |k - l| := by
    rw [kruzhkovFlux_eq_max_min, kruzhkovFlux_eq_max_min,
      show f (max k u) - f (min k u) - (f (max l u) - f (min l u)) =
        (f (max k u) - f (max l u)) - (f (min k u) - f (min l u)) by abel]
    have hm : |min k u - min l u| ≤ |k - l| := by
      simpa using abs_min_sub_min_le_max k u l u
    calc
      _ ≤ ‖f (max k u) - f (max l u)‖ + ‖f (min k u) - f (min l u)‖ := norm_sub_le _ _
      _ ≤ L * |k - l| + L * |k - l| :=
        add_le_add (hA.trans (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs k l u) L.coe_nonneg))
          (hB.trans (mul_le_mul_of_nonneg_left hm L.coe_nonneg))
      _ = _ := by ring
  change max ‖abs (u - k) - abs (u - l)‖ ‖kruzhkovFlux f k u - kruzhkovFlux f l u‖ ≤ _
  rw [Real.norm_eq_abs]
  exact max_le (h₁.trans (by nlinarith [abs_nonneg (k - l), L.coe_nonneg]))
    (h₂.trans (by nlinarith [abs_nonneg (k - l)]))

private def kruzhkovDiagonalIntegral (f : ℝ → Space) (φ : Spacetime → ℝ)
    (u v : Spacetime → ℝ) (h : Spacetime) : ℝ :=
  ∫ z : Spacetime, fderiv ℝ φ z (kruzhkovEntropyVector f (v (z - h)) (u z)) ∂volST

private lemma integrable_kruzhkov_diagonal {f : ℝ → Space} (hf : Continuous f)
    {u v : Spacetime → ℝ} (hu : Measurable u) (hv : Measurable v) {M : ℝ}
    (hU : ∀ z, |u z| ≤ M) (hV : ∀ z, |v z| ≤ M)
    {φ : Spacetime → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (h : Spacetime) :
    Integrable (fun z ↦ fderiv ℝ φ z (kruzhkovEntropyVector f (v (z - h)) (u z))) volST := by
  have hc := hφ.continuous_fderiv (by simp)
  obtain ⟨N, hN⟩ := hc.norm.bddAbove_range_of_hasCompactSupport ((hφc.fderiv ℝ).norm)
  obtain ⟨B, _, hB⟩ := exists_bound_kruzhkovEntropyVector hf M
  have hm : Measurable (fun z ↦ kruzhkovEntropyVector f (v (z - h)) (u z)) :=
    (continuous_kruzhkovEntropyVector hf).measurable.comp
      ((hv.comp (measurable_id.sub measurable_const)).prodMk hu)
  refine integrable_compact_of_bound (measurable_clm_apply hc.measurable hm).aestronglyMeasurable
    hφc (B := N * B) ?_ ?_
  · intro z hz
    rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ φ)
      (fun hm ↦ hz (tsupport_fderiv_subset ℝ (f := φ) hm)), zero_apply]
  · intro z
    exact ((fderiv ℝ φ z).le_opNorm _).trans
      (mul_le_mul (hN (mem_range_self z)) (hB _ _ (hV _) (hU _))
        (norm_nonneg _) ((norm_nonneg _).trans (hN (mem_range_self z))))

/-- Local strong continuity of translations passes the doubled entropy to the diagonal. -/
private lemma continuousAt_kruzhkovDiagonalIntegral {f : ℝ → Space} (hf : Continuous f)
    {u v : Spacetime → ℝ} (hu : Measurable u) (hv : Measurable v) {M : ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L f (Icc (-M) M)) (hU : ∀ z, |u z| ≤ M) (hV : ∀ z, |v z| ≤ M)
    {φ : Spacetime → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ContinuousAt (kruzhkovDiagonalIntegral f φ u v) (0 : Spacetime) := by
  let K := cthickening 1 (tsupport φ)
  have hK : IsCompact K := hφc.cthickening
  let V := K.indicator v
  have hVm : Measurable V := hv.indicator hK.measurableSet
  have hVi : Integrable V volST := integrable_compact_of_bound hVm.aestronglyMeasurable hK
    (fun z hz ↦ indicator_of_notMem hz _) (fun z ↦ by
      by_cases hz : z ∈ K
      · simpa only [V, indicator_of_mem hz, Real.norm_eq_abs] using hV z
      · simp only [V, indicator_of_notMem hz, norm_zero]
        exact (abs_nonneg (v z)).trans (hV z))
  have hT := (memLp_one_iff_integrable.mpr hVi).tendsto_eLpNorm_comp_add_sub le_rfl ENNReal.one_ne_top
  have hT' := hT.comp (show Tendsto (fun h : Spacetime ↦ -h) (𝓝 0) (𝓝 0) by simpa using
    (continuous_neg.tendsto (0 : Spacetime)))
  have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hT'
  have hI (h : Spacetime) : Integrable (fun z ↦ V (z - h) - V z) volST :=
    (((measurePreserving_add_right volST (-h)).integrable_comp_of_integrable hVi).sub hVi).congr
      (.of_forall fun z ↦ by simp [sub_eq_add_neg])
  have ht' : Tendsto (fun h : Spacetime ↦ ∫ z : Spacetime, ‖V (z - h) - V z‖ ∂volST) (𝓝 0) (𝓝 0) := by
    simp only [← lpNorm_one_eq_integral_norm ((hI _).aestronglyMeasurable), lpNorm]
    change Tendsto (fun h : Spacetime ↦ (eLpNorm (fun z ↦ V (z - h) - V z) 1 volST).toReal)
      (𝓝 0) (𝓝 0)
    simpa only [Function.comp_def, ENNReal.toReal_zero, sub_eq_add_neg] using ht
  obtain ⟨N, hN⟩ := (hφ.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    ((hφc.fderiv ℝ).norm)
  have hN₀ : 0 ≤ N := (norm_nonneg _).trans (hN (mem_range_self 0))
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (g := fun h : Spacetime ↦ (N * (1 + 2 * L)) * ∫ z : Spacetime, ‖V (z - h) - V z‖ ∂volST)
  · filter_upwards [ball_mem_nhds (0 : Spacetime) zero_lt_one] with h hh
    rw [kruzhkovDiagonalIntegral, kruzhkovDiagonalIntegral, ← integral_sub
      (integrable_kruzhkov_diagonal hf hu hv hU hV hφ hφc h)
      (integrable_kruzhkov_diagonal hf hu hv hU hV hφ hφc 0), ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hI h).norm.const_mul _) (.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ tsupport φ
    · have h₀ : z ∈ K :=
        mem_cthickening_of_dist_le _ z 1 _ hz (by simp)
      have h₁ : z - h ∈ K := mem_cthickening_of_dist_le _ z 1 _ hz (by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact (mem_ball_zero_iff.mp hh).le)
      simp only [sub_zero, V, indicator_of_mem h₀, indicator_of_mem h₁, Real.norm_eq_abs, ← map_sub]
      calc
        _ ≤ ‖fderiv ℝ φ z‖ * ‖kruzhkovEntropyVector f (v (z - h)) (u z) -
            kruzhkovEntropyVector f (v z) (u z)‖ := (fderiv ℝ φ z).le_opNorm _
        _ ≤ N * ((1 + 2 * L) * |v (z - h) - v z|) :=
          mul_le_mul (hN (mem_range_self _))
            (norm_kruzhkovEntropyVector_sub_le hL (hV _) (hV _) (hU _)) (norm_nonneg _) hN₀
        _ = _ := by ring
    · rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ φ)
        (fun hm ↦ hz (tsupport_fderiv_subset ℝ (f := φ) hm)), zero_apply, zero_apply, sub_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hN₀ (by positivity)) (norm_nonneg _)
  · simpa only [mul_zero] using tendsto_const_nhds.mul ht'

private instance : (volST).IsNegInvariant where
  neg_eq_self := ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure Space))).map_eq

/-- The shear taking the second point to its displacement from the first preserves volume. -/
private lemma measurePreserving_kruzhkovShear :
    MeasurePreserving (fun p : Spacetime × Spacetime ↦ (p.1, p.1 - p.2))
      ((volST).prod volST) ((volST).prod volST) :=
  (MeasurePreserving.id volST).skew_product (measurable_fst.sub measurable_snd)
    (.of_forall fun x ↦ ((volST).measurePreserving_sub_left x).map_eq)

/-- Express the doubled inequality as the average of translated diagonal integrals. -/
private lemma kruzhkov_weighted_diagonal_nonneg {f : ℝ → Space} (hf : Continuous f)
    {u v : Spacetime → ℝ} (hu : Measurable u) (hv : Measurable v) {M : ℝ}
    (hU : ∀ z, |u z| ≤ M) (hV : ∀ z, |v z| ≤ M)
    (hEntU : HasInteriorKruzhkovInequality f u) (hEntV : HasInteriorKruzhkovInequality f v)
    {φ η : Spacetime → ℝ} (hφ : IsPositiveTimeTest φ) (hφ₀ : ∀ z, 0 ≤ φ z)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη₀ : ∀ z, 0 ≤ η z)
    (hGeom : ∀ z ∈ tsupport φ, ∀ h ∈ tsupport η, z - h ∈ positiveTimes) :
    Integrable (fun h ↦ η h * kruzhkovDiagonalIntegral f φ u v h) volST ∧
      0 ≤ ∫ h, η h * kruzhkovDiagonalIntegral f φ u v h ∂volST := by
  let A (z w : Spacetime) := η (z - w) • fderiv ℝ φ z
  let F (p : Spacetime × Spacetime) := η (p.1 - p.2) *
    fderiv ℝ φ p.1 (kruzhkovEntropyVector f (v p.2) (u p.1))
  let T (p : Spacetime × Spacetime) := (p.1, p.1 - p.2)
  have hA : Continuous (Function.uncurry A) :=
    (hη.continuous.comp (continuous_fst.sub continuous_snd)).smul
      ((hφ.1.continuous_fderiv (by simp)).comp continuous_fst)
  have hzero (z w : Spacetime) (h : z ∉ tsupport φ ∨ z - w ∉ tsupport η) : A z w = 0 := by
    rcases h with hz | hw
    · simp [A, image_eq_zero_of_notMem_tsupport (f := fderiv ℝ φ)
        (fun hm ↦ hz (tsupport_fderiv_subset ℝ (f := φ) hm))]
    · simp [A, image_eq_zero_of_notMem_tsupport hw]
  have hi : Integrable F ((volST).prod volST) := by
    simpa only [A, F, smul_apply, smul_eq_mul] using
      integrable_kruzhkovDouble hf hu hv hU hV hφ.2.1 hηc hA hzero
  have hTi : Integrable (F ∘ T) ((volST).prod volST) :=
    measurePreserving_kruzhkovShear.integrable_comp_of_integrable hi
  have hTe : MeasurableEmbedding T := by
    refine ⟨?_, measurePreserving_kruzhkovShear.measurable, ?_⟩
    · rintro ⟨z, w⟩ ⟨x, y⟩ h
      rw [Prod.mk.injEq] at h
      exact Prod.ext h.1 (sub_right_inj.mp (h.1 ▸ h.2))
    · intro s hs
      have h : T '' s = T ⁻¹' s := by
        ext p
        constructor
        · rintro ⟨q, hq, rfl⟩
          simpa [T, sub_sub_cancel] using hq
        · intro hp
          exact ⟨T p, hp, by simp [T, sub_sub_cancel]⟩
      rw [h]
      exact measurePreserving_kruzhkovShear.measurable hs
  have hE (h : Spacetime) : ∫ z, (F ∘ T) (z, h) ∂volST =
      η h * kruzhkovDiagonalIntegral f φ u v h := by
    simp [F, T, sub_sub_cancel, kruzhkovDiagonalIntegral, integral_const_mul]
  constructor
  · simpa only [← hE] using hTi.integral_prod_right
  · have h := kruzhkov_integral_double_nonneg hf hu hv hU hV hEntU hEntV hφ hφ₀ hη hηc hη₀ hGeom
    change 0 ≤ ∫ p, F p ∂((volST).prod volST) at h
    rw [← measurePreserving_kruzhkovShear.integral_comp hTe F] at h
    change 0 ≤ ∫ p, (F ∘ T) p ∂((volST).prod volST) at h
    rw [integral_prod_symm _ hTi] at h
    simpa only [hE] using h

/-- Kružkov's doubling-of-variables argument yields the interior Kato inequality. -/
private lemma kruzhkov_kato {f : ℝ → Space} (hf : Continuous f)
    {u v : Spacetime → ℝ} (hu : Measurable u) (hv : Measurable v) {M : ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L f (Icc (-M) M)) (hU : ∀ z, |u z| ≤ M) (hV : ∀ z, |v z| ≤ M)
    (hEntU : HasInteriorKruzhkovInequality f u) (hEntV : HasInteriorKruzhkovInequality f v)
    {φ : Spacetime → ℝ} (hφ : IsPositiveTimeTest φ) (hφ₀ : ∀ z, 0 ≤ φ z) :
    0 ≤ ∫ z : Spacetime, fderiv ℝ φ z (kruzhkovEntropyVector f (v z) (u z)) ∂volST := by
  let Q := kruzhkovDiagonalIntegral f φ u v
  have hQ : ContinuousAt Q 0 := continuousAt_kruzhkovDiagonalIntegral hf hu hv hL hU hV hφ.1 hφ.2.1
  suffices h : 0 ≤ Q 0 by simpa [Q, kruzhkovDiagonalIntegral] using h
  by_contra hn
  have hq : Q 0 < 0 := lt_of_not_ge hn
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (hQ (Iio_mem_nhds (show Q 0 < Q 0 / 2 by linarith)))
  have hOpen : IsOpen positiveTimes := isOpen_Ioi.prod isOpen_univ
  obtain ⟨r, hr, hGeom⟩ := hφ.2.1.exists_cthickening_subset_open hOpen hφ.2.2
  let ρ : ContDiffBump (0 : Spacetime) := ⟨min r (δ / 2) / 2, min r (δ / 2),
    by positivity, by have := lt_min hr (half_pos hδ); linarith⟩
  have hR : ρ.rOut ≤ r := min_le_left _ _
  have hD : ρ.rOut < δ := (min_le_right _ _).trans_lt (by linarith)
  have he := kruzhkov_weighted_diagonal_nonneg hf hu hv hU hV hEntU hEntV hφ hφ₀
    (η := ρ.normed volST) ρ.contDiff_normed ρ.hasCompactSupport_normed ρ.nonneg_normed
    (fun z hz h hh ↦ hGeom (mem_cthickening_of_dist_le _ z r _ hz (by
      rw [(ρ.tsupport_normed_eq (μ := volST)), mem_closedBall, dist_zero_right] at hh
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hh.trans hR)))
  have hUpper : ∫ h, ρ.normed volST h * Q h ∂volST ≤ ∫ h, ρ.normed volST h * (Q 0 / 2) ∂volST := by
    refine integral_mono he.1 (ρ.integrable_normed.mul_const _) fun h ↦ ?_
    by_cases hh : h ∈ tsupport (ρ.normed volST)
    · apply mul_le_mul_of_nonneg_left _ (ρ.nonneg_normed h)
      exact (hδsub (mem_ball.mpr (((mem_closedBall.mp ((ρ.tsupport_normed_eq (μ := volST)) ▸ hh))).trans_lt hD))).le
    · rw [image_eq_zero_of_notMem_tsupport hh, zero_mul, zero_mul]
  rw [integral_mul_const, ρ.integral_normed, one_mul] at hUpper
  exact (not_le_of_gt (show Q 0 / 2 < 0 by linarith)) (he.2.trans hUpper)

/-- A smooth distance which dominates the distance to the spatial origin. -/
private def kruzhkovRadius (x : Space) : ℝ :=
  ‖WithLp.toLp 2 ((1 : ℝ), x)‖

private lemma norm_le_kruzhkovRadius (x : Space) : ‖x‖ ≤ kruzhkovRadius x := by
  rw [kruzhkovRadius, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_left (sq_nonneg _)

private lemma lipschitz_kruzhkovRadius : LipschitzWith 1 (kruzhkovRadius : Space → ℝ) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  have he : WithLp.toLp (2 : ℝ≥0∞) ((1 : ℝ), x) - WithLp.toLp 2 ((1 : ℝ), y) =
      WithLp.toLp 2 ((0 : ℝ), x - y) := by
    change WithLp.toLp 2 ((1 : ℝ) - 1, x - y) = _
    simp
  simpa only [kruzhkovRadius, Real.norm_eq_abs, NNReal.coe_one, one_mul, he, WithLp.norm_toLp_snd]
    using abs_norm_sub_norm_le (WithLp.toLp (2 : ℝ≥0∞) ((1 : ℝ), x)) (WithLp.toLp 2 ((1 : ℝ), y))

private lemma contDiff_kruzhkovRadius : ContDiff ℝ ∞ (kruzhkovRadius : Space → ℝ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have h := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.contDiff.contDiffAt.comp x
    (contDiffAt_const.prodMk contDiffAt_id : ContDiffAt ℝ ∞ (fun y : Space ↦ ((1 : ℝ), y)) x)
  exact h.norm ℝ (fun he ↦ one_ne_zero (congrArg (fun q : WithLp 2 (ℝ × Space) ↦ q.fst) he))

/-- A cutoff moving inwards from radius `R` at speed `L`. -/
private def kruzhkovCone (L R : ℝ) (z : Spacetime) : ℝ :=
  Real.smoothTransition (R - L * z.1 - kruzhkovRadius z.2)

private lemma contDiff_kruzhkovCone (L R : ℝ) : ContDiff ℝ ∞ (kruzhkovCone L R : Spacetime → ℝ) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).sub (contDiff_kruzhkovRadius.comp contDiff_snd))

private lemma kruzhkovCone_eq_zero {L R : ℝ} {z : Spacetime}
    (h : R - L * z.1 ≤ ‖z.2‖) : kruzhkovCone L R z = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (h.trans (norm_le_kruzhkovRadius _)))

/-- The outgoing speed bound on the flux makes the cutoff derivative nonpositive. -/
private lemma kruzhkovCone_directional_nonpos {L R : ℝ} {z e : Spacetime}
    (h : ‖e.2‖ ≤ L * e.1) : fderiv ℝ (kruzhkovCone L R) z e ≤ 0 := by
  let r (z : Spacetime) := R - L * z.1 - kruzhkovRadius z.2
  have hr : HasFDerivAt r
      (-L • fst ℝ ℝ Space - (fderiv ℝ kruzhkovRadius z.2).comp (snd ℝ ℝ Space)) z := by
    have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_mul L
    have h₂ := ((contDiff_kruzhkovRadius.differentiable (by simp) z.2).hasFDerivAt).comp z
      (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
    simpa only [zero_sub, neg_smul, Pi.sub_def, Function.comp_def, neg_smul_neg, ← neg_smul] using (((hasFDerivAt_const (𝕜 := ℝ) R z).sub h₁).sub h₂)
  have hd := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) (r z)).hasDerivAt
  have he : HasFDerivAt (kruzhkovCone L R)
      (deriv Real.smoothTransition (r z) •
        (-L • fst ℝ ℝ Space - (fderiv ℝ kruzhkovRadius z.2).comp (snd ℝ ℝ Space))) z :=
    hd.comp_hasFDerivAt z hr
  rw [he.fderiv, smul_apply, smul_eq_mul]
  apply mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg
  change -L * e.1 - (fderiv ℝ kruzhkovRadius z.2) e.2 ≤ 0
  have hN : ‖fderiv ℝ kruzhkovRadius z.2‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ lipschitz_kruzhkovRadius (x₀ := z.2)
  have hc := (fderiv ℝ kruzhkovRadius z.2).le_opNorm e.2
  rw [Real.norm_eq_abs] at hc
  have hA := (neg_abs_le ((fderiv ℝ kruzhkovRadius z.2) e.2)).trans' <|
    neg_le_neg ((hc.trans (mul_le_of_le_one_left (norm_nonneg _) hN)).trans h)
  linarith

private def kruzhkovConeMass (L R : ℝ) (u v : Spacetime → ℝ) (t : ℝ) : ℝ :=
  ∫ x : Space, kruzhkovCone L R (t, x) * |u (t, x) - v (t, x)|

private lemma integrable_kruzhkovConeMass_slice {u v : Spacetime → ℝ}
    (hu : Measurable u) (hv : Measurable v) {M : ℝ}
    (hU : ∀ z, |u z| ≤ M) (hV : ∀ z, |v z| ≤ M) (L R t : ℝ) :
    Integrable (fun x : Space ↦ kruzhkovCone L R (t, x) * |u (t, x) - v (t, x)|) := by
  have hm₀ : Measurable (fun x : Space ↦ (t, x)) := measurable_prodMk_left
  have hχ := (contDiff_kruzhkovCone (d := d) L R).continuous.measurable.comp hm₀
  have hm := continuous_abs.measurable.comp ((hu.comp hm₀).sub (hv.comp hm₀))
  refine integrable_compact_of_bound (hχ.mul hm).aestronglyMeasurable (isCompact_closedBall 0 (R - L * t))
    (B := M + M) ?_ ?_
  · intro x hx
    have h : R - L * t ≤ ‖x‖ := (not_le.mp (fun h ↦ hx (mem_closedBall_zero_iff.mpr h))).le
    rw [kruzhkovCone_eq_zero (z := (t, x)) h, zero_mul]
  · intro x
    rw [Real.norm_eq_abs]
    have h₀ : 0 ≤ kruzhkovCone L R (t, x) := Real.smoothTransition.nonneg _
    rw [abs_of_nonneg (mul_nonneg h₀ (abs_nonneg _))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
      ((abs_sub_le (u (t, x)) 0 (v (t, x))).trans (by simpa [abs_neg] using add_le_add (hU (t, x)) (hV (t, x))))

private lemma measurable_kruzhkovConeMass {u v : Spacetime → ℝ}
    (hu : Measurable u) (hv : Measurable v) (L R : ℝ) :
    Measurable (kruzhkovConeMass L R u v) := by
  have hm := (contDiff_kruzhkovCone L R).continuous.measurable.mul
    (continuous_abs.measurable.comp (hu.sub hv))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Space))).measurable

private lemma kruzhkovConeMass_nonneg (L R : ℝ) (u v : Spacetime → ℝ) (t : ℝ) :
    0 ≤ kruzhkovConeMass L R u v t :=
  integral_nonneg (fun _ ↦ mul_nonneg (Real.smoothTransition.nonneg _) (abs_nonneg _))

/-- The cone mass has nonpositive distributional time derivative on positive times. -/
private lemma kruzhkovConeMass_distribution {f : ℝ → Space} (hf : Continuous f)
    {u v : Spacetime → ℝ} (hu : Measurable u) (hv : Measurable v) {M : ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L f (Icc (-M) M)) (hU : ∀ z, |u z| ≤ M) (hV : ∀ z, |v z| ≤ M)
    (hEntU : HasInteriorKruzhkovInequality f u) (hEntV : HasInteriorKruzhkovInequality f v)
    (R : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioi 0) (hη₀ : ∀ t, 0 ≤ η t) :
    Integrable (fun t : ℝ ↦ deriv η t * kruzhkovConeMass L R u v t) ∧
      0 ≤ ∫ t : ℝ, deriv η t * kruzhkovConeMass L R u v t := by
  let χ : Spacetime → ℝ := kruzhkovCone L R
  let φ : Spacetime → ℝ := fun z ↦ η z.1 * χ z
  have hχ := contDiff_kruzhkovCone (d := d) L R
  have hK : IsCompact (tsupport η ×ˢ closedBall (0 : Space) R) :=
    hηc.prod (isCompact_closedBall _ _)
  have hs : tsupport φ ⊆ tsupport η ×ˢ closedBall (0 : Space) R := by
    apply closure_minimal _ ((isClosed_tsupport _).prod isClosed_closedBall)
    intro z hz
    have ht : z.1 ∈ tsupport η := by
      by_contra ht
      exact hz (show φ z = 0 by simp [φ, image_eq_zero_of_notMem_tsupport ht])
    refine ⟨ht, ?_⟩
    by_contra hx
    have hx' : R ≤ ‖z.2‖ := (not_le.mp (fun h ↦ hx (mem_closedBall_zero_iff.mpr h))).le
    have ht' : 0 ≤ (L : ℝ) * z.1 := mul_nonneg L.coe_nonneg (hηs ht).le
    have he := kruzhkovCone_eq_zero (z := z) (sub_le_self R ht' |>.trans hx')
    exact hz (show φ z = 0 by simp [φ, χ, he])
  have hφ : IsPositiveTimeTest φ := ⟨(hη.comp contDiff_fst).mul hχ,
    hK.of_isClosed_subset (isClosed_tsupport _) hs, fun z hz ↦ ⟨hηs (hs hz).1, mem_univ _⟩⟩
  have hn := kruzhkov_kato hf hu hv hL hU hV hEntU hEntV hφ
    (fun z ↦ mul_nonneg (hη₀ z.1) (Real.smoothTransition.nonneg _))
  let P (z : Spacetime) := deriv η z.1 * (χ z * |u z - v z|)
  have hηdc : HasCompactSupport (deriv η) := hηc.deriv
  have hηd := hη.continuous_deriv (by simp)
  have hηds : tsupport (deriv η) ⊆ tsupport η := tsupport_deriv_subset
  obtain ⟨N, hN⟩ := hηd.norm.bddAbove_range_of_hasCompactSupport hηdc.norm
  have hP : Integrable P volST := by
    have hm : Measurable P := (hηd.measurable.comp measurable_fst).mul
      (hχ.continuous.measurable.mul (continuous_abs.measurable.comp (hu.sub hv)))
    refine integrable_compact_of_bound hm.aestronglyMeasurable hK (B := N * (M + M)) ?_ ?_
    · intro z hz
      by_cases ht : z.1 ∈ tsupport η
      · have hx : R ≤ ‖z.2‖ :=
          (not_le.mp (fun h ↦ hz ⟨ht, mem_closedBall_zero_iff.mpr h⟩)).le
        have htz : 0 ≤ (L : ℝ) * z.1 := mul_nonneg L.coe_nonneg (hηs ht).le
        have he := kruzhkovCone_eq_zero (z := z) ((sub_le_self R htz).trans hx)
        simp [P, χ, he]
      · have he := image_eq_zero_of_notMem_tsupport (f := deriv η) (fun hd ↦ ht (hηds hd))
        simp [P, he]
    · intro z
      have ha : |u z - v z| ≤ M + M := (abs_sub_le (u z) 0 (v z)).trans (by
        simpa [abs_neg] using add_le_add (hU z) (hV z))
      change ‖deriv η z.1 * (χ z * |u z - v z|)‖ ≤ _
      have h₀ : 0 ≤ χ z := Real.smoothTransition.nonneg _
      rw [norm_mul, norm_mul, Real.norm_eq_abs (χ z), abs_of_nonneg h₀,
        Real.norm_eq_abs |u z - v z|, abs_abs]
      exact mul_le_mul (hN (mem_range_self _))
        ((mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans ha)
        (mul_nonneg (Real.smoothTransition.nonneg _) (abs_nonneg _))
        ((norm_nonneg _).trans (hN (mem_range_self (0 : ℝ))))
  have hle (z : Spacetime) :
      fderiv ℝ φ z (kruzhkovEntropyVector f (v z) (u z)) ≤ P z := by
    have ht : HasFDerivAt (fun p : Spacetime ↦ η p.1) (deriv η z.1 • fst ℝ ℝ Space) z :=
      ((hη.differentiable (by simp) z.1).hasDerivAt).comp_hasFDerivAt z (hasFDerivAt_fst (p := z))
    have hd : HasFDerivAt φ (η z.1 • fderiv ℝ χ z + χ z • (deriv η z.1 • fst ℝ ℝ Space)) z :=
      ht.mul ((hχ.differentiable (by simp) z).hasFDerivAt)
    have hneg : fderiv ℝ χ z (kruzhkovEntropyVector f (v z) (u z)) ≤ 0 :=
      kruzhkovCone_directional_nonpos (norm_kruzhkovFlux_le hL (hV z) (hU z))
    rw [hd.fderiv]
    change η z.1 * (fderiv ℝ χ z) (kruzhkovEntropyVector f (v z) (u z)) +
      χ z * (deriv η z.1 * |u z - v z|) ≤ deriv η z.1 * (χ z * |u z - v z|)
    calc
      _ ≤ 0 + χ z * (deriv η z.1 * |u z - v z|) :=
        add_le_add (mul_nonpos_of_nonneg_of_nonpos (hη₀ z.1) hneg) le_rfl
      _ = _ := by ring
  have hI : Integrable (fun z ↦ fderiv ℝ φ z (kruzhkovEntropyVector f (v z) (u z))) volST := by
    simpa only [sub_zero] using integrable_kruzhkov_diagonal hf hu hv hU hV hφ.1 hφ.2.1 0
  have hi := hn.trans (integral_mono hI hP hle)
  change 0 ≤ ∫ z : Spacetime, P z ∂((volume : Measure ℝ).prod (volume : Measure Space)) at hi
  rw [integral_prod P hP] at hi
  constructor
  · have hPi : Integrable P ((volume : Measure ℝ).prod (volume : Measure Space)) := hP
    simpa only [P, χ, integral_const_mul, kruzhkovConeMass] using hPi.integral_prod_left
  · simpa only [P, χ, integral_const_mul, kruzhkovConeMass] using hi

/-- Product disintegration identifies the almost everywhere bounded representatives on each
positive-time slice, for almost every time. -/
private lemma ae_ae_positiveTime {p : Spacetime → Prop}
    (h : ∀ᵐ z ∂((volST).restrict positiveTimes), p z) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ᵐ x ∂(volume : Measure Space), p (t, x) := by
  have he : (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Space) =
      (volST).restrict positiveTimes := Measure.restrict_prod_eq_prod_univ _
  exact Measure.ae_ae_of_ae_prod (he ▸ h)

private lemma ae_ae_kruzhkovTruncate_eq {u : ℝ → Space → ℝ} {M : ℝ}
    (h : ∀ᵐ z ∂((volST).restrict positiveTimes), |u z.1 z.2| ≤ M) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ᵐ x ∂(volume : Measure Space),
      kruzhkovTruncate M (Function.uncurry u) (t, x) = u t x :=
  ae_ae_positiveTime (p := fun z ↦ kruzhkovTruncate M (Function.uncurry u) z = u z.1 z.2)
    (h.mono fun z hz ↦ kruzhkovTruncate_eq (u := Function.uncurry u) (z := z) hz)

/-- Clipping on a spacetime null set also leaves the boundary entropy inequality intact. -/
private lemma isKruzhkovSolution_truncate {f : ℝ → Space} {u₀ : Space → ℝ} {u : ℝ → Space → ℝ}
    (hu : IsKruzhkovSolution f u₀ u) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ z ∂((volST).restrict positiveTimes), |u z.1 z.2| ≤ M) :
    IsKruzhkovSolution f u₀ (Function.curry (kruzhkovTruncate M (Function.uncurry u))) := by
  refine ⟨measurable_kruzhkovTruncate hu.measurable M, ⟨M, .of_forall (abs_kruzhkovTruncate_le hM _)⟩, ?_⟩
  intro k φ hφ hn
  have he := hu.2.2 k φ hφ hn
  refine he.trans_eq (congrArg (· + (∫ x, |u₀ x - k| * φ (0, x))) ?_)
  apply integral_congr_ae
  filter_upwards [ae_ae_kruzhkovTruncate_eq h] with t ht
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  simp only [Function.curry, hx]

/-- Short boundary tests are 1 at time zero and decrease to 0 in a prescribed positive time. -/
private lemma exists_kruzhkovBoundaryTest {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ ζ 0 = 1 ∧
      (∀ t, 0 ≤ ζ t) ∧ (∀ t, ζ t ≤ 1) ∧ (∀ t ≥ ε, ζ t = 0) ∧
      (∀ t > 0, deriv ζ t ≤ 0) ∧ (∫ t in Ioi (0 : ℝ), deriv ζ t) = -1 := by
  let a (t : ℝ) := Real.smoothTransition (1 - t / ε)
  let b (t : ℝ) := Real.smoothTransition (1 + t)
  let ζ (t : ℝ) := a t * b t
  have ha : ContDiff ℝ ∞ a :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const ε))
  have hb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)
  have hc : ContDiff ℝ ∞ ζ := ha.mul hb
  have hstop (t : ℝ) (ht : ε ≤ t) : ζ t = 0 := by
    have hz : a t = 0 :=
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hε).mpr (by simpa using ht)))
    simp [ζ, hz]
  have hbot (t : ℝ) (ht : t ≤ -1) : ζ t = 0 := by
    have hz : b t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [ζ, hz]
  have hζc : HasCompactSupport ζ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) <| closure_minimal (fun t ht ↦ by
      exact ⟨le_of_not_gt (fun hl ↦ ht (hbot t hl.le)), le_of_not_gt (fun hr ↦ ht (hstop t hr.le))⟩)
      isClosed_Icc
  have hζ0 : ζ 0 = 1 := by simp [ζ, a, b]
  have hmono : Antitone a := Real.smoothTransition.monotone.comp_antitone fun x y hxy ↦
    sub_le_sub_left (div_le_div_of_nonneg_right hxy hε.le) _
  refine ⟨ζ, hc, hζc, hζ0, fun _ ↦ mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    fun _ ↦ (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _), hstop, ?_, ?_⟩
  · intro t ht
    have he : ζ =ᶠ[𝓝 t] a := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hb₁ : b s = 1 := Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.mp hs])
      simp [ζ, hb₁]
    rw [he.deriv_eq]
    exact hmono.deriv_nonpos
  · rw [HasCompactSupport.integral_Ioi_deriv_eq (hc.of_le (by simp)) hζc, hζ0]

/-- The boundary entropy terms force the initial datum to be locally measurable. For a state
above the solution range, a sufficiently short initial test has strictly negative interior
entropy integral, so the boundary term must exist and be strictly positive. -/
private lemma aemeasurable_initial_of_kruzhkov {f : ℝ → Space} (hf : Continuous f)
    {u₀ : Space → ℝ} {u : ℝ → Space → ℝ} (hu : IsKruzhkovSolution f u₀ u) {M : ℝ}
    (hU : ∀ t x, |u t x| ≤ M) {R : ℝ} (hR : 0 < R) :
    AEMeasurable u₀ (volume.restrict (ball (0 : Space) R)) := by
  let ρ : ContDiffBump (0 : Space) := ⟨R, R + 1, hR, by linarith⟩
  let χ := ρ.normed (volume : Measure Space)
  have hχ : ContDiff ℝ ∞ χ := ρ.contDiff_normed
  have hχc : HasCompactSupport χ := ρ.hasCompactSupport_normed
  have hχ₀ (x : Space) : 0 ≤ χ x := ρ.nonneg_normed x
  have hχpos (x : Space) (hx : x ∈ ball 0 R) : 0 < χ x := by
    have hs : x ∈ Function.support χ := by
      change x ∈ Function.support (ρ.normed (volume : Measure Space))
      rw [ρ.support_normed_eq]
      exact ball_subset_ball (le_add_of_nonneg_right zero_le_one) hx
    exact lt_of_le_of_ne (hχ₀ x) (Ne.symm hs)
  let D (x : Space) := ‖fderiv ℝ χ x‖
  have hD : Integrable D := ((hχ.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport
    ((hχc.fderiv ℝ).norm))
  have hA (k : ℝ) (hk : M < k) : AEMeasurable (fun x ↦ |u₀ x - k|)
      (volume.restrict (ball (0 : Space) R)) := by
    obtain ⟨B, hB₀, hB⟩ := exists_bound_kruzhkovEntropyVector hf (max M |k|)
    let C := B * ∫ x, D x
    have hC : 0 ≤ C := mul_nonneg hB₀ (integral_nonneg (fun _ ↦ norm_nonneg _))
    let ε := (k - M) / (2 * (C + 1))
    have hε : 0 < ε := div_pos (sub_pos.mpr hk) (by positivity)
    obtain ⟨ζ, hζ, hζc, hζ0, hζN, hζ1, hζs, hζd, hζI⟩ := exists_kruzhkovBoundaryTest hε
    let φ (z : Spacetime) := ζ z.1 * χ z.2
    have hφ : ContDiff ℝ ∞ φ := (hζ.comp contDiff_fst).mul (hχ.comp contDiff_snd)
    have hφc : HasCompactSupport φ := (IsCompact.prod hζc hχc).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun z hz ↦ by
        refine ⟨?_, ?_⟩
        · exact by_contra (fun he ↦ hz (show φ z = 0 by simp [φ, image_eq_zero_of_notMem_tsupport he]))
        · exact by_contra (fun he ↦ hz (show φ z = 0 by simp [φ, image_eq_zero_of_notMem_tsupport he])))
        ((isClosed_tsupport _).prod (isClosed_tsupport _)))
    let E (z : Spacetime) := fderiv ℝ φ z (kruzhkovEntropyVector f k (u z.1 z.2))
    have hE : Integrable E ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Space)) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      exact (integrable_kruzhkov_test hf hu.measurable (fun z ↦ hU z.1 z.2) k hφ hφc).integrableOn
    have he := hu.2.2 k φ ⟨hφ, hφc, subset_univ _⟩ (fun z ↦ mul_nonneg (hζN z.1) (hχ₀ z.2))
    have hEeq (t : ℝ) (x : Space) : E (t, x) =
        deriv ζ t * (χ x * |u t x - k|) +
          ζ t * (fderiv ℝ χ x (kruzhkovFlux f k (u t x))) := by
      have ht : HasFDerivAt (fun z : Spacetime ↦ ζ z.1) (deriv ζ t • fst ℝ ℝ Space) (t, x) :=
        ((hζ.differentiable (by simp) t).hasDerivAt).comp_hasFDerivAt _ hasFDerivAt_fst
      have hx₀ : HasFDerivAt χ (fderiv ℝ χ x) ((t, x) : Spacetime).2 :=
        (hχ.differentiable (by simp) x).hasFDerivAt
      have hx := hx₀.comp (t, x) (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, x)))
      have hd : HasFDerivAt φ (ζ t • (fderiv ℝ χ x).comp (snd ℝ ℝ Space) +
          χ x • (deriv ζ t • fst ℝ ℝ Space)) (t, x) := ht.mul hx
      change fderiv ℝ φ (t, x) (kruzhkovEntropyVector f k (u t x)) = _
      rw [hd.fderiv]
      change ζ t * (fderiv ℝ χ x (kruzhkovFlux f k (u t x))) +
        χ x * (deriv ζ t * |u t x - k|) = _
      ring
    have hEbound (t : ℝ) (ht : 0 < t) :
        (∫ x : Space, E (t, x)) ≤ (k - M) * deriv ζ t + C * ζ t := by
      have hBflux (x : Space) : ‖kruzhkovFlux f k (u t x)‖ ≤ B :=
        (le_max_right ‖|u t x - k|‖ _).trans (hB _ _ (le_max_right _ _) ((hU _ _).trans (le_max_left _ _)))
      have huTest : Measurable (u t) := hu.measurable.comp measurable_prodMk_left
      have hFluxMeas : Measurable (fun x ↦ kruzhkovFlux f k (u t x)) := by
        simp_rw [kruzhkovFlux_eq_max_min]
        exact ((hf.measurable.comp (measurable_const.max huTest)).sub
          (hf.measurable.comp (measurable_const.min huTest)))
      have hF (x : Space) : ‖fderiv ℝ χ x (kruzhkovFlux f k (u t x))‖ ≤ B * D x := by
        rw [mul_comm]
        exact ((fderiv ℝ χ x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hBflux x) (norm_nonneg _))
      have hFI : Integrable (fun x ↦ fderiv ℝ χ x (kruzhkovFlux f k (u t x))) :=
        (hD.const_mul B).mono ((measurable_clm_apply (hχ.continuous_fderiv (by simp)).measurable
          hFluxMeas).aestronglyMeasurable) (.of_forall fun x ↦ (hF x).trans (le_abs_self _))
      have hTI : Integrable (fun x ↦ χ x * |u t x - k|) := ρ.integrable_normed.mul_bdd
        (continuous_abs.measurable.comp (huTest.sub measurable_const)).aestronglyMeasurable
        (c := M + |k|) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub_le (u t x) 0 k).trans (by simpa using add_le_add (hU t x) (le_refl |k|)))
      have hBound (x : Space) : E (t, x) ≤
          ((k - M) * deriv ζ t) * χ x + ζ t * (B * D x) := by
        rw [hEeq]
        have hLow : k - M ≤ |u t x - k| := by
          have h := (le_abs_self _).trans (hU t x)
          linarith [neg_le_abs (u t x - k)]
        calc
          _ ≤ deriv ζ t * (χ x * (k - M)) + ζ t * (B * D x) :=
            add_le_add (mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hLow (hχ₀ x)) (hζd t ht))
              (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hF x)) (hζN t))
          _ = _ := by ring
      have hInt : Integrable (fun x : Space ↦ E (t, x)) := by
        simp_rw [hEeq]
        exact (hTI.const_mul _).add (hFI.const_mul _)
      refine (integral_mono hInt ((ρ.integrable_normed.const_mul _).add ((hD.const_mul B).const_mul _))
        hBound).trans_eq ?_
      simp only [Pi.add_apply]
      rw [integral_add (ρ.integrable_normed.const_mul _) ((hD.const_mul B).const_mul _),
        integral_const_mul, integral_const_mul, ρ.integral_normed, mul_one, integral_const_mul]
      simp only [D, C, mul_comm (ζ t)]
    have hζI' : IntegrableOn ζ (Ioi (0 : ℝ)) := (hζ.continuous.integrable_of_hasCompactSupport hζc).integrableOn
    have hζdI : IntegrableOn (deriv ζ) (Ioi (0 : ℝ)) :=
      ((hζ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hζc.deriv).integrableOn
    have hζsmall : ∫ t in Ioi (0 : ℝ), ζ t ≤ ε := by
      have heq : ∫ t in Ioi (0 : ℝ), ζ t = ∫ t in Ioc (0 : ℝ) ε, ζ t := by
        exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          (Ioc_subset_Ioi_self) (fun t ht ↦ hζs t (le_of_not_ge fun h ↦ ht.2 ⟨ht.1, h⟩))
      rw [heq]
      have hI : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 ε) :=
        integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne
      refine (setIntegral_mono_on (hζI'.mono_set Ioc_subset_Ioi_self) hI measurableSet_Ioc
        (fun t _ ↦ hζ1 t)).trans_eq ?_
      simp [max_eq_left hε.le]
    have hIntNeg : (∫ t in Ioi (0 : ℝ), ∫ x : Space, E (t, x)) < 0 := by
      have hb := setIntegral_mono_on hE.integral_prod_left
        ((hζdI.const_mul (k - M)).add (hζI'.const_mul C)) measurableSet_Ioi
        (fun t ht ↦ hEbound t ht)
      simp only [Pi.add_apply] at hb
      rw [integral_add (hζdI.const_mul _) (hζI'.const_mul _), integral_const_mul,
        integral_const_mul, hζI] at hb
      refine hb.trans_lt ?_
      have hc := mul_le_mul_of_nonneg_left hζsmall hC
      have hεC : ε * (2 * (C + 1)) = k - M := div_mul_cancel₀ _ (by positivity)
      nlinarith
    have hPos : 0 < ∫ x, |u₀ x - k| * χ x := by
      have hForm (t : ℝ) (x : Space) := kruzhkov_test_integrand_eq
        (hφ.differentiable (by simp)) f k (u t x) t x
      simp only [← hForm, φ, hζ0, one_mul] at he
      change 0 ≤ (∫ t in Ioi (0 : ℝ), ∫ x : Space, E (t, x)) + ∫ x, |u₀ x - k| * χ x at he
      linarith
    have hInit : Integrable (fun x ↦ |u₀ x - k| * χ x) := by
      by_contra h
      rw [integral_undef h] at hPos
      exact (lt_irrefl _) hPos
    apply ((hInit.aemeasurable.mono_measure Measure.restrict_le_self).div hχ.continuous.measurable.aemeasurable).congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact mul_div_cancel_right₀ _ (hχpos x hx).ne'
  let k := M + 1
  let l := M + 2
  have hk := hA k (by dsimp [k]; linarith)
  have hl := hA l (by dsimp [l]; linarith)
  have hm : AEMeasurable (fun x ↦ (|u₀ x - k| ^ 2 - |u₀ x - l| ^ 2 - (k ^ 2 - l ^ 2)) /
      (2 * (l - k))) (volume.restrict (ball (0 : Space) R)) :=
    (((hk.pow_const (2 : ℕ)).sub (hl.pow_const (2 : ℕ))).sub aemeasurable_const).div aemeasurable_const
  refine hm.congr ?_
  exact .of_forall fun x ↦ by
    change (|u₀ x - k| ^ 2 - |u₀ x - l| ^ 2 - (k ^ 2 - l ^ 2)) / (2 * (l - k)) = u₀ x
    rw [sq_abs, sq_abs]
    apply (div_eq_iff (by dsimp [k, l]; intro he; linarith : 2 * (l - k) ≠ 0)).2
    ring

/-- The cone mass is small at almost every sufficiently early positive time, by the local
initial traces on the initial ball. -/
private lemma kruzhkovConeMass_near_zero {u₀ : Space → ℝ} {u v : ℝ → Space → ℝ}
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v)) {M : ℝ}
    (hM : 0 ≤ M) (hU : ∀ᵐ z ∂((volST).restrict positiveTimes), |u z.1 z.2| ≤ M)
    (hV : ∀ᵐ z ∂((volST).restrict positiveTimes), |v z.1 z.2| ≤ M)
    (htu : HasLocalInitialTrace u₀ u) (htv : HasLocalInitialTrace u₀ v)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R)
    (h₀ : AEMeasurable u₀ (volume.restrict (ball (0 : Space) R))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t < δ →
      kruzhkovConeMass L R (kruzhkovTruncate M (Function.uncurry u))
        (kruzhkovTruncate M (Function.uncurry v)) t ≤ ε := by
  let U := kruzhkovTruncate M (Function.uncurry u)
  let V := kruzhkovTruncate M (Function.uncurry v)
  have he := (htu R hR).add (htv R hR)
  have hE : (fun t : ℝ ↦
    (∫⁻ x in ball (0 : Space) R, ENNReal.ofReal |u t x - u₀ x|) +
    ∫⁻ x in ball (0 : Space) R, ENNReal.ofReal |v t x - u₀ x|) ⁻¹' Iio (ENNReal.ofReal ε)
      ∈ 𝓝[>] (0 : ℝ) := he (Iio_mem_nhds (by simpa using hε))
  obtain ⟨δ, hδ, hδE⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hE
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_ae_kruzhkovTruncate_eq hU,
    ae_ae_kruzhkovTruncate_eq hV] with t ht htU htV
  intro htδ
  have htE := hδE (show t ∈ Ioo 0 δ from ⟨ht, htδ⟩)
  have hp : ∀ x : Space, 0 ≤ kruzhkovCone L R (t, x) * |U (t, x) - V (t, x)| :=
    fun x ↦ mul_nonneg (Real.smoothTransition.nonneg _) (abs_nonneg _)
  have hi := integrable_kruzhkovConeMass_slice (measurable_kruzhkovTruncate hu M)
    (measurable_kruzhkovTruncate hv M) (abs_kruzhkovTruncate_le hM _)
    (abs_kruzhkovTruncate_le hM _) L R t
  change kruzhkovConeMass L R U V t ≤ ε
  rw [← ENNReal.ofReal_le_ofReal_iff hε.le, kruzhkovConeMass,
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall hp)]
  have hcut : (∫⁻ x : Space, ENNReal.ofReal (kruzhkovCone L R (t, x) * |U (t, x) - V (t, x)|)) ≤
      ∫⁻ x in ball (0 : Space) R, ENNReal.ofReal |U (t, x) - V (t, x)| := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ ball (0 : Space) R
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _))
    · rw [indicator_of_notMem hx, kruzhkovCone_eq_zero (z := (t, x)) (by
        exact (sub_le_self R (mul_nonneg hL ht.le)).trans
          (le_of_not_gt (fun h ↦ hx (mem_ball_zero_iff.mpr h)))), zero_mul, ENNReal.ofReal_zero]
  refine hcut.trans ?_
  have hA : AEMeasurable (fun x ↦ ENNReal.ofReal |u t x - u₀ x|)
      (volume.restrict (ball (0 : Space) R)) :=
    (ENNReal.continuous_ofReal.measurable.comp continuous_abs.measurable).comp_aemeasurable
      ((hu.comp measurable_prodMk_left).aemeasurable.sub h₀)
  calc
    _ = ∫⁻ x in ball (0 : Space) R, ENNReal.ofReal |u t x - v t x| := by
      apply lintegral_congr_ae
      filter_upwards [htU.filter_mono (ae_mono Measure.restrict_le_self),
        htV.filter_mono (ae_mono Measure.restrict_le_self)] with x hx hy
      simp only [U, V, hx, hy]
    _ ≤ ∫⁻ x in ball (0 : Space) R,
        (ENNReal.ofReal |u t x - u₀ x| + ENNReal.ofReal |v t x - u₀ x|) := by
      refine lintegral_mono fun x ↦ ?_
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((abs_sub_le (u t x) (u₀ x) (v t x)).trans_eq (by rw [abs_sub_comm (u₀ x)]))
    _ ≤ ENNReal.ofReal ε := by
      rw [lintegral_add_left' hA]
      exact (mem_Iio.mp htE).le

/-- Smooth nonnegative time tests can have derivative equal to the difference of two separated
normalized bumps. -/
private lemma exists_nonneg_timeTest_deriv_eq {b g : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (hg : ContDiff ℝ ∞ g) (hbi : Integrable b) (hgi : Integrable g)
    (hb₀ : ∀ t, 0 ≤ b t) (hg₀ : ∀ t, 0 ≤ g t)
    (hb₁ : ∫ t, b t = 1) (hg₁ : ∫ t, g t = 1)
    {a m c : ℝ} (ha : 0 < a) (ham : a ≤ m) (hmc : m ≤ c)
    (hbs : tsupport b ⊆ Ioo a c) (hgs : tsupport g ⊆ Ioo a c)
    (hbStop : ∀ t ≥ m, b t = 0) (hgStart : ∀ t ≤ m, g t = 0) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ioi 0 ∧
      (∀ t, 0 ≤ η t) ∧ deriv η = fun t ↦ b t - g t := by
  have hd : ContDiff ℝ ∞ (fun t ↦ b t - g t) := hb.sub hg
  have hs : tsupport (fun t ↦ b t - g t) ⊆ Ioo a c := by
    have h := tsupport_sub b g
    exact h.trans (union_subset hbs hgs)
  have hi : ∫ t, b t - g t = 0 := by rw [integral_sub hbi hgi, hb₁, hg₁, sub_self]
  obtain ⟨η, hη, hηs, hEq⟩ := hd.exists_contDiff_deriv_eq_of_integral_eq_zero hs hi
  refine ⟨η, hη, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (hηs.trans Ioo_subset_Icc_self), hηs.trans (fun t ht ↦ ha.trans ht.1), ?_, hEq⟩
  have hZ (t : ℝ) (ht : t ∉ Ioo a c) : η t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ ht (hηs h))
  have hD := hη.differentiable (by simp)
  have hInc : MonotoneOn η (Iic m) :=
    monotoneOn_of_deriv_nonneg (convex_Iic _) hη.continuous.continuousOn
      hD.differentiableOn (fun t ht ↦ by
        have htm : t ≤ m := (interior_subset ht).out
        rw [hEq]
        change 0 ≤ b t - g t
        rw [hgStart t htm, sub_zero]
        exact hb₀ t)
  have hDec : AntitoneOn η (Ici m) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _) hη.continuous.continuousOn
      hD.differentiableOn (fun t ht ↦ by
        have htm : m ≤ t := (interior_subset ht).out
        rw [hEq]
        change b t - g t ≤ 0
        rw [hbStop t htm, zero_sub]
        exact neg_nonpos.mpr (hg₀ t))
  intro t
  by_cases ht : t ∈ Ioo a c
  · rcases le_or_gt t m with hm | hm
    · rw [← hZ a (fun h ↦ lt_irrefl a h.1)]
      exact hInc ham hm ht.1.le
    · rw [← hZ c (fun h ↦ lt_irrefl c h.2)]
      exact hDec hm.le hmc ht.2.le
  · rw [hZ t ht]

/-- A nonnegative cone mass that is distributionally nonincreasing and arbitrarily small
at almost every early time vanishes almost everywhere. -/
private lemma ae_eq_zero_of_timeTest_deriv {F : ℝ → ℝ}
    (hF : Measurable F) (hF₀ : ∀ t, 0 ≤ F t)
    (hNear : ∀ ε > 0, ∃ δ > 0, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t < δ → F t ≤ ε)
    (hDist : ∀ {η : ℝ → ℝ}, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioi 0 →
      (∀ t, 0 ≤ η t) → Integrable (fun t ↦ deriv η t * F t) ∧ 0 ≤ ∫ t, deriv η t * F t) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), F t = 0 := by
  have hbump (c : ℝ) (ρ : ContDiffBump c) (hρ : ρ.rOut < c) :
      ∀ᵐ t ∂(volume : Measure ℝ), t ∈ ball c ρ.rOut → F t = 0 := by
    let g := ρ.normed (volume : Measure ℝ)
    have hAux (ε : ℝ) (hε : 0 < ε) :
        Integrable (fun t ↦ g t * F t) ∧ (∫ t, g t * F t) ≤ ε := by
      obtain ⟨δ, hδ, hδF⟩ := hNear ε hε
      let m := min δ (c - ρ.rOut) / 2
      have hm : 0 < m := half_pos (lt_min hδ (sub_pos.mpr hρ))
      have hmδ : m < δ := (half_lt_self (lt_min hδ (sub_pos.mpr hρ))).trans_le (min_le_left _ _)
      have hmc : m < c - ρ.rOut :=
        (half_lt_self (lt_min hδ (sub_pos.mpr hρ))).trans_le (min_le_right _ _)
      let β : ContDiffBump (m / 2) := ⟨m / 8, m / 4, by positivity, by linarith⟩
      let b := β.normed (volume : Measure ℝ)
      have hbs : tsupport b = Icc (m / 4) (3 * m / 4) := by
        rw [show tsupport b = tsupport (β.normed (volume : Measure ℝ)) from rfl, β.tsupport_normed_eq,
          Real.closedBall_eq_Icc]
        dsimp only [β]
        congr 1 <;> ring
      have hgs : tsupport g = Icc (c - ρ.rOut) (c + ρ.rOut) := by
        rw [show tsupport g = tsupport (ρ.normed (volume : Measure ℝ)) from rfl, ρ.tsupport_normed_eq,
          Real.closedBall_eq_Icc]
      have hbe (t : ℝ) (ht : m ≤ t) : b t = 0 := image_eq_zero_of_notMem_tsupport (by
        rw [hbs]
        intro he
        linarith [he.2])
      have hge (t : ℝ) (ht : t ≤ m) : g t = 0 := image_eq_zero_of_notMem_tsupport (by
        rw [hgs]
        intro he
        linarith [he.1])
      obtain ⟨η, hη, hηc, hηs, hη₀, hEq⟩ := exists_nonneg_timeTest_deriv_eq
        (b := b) (g := g) β.contDiff_normed ρ.contDiff_normed β.integrable_normed ρ.integrable_normed
        β.nonneg_normed ρ.nonneg_normed β.integral_normed ρ.integral_normed
        (a := m / 8) (m := m) (c := c + ρ.rOut + 1) (by positivity) (by linarith)
        (by linarith [ρ.rOut_pos])
        (by rw [hbs]; exact Icc_subset_Ioo (by linarith) (by linarith [ρ.rOut_pos]))
        (by rw [hgs]; exact Icc_subset_Ioo (by linarith) (by linarith)) hbe hge
      have hD := hDist hη hηc hηs hη₀
      have hbi : Integrable (fun t ↦ b t * F t) := hD.1.mono
        ((β.contDiff_normed (n := ⊤)).continuous.measurable.mul hF).aestronglyMeasurable
        (.of_forall fun t ↦ by
          by_cases ht : t ≤ m
          · simp [hEq, hge t ht]
          · simp only [hbe t (le_of_not_ge ht), zero_mul, norm_zero, norm_nonneg])
      have hgi : Integrable (fun t ↦ g t * F t) := hD.1.mono
        ((ρ.contDiff_normed (n := ⊤)).continuous.measurable.mul hF).aestronglyMeasurable
        (.of_forall fun t ↦ by
          by_cases ht : t ≤ m
          · simp only [hge t ht, zero_mul, norm_zero, norm_nonneg]
          · simp [hEq, hbe t (le_of_not_ge ht)])
      refine ⟨hgi, ?_⟩
      rw [hEq] at hD
      have hIneq := hD.2
      simp only [sub_mul, integral_sub hbi hgi, sub_nonneg] at hIneq
      refine hIneq.trans ?_
      have hδF' := (ae_restrict_iff' measurableSet_Ioi).mp hδF
      have hle : (∫ t, b t * F t) ≤ ∫ t, b t * ε := by
        apply integral_mono_ae hbi (β.integrable_normed.mul_const _)
        filter_upwards [hδF'] with t ht
        change b t * F t ≤ b t * ε
        by_cases ht' : t ∈ tsupport b
        · rw [hbs] at ht'
          have ht₀ : t ∈ Ioi (0 : ℝ) := mem_Ioi.mpr ((by linarith : 0 < m / 4).trans_le ht'.1)
          have htδ : t < δ := ht'.2.trans_lt (by linarith)
          exact mul_le_mul_of_nonneg_left (ht ht₀ htδ) (β.nonneg_normed _)
        · rw [image_eq_zero_of_notMem_tsupport ht', zero_mul, zero_mul]
      rwa [integral_mul_const, β.integral_normed, one_mul] at hle
    have he : ∫ t, g t * F t = 0 := le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ by simpa using (hAux ε hε).2)
      (integral_nonneg (fun t ↦ mul_nonneg (ρ.nonneg_normed t) (hF₀ t)))
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun t ↦ mul_nonneg (ρ.nonneg_normed t) (hF₀ t)) (hAux 1 one_pos).1).mp he
    filter_upwards [hae] with t ht
    intro ht'
    have hne : g t ≠ 0 := by
      change t ∈ Function.support g
      simpa only [g, ρ.support_normed_eq] using ht'
    exact (mul_eq_zero.mp ht).resolve_left hne
  let r (n : ℕ) : ℝ := ((n : ℝ) + 1) / 2
  let c (n : ℕ) : ℝ := r n + ((n : ℝ) + 1)⁻¹ / 2
  let ρ (n : ℕ) : ContDiffBump (c n) := ⟨r n / 2, r n, by dsimp [r]; positivity, by
    have hr : 0 < r n := by dsimp [r]; positivity
    linarith⟩
  have hρ (n : ℕ) : (ρ n).rOut < c n := lt_add_of_pos_right _ (by positivity)
  have hAll := ae_all_iff.mpr (fun n ↦ hbump (c n) (ρ n) (hρ n))
  filter_upwards [hAll.filter_mono (ae_mono Measure.restrict_le_self), ae_restrict_mem measurableSet_Ioi]
    with t ht ht₀
  obtain ⟨n, hn⟩ := exists_nat_gt (max t t⁻¹)
  have ht₀' : 0 < t := ht₀
  have hnt : t < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hnInv : ((n : ℝ) + 1)⁻¹ < t := by
    have h₁ : t⁻¹ < (n : ℝ) + 1 := by linarith [(le_max_right t t⁻¹).trans_lt hn]
    rwa [inv_lt_comm₀ (by positivity) ht₀']
  apply ht n
  rw [Real.ball_eq_Ioo]
  change c n - r n < t ∧ t < c n + r n
  dsimp only [c, r]
  constructor <;> nlinarith [show 0 < ((n : ℝ) + 1)⁻¹ by positivity]

/-- **34.9**, uniqueness: for a `C¹` flux, two entropy solutions with the same initial trace
agree a.e. on positive times. -/
theorem kruzhkov_unique (f : ℝ → EuclideanSpace ℝ (Fin d)) (hf : ContDiff ℝ 1 f)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsKruzhkovSolution f u₀ u) (hv : IsKruzhkovSolution f u₀ v)
    (htu : HasLocalInitialTrace u₀ u) (htv : HasLocalInitialTrace u₀ v) :
    Function.uncurry u =ᵐ[(volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict
      (Set.Ioi 0 ×ˢ Set.univ)] Function.uncurry v := by
  obtain ⟨Mu, hMu⟩ := hu.2.1
  obtain ⟨Mv, hMv⟩ := hv.2.1
  let M := max 0 (max Mu Mv)
  have hM : 0 ≤ M := le_max_left _ _
  have hU := hMu.mono (fun _ hz ↦ hz.trans ((le_max_left Mu Mv).trans (le_max_right 0 _)))
  have hV := hMv.mono (fun _ hz ↦ hz.trans ((le_max_right Mu Mv).trans (le_max_right 0 _)))
  let U := kruzhkovTruncate M (Function.uncurry u)
  let V := kruzhkovTruncate M (Function.uncurry v)
  have hUm : Measurable U := measurable_kruzhkovTruncate hu.measurable M
  have hVm : Measurable V := measurable_kruzhkovTruncate hv.measurable M
  have hUb : ∀ z, |U z| ≤ M := abs_kruzhkovTruncate_le hM _
  have hVb : ∀ z, |V z| ≤ M := abs_kruzhkovTruncate_le hM _
  have hEntU : HasInteriorKruzhkovInequality f U := hasInteriorKruzhkovInequality_truncate hf.continuous hu hM hU
  have hEntV : HasInteriorKruzhkovInequality f V := hasInteriorKruzhkovInequality_truncate hf.continuous hv hM hV
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_flux hf M
  have hCone (R : ℝ) (hR : 0 < R) : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), kruzhkovConeMass L R U V t = 0 := by
    have hu₀ := aemeasurable_initial_of_kruzhkov hf.continuous (isKruzhkovSolution_truncate hu hM hU)
      (fun t x ↦ hUb (t, x)) hR
    apply ae_eq_zero_of_timeTest_deriv (measurable_kruzhkovConeMass hUm hVm L R)
      (kruzhkovConeMass_nonneg L R U V)
      (fun ε hε ↦ kruzhkovConeMass_near_zero hu.measurable hv.measurable hM hU hV htu htv
        L.coe_nonneg hR hu₀ hε)
    exact kruzhkovConeMass_distribution hf.continuous hUm hVm hL hUb hVb hEntU hEntV R
  have hEq : U =ᵐ[(volST).restrict positiveTimes] V := by
    have hProd : (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Space) =
        (volST).restrict positiveTimes := Measure.restrict_prod_eq_prod_univ _
    rw [← hProd]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hUm hVm)).2
    have hAll := ae_all_iff.mpr (fun n : ℕ ↦ hCone ((n : ℝ) + 1) (by positivity))
    filter_upwards [hAll] with t ht
    have hSlice (n : ℕ) : ∀ᵐ x ∂(volume : Measure Space),
        kruzhkovCone L ((n : ℝ) + 1) (t, x) * |U (t, x) - V (t, x)| = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun _ ↦ mul_nonneg (Real.smoothTransition.nonneg _) (abs_nonneg _))
        (integrable_kruzhkovConeMass_slice hUm hVm hUb hVb L ((n : ℝ) + 1) t)).mp (ht n)
    filter_upwards [ae_all_iff.mpr hSlice] with x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ((L : ℝ) * t + kruzhkovRadius x)
    have hχ : 0 < kruzhkovCone L ((n : ℝ) + 1) (t, x) :=
      Real.smoothTransition.pos_of_pos (by linarith)
    exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp (hx n)).resolve_left hχ.ne'))
  have hEqU : U =ᵐ[(volST).restrict positiveTimes] Function.uncurry u :=
    hU.mono (fun z hz ↦ kruzhkovTruncate_eq (u := Function.uncurry u) (z := z) hz)
  have hEqV : V =ᵐ[(volST).restrict positiveTimes] Function.uncurry v :=
    hV.mono (fun z hz ↦ kruzhkovTruncate_eq (u := Function.uncurry v) (z := z) hz)
  exact (hEqU.symm.trans hEq).trans hEqV

end Kruzhkov

end CKMA
