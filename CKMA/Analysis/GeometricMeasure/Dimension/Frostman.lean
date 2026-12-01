/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Frostman's lemma for compact Euclidean sets

Positive Hausdorff measure gives a positive lower bound for finite ball-covering
costs. A finite Vitali selection transfers that bound to weighted covers.
Hahn–Banach and Riesz–Markov–Kakutani then give a probability on the compact set.
In the reverse direction, the ball bound controls the measure of sets of small
diameter and yields domination by Hausdorff measure.

## Main results

* `CKMA.HasFrostmanBound`: Frostman ball-growth condition.
* `CKMA.frostman_compact` (**37.4**): existence of a supported Frostman probability.
-/

public section

noncomputable section

namespace CKMA

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal MeasureTheory BigOperators CompactlySupported

/-- Frostman ball growth. Finiteness of the measure and positivity of the exponent
and constant are separate hypotheses of the existence theorem. -/
@[expose]
def HasFrostmanBound {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (μ : Measure E) (s C : ℝ) : Prop :=
  ∀ (x : E) (r : ℝ), 0 < r → μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)

/-- The defining ball bound of `HasFrostmanBound`. -/
theorem hasFrostmanBound_iff {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {μ : Measure E} {s C : ℝ} : HasFrostmanBound μ s C ↔
      ∀ (x : E) (r : ℝ), 0 < r → μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s) :=
  Iff.rfl

private structure FrostmanBall (E : Type*) where
  center : E
  radius : ℝ
  radius_pos : 0 < radius

private def FrostmanBall.carrier {E : Type*} [MetricSpace E] (b : FrostmanBall E) : Set E :=
  ball b.center b.radius

private theorem FrostmanBall.ediam_carrier_le {E : Type*} [MetricSpace E] (b : FrostmanBall E) :
    ediam b.carrier ≤ ENNReal.ofReal (2 * b.radius) := by
  refine Metric.ediam_le fun x hx y hy ↦ ?_
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have hx' : dist x b.center < b.radius := hx
  have hy' : dist y b.center < b.radius := hy
  have h := dist_triangle x b.center y
  rw [dist_comm b.center y] at h
  linarith

private theorem frostman_diameter_sum_le {E : Type*} [MetricSpace E] {s : ℝ} (hs : 0 ≤ s)
    (T : Finset (FrostmanBall E)) :
    (∑ b ∈ T, ediam b.carrier ^ s) ≤ ENNReal.ofReal ((2 : ℝ) ^ s * ∑ b ∈ T, b.radius ^ s) := by
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
    (fun b _ ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg b.radius_pos.le _))]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [← Real.mul_rpow (by norm_num) b.radius_pos.le, ← ENNReal.ofReal_rpow_of_nonneg
    (by linarith [b.radius_pos]) hs]
  exact ENNReal.rpow_le_rpow b.ediam_carrier_le hs

private theorem exists_pos_le_frostman_ball_sum {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs : 0 < s)
    {K : Set E} (hK : 0 < Measure.hausdorffMeasure s K) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : Finset (FrostmanBall E),
      K ⊆ ⋃ b ∈ T, b.carrier → c ≤ ∑ b ∈ T, b.radius ^ s := by
  classical
  by_contra! h
  let ρ (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have hρ (n : ℕ) : 0 < ρ n := by dsimp only [ρ]; positivity
  have hρ0 : Tendsto ρ atTop (𝓝 0) := by
    have hc : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 hc)
  choose T hCov hCost using fun n : ℕ ↦ h (ρ n ^ s) (Real.rpow_pos_of_pos (hρ n) s)
  let A (n : ℕ) (b : T n) := b.1.carrier
  have hsmall (n : ℕ) (b : T n) : b.1.radius ≤ ρ n := by
    apply (Real.rpow_le_rpow_iff b.1.radius_pos.le (hρ n).le hs).mp
    have hb : b.1.radius ^ s ≤ ∑ t ∈ T n, t.radius ^ s :=
      Finset.single_le_sum (fun (t : FrostmanBall E) _ ↦ Real.rpow_nonneg t.radius_pos.le s)
        b.2
    exact hb.trans (hCost n).le
  have hDiam (n : ℕ) (b : T n) : ediam (A n b) ≤ ENNReal.ofReal (2 * ρ n) :=
    b.1.ediam_carrier_le.trans (ENNReal.ofReal_le_ofReal (by linarith [hsmall n b]))
  have hC (n : ℕ) : K ⊆ ⋃ b : T n, A n b := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp (hCov n hx)
    exact Set.mem_iUnion.mpr ⟨⟨b, hb⟩, hxb⟩
  have hRad : Tendsto (fun n ↦ ENNReal.ofReal (2 * ρ n)) atTop (𝓝 0) := by
    have hT : Tendsto (fun n ↦ ENNReal.ofReal (2 * ρ n)) atTop (𝓝 (ENNReal.ofReal (2 * 0))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hρ0.const_mul 2)
    simpa only [mul_zero, ENNReal.ofReal_zero] using hT
  have hH := Measure.hausdorffMeasure_le_liminf_sum s K _ hRad A
    (Eventually.of_forall hDiam) (Eventually.of_forall hC)
  have hSum (n : ℕ) : (∑ b : T n, ediam (A n b) ^ s) ≤ ENNReal.ofReal ((2 : ℝ) ^ s * ρ n ^ s) := by
    change (∑ b : T n, ediam b.1.carrier ^ s) ≤ _
    rw [Finset.sum_coe_sort (T n) (fun b ↦ ediam b.carrier ^ s)]
    exact (frostman_diameter_sum_le hs.le (T n)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hCost n).le (Real.rpow_nonneg (by norm_num) _)))
  have hP : Tendsto (fun n ↦ ρ n ^ s) atTop (𝓝 0) := by
    have hp : Tendsto (fun n ↦ ρ n ^ s) atTop (𝓝 ((0 : ℝ) ^ s)) :=
      (Real.continuous_rpow_const hs.le).continuousAt.tendsto.comp hρ0
    simpa only [Real.zero_rpow hs.ne'] using hp
  have hLim : Tendsto (fun n ↦ ENNReal.ofReal ((2 : ℝ) ^ s * ρ n ^ s)) atTop (𝓝 0) := by
    have hT : Tendsto (fun n ↦ ENNReal.ofReal ((2 : ℝ) ^ s * ρ n ^ s)) atTop
        (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ s * 0))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hP.const_mul _)
    simpa only [mul_zero, ENNReal.ofReal_zero] using hT
  have hFin := liminf_le_liminf (f := atTop) (Eventually.of_forall hSum)
  rw [hLim.liminf_eq] at hFin
  exact (not_le_of_gt hK) (hH.trans hFin)

private theorem frostman_measure_le_ediam_rpow {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {s C : ℝ} (hs : 0 < s) (hC : 0 < C) {μ : Measure E}
    (hμ : HasFrostmanBound μ s C) {S : Set E} (hS : ediam S ≠ ∞) :
    μ S ≤ ENNReal.ofReal C * ediam S ^ s := by
  by_cases hSe : S = ∅
  · rw [hSe, measure_empty]
    exact bot_le
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hSe
  let D := (ediam S).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hSmall {t : ℝ} (ht : 0 < t) : μ S ≤ ENNReal.ofReal (C * (D + t) ^ s) := by
    refine (measure_mono (t := ball x (D + t)) ?_).trans (hμ x _ (add_pos_of_nonneg_of_pos hD ht))
    intro y hy
    have hh := ENNReal.toReal_mono hS (edist_le_ediam_of_mem hy hx)
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hh
    exact mem_ball.mpr (hh.trans_lt (lt_add_of_pos_right D ht))
  have hLim : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (C * (D + t) ^ s)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (C * D ^ s))) := by
    have hcont : Continuous fun t : ℝ ↦ ENNReal.ofReal (C * (D + t) ^ s) := by
      exact ENNReal.continuous_ofReal.comp
        (((Real.continuous_rpow_const hs.le).comp (continuous_const.add continuous_id)).const_mul _)
    have ht : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (C * (D + t) ^ s)) (𝓝 0)
        (𝓝 (ENNReal.ofReal (C * (D + 0) ^ s))) := hcont.continuousAt
    simpa only [add_zero] using ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hEventually : ∀ᶠ t : ℝ in 𝓝[>] 0, μ S ≤ ENNReal.ofReal (C * (D + t) ^ s) :=
    Filter.Eventually.mono (show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0 : ℝ) from
      self_mem_nhdsWithin) fun _ ht ↦ hSmall ht
  have hI : μ S ≤ ENNReal.ofReal (C * D ^ s) := ge_of_tendsto hLim hEventually
  rw [ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_rpow_of_nonneg hD hs.le,
    ENNReal.ofReal_toReal hS] at hI
  exact hI

private theorem hausdorffMeasure_pos_of_frostman {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {K : Set E} (hK : MeasurableSet K) {s C : ℝ} (hs : 0 < s) (hC : 0 < C)
    {μ : Measure E} [IsProbabilityMeasure μ] (hsupp : μ Kᶜ = 0)
    (hμ : HasFrostmanBound μ s C) : 0 < Measure.hausdorffMeasure s K := by
  have hC' : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  let ν := (ENNReal.ofReal C)⁻¹ • μ
  have hν : ν ≤ Measure.hausdorffMeasure s :=
    Measure.le_hausdorffMeasure s ν 1 zero_lt_one fun S hS ↦ by
      have h := frostman_measure_le_ediam_rpow hs hC hμ (ne_top_of_le_ne_top ENNReal.one_ne_top hS)
      change (ENNReal.ofReal C)⁻¹ * μ S ≤ ediam S ^ s
      calc
        _ ≤ (ENNReal.ofReal C)⁻¹ * (ENNReal.ofReal C * ediam S ^ s) := by gcongr
        _ = _ := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hC' ENNReal.ofReal_ne_top, one_mul]
  have hMass : μ K = 1 := by
    have h := measure_add_measure_compl (μ := μ) hK
    rwa [hsupp, add_zero, measure_univ] at h
  have hνpos : 0 < ν K := by
    change 0 < (ENNReal.ofReal C)⁻¹ * μ K
    rw [hMass, mul_one]
    exact ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
  exact hνpos.trans_le (hν K)

private def FrostmanBall.enlarge {E : Type*} (b : FrostmanBall E) : FrostmanBall E :=
  ⟨b.center, 4 * b.radius, mul_pos (by norm_num) b.radius_pos⟩

private theorem FrostmanBall.enlarge_injective {E : Type*} :
    Function.Injective (FrostmanBall.enlarge (E := E)) := by
  intro a b h
  have hc' := congrArg (FrostmanBall.center (E := E)) h
  have hc : a.center = b.center := hc'
  have hr' := congrArg (FrostmanBall.radius (E := E)) h
  have hr : 4 * a.radius = 4 * b.radius := hr'
  have he : a.radius = b.radius := by linarith
  cases a
  cases b
  cases hc
  cases he
  rfl

private theorem frostman_exists_disjoint_cover {E : Type*} [MetricSpace E]
    {K : Set E} (hK : K.Nonempty) {T : Finset (FrostmanBall E)}
    (hCov : ∀ x ∈ K, ∃ b ∈ T, x ∈ b.carrier) :
    ∃ V ⊆ T, V.Nonempty ∧ Set.PairwiseDisjoint (V : Set (FrostmanBall E)) FrostmanBall.carrier ∧
      K ⊆ ⋃ b ∈ V, b.enlarge.carrier := by
  classical
  obtain ⟨x, hx⟩ := hK
  obtain ⟨b, hb, _⟩ := hCov x hx
  obtain ⟨m, hm, hMax⟩ := Finset.exists_max_image T FrostmanBall.radius ⟨b, hb⟩
  obtain ⟨S, hST, hD, hV⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    (T : Set (FrostmanBall E)) FrostmanBall.center FrostmanBall.radius m.radius hMax
    4 (by norm_num)
  let V := (T.finite_toSet.subset hST).toFinset
  have hv (a : FrostmanBall E) : a ∈ V ↔ a ∈ S := Set.Finite.mem_toFinset _
  have hSub : V ⊆ T := fun a ha ↦ hST ((hv a).mp ha)
  have hne : V.Nonempty := by
    obtain ⟨a, ha, _⟩ := hV b hb
    exact ⟨a, (hv a).mpr ha⟩
  refine ⟨V, hSub, hne, ?_, ?_⟩
  · intro a ha b hb hab
    exact hD ((hv a).mp ha) ((hv b).mp hb) hab
  · intro y hy
    obtain ⟨a, ha, hay⟩ := hCov y hy
    obtain ⟨b, hb, hs⟩ := hV a ha
    exact Set.mem_iUnion₂.mpr ⟨b, (hv b).mpr hb, hs hay⟩

private theorem frostman_cost_of_enlarged_cover {E : Type*} [MetricSpace E]
    {K : Set E} {s c : ℝ}
    (hc : ∀ T : Finset (FrostmanBall E), K ⊆ ⋃ b ∈ T, b.carrier → c ≤ ∑ b ∈ T, b.radius ^ s)
    {V : Finset (FrostmanBall E)} (hV : K ⊆ ⋃ b ∈ V, b.enlarge.carrier) :
    c / (4 : ℝ) ^ s ≤ ∑ b ∈ V, b.radius ^ s := by
  classical
  have hC : K ⊆ ⋃ b ∈ V.image FrostmanBall.enlarge, b.carrier := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := Set.mem_iUnion₂.mp (hV hx)
    exact Set.mem_iUnion₂.mpr ⟨a.enlarge, Finset.mem_image_of_mem _ ha, hax⟩
  have hn := hc (V.image FrostmanBall.enlarge) hC
  rw [Finset.sum_image FrostmanBall.enlarge_injective.injOn] at hn
  have he (a : FrostmanBall E) : a.enlarge.radius ^ s = (4 : ℝ) ^ s * a.radius ^ s :=
    Real.mul_rpow (by norm_num) a.radius_pos.le
  simp only [he, ← Finset.mul_sum] at hn
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _)).2
  rwa [mul_comm]

private def FrostmanBall.indicatorOne {E : Type*} [MetricSpace E]
    (b : FrostmanBall E) (x : E) : ℝ :=
  b.carrier.indicator 1 x

private theorem FrostmanBall.indicatorOne_of_mem {E : Type*} [MetricSpace E] (b : FrostmanBall E)
    {x : E} (hx : x ∈ b.carrier) : b.indicatorOne x = 1 :=
  indicator_of_mem hx _

private theorem FrostmanBall.indicatorOne_of_notMem {E : Type*} [MetricSpace E] (b : FrostmanBall E)
    {x : E} (hx : x ∉ b.carrier) : b.indicatorOne x = 0 :=
  indicator_of_notMem hx _

private theorem frostman_sum_indicators_le_one {E : Type*} [MetricSpace E]
    {V : Finset (FrostmanBall E)} (hV : Set.PairwiseDisjoint (V : Set (FrostmanBall E))
      FrostmanBall.carrier) (x : E) : ∑ b ∈ V, b.indicatorOne x ≤ 1 := by
  classical
  by_cases h : ∃ b ∈ V, x ∈ b.carrier
  · obtain ⟨a, ha, hax⟩ := h
    rw [Finset.sum_eq_single a]
    · rw [a.indicatorOne_of_mem hax]
    · intro b hb hba
      exact b.indicatorOne_of_notMem (fun hx ↦ Set.disjoint_left.mp (hV hb ha hba) hx hax)
    · exact fun hna ↦ (hna ha).elim
  · push Not at h
    rw [Finset.sum_eq_zero fun b hb ↦ b.indicatorOne_of_notMem (h b hb)]
    exact zero_le_one

private def frostmanHeightOn {E : Type*} [MetricSpace E] (T : Finset (FrostmanBall E))
    (w : FrostmanBall E → ℝ) (x : E) : ℝ :=
  ∑ b ∈ T, w b * b.indicatorOne x

private def frostmanCostOn {E : Type*} (s : ℝ) (T : Finset (FrostmanBall E))
    (w : FrostmanBall E → ℝ) : ℝ :=
  ∑ b ∈ T, w b * b.radius ^ s

private theorem frostman_cover_of_pos_le_height {E : Type*} [MetricSpace E]
    {K : Set E} {T : Finset (FrostmanBall E)} {w : FrostmanBall E → ℝ} {m : ℝ} (hm : 0 < m)
    (hH : ∀ x ∈ K, m ≤ frostmanHeightOn T w x) :
    ∀ x ∈ K, ∃ b ∈ T, x ∈ b.carrier := by
  intro x hx
  by_contra! h
  have hz : frostmanHeightOn T w x = 0 := by
    unfold frostmanHeightOn
    exact Finset.sum_eq_zero fun b hb ↦ by rw [b.indicatorOne_of_notMem (h b hb), mul_zero]
  have hle := hH x hx
  rw [hz] at hle
  exact (not_le_of_gt hm) hle

private theorem frostman_sum_subtract_weights {ι : Type*} [DecidableEq ι]
    {T V : Finset ι} (hV : V ⊆ T) {w v : ι → ℝ} {r : ℝ}
    (hv : ∀ i ∈ T, 0 ≤ v i)
    (he : ∀ i ∈ T, w i = v i + if i ∈ V then r else 0)
    (g : ι → ℝ) :
    (∑ i ∈ T, w i * g i) =
      (∑ i ∈ T.filter (fun i ↦ 0 < v i), v i * g i) + r * ∑ i ∈ V, g i := by
  have hNZ : (∑ i ∈ T, v i * g i) =
      ∑ i ∈ T.filter (fun i ↦ 0 < v i), v i * g i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases h : 0 < v i
    · rw [ite_eq_left h]
    · have hzero := le_antisymm (le_of_not_gt h) (hv i hi)
      rw [ite_eq_right h, hzero, zero_mul]
  have hFilter : T.filter (fun i ↦ i ∈ V) = V := by
    ext i
    exact Finset.mem_filter.trans ⟨And.right, fun hi ↦ ⟨hV hi, hi⟩⟩
  have hTerm (i : ι) (hi : i ∈ T) :
      w i * g i = v i * g i + if i ∈ V then r * g i else 0 := by
    rw [he i hi, add_mul, ite_mul, zero_mul]
  calc
    _ = ∑ i ∈ T, (v i * g i + if i ∈ V then r * g i else 0) :=
      Finset.sum_congr rfl hTerm
    _ = _ := by
      rw [Finset.sum_add_distrib, hNZ, ← Finset.sum_filter, hFilter, Finset.mul_sum]

/-- Remove a disjoint layer of the weighted cover at a time. Its fourfold
enlargements pay the unweighted covering cost, and it lowers each point's
coverage by at most the weight removed from that layer. -/
private theorem frostman_weighted_cost_lower {E : Type*} [MetricSpace E]
    {K : Set E} (hK : K.Nonempty) {c s : ℝ} (hc : 0 < c)
    (hCover : ∀ T : Finset (FrostmanBall E), K ⊆ ⋃ b ∈ T, b.carrier → c ≤ ∑ b ∈ T, b.radius ^ s)
    {T : Finset (FrostmanBall E)} (w : FrostmanBall E → ℝ) (hw : ∀ b ∈ T, 0 < w b)
    {m : ℝ} (hm : 0 < m) (hH : ∀ x ∈ K, m ≤ frostmanHeightOn T w x) :
    m * (c / (4 : ℝ) ^ s) ≤ frostmanCostOn s T w := by
  classical
  induction T using Finset.strongInductionOn generalizing w m
  rename_i T IH
  obtain ⟨V, hVT, hVN, hVD, hVC⟩ := frostman_exists_disjoint_cover hK
    (frostman_cover_of_pos_le_height hm hH)
  have hcV := frostman_cost_of_enlarged_cover hCover hVC
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image V w hVN
  let r := min m (w a)
  have hr : 0 ≤ r := le_min hm.le (hw a (hVT ha)).le
  let v (b : FrostmanBall E) := w b - if b ∈ V then r else 0
  let R := T.filter (fun b ↦ 0 < v b)
  have hv : ∀ b ∈ T, 0 ≤ v b := by
    intro b hb
    by_cases hbV : b ∈ V
    · dsimp only [v]
      rw [ite_eq_left hbV]
      exact sub_nonneg.mpr ((min_le_right _ _).trans (hmin b hbV))
    · dsimp only [v]
      rw [ite_eq_right hbV, sub_zero]
      exact (hw b hb).le
  have he : ∀ b ∈ T, w b = v b + if b ∈ V then r else 0 := by
    intro b hb
    dsimp only [v]
    rw [sub_add_cancel]
  have hsplit (g : FrostmanBall E → ℝ) :
      (∑ b ∈ T, w b * g b) = (∑ b ∈ R, v b * g b) + r * ∑ b ∈ V, g b :=
    frostman_sum_subtract_weights hVT hv he g
  have hR : (m - r) * (c / (4 : ℝ) ^ s) ≤ frostmanCostOn s R v := by
    by_cases hpos : 0 < m - r
    · have hEq : r = w a := by
        apply min_eq_right
        by_contra! h
        have hE : r = m := min_eq_left h.le
        linarith
      have haR : a ∉ R := by
        simp only [R, Finset.mem_filter, v, ite_eq_left ha, hEq, sub_self, lt_irrefl, and_false,
          not_false_eq_true]
      have hRlt : R ⊂ T := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun hRT ↦ haR (hRT.symm ▸ hVT ha)⟩
      refine IH R hRlt v (fun b hb ↦ (Finset.mem_filter.mp hb).2) hpos ?_
      intro x hx
      have hp := hH x hx
      rw [frostmanHeightOn, hsplit] at hp
      have hdom := mul_le_mul_of_nonneg_left (frostman_sum_indicators_le_one hVD x) hr
      unfold frostmanHeightOn
      linarith
    · have hNonneg : 0 ≤ frostmanCostOn s R v :=
        Finset.sum_nonneg fun b hb ↦ mul_nonneg (Finset.mem_filter.mp hb).2.le
          (Real.rpow_nonneg b.radius_pos.le _)
      exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hpos) (by positivity)).trans hNonneg
  rw [frostmanCostOn, hsplit]
  have hV := mul_le_mul_of_nonneg_left hcV hr
  unfold frostmanCostOn at hR
  nlinarith

private def frostmanWeightedSum {E : Type*} (w : FrostmanBall E →₀ ℝ≥0)
    (g : FrostmanBall E → ℝ) : ℝ :=
  w.sum fun b a ↦ (a : ℝ) * g b

private theorem frostmanWeightedSum_add {E : Type*} (w v : FrostmanBall E →₀ ℝ≥0)
    (g : FrostmanBall E → ℝ) :
    frostmanWeightedSum (w + v) g = frostmanWeightedSum w g + frostmanWeightedSum v g := by
  classical
  exact Finsupp.sum_add_index (fun b _ ↦ by simp) (fun b _ a c ↦ by simp [add_mul])

private theorem frostmanWeightedSum_smul {E : Type*} (c : ℝ≥0) (w : FrostmanBall E →₀ ℝ≥0)
    (g : FrostmanBall E → ℝ) :
    frostmanWeightedSum (c • w) g = (c : ℝ) * frostmanWeightedSum w g := by
  unfold frostmanWeightedSum
  rw [Finsupp.sum_smul_index (fun b ↦ by simp)]
  simp only [Finsupp.sum, Finset.mul_sum, NNReal.coe_mul, mul_assoc]

private theorem frostmanWeightedSum_single {E : Type*} (b : FrostmanBall E) (c : ℝ≥0)
    (g : FrostmanBall E → ℝ) : frostmanWeightedSum (Finsupp.single b c) g = (c : ℝ) * g b :=
  Finsupp.sum_single_index (by simp)

private theorem frostmanWeightedSum_nonneg {E : Type*} (w : FrostmanBall E →₀ ℝ≥0)
    {g : FrostmanBall E → ℝ} (hg : ∀ b, 0 ≤ g b) : 0 ≤ frostmanWeightedSum w g :=
  Finset.sum_nonneg fun b _ ↦ mul_nonneg (w b).coe_nonneg (hg b)

private def frostmanCovers {E : Type*} [MetricSpace E] {K : Set E} (s : ℝ)
    (f : C(K, ℝ)) : Set ℝ :=
  {c | ∃ w : FrostmanBall E →₀ ℝ≥0, (∀ x : K, f x ≤ frostmanWeightedSum w
    (fun b ↦ b.indicatorOne x.1)) ∧ c = frostmanWeightedSum w (fun b ↦ b.radius ^ s)}

/-- The sublinear envelope of the costs of weighted ball covers of a function. -/
private def frostmanGauge {E : Type*} [MetricSpace E] {K : Set E}
    (s : ℝ) (f : C(K, ℝ)) : ℝ :=
  sInf (frostmanCovers s f)

private theorem frostmanCovers_bddBelow {E : Type*} [MetricSpace E] {K : Set E}
    (s : ℝ) (f : C(K, ℝ)) : BddBelow (frostmanCovers s f) := by
  refine ⟨0, ?_⟩
  rintro c ⟨w, _, rfl⟩
  exact frostmanWeightedSum_nonneg w fun b ↦ Real.rpow_nonneg b.radius_pos.le s

private theorem frostmanGauge_le_of_cover {E : Type*} [MetricSpace E] {K : Set E}
    (s : ℝ) (f : C(K, ℝ)) (w : FrostmanBall E →₀ ℝ≥0)
    (hw : ∀ x : K, f x ≤ frostmanWeightedSum w (fun b ↦ b.indicatorOne x.1)) :
    frostmanGauge s f ≤ frostmanWeightedSum w (fun b ↦ b.radius ^ s) :=
  csInf_le (frostmanCovers_bddBelow s f) ⟨w, hw, rfl⟩

private theorem frostmanCovers_nonempty {E : Type*} [MetricSpace E] {K : Set E}
    (hK : IsCompact K) (hKn : K.Nonempty) (s : ℝ) (f : C(K, ℝ)) :
    (frostmanCovers s f).Nonempty := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨a, ha⟩ := hKn
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball a
  let b : FrostmanBall E := ⟨a, r, by simpa only [Metric.mem_ball, dist_self] using hr ha⟩
  refine ⟨_, Finsupp.single b ‖f‖₊, ?_, rfl⟩
  intro x
  rw [frostmanWeightedSum_single, b.indicatorOne_of_mem (hr x.2), mul_one]
  exact (le_abs_self (f x)).trans (ContinuousMap.norm_coe_le_norm f x)

private theorem frostmanGauge_nonneg {E : Type*} [MetricSpace E] {K : Set E}
    (hK : IsCompact K) (hKn : K.Nonempty) (s : ℝ) (f : C(K, ℝ)) : 0 ≤ frostmanGauge s f :=
  le_csInf (frostmanCovers_nonempty hK hKn s f) fun _ ⟨w, _, h⟩ ↦
    h.symm ▸ frostmanWeightedSum_nonneg w (fun b ↦ Real.rpow_nonneg b.radius_pos.le s)

private theorem frostmanGauge_add_le {E : Type*} [MetricSpace E] {K : Set E}
    (hK : IsCompact K) (hKn : K.Nonempty) (s : ℝ) (f g : C(K, ℝ)) :
    frostmanGauge s (f + g) ≤ frostmanGauge s f + frostmanGauge s g := by
  have h : frostmanGauge s (f + g) - frostmanGauge s g ≤ frostmanGauge s f := by
    apply le_csInf (frostmanCovers_nonempty hK hKn s f)
    rintro a ⟨w, hw, rfl⟩
    have h' : frostmanGauge s (f + g) - frostmanWeightedSum w (fun b ↦ b.radius ^ s) ≤
        frostmanGauge s g := by
      apply le_csInf (frostmanCovers_nonempty hK hKn s g)
      rintro b ⟨v, hv, rfl⟩
      have hsum := frostmanGauge_le_of_cover s (f + g) (w + v) fun x ↦ by
        rw [frostmanWeightedSum_add, ContinuousMap.add_apply]
        exact add_le_add (hw x) (hv x)
      rw [frostmanWeightedSum_add] at hsum
      linarith
    linarith
  linarith

private theorem frostmanGauge_smul_le {E : Type*} [MetricSpace E] {K : Set E}
    (hK : IsCompact K) (hKn : K.Nonempty) (s : ℝ) {c : ℝ} (hc : 0 < c) (f : C(K, ℝ)) :
    frostmanGauge s (c • f) ≤ c * frostmanGauge s f := by
  apply (div_le_iff₀ hc).mp
    (show frostmanGauge s (c • f) / c ≤ frostmanGauge s f from ?_) |>.trans_eq (mul_comm _ _)
  apply le_csInf (frostmanCovers_nonempty hK hKn s f)
  rintro a ⟨w, hw, rfl⟩
  apply (div_le_iff₀ hc).mpr
  let cNN : ℝ≥0 := ⟨c, hc.le⟩
  rw [mul_comm, ← show (cNN : ℝ) = c from rfl, ← frostmanWeightedSum_smul]
  apply frostmanGauge_le_of_cover
  intro x
  rw [frostmanWeightedSum_smul, ContinuousMap.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hw x) hc.le

private theorem frostmanGauge_smul {E : Type*} [MetricSpace E] {K : Set E}
    (hK : IsCompact K) (hKn : K.Nonempty) (s : ℝ) {c : ℝ} (hc : 0 < c) (f : C(K, ℝ)) :
    frostmanGauge s (c • f) = c * frostmanGauge s f := by
  refine le_antisymm (frostmanGauge_smul_le hK hKn s hc f) ?_
  have h := frostmanGauge_smul_le hK hKn s (inv_pos.mpr hc) (c • f)
  rw [inv_smul_smul₀ hc.ne'] at h
  calc
    _ ≤ c * (c⁻¹ * frostmanGauge s (c • f)) := mul_le_mul_of_nonneg_left h hc.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

private theorem frostmanGauge_le_zero_of_nonpos {E : Type*} [MetricSpace E] {K : Set E}
    (s : ℝ) {f : C(K, ℝ)} (hf : f ≤ 0) : frostmanGauge s f ≤ 0 := by
  have h := frostmanGauge_le_of_cover s f (0 : FrostmanBall E →₀ ℝ≥0) fun x ↦ by
    simpa [frostmanWeightedSum] using (ContinuousMap.le_def.mp hf x)
  simpa [frostmanWeightedSum] using h

private theorem frostmanGauge_one_pos {E : Type*} [MetricSpace E] {K : Set E}
    (hK : IsCompact K) (hKn : K.Nonempty) {c s : ℝ} (hc : 0 < c)
    (hCover : ∀ T : Finset (FrostmanBall E), K ⊆ ⋃ b ∈ T, b.carrier → c ≤ ∑ b ∈ T, b.radius ^ s) :
    0 < frostmanGauge s (1 : C(K, ℝ)) := by
  apply (div_pos hc (Real.rpow_pos_of_pos (show (0 : ℝ) < 4 by norm_num) s)).trans_le
  apply le_csInf (frostmanCovers_nonempty hK hKn s 1)
  rintro a ⟨w, hw, rfl⟩
  have h := frostman_weighted_cost_lower hKn hc hCover (T := w.support) (fun b ↦ (w b : ℝ))
    (fun b hb ↦ NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hb)))
    zero_lt_one (fun x hx ↦ hw ⟨x, hx⟩)
  simpa only [one_mul, frostmanCostOn, frostmanWeightedSum, Finsupp.sum] using h

private theorem exists_frostman_functional {E : Type*} [MetricSpace E] {K : Set E}
    (hK : IsCompact K) (hKn : K.Nonempty) {s : ℝ} (h1 : 0 < frostmanGauge s (1 : C(K, ℝ))) :
    ∃ L : C(K, ℝ) →ₗ[ℝ] ℝ, L 1 = 1 ∧ (∀ f, 0 ≤ f → 0 ≤ L f) ∧
      ∀ f, L f ≤ (frostmanGauge s (1 : C(K, ℝ)))⁻¹ * frostmanGauge s f := by
  let : Nonempty K := hKn.to_subtype
  let p : C(K, ℝ) → ℝ := frostmanGauge s
  let f : C(K, ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton 1 (p 1) one_ne_zero
  have hf : ∀ x : f.domain, f x ≤ p x := by
    rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [LinearPMap.mkSpanSingleton'_apply]
    change c * p 1 ≤ p (c • 1)
    rcases le_or_gt c 0 with hc | hc
    · exact (mul_nonpos_of_nonpos_of_nonneg hc h1.le).trans (frostmanGauge_nonneg hK hKn s _)
    · exact (frostmanGauge_smul hK hKn s hc 1).ge
  obtain ⟨g, hg, hg'⟩ := exists_extension_of_le_sublinear f p
    (fun c hc x ↦ frostmanGauge_smul hK hKn s hc x) (frostmanGauge_add_le hK hKn s) hf
  have hg1 : g 1 = p 1 := by
    have hmem : (1 : C(K, ℝ)) ∈ f.domain := Submodule.mem_span_singleton_self _
    exact (hg ⟨1, hmem⟩).trans (LinearPMap.mkSpanSingleton_apply ℝ ℝ one_ne_zero (p 1))
  refine ⟨(p 1)⁻¹ • g, ?_, ?_, ?_⟩
  · change (p 1)⁻¹ * g 1 = 1
    rw [hg1, inv_mul_cancel₀ h1.ne']
  · intro u hu
    change 0 ≤ (p 1)⁻¹ * g u
    apply mul_nonneg (inv_nonneg.mpr h1.le)
    have hu' : -u ≤ 0 := ContinuousMap.le_def.mpr fun y ↦ by
      simpa only [ContinuousMap.neg_apply, ContinuousMap.zero_apply] using
        neg_nonpos.mpr (ContinuousMap.le_def.mp hu y)
    have h := (hg' (-u)).trans (frostmanGauge_le_zero_of_nonpos s hu')
    rw [map_neg] at h
    exact neg_nonpos.mp h
  · intro u
    exact mul_le_mul_of_nonneg_left (hg' u) (inv_nonneg.mpr h1.le)

private theorem frostmanGauge_le_rpow {E : Type*} [MetricSpace E] {K : Set E} (s : ℝ)
    (f : C(K, ℝ)) (b : FrostmanBall E) (hf1 : ∀ y, f y ≤ 1) (hf0 : ∀ y, y.1 ∉ b.carrier → f y = 0) :
    frostmanGauge s f ≤ b.radius ^ s := by
  have h := frostmanGauge_le_of_cover s f (Finsupp.single b 1) fun y ↦ by
    rw [frostmanWeightedSum_single, NNReal.coe_one, one_mul]
    by_cases hy : y.1 ∈ b.carrier
    · rw [b.indicatorOne_of_mem hy]
      exact hf1 y
    · rw [b.indicatorOne_of_notMem hy, hf0 y hy]
  rwa [frostmanWeightedSum_single, NNReal.coe_one, one_mul] at h

/-- Extend the value of the covering gauge on constants by Hahn–Banach.
The normalized positive functional gives the desired probability by
Riesz–Markov–Kakutani, with ball bounds from Urysohn cutoffs. -/
private theorem exists_frostman_probability {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {K : Set E} (hK : IsCompact K) {s : ℝ} (hs : 0 < s)
    (hH : 0 < Measure.hausdorffMeasure s K) :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧
      ∃ C : ℝ, 0 < C ∧ HasFrostmanBound μ s C := by
  have hKn : K.Nonempty := by
    by_contra! h
    rw [h, measure_empty] at hH
    exact lt_irrefl _ hH
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨c, hc, hCover⟩ := exists_pos_le_frostman_ball_sum hs hH
  have hp := frostmanGauge_one_pos hK hKn hc hCover
  let C := (frostmanGauge s (1 : C(K, ℝ)))⁻¹
  have hC : 0 < C := inv_pos.mpr hp
  obtain ⟨L, hL1, hLpos, hL⟩ := exists_frostman_functional hK hKn hp
  let ccToC : C_c(K, ℝ) →ₗ[ℝ] C(K, ℝ) :=
    { toFun := CompactlySupportedContinuousMap.toContinuousMap
      map_add' := fun f g ↦ by ext y; simp
      map_smul' := fun a f ↦ by ext y; simp [smul_eq_mul] }
  let Λ : C_c(K, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (L.comp ccToC) fun g hg ↦ by
    apply hLpos
    exact ContinuousMap.le_def.mpr (CompactlySupportedContinuousMap.le_def.mp hg)
  let ν := RealRMK.rieszMeasure Λ
  have hΛ (g : C(K, ℝ)) : Λ (CompactlySupportedContinuousMap.continuousMapEquiv g) = L g := rfl
  have : IsProbabilityMeasure ν := by
    constructor
    have h := RealRMK.integral_rieszMeasure (Λ := Λ)
      (CompactlySupportedContinuousMap.continuousMapEquiv (1 : C(K, ℝ)))
    change (∫ _ : K, (1 : ℝ) ∂ν) = _ at h
    rw [hΛ, hL1, integral_const, smul_eq_mul, mul_one] at h
    exact (ENNReal.toReal_eq_one_iff (ν univ)).mp h
  have hB (b : FrostmanBall E) : ν (Subtype.val ⁻¹' b.carrier) ≤
      ENNReal.ofReal (C * b.radius ^ s) := by
    let U : Set K := Subtype.val ⁻¹' b.carrier
    have hU : IsOpen U := isOpen_ball.preimage continuous_subtype_val
    change ν U ≤ _
    rw [hU.measure_eq_iSup_isCompact ν]
    refine iSup_le fun F ↦ iSup_le fun hFU ↦ iSup_le fun hF ↦ ?_
    have hdis : Disjoint Uᶜ F := Set.disjoint_left.mpr fun x hx hxF ↦ hx (hFU hxF)
    obtain ⟨g, hg0, hg1, hg⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
      hF.isClosed hdis
    let gcc := CompactlySupportedContinuousMap.continuousMapEquiv g
    have hνF : ν F ≤ ENNReal.ofReal (L g) := by
      rw [← hΛ g]
      exact RealRMK.rieszMeasure_le_of_eq_one (Λ := Λ) (f := gcc) (fun y ↦ (hg y).1)
        hF fun y hy ↦ hg1 hy
    refine hνF.trans (ENNReal.ofReal_le_ofReal ((hL g).trans ?_))
    exact mul_le_mul_of_nonneg_left
      (frostmanGauge_le_rpow s g b (fun y ↦ (hg y).2) (fun y hy ↦ hg0 hy)) hC.le
  let μ := Measure.map (Subtype.val : K → E) ν
  refine ⟨μ, inferInstance, ?_,
    C, hC, ?_⟩
  · change (Measure.map (Subtype.val : K → E) ν) Kᶜ = 0
    rw [Measure.map_apply measurable_subtype_coe hK.isClosed.measurableSet.compl]
    rw [show (Subtype.val : K → E) ⁻¹' Kᶜ = ∅ by ext y; simp, measure_empty]
  · intro x r hr
    change (Measure.map (Subtype.val : K → E) ν) (ball x r) ≤ _
    rw [Measure.map_apply measurable_subtype_coe measurableSet_ball]
    exact hB ⟨x, r, hr⟩

/-- **37.4**: positivity of Hausdorff measure on a compact Euclidean set is equivalent to
an actually supported probability with a finite Frostman constant. At positive exponent this
positivity is equivalent to positivity of Hausdorff content. -/
theorem frostman_compact {d : ℕ} {s : ℝ} (hs : 0 < s)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
    0 < Measure.hausdorffMeasure s K ↔
      ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧
        ∃ C : ℝ, 0 < C ∧ HasFrostmanBound μ s C := by
  refine ⟨exists_frostman_probability hK hs, ?_⟩
  rintro ⟨μ, hμ, hsupp, C, hC, hbound⟩
  exact hausdorffMeasure_pos_of_frostman hK.isClosed.measurableSet hs hC hsupp hbound

end CKMA
