/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Complex.Basic

import CKMA.Dynamics.ODE.Planar.Bendixson.Chord
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Topology.JordanCurve.Path

/-!
# Crossing order for a transverse orbit

Between two consecutive crossings of the real segment the orbit arc and its
chord form a Jordan curve, by TauCeti's gluing theorem for arcs. After the second
crossing the orbit lies above the chord. A first return to this boundary would
either force an earlier periodic return or reach the chord from below, in the
opposite component. The first maximum among the finitely many intervening
crossings reduces nonconsecutive crossings to this argument.

Source: GAPS 31.38.
-/

public noncomputable section

open Complex Filter Function Metric Set Topology

namespace CKMA

section ConsecutiveCrossings

variable {γ : ℝ → ℂ} {s t p q : ℝ}

/-- A positive period of a curve between distinct consecutive crossings exceeds their time
difference. -/
private theorem crossing_gap_lt_period {T : ℝ} (hT : 0 < T) (hper : Periodic γ T)
    (hp : p ∈ Icc (0 : ℝ) 1) (hpq : p < q) (hs : γ s = (p : ℂ)) (ht : γ t = (q : ℂ))
    (havoid : ∀ u ∈ Ioo s t, γ u ∉ ofReal '' Icc (0 : ℝ) 1) : t - s < T := by
  by_contra! hle
  have hst : s + T ≤ t := by linarith
  rcases eq_or_lt_of_le hst with heq | hlt
  · have h := (hper s).symm
    rw [heq, hs, ht] at h
    exact hpq.ne (ofReal_injective h)
  · apply havoid (s + T) ⟨lt_add_of_pos_right s hT, hlt⟩
    rw [hper s, hs]
    exact mem_image_of_mem _ hp

/-- A curve whose repeated values imply periodicity is injective between distinct consecutive
crossings. -/
private theorem injOn_Icc_of_consecutive_crossings
    (hper : ∀ u v, γ u = γ v → Periodic γ (v - u))
    (hp : p ∈ Icc (0 : ℝ) 1) (hpq : p < q) (hs : γ s = (p : ℂ)) (ht : γ t = (q : ℂ))
    (havoid : ∀ u ∈ Ioo s t, γ u ∉ ofReal '' Icc (0 : ℝ) 1) : InjOn γ (Icc s t) := by
  have h (u v : ℝ) (hu : u ∈ Icc s t) (hv : v ∈ Icc s t) (hlt : u < v) (heq : γ u = γ v) :
      False := by
    have hgap := crossing_gap_lt_period (sub_pos.mpr hlt) (hper u v heq) hp hpq hs ht havoid
    linarith [hu.1, hv.2]
  intro u hu v hv heq
  exact le_antisymm (le_of_not_gt fun hvu ↦ h v u hv hu hvu heq.symm)
    (le_of_not_gt fun huv ↦ h u v hu hv huv heq)

/-- The arc between consecutive crossings intersects the normalized transverse segment at its
two endpoints. -/
private theorem image_Icc_inter_realIcc_subset_pair (hs : γ s = (p : ℂ)) (ht : γ t = (q : ℂ))
    (havoid : ∀ u ∈ Ioo s t, γ u ∉ ofReal '' Icc (0 : ℝ) 1) :
    (γ '' Icc s t) ∩ (ofReal '' Icc (0 : ℝ) 1) ⊆ ({(p : ℂ), (q : ℂ)} : Set ℂ) := by
  rintro z ⟨⟨u, hu, rfl⟩, hz⟩
  rcases eq_or_lt_of_le hu.1 with rfl | hlt
  · exact hs ▸ mem_insert _ _
  rcases eq_or_lt_of_le hu.2 with rfl | hlt'
  · rw [ht]
    exact mem_insert_of_mem _ (mem_singleton _)
  · exact (havoid _ ⟨hlt, hlt'⟩ hz).elim

/-- The orbit arc and the real chord between its consecutive crossings form a Jordan curve. -/
private theorem isJordanCurve_image_Icc_union_realIcc
    (hγ : Continuous γ) (hγi : InjOn γ (Icc s t)) (hst : s < t)
    (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p < q) (hs : γ s = (p : ℂ)) (ht : γ t = (q : ℂ))
    (havoid : ∀ u ∈ Ioo s t, γ u ∉ ofReal '' Icc (0 : ℝ) 1) :
    TauCeti.IsJordanCurve ((γ '' Icc s t) ∪ ofReal '' Icc p q) := by
  let α : Path (p : ℂ) (q : ℂ) := ((Path.segment s t).map hγ).cast hs.symm ht.symm
  let β : Path (p : ℂ) (q : ℂ) := (Path.segment p q).map continuous_ofReal
  have hα : range α = γ '' Icc s t := by
    dsimp only [α]
    rw [Path.cast_coe, Path.map_coe, range_comp, Path.range_segment, segment_eq_Icc hst.le]
  have hβ : range β = ofReal '' Icc p q := by
    dsimp only [β]
    rw [Path.map_coe, range_comp, Path.range_segment, segment_eq_Icc hpq.le]
  have hαi : Injective α := by
    intro u v huv
    simp only [α, Path.cast_coe, Path.map_coe, Function.comp_apply] at huv
    apply Path.segment_injective_of_ne hst.ne
    refine hγi ?_ ?_ huv
    · rw [← segment_eq_Icc hst.le, ← Path.range_segment]
      exact mem_range_self u
    · rw [← segment_eq_Icc hst.le, ← Path.range_segment]
      exact mem_range_self v
  have hβi : Injective β := by
    simp only [β, Path.map_coe]
    exact ofReal_injective.comp (Path.segment_injective_of_ne hpq.ne)
  have hI : range α ∩ range β = ({(p : ℂ), (q : ℂ)} : Set ℂ) := by
    rw [hα, hβ]
    apply Subset.antisymm
    · exact (inter_subset_inter_right _ (image_mono (Icc_subset_Icc hp hq))).trans
        (image_Icc_inter_realIcc_subset_pair hs ht havoid)
    · intro z hz
      rcases mem_insert_iff.mp hz with rfl | hz
      · exact ⟨⟨s, left_mem_Icc.mpr hst.le, hs⟩, mem_image_of_mem _ (left_mem_Icc.mpr hpq.le)⟩
      · obtain rfl := mem_singleton_iff.mp hz
        exact ⟨⟨t, right_mem_Icc.mpr hst.le, ht⟩, mem_image_of_mem _ (right_mem_Icc.mpr hpq.le)⟩
  rw [← hα, ← hβ]
  exact TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hαi hβi hI

/-- A property valid locally in the compact parameter interval holds locally on an injective
curve's image. -/
private theorem exists_ball_property_of_eventually_Icc (hγ : Continuous γ)
    (hγi : InjOn γ (Icc s t)) {u : ℝ} (hu : u ∈ Icc s t) {P : ℂ → Prop}
    (hP : ∀ᶠ v in 𝓝[Icc s t] u, P (γ v)) :
    ∃ r > 0, ∀ z ∈ ball (γ u) r, z ∈ γ '' Icc s t → P z := by
  rw [eventually_nhdsWithin_iff] at hP
  obtain ⟨U, hUP, hUo, huU⟩ := _root_.mem_nhds_iff.mp hP
  have hK : IsCompact (γ '' (Icc s t \ U)) :=
    (isCompact_Icc.diff hUo).image hγ
  have huK : γ u ∉ γ '' (Icc s t \ U) := by
    rintro ⟨v, hv, hvu⟩
    exact hv.2 (hγi hv.1 hu hvu ▸ huU)
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds huK)
  refine ⟨r, hr, fun z hz ↦ ?_⟩
  rintro ⟨v, hv, rfl⟩
  have hvU : v ∈ U := by
    by_contra hvU
    exact hrK hz ⟨v, ⟨hv, hvU⟩, rfl⟩
  exact hUP hvU hv

/-- If a curve leaves its first crossing above the segment, its arc stays above the segment in
some neighborhood of that crossing. -/
private theorem exists_ball_image_Icc_im_nonneg (hγ : Continuous γ) (hγi : InjOn γ (Icc s t))
    (hst : s ≤ t) (hs : γ s = (p : ℂ)) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ u ∈ Ioo s (s + δ), 0 < (γ u).im) :
    ∃ r > 0, ∀ z ∈ ball (p : ℂ) r, z ∈ γ '' Icc s t → 0 ≤ z.im := by
  rw [← hs]
  refine exists_ball_property_of_eventually_Icc hγ hγi (left_mem_Icc.mpr hst) ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds (lt_add_of_pos_right s hδ)] with u hu hI
  rcases eq_or_lt_of_le hI.1 with rfl | hsu
  · simp only [hs, ofReal_im, le_refl]
  · exact (hpos u ⟨hsu, hu⟩).le

/-- If the curve approaches its second crossing from below the segment, its arc stays below the
segment in some neighborhood of that crossing. -/
private theorem exists_ball_image_Icc_im_nonpos (hγ : Continuous γ) (hγi : InjOn γ (Icc s t))
    (hst : s ≤ t) (ht : γ t = (q : ℂ)) {δ : ℝ} (hδ : 0 < δ)
    (hneg : ∀ u ∈ Ioo (t - δ) t, (γ u).im < 0) :
    ∃ r > 0, ∀ z ∈ ball (q : ℂ) r, z ∈ γ '' Icc s t → z.im ≤ 0 := by
  rw [← ht]
  refine exists_ball_property_of_eventually_Icc hγ hγi (right_mem_Icc.mpr hst) ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Ioi_mem_nhds (sub_lt_self t hδ)] with u hu hI
  rcases eq_or_lt_of_le hI.2 with rfl | hut
  · simp only [ht, ofReal_im, le_refl]
  · exact (hneg u ⟨hu, hut⟩).le

/-- A first later hit of the orbit arc plus chord can only meet the chord to the left of its
second endpoint. Any other return to the arc would have an earlier translate of its first
endpoint by the period of the return. -/
private theorem first_hit_mem_realIco
    (hper : ∀ u v, γ u = γ v → Periodic γ (v - u)) (hst : s < t)
    (hp : p ∈ Icc (0 : ℝ) 1) (hpq : p < q) (hs : γ s = (p : ℂ)) (ht : γ t = (q : ℂ))
    (havoid : ∀ v ∈ Ioo s t, γ v ∉ ofReal '' Icc (0 : ℝ) 1)
    {u : ℝ} (htu : t < u)
    (hfirst : ∀ v ∈ Ioo t u, γ v ∉ (γ '' Icc s t) ∪ ofReal '' Icc p q)
    (hu : γ u ∈ (γ '' Icc s t) ∪ ofReal '' Icc p q) :
    γ u ∈ ofReal '' Ico p q := by
  have harc : γ u ∈ γ '' Icc s t → γ u = (p : ℂ) := by
    rintro ⟨v, hv, hvu⟩
    rcases eq_or_lt_of_le hv.1 with rfl | hsv
    · exact hvu.symm.trans hs
    have hpos : 0 < u - v := sub_pos.mpr (hv.2.trans_lt htu)
    have hT := hper v u hvu
    have hgap := crossing_gap_lt_period hpos hT hp hpq hs ht havoid
    have hmem : s + (u - v) ∈ Ioo t u := ⟨by linarith, by linarith⟩
    exact (hfirst _ hmem (Or.inl ⟨s, left_mem_Icc.mpr hst.le, (hT s).symm⟩)).elim
  rcases hu with huA | ⟨r, hr, hru⟩
  · exact ⟨p, ⟨le_rfl, hpq⟩, (harc huA).symm⟩
  · rcases eq_or_lt_of_le hr.2 with rfl | hrq
    · have hp' := harc ⟨t, right_mem_Icc.mpr hst.le, ht.trans hru⟩
      exact (hpq.ne (ofReal_injective (hp'.symm.trans hru.symm))).elim
    · exact ⟨r, ⟨hr.1, hrq⟩, hru⟩

end ConsecutiveCrossings


section NoReturn

variable {γ : ℝ → ℂ} {s t p q : ℝ}

/-- After a transverse crossing the orbit visits the upper half of each ball around the
crossing for all sufficiently small positive time shifts. -/
private theorem exists_post_ball_im_pos (hγ : Continuous γ) {q r t : ℝ} (hr : 0 < r)
    (ht : γ t = (q : ℂ)) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ u ∈ Ioo t (t + δ), 0 < (γ u).im) :
    ∃ η > 0, ∀ u ∈ Ioo t (t + η), γ u ∈ ball (q : ℂ) r ∧ 0 < (γ u).im := by
  have hnbhd : ∀ᶠ u in 𝓝 t, γ u ∈ ball (q : ℂ) r :=
    hγ.continuousAt.eventually (ht ▸ ball_mem_nhds (γ t) hr)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hnbhd
  refine ⟨min ρ δ, lt_min hρ hδ, fun u hu ↦ ⟨hball ?_, hpos u ⟨hu.1, ?_⟩⟩⟩
  · rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
    linarith [hu.2, min_le_left ρ δ]
  · exact hu.2.trans_le (add_le_add_right (min_le_right ρ δ) t)

/-- Immediately before a transverse crossing there is a point of negative height in each
ball around the crossing, with time greater than any fixed earlier time. -/
private theorem exists_pre_ball_im_neg (hγ : Continuous γ) {p r t l : ℝ} (hr : 0 < r)
    (ht : γ t = (p : ℂ)) (hl : l < t) {δ : ℝ} (hδ : 0 < δ)
    (hneg : ∀ u ∈ Ioo (t - δ) t, (γ u).im < 0) :
    ∃ v ∈ Ioo l t, γ v ∈ ball (p : ℂ) r ∧ (γ v).im < 0 := by
  have hnbhd : ∀ᶠ u in 𝓝 t, γ u ∈ ball (p : ℂ) r :=
    hγ.continuousAt.eventually (ht ▸ ball_mem_nhds (γ t) hr)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hnbhd
  let e := min (t - l) (min ρ δ) / 2
  have hE := lt_min (sub_pos.mpr hl) (lt_min hρ hδ)
  have he0 : 0 < e := half_pos hE
  have heL : e < t - l := (half_lt_self hE).trans_le (min_le_left _ _)
  have heρ : e < ρ := (half_lt_self hE).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have heδ : e < δ := (half_lt_self hE).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨t - e, ⟨by linarith, sub_lt_self t he0⟩, hball ?_,
    hneg _ ⟨sub_lt_sub_left heδ t, sub_lt_self t he0⟩⟩
  rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos he0]
  exact heρ

/-- A curve that avoids a closed curve throughout an interval keeps its endpoints in the same
complementary component. -/
private theorem mem_connectedComponentIn_of_forall_Icc {a b : ℝ} (hγ : Continuous γ)
    {C : Set ℂ} (hab : a ≤ b) (hdisj : ∀ u ∈ Icc a b, γ u ∉ C) :
    γ b ∈ connectedComponentIn Cᶜ (γ a) :=
  (isPreconnected_Icc.image _ hγ.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ (left_mem_Icc.mpr hab))
    (by rintro _ ⟨u, hu, rfl⟩; exact hdisj u hu)
    (mem_image_of_mem _ (right_mem_Icc.mpr hab))

/-- A first return to the Jordan curve must come from below the chord, in the component
opposite the one occupied just after the second crossing. -/
private theorem not_first_hit_chord (hγ : Continuous γ)
    (hper : ∀ u v, γ u = γ v → Periodic γ (v - u)) (hst : s < t)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hpq : p < q) (hs : γ s = (p : ℂ)) (ht : γ t = (q : ℂ))
    (havoid : ∀ u ∈ Ioo s t, γ u ∉ ofReal '' Icc (0 : ℝ) 1)
    (hneg : ∀ u, γ u ∈ ofReal '' Icc (0 : ℝ) 1 →
      ∃ δ > 0, ∀ v ∈ Ioo (u - δ) u, (γ v).im < 0)
    {A C : Set ℂ} (hAdf : A = γ '' Icc s t) (hCdf : C = A ∪ ofReal '' Icc p q)
    (hA : IsClosed A) (hAd : Disjoint A (ofReal '' Ioo p q)) (hJ : TauCeti.IsJordanCurve C)
    {r R : ℝ} (hR : 0 < R)
    (hpA : ∀ z ∈ ball (p : ℂ) R, z ∈ A → 0 ≤ z.im)
    (hqA : ∀ z ∈ ball (q : ℂ) r, z ∈ A → z.im ≤ 0)
    {a u : ℝ} (ha : a ∈ Ioo t u) (hab : γ a ∈ ball (q : ℂ) r) (ha' : 0 < (γ a).im)
    (hfirst : ∀ v ∈ Ioo t u, γ v ∉ C) (hu : γ u ∈ C) : False := by
  have hch : γ u ∈ ofReal '' Ico p q :=
    first_hit_mem_realIco hper hst hp hpq hs ht havoid
      (ha.1.trans ha.2) (by simpa only [hCdf, hAdf] using hfirst)
      (by simpa only [hCdf, hAdf] using hu)
  obtain ⟨w, hw, hwu⟩ := hch
  have hwuSeg : γ u ∈ ofReal '' Icc (0 : ℝ) 1 :=
    ⟨w, ⟨hp.1.trans hw.1, hw.2.le.trans hq.2⟩, hwu⟩
  obtain ⟨δ, hδ, hδneg⟩ := hneg u hwuSeg
  obtain ⟨ρ, hρ, hwA⟩ :
      ∃ ρ > 0, ∀ z ∈ ball (w : ℂ) ρ, z ∈ A → 0 ≤ z.im := by
    rcases eq_or_lt_of_le hw.1 with h | h
    · rw [← h]
      exact ⟨R, hR, hpA⟩
    · have hwA : (w : ℂ) ∉ A := fun hA' ↦
        disjoint_left.mp hAd hA' (mem_image_of_mem _ ⟨h, hw.2⟩)
      obtain ⟨ρ, hρ, hρA⟩ := Metric.mem_nhds_iff.mp (hA.isOpen_compl.mem_nhds hwA)
      exact ⟨ρ, hρ, fun z hz hzA ↦ (hρA hz hzA).elim⟩
  obtain ⟨v, hv, hvb, hvneg⟩ := exists_pre_ball_im_neg hγ hρ hwu.symm ha.2 hδ hδneg
  have hvComp := mem_connectedComponentIn_of_forall_Icc hγ hv.1.le
    (fun k hk ↦ hfirst k ⟨ha.1.trans_le hk.1, hk.2.trans_lt hv.2⟩)
  exact notMem_connectedComponentIn_union_realIcc hA hpq
    (right_mem_Icc.mpr hpq.le) ⟨hw.1, hw.2.le⟩ hAd (hCdf ▸ hJ) hqA hwA hab hvb ha' hvneg
    (hCdf ▸ hvComp)

/-- The first return time to a closed set exists on a compact time interval containing a hit.
The minimum lies strictly after the left endpoint if the curve starts outside the set. -/
private theorem exists_first_hit_Icc (hγ : Continuous γ) {C : Set ℂ} (hC : IsClosed C)
    {a b : ℝ} (hab : a ≤ b) (ha : γ a ∉ C) (hb : γ b ∈ C) :
    ∃ u ∈ Ioc a b, γ u ∈ C ∧ ∀ v ∈ Ico a u, γ v ∉ C := by
  let S := Icc a b ∩ γ ⁻¹' C
  have hSc : IsCompact S := isCompact_Icc.inter_right (hC.preimage hγ)
  obtain ⟨u, hu, hmin⟩ := hSc.exists_isLeast ⟨b, right_mem_Icc.mpr hab, hb⟩
  have hau : a < u := lt_of_le_of_ne hu.1.1 (fun h ↦ ha (h ▸ hu.2))
  refine ⟨u, ⟨hau, hu.1.2⟩, hu.2, fun v hv hvC ↦ ?_⟩
  exact (not_le_of_gt hv.2) (hmin ⟨⟨hv.1, hv.2.le.trans hu.1.2⟩, hvC⟩)

/-- A real subinterval avoiding the two crossing points is disjoint from the orbit arc. -/
private theorem disjoint_arc_of_real_subset {U : Set ℝ}
    (hs : γ s = (p : ℂ)) (ht : γ t = (q : ℂ))
    (havoid : ∀ u ∈ Ioo s t, γ u ∉ ofReal '' Icc (0 : ℝ) 1)
    (hU : U ⊆ Icc 0 1) (hpU : p ∉ U) (hqU : q ∉ U) :
    Disjoint (γ '' Icc s t) (ofReal '' U) := by
  have hends := image_Icc_inter_realIcc_subset_pair hs ht havoid
  rw [disjoint_left]
  rintro z hz ⟨k, hk, rfl⟩
  have h := hends ⟨hz, mem_image_of_mem _ (hU hk)⟩
  rcases mem_insert_iff.mp h with h | h
  · exact hpU (ofReal_injective h ▸ hk)
  · exact hqU (ofReal_injective (mem_singleton_iff.mp h) ▸ hk)

/-- The positive orbit after the second crossing stays in the complementary component
above the chord near that endpoint. -/
private theorem exists_component_after_consecutive_crossings (hγ : Continuous γ)
    (hper : ∀ u v, γ u = γ v → Periodic γ (v - u)) (hst : s < t)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hpq : p < q) (hs : γ s = (p : ℂ)) (ht : γ t = (q : ℂ))
    (havoid : ∀ u ∈ Ioo s t, γ u ∉ ofReal '' Icc (0 : ℝ) 1)
    (hneg : ∀ u, γ u ∈ ofReal '' Icc (0 : ℝ) 1 → ∃ δ > 0,
      ∀ v ∈ Ioo (u - δ) u, (γ v).im < 0)
    {A C : Set ℂ} (hAdf : A = γ '' Icc s t) (hCdf : C = A ∪ ofReal '' Icc p q)
    (hA : IsClosed A) (hAi : Disjoint A (ofReal '' Ioo p q)) (hJ : TauCeti.IsJordanCurve C)
    {r R δ : ℝ} (hr : 0 < r) (hR : 0 < R) (hδ : 0 < δ)
    (hpos : ∀ u ∈ Ioo t (t + δ), 0 < (γ u).im)
    (hpA : ∀ z ∈ ball (p : ℂ) R, z ∈ A → 0 ≤ z.im)
    (hqA : ∀ z ∈ ball (q : ℂ) r, z ∈ A → z.im ≤ 0) :
    ∃ a : ℝ, γ a ∈ ball (q : ℂ) r ∧ 0 < (γ a).im ∧
      ∀ v, t < v → γ v ∉ C ∧ γ v ∈ connectedComponentIn Cᶜ (γ a) := by
  obtain ⟨η, hη, hsafe⟩ := exists_post_ball_im_pos hγ hr ht hδ hpos
  let a := t + η / 2
  have ha : a ∈ Ioo t (t + η) := ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith⟩
  have hsafeC : ∀ u ∈ Ioo t (t + η), γ u ∉ C := by
    intro u hu
    obtain ⟨hub, hu'⟩ := hsafe u hu
    rw [hCdf]
    rintro (huA | ⟨j, hj, hju⟩)
    · exact hu'.not_ge (hqA _ hub huA)
    · rw [← hju, ofReal_im] at hu'
      exact (lt_irrefl 0) hu'
  have hno : ∀ u, t < u → γ u ∉ C := by
    intro u hu hbad
    have hau : a < u := by
      by_contra! hua
      exact hsafeC u ⟨hu, hua.trans_lt ha.2⟩ hbad
    obtain ⟨b, hb, hbC, hfirst⟩ := exists_first_hit_Icc hγ hJ.isClosed hau.le (hsafeC a ha) hbad
    have hfirst' (j : ℝ) (hj : j ∈ Ioo t b) : γ j ∉ C := by
      by_cases hja : j < a
      · exact hsafeC j ⟨hj.1, hja.trans ha.2⟩
      · exact hfirst j ⟨le_of_not_gt hja, hj.2⟩
    exact not_first_hit_chord hγ hper hst hp hq hpq hs ht havoid hneg
      hAdf hCdf hA hAi hJ hR hpA hqA ⟨ha.1, hb.1⟩ (hsafe a ha).1 (hsafe a ha).2 hfirst' hbC
  refine ⟨a, (hsafe a ha).1, (hsafe a ha).2, fun v hv ↦ ⟨hno v hv, ?_⟩⟩
  exact
    (isPreconnected_uIcc.image _ hγ.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ left_mem_uIcc) (by
        rintro _ ⟨u, hu, rfl⟩
        exact hno u (ordConnected_Ioi.uIcc_subset ha.1 hv hu))
      (mem_image_of_mem _ right_mem_uIcc)

/-- A transverse orbit with two consecutive distinct crossings moving right has every later
crossing strictly to the right of its second crossing. -/
theorem lt_of_later_consecutive_crossing (hγ : Continuous γ)
    (hper : ∀ u v, γ u = γ v → Periodic γ (v - u)) (hst : s < t)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hpq : p < q) (hs : γ s = (p : ℂ)) (ht : γ t = (q : ℂ))
    (havoid : ∀ u ∈ Ioo s t, γ u ∉ ofReal '' Icc (0 : ℝ) 1)
    (hsgn : ∀ u, γ u ∈ ofReal '' Icc (0 : ℝ) 1 → ∃ δ > 0,
      (∀ v ∈ Ioo u (u + δ), 0 < (γ v).im) ∧ ∀ v ∈ Ioo (u - δ) u, (γ v).im < 0)
    {v w : ℝ} (hv : t < v) (hw : w ∈ Icc (0 : ℝ) 1) (hvw : γ v = (w : ℂ)) : q < w := by
  let A := γ '' Icc s t
  let C := A ∪ ofReal '' Icc p q
  have hA : IsClosed A := (isCompact_Icc.image hγ).isClosed
  have hγi := injOn_Icc_of_consecutive_crossings hper hp hpq hs ht havoid
  have hJ := isJordanCurve_image_Icc_union_realIcc hγ hγi hst hp.1 hq.2 hpq hs ht havoid
  have hAi : Disjoint A (ofReal '' Ioo p q) := disjoint_arc_of_real_subset hs ht havoid
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc hp.1 hq.2))
    (fun h ↦ (lt_irrefl p) h.1) (fun h ↦ (lt_irrefl q) h.2)
  obtain ⟨δₛ, hδₛ, hposₛ, hnegₛ⟩ := hsgn s (hs ▸ mem_image_of_mem _ hp)
  obtain ⟨δₜ, hδₜ, hposₜ, hnegₜ⟩ := hsgn t (ht ▸ mem_image_of_mem _ hq)
  obtain ⟨R, hR, hpA⟩ := exists_ball_image_Icc_im_nonneg hγ hγi hst.le hs hδₛ hposₛ
  obtain ⟨r, hr, hqA⟩ := exists_ball_image_Icc_im_nonpos hγ hγi hst.le ht hδₜ hnegₜ
  obtain ⟨a, ha, ha', hstay⟩ := exists_component_after_consecutive_crossings
    hγ hper hst hp hq hpq hs ht havoid
    (fun u hu ↦ let ⟨δ, hδ, _, hneg⟩ := hsgn u hu; ⟨δ, hδ, hneg⟩)
    rfl rfl hA hAi hJ hr hR hδₜ hposₜ hpA hqA
  obtain ⟨hvNo, hvComp⟩ := hstay v hv
  by_contra! hwq
  by_cases hpw : p ≤ w
  · exact hvNo (Or.inr ⟨w, ⟨hpw, hwq⟩, hvw.symm⟩)
  have hwp : w ∈ Ico 0 p := ⟨hw.1, lt_of_not_ge hpw⟩
  have hAl : Disjoint A (ofReal '' Ico 0 p) := disjoint_arc_of_real_subset hs ht havoid
    (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hp.2))
    (fun h ↦ (lt_irrefl p) h.2) (fun h ↦ hpq.not_gt h.2)
  obtain ⟨u, _, hub, hu'⟩ := exists_pre_ball_im_neg hγ hR hs
    (sub_lt_self s zero_lt_one) hδₛ hnegₛ
  have huComp := mem_connectedComponentIn_left_union_realIcc (q := q) hAl hpA hub hu' hwp
  have hsep := notMem_connectedComponentIn_union_realIcc hA hpq (right_mem_Icc.mpr hpq.le)
    (left_mem_Icc.mpr hpq.le) hAi hJ hqA hpA ha hub ha' hu'
  apply hsep
  rw [connectedComponentIn_eq hvComp, hvw, ← connectedComponentIn_eq huComp]
  refine mem_connectedComponentIn ?_
  rintro (huA | ⟨j, _, hju⟩)
  · exact hu'.not_ge (hpA _ hub huA)
  · rw [← hju, ofReal_im] at hu'
    exact (lt_irrefl 0) hu'

end NoReturn


/-- A point on the normalized real segment has real coordinate in the unit interval, which
determines the point. -/
private theorem re_mem_Icc_and_eq_of_mem_realIcc {z : ℂ}
    (hz : z ∈ ofReal '' Icc (0 : ℝ) 1) :
    z.re ∈ Icc (0 : ℝ) 1 ∧ z = (z.re : ℂ) := by
  obtain ⟨r, hr, rfl⟩ := hz
  rw [ofReal_re]
  exact ⟨hr, rfl⟩

/-- If a later crossing is below a rightward pair, the first occurrence of the largest
intervening real coordinate has a strictly smaller immediately preceding crossing. -/
private theorem exists_consecutive_leading_to_maximum {γ : ℝ → ℂ} {t₁ t₂ t₃ : ℝ}
    (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ < t₃)
    (hfin : {u : ℝ | u ∈ Icc t₁ t₃ ∧ γ u ∈ ofReal '' Icc (0 : ℝ) 1}.Finite)
    (h₁ : γ t₁ ∈ ofReal '' Icc (0 : ℝ) 1) (h₂ : γ t₂ ∈ ofReal '' Icc (0 : ℝ) 1)
    (h₁₂ : (γ t₁).re < (γ t₂).re) (h₃₂ : (γ t₃).re < (γ t₂).re) :
    ∃ s t : ℝ, s < t ∧ t < t₃ ∧
      γ s ∈ ofReal '' Icc (0 : ℝ) 1 ∧ γ t ∈ ofReal '' Icc (0 : ℝ) 1 ∧
      (γ s).re < (γ t).re ∧ (γ t₃).re < (γ t).re ∧
      ∀ u ∈ Ioo s t, γ u ∉ ofReal '' Icc (0 : ℝ) 1 := by
  let S := {u : ℝ | u ∈ Icc t₁ t₃ ∧ γ u ∈ ofReal '' Icc (0 : ℝ) 1}
  let P : ℝ → ℝ := fun u ↦ (γ u).re
  have hs₁ : t₁ ∈ S := ⟨⟨le_rfl, ht₁₂.trans ht₂₃.le⟩, h₁⟩
  have hs₂ : t₂ ∈ S := ⟨⟨ht₁₂, ht₂₃.le⟩, h₂⟩
  obtain ⟨r, hr, hmax⟩ := (hfin.image P).isCompact.exists_isGreatest
    ⟨P t₂, mem_image_of_mem P hs₂⟩
  have hmax' (u : ℝ) (hu : u ∈ S) : P u ≤ r := hmax (mem_image_of_mem P hu)
  have h₁r : P t₁ < r := h₁₂.trans_le (hmax' t₂ hs₂)
  have h₃r : P t₃ < r := h₃₂.trans_le (hmax' t₂ hs₂)
  let T := {u : ℝ | u ∈ S ∧ P u = r}
  have hTf : T.Finite := hfin.subset fun u hu ↦ hu.1
  obtain ⟨t, ht, hmin⟩ := hTf.isCompact.exists_isLeast (by
    obtain ⟨u, hu, heq⟩ := hr
    exact ⟨u, hu, heq⟩)
  have htS : t ∈ S := ht.1
  have htr : P t = r := ht.2
  have ht₁t : t₁ < t :=
    lt_of_le_of_ne htS.1.1 (fun he ↦ h₁r.ne ((congrArg P he).trans htr))
  have htt₃ : t < t₃ :=
    lt_of_le_of_ne htS.1.2 (fun he ↦ h₃r.ne ((congrArg P he.symm).trans htr))
  let U := S ∩ Iio t
  have hUf : U.Finite := hfin.subset inter_subset_left
  obtain ⟨s, hs, hlast⟩ := hUf.isCompact.exists_isGreatest ⟨t₁, hs₁, ht₁t⟩
  have hsS : s ∈ S := hs.1
  have hst : s < t := hs.2
  have hpr : P s < r :=
    lt_of_le_of_ne (hmax' s hsS) (fun he ↦ hst.not_ge (hmin ⟨hsS, he⟩))
  have hps : P s < P t := by rwa [htr]
  have hp₃ : P t₃ < P t := by rwa [htr]
  refine ⟨s, t, hst, htt₃, hsS.2, htS.2, hps, hp₃, fun u hu hcross ↦ ?_⟩
  have huS : u ∈ S := ⟨⟨hsS.1.1.trans hu.1.le, hu.2.le.trans htS.1.2⟩, hcross⟩
  exact hu.1.not_ge (hlast ⟨huS, hu.2⟩)

/-- Three crossings of a continuous orbit with positive transverse sign cannot move right
and then left. Crossings may be nonconsecutive. -/
theorem not_lt_of_later_crossing {γ : ℝ → ℂ} {t₁ t₂ t₃ : ℝ}
    (hγ : Continuous γ) (hper : ∀ u v, γ u = γ v → Periodic γ (v - u))
    (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ < t₃)
    (hfin : {u : ℝ | u ∈ Icc t₁ t₃ ∧ γ u ∈ ofReal '' Icc (0 : ℝ) 1}.Finite)
    (hsgn : ∀ u, γ u ∈ ofReal '' Icc (0 : ℝ) 1 → ∃ δ > 0,
      (∀ v ∈ Ioo u (u + δ), 0 < (γ v).im) ∧ ∀ v ∈ Ioo (u - δ) u, (γ v).im < 0)
    (h₁ : γ t₁ ∈ ofReal '' Icc (0 : ℝ) 1) (h₂ : γ t₂ ∈ ofReal '' Icc (0 : ℝ) 1)
    (h₃ : γ t₃ ∈ ofReal '' Icc (0 : ℝ) 1)
    (h₁₂ : (γ t₁).re < (γ t₂).re) : ¬ (γ t₃).re < (γ t₂).re := by
  intro h₃₂
  obtain ⟨s, t, hst, htt₃, hs, ht, hsre, htre, hgap⟩ :=
    exists_consecutive_leading_to_maximum ht₁₂ ht₂₃ hfin h₁ h₂ h₁₂ h₃₂
  obtain ⟨hp, hps⟩ := re_mem_Icc_and_eq_of_mem_realIcc hs
  obtain ⟨hq, hqt⟩ := re_mem_Icc_and_eq_of_mem_realIcc ht
  obtain ⟨hr, hrt₃⟩ := re_mem_Icc_and_eq_of_mem_realIcc h₃
  exact htre.not_gt
    (lt_of_later_consecutive_crossing hγ hper hst hp hq hsre hps hqt hgap hsgn htt₃ hr hrt₃)

end CKMA
