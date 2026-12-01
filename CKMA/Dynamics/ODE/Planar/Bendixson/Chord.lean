/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.PlaneSeparation.LocalSeparation

/-!
# Complementary components along a chord

Small vertical translates of the interior chord avoid the arc that closes it into
a Jordan curve. The translates connect local half-balls on the same side, and
TauCeti's separation of opposite sides of a straight piece of a Jordan curve
identifies their complementary components. At an endpoint where the arc leaves
upwards, the real interval extending away from the chord belongs to the component
below it.

Source: GAPS 31.38.
-/

public noncomputable section

open Complex Filter Function Metric Set Topology

namespace CKMA

/-- Displacement by an imaginary real multiple has distance equal to the absolute multiplier. -/
theorem dist_add_real_smul_I (x : ℂ) (t : ℝ) : dist (x + t • I) x = |t| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_I, mul_one, Real.norm_eq_abs]

/-- The imaginary height of a shifted real point is its translation parameter. -/
theorem im_ofReal_add_real_smul_I (x t : ℝ) : ((x : ℂ) + t • I).im = t := by
  simp only [add_im, ofReal_im, smul_im, I_im, smul_eq_mul, mul_one, zero_add]

/-- A real interval between two interior points can be translated to either side of the
real line by one small displacement while missing a closed set disjoint from the open interval. -/
private theorem exists_shifted_uIcc_join {A : Set ℂ} (hA : IsClosed A)
    {p q x y : ℝ} (hAd : Disjoint A (ofReal '' Ioo p q)) (hx : x ∈ Ioo p q)
    (hy : y ∈ Ioo p q) {c ε : ℝ} (hc : c ≠ 0) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < c * k ∧ |k| < ε ∧
      (y : ℂ) + k • I ∈ connectedComponentIn (A ∪ ofReal '' Icc p q)ᶜ ((x : ℂ) + k • I) := by
  let K := ofReal '' uIcc x y
  have hK : IsCompact K := isCompact_uIcc.image continuous_ofReal
  have hKsub : K ⊆ Aᶜ := fun z hz ↦
    fun hza ↦ disjoint_left.mp hAd hza
      (image_mono (ordConnected_Ioo.uIcc_subset hx hy) hz)
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hA.isOpen_compl hKsub
  let e := min δ ε / 2
  have he0 : 0 < e := half_pos (lt_min hδ hε)
  have heδ : e < δ := (half_lt_self (lt_min hδ hε)).trans_le (min_le_left _ _)
  have heε : e < ε := (half_lt_self (lt_min hδ hε)).trans_le (min_le_right _ _)
  obtain ⟨k, hk, hke⟩ : ∃ k : ℝ, 0 < c * k ∧ |k| = e := by
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · exact ⟨-e, mul_pos_of_neg_of_neg hneg (neg_neg_of_pos he0), by rw [abs_neg, abs_of_pos he0]⟩
    · exact ⟨e, mul_pos hpos he0, abs_of_pos he0⟩
  let T := (fun t : ℝ ↦ (t : ℂ) + k • I) '' uIcc x y
  have hTc : Continuous (fun t : ℝ ↦ (t : ℂ) + k • I) := by fun_prop
  have hT : IsPreconnected T := isPreconnected_uIcc.image _ hTc.continuousOn
  have hTsub : T ⊆ (A ∪ ofReal '' Icc p q)ᶜ := by
    rintro z ⟨w, hw, rfl⟩
    rw [compl_union, mem_inter_iff]
    refine ⟨hthick ?_, ?_⟩
    · refine mem_thickening_iff.mpr ⟨(w : ℂ), mem_image_of_mem _ hw, ?_⟩
      simpa only [dist_add_real_smul_I, hke] using heδ
    · rintro ⟨v, hv, heq⟩
      have he := congrArg Complex.im heq
      rw [ofReal_im, im_ofReal_add_real_smul_I] at he
      exact (ne_of_gt hk) (by rw [← he, mul_zero])
  refine ⟨k, hk, hke.trans_lt heε, hT.subset_connectedComponentIn ?_ hTsub ?_⟩
  · exact mem_image_of_mem _ left_mem_uIcc
  · exact mem_image_of_mem _ right_mem_uIcc

/-- Points in an open ball and on the same open side of the horizontal line share a complementary
component when the closed set stays on the other side inside that ball. -/
private theorem mem_connectedComponentIn_of_im_mul_pos {C : Set ℂ} {c r : ℝ} {z x y : ℂ}
    (hC : ∀ w ∈ ball z r, w ∈ C → c * w.im ≤ 0) (hx : x ∈ ball z r) (hy : y ∈ ball z r)
    (hx' : 0 < c * x.im) (hy' : 0 < c * y.im) : y ∈ connectedComponentIn Cᶜ x := by
  let S := ball z r ∩ {w : ℂ | 0 < c * w.im}
  have him (w : ℂ) : imLm w = w.im := rfl
  have hconv : Convex ℝ S := by
    refine (convex_ball z r).inter ?_
    simpa only [LinearMap.smul_apply, him, smul_eq_mul] using
      convex_halfSpace_gt (c • Complex.imLm).isLinear 0
  refine hconv.isPreconnected.subset_connectedComponentIn ⟨hx, hx'⟩ ?_ ⟨hy, hy'⟩
  exact fun w hw hwC ↦ (not_lt_of_ge (hC w hw.1 hwC)) hw.2

/-- Interior real points of an interval can approach either endpoint inside an arbitrary ball. -/
private theorem exists_Ioo_mem_ball_of_mem_Icc {p q t ρ : ℝ} (hpq : p < q)
    (ht : t ∈ Icc p q) (hρ : 0 < ρ) :
    ∃ t' ∈ Ioo p q, dist (t' : ℂ) (t : ℂ) < ρ := by
  have hc : t ∈ closure (Ioo p q) := by rwa [closure_Ioo hpq.ne]
  obtain ⟨t', ht', hdist⟩ := Metric.mem_closure_iff.mp hc ρ hρ
  refine ⟨t', ht', ?_⟩
  rw [dist_comm, dist_eq_norm, ← ofReal_sub, norm_real, ← dist_eq_norm]
  exact hdist

/-- Points near a chord on the same side of the line can be connected around the chord when the
arc remains on the opposite side in their neighborhoods. -/
theorem mem_connectedComponentIn_union_realIcc {A : Set ℂ} (hA : IsClosed A)
    {p q s t r R c : ℝ} (hpq : p < q) (hs : s ∈ Icc p q) (ht : t ∈ Icc p q)
    (hAd : Disjoint A (ofReal '' Ioo p q))
    (hsA : ∀ w ∈ ball (s : ℂ) r, w ∈ A → c * w.im ≤ 0)
    (htA : ∀ w ∈ ball (t : ℂ) R, w ∈ A → c * w.im ≤ 0)
    {x y : ℂ} (hx : x ∈ ball (s : ℂ) r) (hy : y ∈ ball (t : ℂ) R)
    (hx' : 0 < c * x.im) (hy' : 0 < c * y.im) :
    y ∈ connectedComponentIn (A ∪ ofReal '' Icc p q)ᶜ x := by
  let C := A ∪ ofReal '' Icc p q
  have hsC (w : ℂ) (hw : w ∈ ball (s : ℂ) r) (hwC : w ∈ C) : c * w.im ≤ 0 := by
    rcases hwC with hwA | ⟨v, hv, rfl⟩
    · exact hsA w hw hwA
    · simp only [ofReal_im, mul_zero, le_refl]
  have htC (w : ℂ) (hw : w ∈ ball (t : ℂ) R) (hwC : w ∈ C) : c * w.im ≤ 0 := by
    rcases hwC with hwA | ⟨v, hv, rfl⟩
    · exact htA w hw hwA
    · simp only [ofReal_im, mul_zero, le_refl]
  have hr := pos_of_mem_ball hx
  have hR := pos_of_mem_ball hy
  obtain ⟨s', hs', hs'I⟩ := exists_Ioo_mem_ball_of_mem_Icc hpq hs (half_pos hr)
  obtain ⟨t', ht', ht'I⟩ := exists_Ioo_mem_ball_of_mem_Icc hpq ht (half_pos hR)
  have hc : c ≠ 0 := fun hc ↦ by simp only [hc, zero_mul, lt_self_iff_false] at hx'
  obtain ⟨k, hk, hkle, hjoin⟩ := exists_shifted_uIcc_join hA hAd hs' ht' hc
    (lt_min (half_pos hr) (half_pos hR))
  let u : ℂ := (s' : ℂ) + k • I
  let v : ℂ := (t' : ℂ) + k • I
  have hu : u ∈ ball (s : ℂ) r := by
    rw [mem_ball]
    refine (dist_triangle u (s' : ℂ) s).trans_lt ?_
    rw [dist_add_real_smul_I]
    linarith [hkle.trans_le (min_le_left (r / 2) (R / 2))]
  have hv : v ∈ ball (t : ℂ) R := by
    rw [mem_ball]
    refine (dist_triangle v (t' : ℂ) t).trans_lt ?_
    rw [dist_add_real_smul_I]
    linarith [hkle.trans_le (min_le_right (r / 2) (R / 2))]
  have hu' : 0 < c * u.im := by rwa [im_ofReal_add_real_smul_I]
  have hv' : 0 < c * v.im := by rwa [im_ofReal_add_real_smul_I]
  have hxu := mem_connectedComponentIn_of_im_mul_pos hsC hx hu hx' hu'
  have hvy := mem_connectedComponentIn_of_im_mul_pos htC hv hy hv' hy'
  exact connectedComponentIn_eq hxu ▸ connectedComponentIn_eq hjoin ▸ hvy


/-- Near an interior chord point away from the arc, the union agrees with the horizontal line. -/
private theorem exists_ball_union_realIcc_eq_line {A : Set ℂ} (hA : IsClosed A)
    {p q m : ℝ} (hm : m ∈ Ioo p q) (hmA : (m : ℂ) ∉ A) :
    ∃ r > 0, ball (m : ℂ) r ⊆ Aᶜ ∧
      ∀ z ∈ ball (m : ℂ) r, z ∈ A ∪ ofReal '' Icc p q ↔ z.im = 0 := by
  obtain ⟨ρ, hρ, hρA⟩ := Metric.mem_nhds_iff.mp (hA.isOpen_compl.mem_nhds hmA)
  let r := min ρ (min (m - p) (q - m))
  have hr : 0 < r := lt_min hρ (lt_min (sub_pos.mpr hm.1) (sub_pos.mpr hm.2))
  have hrA : ball (m : ℂ) r ⊆ Aᶜ := (ball_subset_ball (min_le_left _ _)).trans hρA
  refine ⟨r, hr, hrA, fun z hz ↦ ?_⟩
  constructor
  · rintro (hzA | ⟨x, hx, rfl⟩)
    · exact (hrA hz hzA).elim
    · exact ofReal_im x
  · intro him
    have hzre : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa only [ofReal_im] using him)
    have hdist : ‖z - (m : ℂ)‖ < r := by
      simpa only [mem_ball, dist_eq_norm] using hz
    have habs : |z.re - m| < r := by
      have h := abs_re_le_norm (z - (m : ℂ))
      rw [sub_re, ofReal_re] at h
      exact h.trans_lt hdist
    have hleft := habs.trans_le ((min_le_right ρ _).trans (min_le_left (m - p) (q - m)))
    have hright := habs.trans_le ((min_le_right ρ _).trans (min_le_right (m - p) (q - m)))
    exact Or.inr ⟨z.re, ⟨by linarith [(abs_lt.mp hleft).1],
      by linarith [(abs_lt.mp hright).2]⟩, hzre.symm⟩

/-- The opposite sides of a chord belong to different complementary components of its
Jordan curve, including neighborhoods at the endpoints where the arc stays on the other side. -/
theorem notMem_connectedComponentIn_union_realIcc {A : Set ℂ} (hA : IsClosed A)
    {p q s t r R : ℝ} (hpq : p < q) (hs : s ∈ Icc p q) (ht : t ∈ Icc p q)
    (hAd : Disjoint A (ofReal '' Ioo p q)) (hJ : TauCeti.IsJordanCurve (A ∪ ofReal '' Icc p q))
    (hsA : ∀ w ∈ ball (s : ℂ) r, w ∈ A → w.im ≤ 0)
    (htA : ∀ w ∈ ball (t : ℂ) R, w ∈ A → 0 ≤ w.im)
    {x y : ℂ} (hx : x ∈ ball (s : ℂ) r) (hy : y ∈ ball (t : ℂ) R)
    (hx' : 0 < x.im) (hy' : y.im < 0) :
    y ∉ connectedComponentIn (A ∪ ofReal '' Icc p q)ᶜ x := by
  let m := (p + q) / 2
  have hm : m ∈ Ioo p q := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hmA : (m : ℂ) ∉ A := fun h ↦
    disjoint_left.mp hAd h (mem_image_of_mem _ hm)
  obtain ⟨ρ, hρ, hρA, hline⟩ := exists_ball_union_realIcc_eq_line hA hm hmA
  let u := (m : ℂ) + (ρ / 2) • I
  let v := (m : ℂ) + (-(ρ / 2)) • I
  have hu : u ∈ ball (m : ℂ) ρ := by
    rw [mem_ball, dist_add_real_smul_I, abs_of_pos (half_pos hρ)]
    exact half_lt_self hρ
  have hv : v ∈ ball (m : ℂ) ρ := by
    rw [mem_ball, dist_add_real_smul_I, abs_neg, abs_of_pos (half_pos hρ)]
    exact half_lt_self hρ
  have hu' : 0 < u.im := by
    rw [im_ofReal_add_real_smul_I]
    exact half_pos hρ
  have hv' : v.im < 0 := by
    rw [im_ofReal_add_real_smul_I]
    exact neg_lt_zero.mpr (half_pos hρ)
  have huJ : u ∈ connectedComponentIn (A ∪ ofReal '' Icc p q)ᶜ x :=
    mem_connectedComponentIn_union_realIcc hA hpq hs (Ioo_subset_Icc_self hm) hAd
      (c := 1) (by simpa only [one_mul] using hsA)
      (fun w hw hwA ↦ (hρA hw hwA).elim) hx hu
      (by simpa only [one_mul] using hx') (by simpa only [one_mul] using hu')
  have hvJ : v ∈ connectedComponentIn (A ∪ ofReal '' Icc p q)ᶜ y :=
    mem_connectedComponentIn_union_realIcc hA hpq ht (Ioo_subset_Icc_self hm) hAd
      (c := -1) (by simpa only [neg_one_mul, neg_nonpos] using htA)
      (fun w hw hwA ↦ (hρA hw hwA).elim) hy hv
      (by simpa only [neg_one_mul, neg_pos] using hy')
      (by simpa only [neg_one_mul, neg_pos] using hv')
  have hform (z : ℂ) : ((1 : ℂ) * (z - (m : ℂ))).im = z.im := by
    rw [one_mul, sub_im, ofReal_im, sub_zero]
  have hsep := hJ.notMem_connectedComponentIn_of_locally_eq_line (v := (1 : ℂ))
    (fun z hz ↦ by rw [hform]; exact hline z hz) hu hv
      (hform u ▸ hu') (hform v ▸ hv')
  intro hyJ
  apply hsep
  rw [← connectedComponentIn_eq huJ, connectedComponentIn_eq hyJ]
  exact hvJ

/-- The portion of the horizontal segment to the left of the chord belongs to the component
that lies below the left chord endpoint when the arc leaves it upwards. -/
theorem mem_connectedComponentIn_left_union_realIcc {A : Set ℂ} {p q r : ℝ}
    (hAd : Disjoint A (ofReal '' Ico 0 p))
    (hpA : ∀ w ∈ ball (p : ℂ) r, w ∈ A → 0 ≤ w.im)
    {x : ℂ} (hx : x ∈ ball (p : ℂ) r) (hx' : x.im < 0) {y : ℝ} (hy : y ∈ Ico 0 p) :
    (y : ℂ) ∈ connectedComponentIn (A ∪ ofReal '' Icc p q)ᶜ x := by
  let C := A ∪ ofReal '' Icc p q
  have hleft : ofReal '' Ico 0 p ⊆ Cᶜ := by
    rintro z ⟨z', hz', rfl⟩ (hA | ⟨t, ht, he⟩)
    · exact disjoint_left.mp hAd hA (mem_image_of_mem _ hz')
    · have htz := ofReal_injective he
      exact hz'.2.not_ge (htz ▸ ht.1)
  obtain ⟨y', hy', hnear⟩ := exists_Ioo_mem_ball_of_mem_Icc hy.2
    (right_mem_Icc.mpr hy.2.le) (pos_of_mem_ball hx)
  have hy'I : y' ∈ Ico 0 p := ⟨hy.1.trans hy'.1.le, hy'.2⟩
  have hy'c : (y' : ℂ) ∈ Cᶜ := hleft (mem_image_of_mem _ hy'I)
  have hy'ball : (y' : ℂ) ∈ ball (p : ℂ) r := mem_ball.mpr hnear
  have hseg : segment ℝ x (y' : ℂ) ⊆ Cᶜ := by
    intro z hz
    have hzball := (convex_ball (p : ℂ) r).segment_subset hx hy'ball hz
    rw [segment_eq_image'] at hz
    obtain ⟨k, hk, rfl⟩ := hz
    rcases eq_or_lt_of_le hk.2 with h | h
    · simpa only [h, one_smul, add_sub_cancel] using hy'c
    · have him : (x + k • ((y' : ℂ) - x)).im < 0 := by
        simp only [add_im, smul_im, sub_im, ofReal_im, zero_sub, smul_eq_mul]
        nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr h) hx']
      rintro (hzA | ⟨a, ha, heq⟩)
      · exact him.not_ge (hpA _ hzball hzA)
      · have he := congrArg Complex.im heq
        simp only [ofReal_im] at he
        exact him.ne' he
  have hpath : (y' : ℂ) ∈ connectedComponentIn Cᶜ x :=
    (convex_segment (𝕜 := ℝ) x (y' : ℂ)).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ x (y' : ℂ)) hseg (right_mem_segment ℝ x (y' : ℂ))
  rw [connectedComponentIn_eq hpath]
  exact (isPreconnected_Ico.image _ continuous_ofReal.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ hy'I) hleft (mem_image_of_mem _ hy)

end CKMA
