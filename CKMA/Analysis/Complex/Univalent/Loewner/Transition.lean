/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import CKMA.Analysis.Complex.Univalent.Koebe
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Transition maps of radial Loewner chains

Schwarz’s lemma estimates the transition maps. Koebe distortion then gives local
Lipschitz bounds in time uniformly on compact subdisks.

Source: GAPS 43.21.
-/

public noncomputable section

namespace CKMA
open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate NNReal

local notation "D" => complexUnitDisk

/-- A radial Loewner chain: univalent nested images with the exponential derivative
normalization `f'(0, t) = eᵗ`. These conditions give a common time Lipschitz constant on
each compact time interval, uniformly on compact subdisks. -/
@[expose]
def IsRadialLoewnerChain (f : ℝ → ℂ → ℂ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → DifferentiableOn ℂ (f t) complexUnitDisk ∧
    Set.InjOn (f t) complexUnitDisk ∧ f t 0 = 0 ∧ deriv (f t) 0 = Real.exp t) ∧
  (∀ s t : ℝ, 0 ≤ s → s ≤ t → f s '' complexUnitDisk ⊆ f t '' complexUnitDisk)

/-- A radial Loewner chain is a nested family of normalized univalent maps of the disk. -/
theorem isRadialLoewnerChain_iff {f : ℝ → ℂ → ℂ} : IsRadialLoewnerChain f ↔
    (∀ t : ℝ, 0 ≤ t → DifferentiableOn ℂ (f t) complexUnitDisk ∧
      Set.InjOn (f t) complexUnitDisk ∧ f t 0 = 0 ∧ deriv (f t) 0 = Real.exp t) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → f s '' complexUnitDisk ⊆ f t '' complexUnitDisk) :=
  Iff.rfl

/-- The transition from an earlier image of a radial chain to a later disk parametrization. -/
@[expose]
def loewnerTransition (f : ℝ → ℂ → ℂ) (s t : ℝ) : ℂ → ℂ :=
  invFunOn (f t) D ∘ f s

/-- The transition is the earlier map composed with the inverse of the later map. -/
theorem loewnerTransition_def (f : ℝ → ℂ → ℂ) (s t : ℝ) :
    loewnerTransition f s t = invFunOn (f t) D ∘ f s :=
  rfl

private theorem zero_mem_disk : (0 : ℂ) ∈ D := mem_ball_self zero_lt_one

/-- A chain transition is a holomorphic disk self-map with its normalized derivative. -/
theorem loewnerTransition_properties {f : ℝ → ℂ → ℂ} (hf : IsRadialLoewnerChain f)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    DifferentiableOn ℂ (loewnerTransition f s t) D ∧ MapsTo (loewnerTransition f s t) D D ∧
    (∀ z ∈ D, f t (loewnerTransition f s t z) = f s z) ∧
    loewnerTransition f s t 0 = 0 ∧ deriv (loewnerTransition f s t) 0 = (Real.exp (s - t) : ℂ) := by
  let φ := loewnerTransition f s t
  have ht := hs.trans hst
  obtain ⟨hsd, _, hs0, hs'⟩ := hf.1 s hs
  obtain ⟨htd, hti, ht0, ht'⟩ := hf.1 t ht
  have himg : MapsTo (f s) D (f t '' D) := fun z hz ↦ hf.2 s t hs hst ⟨z, hz, rfl⟩
  have hright := (surjOn_image (f t) D).rightInvOn_invFunOn
  have hφm : MapsTo φ D D := (surjOn_image (f t) D).mapsTo_invFunOn.comp himg
  have hφd : DifferentiableOn ℂ φ D := (htd.invFunOn isOpen_ball hti).comp hsd himg
  have he (z : ℂ) (hz : z ∈ D) : f t (φ z) = f s z := hright (himg hz)
  have hφ0 : φ 0 = 0 := hti (hφm zero_mem_disk) zero_mem_disk ((he _ zero_mem_disk).trans
    (hs0.trans ht0.symm))
  refine ⟨hφd, hφm, he, hφ0, ?_⟩
  have hd := ((htd.differentiableAt (isOpen_ball.mem_nhds (hφm zero_mem_disk))).hasDerivAt).comp
    0 (hφd.differentiableAt (isOpen_ball.mem_nhds zero_mem_disk)).hasDerivAt
  have hh : HasDerivAt (f s) (deriv (f t) 0 * deriv φ 0) 0 := by
    rw [hφ0] at hd
    exact hd.congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds zero_mem_disk)
      fun z hz ↦ (he z hz).symm)
  rw [hh.deriv, ht'] at hs'
  change deriv φ 0 = _
  rw [Real.exp_sub, Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero t)),
    mul_comm, hs']

/-- Schwarz's lemma restricts each transition to every disk centered at the origin. -/
theorem norm_loewnerTransition_le {f : ℝ → ℂ → ℂ} (hf : IsRadialLoewnerChain f)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {z : ℂ} (hz : z ∈ D) :
    ‖loewnerTransition f s t z‖ ≤ ‖z‖ := by
  obtain ⟨hd, hm, _, h0, _⟩ := loewnerTransition_properties hf hs hst
  exact Complex.norm_le_norm_of_mapsTo_ball hd
    (fun z hz ↦ ball_subset_closedBall (hm hz)) h0 (mem_ball_zero_iff.1 hz)

/-- A disk self-map whose value at zero is a positive real number close to one stays close to
one throughout each smaller disk. -/
private theorem norm_sub_one_le_of_norm_le_one {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F D) (hm : ∀ z ∈ D, ‖F z‖ ≤ 1) {a : ℝ}
    (ha₀ : 0 ≤ a) (ha : a < 1) (h0 : F 0 = a) {z : ℂ} {r : ℝ}
    (hz : ‖z‖ ≤ r) (hr : r < 1) :
    ‖F z - 1‖ ≤ (1 + r) / (1 - r) * (1 - a) := by
  have haz : ‖(a : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ha₀]; exact ha
  have hzD : z ∈ D := mem_ball_zero_iff.2 (hz.trans_lt hr)
  let W := TauCeti.blaschkeFactor (a : ℂ) ∘ F
  have hwD : MapsTo F D (closedBall 0 1) := fun z hz ↦ mem_closedBall_zero_iff.2 (hm z hz)
  have hWd := (TauCeti.analyticOnNhd_blaschkeFactor (a : ℂ)).differentiableOn.comp hF hwD
  have hWm : MapsTo W D (closedBall 0 1) := fun z hz ↦
    mem_closedBall_zero_iff.2 (TauCeti.norm_blaschkeFactor_le_one haz.le (hm z hz))
  have hW0 : W 0 = 0 := by
    rw [show W 0 = TauCeti.blaschkeFactor (a : ℂ) (F 0) from rfl, h0,
      TauCeti.blaschkeFactor_of_norm_lt_one haz, sub_self, zero_div]
  have hS := (Complex.norm_le_norm_of_mapsTo_ball hWd hWm hW0
    (mem_ball_zero_iff.1 hzD)).trans hz
  change ‖TauCeti.blaschkeFactor (a : ℂ) (F z)‖ ≤ r at hS
  have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hm z hzD) haz
  rw [TauCeti.blaschkeFactor_of_norm_lt_one haz, norm_div, div_le_iff₀] at hS
  swap
  · exact norm_pos_iff.2 hden
  have hW : ‖1 - conj (a : ℂ) * F z‖ ≤ (1 - a) + a * ‖F z - 1‖ := by
    rw [Complex.conj_ofReal, show (1 : ℂ) - (a : ℂ) * F z =
      ((1 : ℂ) - a) - (a : ℂ) * (F z - 1) by ring]
    have h := norm_sub_le ((1 : ℂ) - a) ((a : ℂ) * (F z - 1))
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg ha₀, Real.norm_of_nonneg (sub_nonneg.mpr ha.le)] at h
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using h
  have h2 := hS.trans (mul_le_mul_of_nonneg_left hW ((norm_nonneg _).trans hz))
  have h3 := norm_add_le (F z - (a : ℂ)) ((a : ℂ) - 1)
  rw [sub_add_sub_cancel, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr ha.le)] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hr)]
  have h4 : r * a * ‖F z - 1‖ ≤ r * ‖F z - 1‖ :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ((norm_nonneg _).trans hz) ha.le)
      (norm_nonneg _)
  rw [Complex.ofReal_one] at h3
  nlinarith only [h2, h3, h4]

/-- The displacement of a transition is controlled by the time increment, uniformly on
every smaller disk. -/
theorem norm_loewnerTransition_sub_le {f : ℝ → ℂ → ℂ} (hf : IsRadialLoewnerChain f)
    {s t r : ℝ} (hs : 0 ≤ s) (hst : s < t) (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖loewnerTransition f s t z - z‖ ≤ (1 + r) / (1 - r) * (t - s) := by
  obtain ⟨hd, hm, _, h0, h'⟩ := loewnerTransition_properties hf hs hst.le
  let φ := loewnerTransition f s t
  let F := dslope φ 0
  have hF : DifferentiableOn ℂ F D :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds zero_mem_disk)).2 hd
  have hFm : ∀ z ∈ D, ‖F z‖ ≤ 1 := by
    intro w hw
    have hmap : MapsTo φ D (closedBall (φ 0) 1) := by
      rw [show φ 0 = 0 from h0]
      exact fun z hz ↦ ball_subset_closedBall (hm hz)
    simpa only [div_one] using Complex.norm_dslope_le_div_of_mapsTo_ball hd hmap hw
  have hF0 : F 0 = (Real.exp (s - t) : ℂ) := by simpa [F, φ] using h'
  have hex : Real.exp (s - t) < 1 := Real.exp_lt_one_iff.2 (sub_neg.2 hst)
  have hest := norm_sub_one_le_of_norm_le_one hF hFm (Real.exp_pos _).le hex hF0 hz hr
  have htime : 1 - Real.exp (s - t) ≤ t - s := by linarith [Real.add_one_le_exp (s - t)]
  have hscale : 0 ≤ (1 + r) / (1 - r) := by
    have := (norm_nonneg z).trans hz
    positivity
  have hφ : φ z - z = z * (F z - 1) := by
    by_cases hz0 : z = 0
    · simp [hz0, φ, h0]
    · rw [show F z = dslope φ 0 z from rfl, dslope_of_ne _ hz0, slope_def_module, sub_zero,
        show φ 0 = 0 from h0, sub_zero, smul_eq_mul, mul_sub, mul_one, ← mul_assoc,
        mul_inv_cancel₀ hz0, one_mul]
  change ‖φ z - z‖ ≤ _
  rw [hφ, norm_mul]
  exact ((mul_le_of_le_one_left (norm_nonneg _) (hz.trans hr.le)).trans hest).trans
    (mul_le_mul_of_nonneg_left htime hscale)

end CKMA

namespace CKMA
open Complex Filter Function MeasureTheory Metric Set Topology
open scoped NNReal

local notation "D" => complexUnitDisk

/-- Koebe distortion bounds the derivatives of a radial chain uniformly on compact time
intervals and smaller disks. -/
private theorem norm_deriv_radialLoewnerChain_le {f : ℝ → ℂ → ℂ} (hf : IsRadialLoewnerChain f)
    {t M r : ℝ} (ht : t ∈ Icc 0 M) (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖deriv (f t) z‖ ≤ Real.exp M * ((1 + r) / (1 - r) ^ 3) := by
  obtain ⟨hd, hi, _, h1⟩ := hf.1 t ht.1
  let c : ℂ := Real.exp t
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_ne_zero t)
  let g : ℂ → ℂ := fun z ↦ f t z / c
  have hgd : DifferentiableOn ℂ g D := hd.div_const c
  have hgi : InjOn g D := fun x hx y hy he ↦ hi hx hy ((div_left_inj₀ hc).mp he)
  have he (w : ℂ) (hw : w ∈ D) : deriv g w = deriv (f t) w / c :=
    (((hd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).div_const c).deriv
  have hg1 : deriv g 0 = 1 := by rw [he 0 (mem_ball_self zero_lt_one), h1, div_self hc]
  have hzD : z ∈ D := mem_ball_zero_iff.2 (hz.trans_lt hr)
  have hdist := (distortion_le_of_class_S hgd hgi hg1 hzD).2
  rw [he z hzD, norm_div, show ‖c‖ = Real.exp t by simp [c]] at hdist
  have hA : (1 + ‖z‖) / (1 - ‖z‖) ^ 3 ≤ (1 + r) / (1 - r) ^ 3 := by
    apply div_le_div₀ (add_nonneg zero_le_one ((norm_nonneg _).trans hz)) (add_le_add_right hz 1)
      (pow_pos (sub_pos.mpr hr) _)
    exact pow_le_pow_left₀ (sub_nonneg.mpr hr.le) (sub_le_sub_left hz 1) 3
  have hnon : 0 ≤ (1 + r) / (1 - r) ^ 3 := by
    have := (norm_nonneg z).trans hz
    positivity
  calc
    _ ≤ (1 + ‖z‖) / (1 - ‖z‖) ^ 3 * Real.exp t := (div_le_iff₀ (Real.exp_pos _)).1 hdist
    _ ≤ (1 + r) / (1 - r) ^ 3 * Real.exp M :=
      mul_le_mul hA (Real.exp_le_exp.2 ht.2) (Real.exp_nonneg _) hnon
    _ = _ := mul_comm _ _

/-- The transition estimate and distortion imply a common Lipschitz constant in time
on every smaller disk and compact nonnegative time interval. -/
theorem exists_lipschitzOnWith_radialLoewnerChain {f : ℝ → ℂ → ℂ} (hf : IsRadialLoewnerChain f)
    (M : ℝ) {r : ℝ} (hr : r < 1) :
    ∃ C : ℝ≥0, ∀ z ∈ closedBall (0 : ℂ) r, LipschitzOnWith C (fun t ↦ f t z) (Icc 0 M) := by
  by_cases hr0 : 0 ≤ r
  · let A : ℝ := Real.exp M * ((1 + r) / (1 - r) ^ 3)
    let B : ℝ := (1 + r) / (1 - r)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hB : 0 ≤ B := by dsimp [B]; positivity
    let C : ℝ≥0 := ⟨A * B, mul_nonneg hA hB⟩
    refine ⟨C, fun z hz ↦ lipschitzOnWith_iff_dist_le_mul.2 ?_⟩
    have hle (s t : ℝ) (hs : s ∈ Icc 0 M) (ht : t ∈ Icc 0 M) (hst : s ≤ t) :
        dist (f s z) (f t z) ≤ (A * B) * dist s t := by
      rcases hst.eq_or_lt with rfl | hst
      · simp
      obtain ⟨_, _, he, _, _⟩ := loewnerTransition_properties hf hs.1 hst.le
      have hzD : z ∈ D := closedBall_subset_ball hr hz
      have hy : loewnerTransition f s t z ∈ closedBall (0 : ℂ) r :=
        mem_closedBall_zero_iff.2 ((norm_loewnerTransition_le hf hs.1 hst.le hzD).trans
          (mem_closedBall_zero_iff.1 hz))
      have hderiv (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) r) : ‖deriv (f t) w‖ ≤ A :=
        norm_deriv_radialLoewnerChain_le hf ht hr (mem_closedBall_zero_iff.1 hw)
      have hd := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun w hw ↦ (hf.1 t ht.1).1.differentiableAt
          (isOpen_ball.mem_nhds (closedBall_subset_ball hr hw))) hderiv
        (convex_closedBall (0 : ℂ) r) hz hy
      rw [← he z hzD, dist_eq_norm, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst.le), neg_sub]
      exact hd.trans ((mul_le_mul_of_nonneg_left
        (norm_loewnerTransition_sub_le hf hs.1 hst hr (mem_closedBall_zero_iff.1 hz)) hA).trans_eq
        (mul_assoc A B (t - s)).symm)
    intro s hs t ht
    rcases le_total s t with hst | hts
    · exact hle s t hs ht hst
    · rw [dist_comm (f s z), dist_comm s]
      exact hle t s ht hs hts
  · refine ⟨0, fun z hz ↦ ?_⟩
    exact (hr0 ((norm_nonneg _).trans (mem_closedBall_zero_iff.1 hz))).elim

/-- A fixed interior evaluation of a radial chain is differentiable at almost every
positive time. -/
theorem ae_differentiableAt_radialLoewnerChain {f : ℝ → ℂ → ℂ} (hf : IsRadialLoewnerChain f)
    {z : ℂ} (hz : z ∈ D) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), DifferentiableAt ℝ (fun s ↦ f s z) t := by
  have h (n : ℕ) : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) (n : ℝ) →
      DifferentiableAt ℝ (fun s ↦ f s z) t := by
    obtain ⟨C, hC⟩ := exists_lipschitzOnWith_radialLoewnerChain hf (n : ℝ) (mem_ball_zero_iff.1 hz)
    filter_upwards [(hC z (mem_closedBall_zero_iff.2 le_rfl)).ae_differentiableWithinAt_of_mem_real]
      with t ht ht'
    exact (ht (Ioo_subset_Icc_self ht')).differentiableAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht') Ioo_subset_Icc_self)
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.2 h] with t ht ht'
  obtain ⟨n, hn⟩ := exists_nat_gt t
  exact ht n ⟨ht', hn⟩

end CKMA
