/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import TauCeti.Topology.FilledHull

import CKMA.Analysis.Complex.PlaneApproximation.Picard
import CKMA.Dynamics.Complex.EscapingSet.Hull
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Order.Filter.AtTopBot.Archimedean
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Filled hull growth of transcendental entire maps

The omitted-pair estimate forces a large circle into the image of every sufficiently
large disk. This is the circle-covering step in Domínguez’s proof of the existence of
escaping points, as presented in The Escaping Set in Transcendental Dynamics, Sect. 4.4.
https://doi.org/10.1365/s13291-025-00300-1

Source: GAPS 46.58.
-/

public noncomputable section

namespace CKMA
open Bornology Complex Filter Function Metric Set Topology
open TauCeti
open scoped Polynomial

private def escapingTestScale : ℝ := (2000000 : ℝ)⁻¹

private theorem escapingTestScale_pos : 0 < escapingTestScale := by
  norm_num [escapingTestScale]

/-- If two concentric circles are both missed in at least one point, an estimate for maps
omitting zero and one bounds the original function on a smaller disk. -/
private theorem norm_sub_le_of_missing_two_spheres {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) {a b : ℂ}
    (ha : ‖a - f 0‖ = 3 * q) (hb : ‖b - f 0‖ = 6 * q)
    (ham : a ∉ f '' ball (0 : ℂ) r) (hbm : b ∉ f '' ball (0 : ℂ) r)
    {z : ℂ} (hz : ‖z‖ ≤ escapingTestScale * r) : ‖f z - f 0‖ ≤ 30 * q := by
  let c : ℝ := escapingTestScale * r
  have hc : 0 < c := mul_pos escapingTestScale_pos hr
  have hba : 3 * q ≤ ‖b - a‖ := by
    have H := norm_sub_norm_le (b - f 0) (a - f 0)
    rw [hb, ha, sub_sub_sub_cancel_right] at H
    linarith
  have hba' : 0 < ‖b - a‖ := (mul_pos (by norm_num) hq).trans_le hba
  have hba'' := norm_pos_iff.1 hba'
  let g (w : ℂ) := (f ((c : ℂ) * w) - a) / (b - a)
  have hg : Differentiable ℂ g := ((hf.comp (by fun_prop)).sub_const a).div_const _
  have hmask (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1000000) :
      (c : ℂ) * w ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have H := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) hc.le
    have he : c * 1000000 = r / 2 := by dsimp [c, escapingTestScale]; ring
    exact (H.trans_eq he).trans_lt (half_lt_self hr)
  have hg0 (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1000000) : g w ≠ 0 :=
    div_ne_zero (fun he ↦ ham ⟨_, hmask w hw, sub_eq_zero.1 he⟩) hba''
  have hg1 (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1000000) : g w ≠ 1 := by
    intro he
    have H := (div_eq_one_iff_eq hba'').1 he
    exact hbm ⟨_, hmask w hw, by linear_combination H⟩
  have h0 : ‖g 0‖ ≤ 2 := by
    change ‖(f ((c : ℂ) * 0) - a) / (b - a)‖ ≤ _
    rw [mul_zero, norm_div, norm_sub_rev, ha, div_le_iff₀ hba']
    linarith
  let w := z / (c : ℂ)
  have hw : ‖w‖ ≤ 1 := by
    dsimp only [w]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, div_le_one hc]
    exact hz
  have hG := norm_le_three_of_omits_zero_one (fun w _ ↦ hg.analyticAt w) hg0 hg1 h0 hw
  change ‖(f ((c : ℂ) * w) - a) / (b - a)‖ ≤ 3 at hG
  rw [show (c : ℂ) * w = z from mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hc.ne'),
    norm_div, div_le_iff₀ hba'] at hG
  have hupper : ‖b - a‖ ≤ 9 * q := by
    have H := norm_add_le (b - f 0) (f 0 - a)
    rw [sub_add_sub_cancel, norm_sub_rev (f 0) a, hb, ha] at H
    linarith
  have H := norm_add_le (f z - a) (a - f 0)
  rw [sub_add_sub_cancel, ha] at H
  linarith

private theorem exists_iteratedDeriv_ne_zero_of_not_polynomial {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hn : ∀ p : ℂ[X], f ≠ fun z ↦ p.eval z) :
    ∃ n : ℕ, 2 ≤ n ∧ iteratedDeriv n f 0 ≠ 0 := by
  by_contra! h
  apply hn (Polynomial.C (f 0) + Polynomial.C (deriv f 0) * Polynomial.X)
  ext z
  have hz : z ∈ ball (0 : ℂ) (‖z‖ + 1) := mem_ball_zero_iff.2 (by linarith)
  have H := Complex.taylorSeries_eq_on_ball' hz
    (hf.differentiableOn : DifferentiableOn ℂ f (ball 0 (‖z‖ + 1)))
  rw [← H, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp
  intro n hn
  have hn' : 2 ≤ n := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    omega
  rw [h n hn', mul_zero, zero_mul]

/-- An entire function with a nonzero Taylor coefficient of order at least two exceeds
a linear bound on every sufficiently large circle. -/
private theorem exists_large_norm_on_scaled_sphere {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ∀ p : ℂ[X], f ≠ fun z ↦ p.eval z) {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) :
    ∃ R : ℝ, 0 < R ∧ ‖f 0‖ ≤ R ∧ ∀ r ≥ R,
      ∃ z ∈ sphere (0 : ℂ) (s * r), C * r < ‖f z‖ := by
  obtain ⟨n, hn₂, hnz⟩ := exists_iteratedDeriv_ne_zero_of_not_polynomial hf hn
  let A : ℝ := ‖iteratedDeriv n f 0‖ * s ^ n
  let B : ℝ := (n.factorial : ℝ) * C
  have hA : 0 < A := mul_pos (norm_pos_iff.2 hnz) (pow_pos hs _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let R := ‖f 0‖ + B / A + 1
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R, hR, by dsimp [R]; linarith [div_nonneg hB hA.le], fun r hr ↦ ?_⟩
  by_contra! hb
  have hr₀ := hR.trans_le hr
  have hr₁ : 1 ≤ r := by dsimp [R] at hr; linarith [norm_nonneg (f 0), div_nonneg hB hA.le]
  have H := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (mul_pos hs hr₀) hf.diffContOnCl hb
  have H₁ := (le_div_iff₀ (pow_pos (mul_pos hs hr₀) _)).1 H
  have H₂ : A * r ^ n ≤ B * r := by
    rw [mul_pow] at H₁
    dsimp only [A, B]
    linarith
  have H₃ : A * r ^ 2 ≤ B * r :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr₁ hn₂) hA.le).trans H₂
  have H₄ : A * r ≤ B := by
    apply (mul_le_mul_iff_of_pos_right hr₀).1
    rw [mul_assoc, ← pow_two]
    exact H₃
  have Hr : B / A < r := by dsimp [R] at hr; linarith [norm_nonneg (f 0)]
  have Hb := (div_lt_iff₀ hA).1 Hr
  linarith

/-- A sufficiently large value in the smaller disk forces one of the two test circles
to be covered by the image. -/
private theorem closedBall_subset_filledHull_image_of_large_norm {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (hcenter : ‖f 0‖ ≤ q) {z : ℂ} (hz : ‖z‖ ≤ escapingTestScale * r)
    (hbig : 30 * q + ‖f 0‖ < ‖f z‖) :
    closedBall (0 : ℂ) (2 * q) ⊆ filledHull (f '' closedBall (0 : ℂ) r) := by
  have hcover : sphere (f 0) (3 * q) ⊆ f '' ball (0 : ℂ) r ∨
      sphere (f 0) (6 * q) ⊆ f '' ball (0 : ℂ) r := by
    by_contra! h
    obtain ⟨a, ha, ham⟩ := not_subset.mp h.1
    obtain ⟨b, hb, hbm⟩ := not_subset.mp h.2
    have H := norm_sub_le_of_missing_two_spheres hf hr hq
      (mem_sphere_iff_norm.1 ha) (mem_sphere_iff_norm.1 hb) ham hbm hz
    have hnorm := norm_sub_norm_le (f z) (f 0)
    linarith
  have hball : closedBall (0 : ℂ) (2 * q) ⊆ closedBall (f 0) (3 * q) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    have htz := norm_sub_le z (f 0)
    linarith [mem_closedBall_zero_iff.1 hz]
  rcases hcover with h | h
  · rw [← filledHull_sphere _ (by positivity : 0 ≤ 3 * q)] at hball
    exact hball.trans (filledHull_mono (h.trans (image_mono ball_subset_closedBall)))
  · have hball' := hball.trans (closedBall_subset_closedBall (by linarith : 3 * q ≤ 6 * q))
    rw [← filledHull_sphere _ (by positivity : 0 ≤ 6 * q)] at hball'
    exact hball'.trans (filledHull_mono (h.trans (image_mono ball_subset_closedBall)))

/-- At every large radius, the filled hull of the image contains the disk of twice
that radius. -/
theorem exists_filledHull_image_closedBall_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ∀ p : ℂ[X], f ≠ fun z ↦ p.eval z) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R, closedBall (0 : ℂ) (2 * r) ⊆ filledHull
      (f '' closedBall (0 : ℂ) r) := by
  obtain ⟨R, hR, h0, hlarge⟩ := exists_large_norm_on_scaled_sphere hf hn escapingTestScale_pos
    (by norm_num : (0 : ℝ) ≤ 31)
  refine ⟨R, hR, fun r hr ↦ ?_⟩
  obtain ⟨z, hz, hbig⟩ := hlarge r hr
  have hr₀ := hR.trans_le hr
  exact closedBall_subset_filledHull_image_of_large_norm hf hr₀ hr₀ (h0.trans hr)
    (mem_sphere_zero_iff_norm.1 hz).le (by linarith [h0.trans hr])

end CKMA

namespace CKMA
open Complex Filter Function Metric Set Topology
open TauCeti
open scoped Polynomial

private def fastEscapingScale : ℝ := (10000000000000000 : ℝ)⁻¹

private theorem fastEscapingScale_pos : 0 < fastEscapingScale := by norm_num [fastEscapingScale]

private theorem fastEscapingScale_le_test : fastEscapingScale ≤ escapingTestScale := by
  norm_num [fastEscapingScale, escapingTestScale]

/-- The maximum of the norm on a closed disk. -/
private def diskMaximum (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup ((fun z ↦ ‖f z‖) '' closedBall (0 : ℂ) r)

private theorem norm_le_diskMaximum {f : ℂ → ℂ} (hf : Continuous f) {r : ℝ} {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) r) : ‖f z‖ ≤ diskMaximum f r :=
  le_csSup ((isCompact_closedBall (0 : ℂ) r).image hf.norm).bddAbove ⟨z, hz, rfl⟩

private theorem exists_norm_eq_diskMaximum {f : ℂ → ℂ} (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r) :
    ∃ z ∈ closedBall (0 : ℂ) r, ‖f z‖ = diskMaximum f r := by
  obtain ⟨z, hz, hm⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr⟩ hf.norm.continuousOn
  refine ⟨z, hz, le_antisymm (norm_le_diskMaximum hf hz) ?_⟩
  unfold diskMaximum
  apply csSup_le (show ((fun w ↦ ‖f w‖) '' closedBall (0 : ℂ) r).Nonempty from
    ⟨_, ⟨z, hz, rfl⟩⟩)
  rintro _ ⟨w, hw, rfl⟩
  exact hm hw

/-- An entire function is its affine Taylor polynomial plus a double zero times an entire
function. -/
private theorem exists_eq_affine_add_sq_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = f 0 + deriv f 0 * z + z ^ 2 * g z := by
  let g := dslope (dslope f 0) 0
  have hd {h : ℂ → ℂ} (hh : Differentiable ℂ h) : Differentiable ℂ (dslope h 0) :=
    differentiableOn_univ.1 ((differentiableOn_dslope (by simp : (univ : Set ℂ) ∈ 𝓝 0)).2
      hh.differentiableOn)
  refine ⟨g, hd (hd hf), fun z ↦ ?_⟩
  have h₁ := sub_smul_dslope f 0 z
  have h₂ := sub_smul_dslope (dslope f 0) 0 z
  simp only [sub_zero, smul_eq_mul] at h₁ h₂
  rw [dslope_same] at h₂
  change z * g z = _ at h₂
  linear_combination -h₁ - z * h₂

/-- The part above the affine Taylor polynomial gives a quadratic comparison between
maximum moduli at two radii. -/
private theorem diskMaximum_le_scaled_add_affine {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s r C : ℝ} (hs : 1 ≤ s) (hsr : s ≤ r)
    (hC : ‖f 0‖ + ‖deriv f 0‖ ≤ C) :
    diskMaximum f s ≤ C * s + (s / r) ^ 2 * (diskMaximum f r + C * r) := by
  obtain ⟨g, hg, he⟩ := exists_eq_affine_add_sq_mul hf
  have hr : 0 < r := zero_lt_one.trans_le (hs.trans hsr)
  have hc : 0 ≤ C := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hC
  have hA (w : ℂ) (u : ℝ) (hu : 1 ≤ u) (hw : ‖w‖ ≤ u) :
      ‖f 0 + deriv f 0 * w‖ ≤ C * u := by
    calc
      _ ≤ ‖f 0‖ + ‖deriv f 0‖ * ‖w‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ (‖f 0‖ + ‖deriv f 0‖) * u := by
        rw [add_mul]
        exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) hu)
          (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (zero_le_one.trans hu)
  have hgB {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) r) :
      ‖g w‖ ≤ (diskMaximum f r + C * r) / r ^ 2 := by
    rw [← closure_ball _ hr.ne'] at hw
    apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hg.diffContOnCl ?_ hw
    intro w hw
    have hwr : ‖w‖ = r := mem_sphere_zero_iff_norm.1 (frontier_ball_subset_sphere hw)
    have hM := norm_le_diskMaximum hf.continuous (mem_closedBall_zero_iff.2 hwr.le)
    apply (le_div_iff₀ (pow_pos hr _)).2
    have h := norm_sub_le (f w) (f 0 + deriv f 0 * w)
    have hEq : f w - (f 0 + deriv f 0 * w) = w ^ 2 * g w := by rw [he w]; ring
    rw [hEq, norm_mul, norm_pow, hwr, mul_comm] at h
    exact h.trans (add_le_add hM (hA w r (hs.trans hsr) hwr.le))
  obtain ⟨z, hz, heq⟩ := exists_norm_eq_diskMaximum hf.continuous (zero_le_one.trans hs)
  have hzn := mem_closedBall_zero_iff.1 hz
  have hgr := hgB (closedBall_subset_closedBall hsr hz)
  have hnum : 0 ≤ diskMaximum f r + C * r := by
    have hM0 : 0 ≤ diskMaximum f r := (norm_nonneg _).trans
      (norm_le_diskMaximum hf.continuous (mem_closedBall_self hr.le))
    positivity
  calc
    _ = ‖f z‖ := heq.symm
    _ ≤ ‖f 0 + deriv f 0 * z‖ + ‖z‖ ^ 2 * ‖g z‖ := by
      have H := norm_add_le (f 0 + deriv f 0 * z) (z ^ 2 * g z)
      rw [← he z, norm_mul, norm_pow] at H
      exact H
    _ ≤ C * s + s ^ 2 * ((diskMaximum f r + C * r) / r ^ 2) :=
      add_le_add (hA z s hs hzn)
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hzn _) hgr (norm_nonneg _) (sq_nonneg _))
    _ = _ := by ring

/-- A comparison on two smaller disks produces radii whose growth also dominates one
application of the map on the smaller of those disks. -/
private theorem exists_filledHull_image_controlled_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ∀ p : ℂ[X], f ≠ fun z ↦ p.eval z) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R,
      let q := diskMaximum f (fastEscapingScale * r) / fastEscapingScale
      r ≤ q ∧ closedBall (0 : ℂ) (2 * q) ⊆ filledHull (f '' closedBall (0 : ℂ) r) := by
  let C := 1 + ‖f 0‖ + ‖deriv f 0‖
  have hC : 1 ≤ C := (le_add_of_nonneg_right (norm_nonneg _)).trans
    (le_add_of_nonneg_right (norm_nonneg _))
  obtain ⟨R, hR, hR0, hbig⟩ := exists_large_norm_on_scaled_sphere hf hn fastEscapingScale_pos
    (show 0 ≤ 2 * C * fastEscapingScale from
      mul_nonneg (mul_nonneg two_pos.le (zero_le_one.trans hC)) fastEscapingScale_pos.le)
  refine ⟨max R (fastEscapingScale⁻¹), hR.trans_le (le_max_left _ _), fun r hr ↦ ?_⟩
  have hrR := (le_max_left R (fastEscapingScale⁻¹)).trans hr
  have hr₀ := hR.trans_le hrR
  have hs : 1 ≤ fastEscapingScale * r := by
    rw [← mul_inv_cancel₀ fastEscapingScale_pos.ne']
    exact mul_le_mul_of_nonneg_left ((le_max_right R _).trans hr) fastEscapingScale_pos.le
  let S := fastEscapingScale * r
  let T := escapingTestScale * r
  let M := diskMaximum f S
  let q := M / fastEscapingScale
  obtain ⟨w, hw, hwbig⟩ := hbig r hrR
  have hML : 2 * C * S < M := by
    have := hwbig.trans_le (norm_le_diskMaximum hf.continuous (sphere_subset_closedBall hw))
    simpa only [S, M, mul_assoc] using this
  have hq : r ≤ q := by
    apply (le_div_iff₀ fastEscapingScale_pos).2
    rw [mul_comm]
    exact (le_mul_of_one_le_left (zero_le_one.trans hs) (by linarith)).trans hML.le
  have hbigM := diskMaximum_le_scaled_add_affine hf hs
    (mul_le_mul_of_nonneg_right fastEscapingScale_le_test hr₀.le)
    (show ‖f 0‖ + ‖deriv f 0‖ ≤ C from by dsimp [C]; linarith)
  change M ≤ C * S + (S / T) ^ 2 * (diskMaximum f T + C * T) at hbigM
  have hratio : S / T = fastEscapingScale / escapingTestScale := by
    simp only [S, T, mul_div_mul_right _ _ hr₀.ne']
  rw [hratio] at hbigM
  have hlarge : 31 * q < diskMaximum f T := by
    have hm : 0 < M := lt_of_le_of_lt (by positivity) hML
    dsimp only [q, S, T] at hML hbigM ⊢
    norm_num [fastEscapingScale, escapingTestScale] at hML hbigM ⊢
    nlinarith only [hML, hbigM, hm]
  obtain ⟨z, hz, he⟩ := exists_norm_eq_diskMaximum hf.continuous
    (mul_nonneg escapingTestScale_pos.le hr₀.le)
  have h0q := (hR0.trans hrR).trans hq
  refine ⟨hq, closedBall_subset_filledHull_image_of_large_norm hf hr₀ (hr₀.trans_le hq) h0q
    (mem_closedBall_zero_iff.1 hz) ?_⟩
  rw [he]
  linarith [hlarge]

/-- A sequence of large radii admits an orbit outside every radius, while the image of
each smaller disk is strictly inside the next smaller disk. -/
theorem exists_fast_escaping_radii {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ∀ p : ℂ[X], f ≠ fun z ↦ p.eval z) :
    ∃ R : ℕ → ℝ, (∀ n, 0 < R n) ∧ Tendsto R atTop atTop ∧
      (∀ n z, ‖z‖ ≤ R n → ‖f z‖ < R (n + 1)) ∧ ∃ z, ∀ n : ℕ, R n ≤ ‖(f^[n]) z‖ := by
  obtain ⟨r₀, hr₀, hgrow⟩ := exists_filledHull_image_controlled_growth hf hn
  let r (n : ℕ) : ℝ := Nat.rec (motive := fun _ ↦ ℝ) r₀
    (fun _ x ↦ 2 * (diskMaximum f (fastEscapingScale * x) / fastEscapingScale)) n
  have hmono (n : ℕ) : r₀ ≤ r n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
        exact ih.trans ((hgrow _ ih).1.trans (le_mul_of_one_le_left
          (hr₀.le.trans (ih.trans (hgrow _ ih).1)) (by norm_num)))
  have hStep (n : ℕ) := (hgrow (r n) (hmono n))
  have hrStep (n : ℕ) : 2 * r n ≤ r (n + 1) := mul_le_mul_of_nonneg_left (hStep n).1 two_pos.le
  let R (n : ℕ) := fastEscapingScale * r n
  have hR₀ (n : ℕ) : 0 < R n := mul_pos fastEscapingScale_pos (hr₀.trans_le (hmono n))
  have hRnext (n : ℕ) : R (n + 1) = 2 * diskMaximum f (R n) := by
    change fastEscapingScale * (2 * (diskMaximum f (R n) / fastEscapingScale)) =
      2 * diskMaximum f (R n)
    field_simp [fastEscapingScale_pos.ne']
  have hgt (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R n) : ‖f z‖ < R (n + 1) := by
    rw [hRnext]
    have h := norm_le_diskMaximum hf.continuous (mem_closedBall_zero_iff.2 hz)
    have hM : 0 < diskMaximum f (R n) := by
      have := (hR₀ n).trans_le (mul_le_mul_of_nonneg_left (hStep n).1 fastEscapingScale_pos.le)
      rwa [mul_div_cancel₀ _ fastEscapingScale_pos.ne'] at this
    linarith
  have ht : Tendsto R atTop atTop := by
    have hcmp (n : ℕ) : (2 : ℝ) ^ n * R 0 ≤ R n := by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ', mul_assoc]
          exact (mul_le_mul_of_nonneg_left ih two_pos.le).trans (by
            dsimp only [R]
            calc
              _ = fastEscapingScale * (2 * r n) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (hrStep n) fastEscapingScale_pos.le)
    exact tendsto_atTop_mono hcmp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const' (hR₀ 0))
  have ho : IsOpenMap f := by
    have hana : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.analyticAt z
    refine hana.is_constant_or_isOpenMap.resolve_left ?_
    rintro ⟨c, hc⟩
    exact hn (Polynomial.C c) (funext fun z ↦ by simpa only [Polynomial.eval_C] using hc z)
  obtain ⟨z, _, hz⟩ := exists_orbit_of_filledHull_growth hf.continuous ho
    (fun n ↦ (hr₀.trans_le (hmono n)).le) (fun n ↦ (hStep n).2)
  refine ⟨R, hR₀, ht, hgt, z, fun n ↦ ?_⟩
  have hscale : fastEscapingScale ≤ 1 := by norm_num [fastEscapingScale]
  exact (mul_le_of_le_one_left (hr₀.le.trans (hmono n)) hscale).trans (hz n)

end CKMA
