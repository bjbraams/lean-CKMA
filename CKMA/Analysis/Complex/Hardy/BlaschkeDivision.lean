/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Hardy.BlaschkeBasic

import CKMA.Analysis.Complex.Hardy.BlaschkeEnumeration
import CKMA.Analysis.Complex.Hardy.BlaschkeJensen
import CKMA.Analysis.Complex.Hardy.BlaschkeProduct
import CKMA.Analysis.Complex.Hardy.FiniteRadial
import CKMA.Analysis.Complex.Hardy.Submean
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Order.Interval.Set.Infinite

/-!
# Division by the Blaschke product of Hardy zeros

Analytic orders permit holomorphic division by every finite partial product and
by the full product. Radial means of the finite quotients admit a uniform bound,
which passes to the zero-free quotient by Fatou's lemma.

Source: GAPS 42.7.
-/

public noncomputable section

namespace CKMA

open Filter Function Metric Set Topology

local notation "D" => complexUnitDisk

/-- An inequality between analytic orders permits holomorphic division on the disk.
The quotient is nonzero wherever the two orders agree. -/
private theorem exists_differentiableOn_eq_mul_of_analyticOrderAt_le {f B : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f D) (hB : DifferentiableOn ℂ B D)
    (hne : ∃ w ∈ D, f w ≠ 0) (hord : ∀ z ∈ D, analyticOrderAt B z ≤ analyticOrderAt f z) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G D ∧ (∀ z ∈ D, f z = B z * G z) ∧
      ∀ z ∈ D, analyticOrderAt B z = analyticOrderAt f z → G z ≠ 0 := by
  let G := toMeromorphicNFOn (f / B) D
  have ha := hf.analyticOnNhd isOpen_ball
  have hb := hB.analyticOnNhd isOpen_ball
  have hm := ha.meromorphicOn.div hb.meromorphicOn
  have hnf : MeromorphicNFOn G D := meromorphicNFOn_toMeromorphicNFOn _ _
  have htop (z : ℂ) (hz : z ∈ D) := analyticOrderAt_ne_top_of_nonzero_disk hf hne hz
  have hbtop (z : ℂ) (hz : z ∈ D) : analyticOrderAt B z ≠ ⊤ :=
    ne_of_lt ((hord z hz).trans_lt (lt_top_iff_ne_top.2 (htop z hz)))
  have he (z : ℂ) (hz : z ∈ D) : meromorphicOrderAt G z =
      (((analyticOrderNatAt f z : ℤ) - (analyticOrderNatAt B z : ℤ) : ℤ) : WithTop ℤ) := by
    have hfz : analyticOrderAt f z = analyticOrderNatAt f z := (ENat.natCast_toNat (htop z hz)).symm
    have hbz : analyticOrderAt B z = analyticOrderNatAt B z :=
      (ENat.natCast_toNat (hbtop z hz)).symm
    rw [meromorphicOrderAt_toMeromorphicNFOn hm hz,
      meromorphicOrderAt_div (ha z hz).meromorphicAt (hb z hz).meromorphicAt,
      (ha z hz).meromorphicOrderAt_eq, (hb z hz).meromorphicOrderAt_eq, hfz, hbz]
    simp
  have hg : AnalyticOnNhd ℂ G D := by
    intro z hz
    apply (hnf hz).meromorphicOrderAt_nonneg_iff_analyticAt.1
    rw [he z hz, ← WithTop.coe_zero, WithTop.coe_le_coe, sub_nonneg]
    exact_mod_cast ENat.toNat_le_toNat (hord z hz) (htop z hz)
  refine ⟨G, hg.differentiableOn, fun z hz ↦ ?_, fun z hz hzord ↦ ?_⟩
  · have hbn : ∀ᶠ w in 𝓝[≠] z, B w ≠ 0 :=
      ((hb z hz).eventually_eq_zero_or_eventually_ne_zero).resolve_left
        (fun h ↦ hbtop z hz (analyticOrderAt_eq_top.2 h))
    have hmul : f =ᶠ[𝓝[≠] z] fun w ↦ B w * G w := by
      filter_upwards [hm.toMeromorphicNFOn_eq_self_on_nhdsNE hz, hbn] with w hw hn
      exact (mul_div_cancel₀ _ hn).symm.trans (congrArg (B w * ·) hw.symm)
    exact tendsto_nhds_unique_of_eventuallyEq
      (ha z hz).continuousAt.continuousWithinAt
      ((hb z hz).mul (hg z hz)).continuousAt.continuousWithinAt hmul
  · apply (hnf hz).meromorphicOrderAt_eq_zero_iff.1
    have hEq : analyticOrderNatAt B z = analyticOrderNatAt f z := congrArg ENat.toNat hzord
    rw [he z hz, hEq]
    simp

end CKMA

namespace CKMA

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal

local notation "D" => complexUnitDisk
local notation "σ" => normalizedAngularMeasure

/-- Continuity on the closed disk and modulus one on the boundary give a uniform lower
bound near the boundary. -/
private theorem exists_le_norm_radial_of_continuousOn_of_norm_eq_one {B : ℂ → ℂ}
    (hB : ContinuousOn B (closedBall 0 1)) (hmod : ∀ z, ‖z‖ = 1 → ‖B z‖ = 1) :
    ∃ r₀ < (1 : ℝ), ∀ r ∈ Ico 0 1, r₀ < r → ∀ t : ℝ,
      (1 / 2 : ℝ) ≤ ‖B ((r : ℂ) * unitCirclePoint t)‖ := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hB.norm)
    (1 / 2) (by norm_num)
  refine ⟨1 - δ, by linarith, fun r hr hrr t ↦ ?_⟩
  let ζ := unitCirclePoint t
  have hζ : ‖ζ‖ = 1 := norm_unitCirclePoint _
  have hx : ((r : ℂ) * ζ) ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, hζ, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1]
    exact hr.2.le
  have hy : ζ ∈ closedBall 0 1 := mem_closedBall_zero_iff.2 (le_of_eq hζ)
  have hd : dist ((r : ℂ) * ζ) ζ < δ := by
    rw [dist_eq_norm, show (r : ℂ) * ζ - ζ = ((r : ℂ) - 1) * ζ by ring, norm_mul,
      hζ, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonpos (sub_nonpos.mpr hr.2.le)]
    linarith
  have hb := h _ hx _ hy hd
  rw [Real.dist_eq, hmod ζ hζ] at hb
  change (1 / 2 : ℝ) ≤ ‖B ((r : ℂ) * ζ)‖
  linarith [(abs_lt.mp hb).1]

/-- Holomorphic division by a boundary-unimodular continuous function keeps radial means
bounded, by comparing sufficiently large circles and using radial monotonicity. -/
private theorem hardyRadialMean_le_of_mul_of_norm_eq_one {p : ℝ} (hp : 0 < p) {f B G : ℂ → ℂ}
    (hB : ContinuousOn B (closedBall 0 1))
    (hmod : ∀ z, ‖z‖ = 1 → ‖B z‖ = 1) (hG : DifferentiableOn ℂ G D)
    (hfac : ∀ z ∈ D, f z = B z * G z) {r : ℝ} (hr : r ∈ Ico 0 1) :
    hardyRadialMean p G r ≤ (2 : ℝ≥0∞) ^ p * hardyGauge p f ^ p := by
  obtain ⟨r₀, hr₀, hnear⟩ := exists_le_norm_radial_of_continuousOn_of_norm_eq_one hB hmod
  obtain ⟨ρ, hρl, hρu⟩ := exists_between (max_lt hr.2 hr₀)
  have hrρ : r < ρ := (le_max_left _ _).trans_lt hρl
  have hρ : ρ ∈ Ico (0 : ℝ) 1 := ⟨hr.1.trans hrρ.le, hρu⟩
  apply (monotoneOn_hardyRadialMean_of_differentiableOn hp hG hr hρ hrρ.le).trans
  rw [hardyGauge_rpow hp]
  refine le_trans (b := (2 : ℝ≥0∞) ^ p * hardyRadialMean p f ρ) ?_ ?_
  swap
  ·
    have hle : hardyRadialMean p f ρ ≤
        ⨆ (s : ℝ) (_hs : 0 ≤ s ∧ s < 1), hardyRadialMean p f s :=
      le_iSup_of_le ρ (le_iSup_of_le hρ le_rfl)
    exact mul_le_mul_right hle _
  rw [hardyRadialMean_def, hardyRadialMean_def, ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro t
  let z := (ρ : ℂ) * unitCirclePoint t
  have hz : z ∈ D := mul_mem_complexUnitDisk_of_mem_closedBall hρ
    (mem_closedBall_zero_iff.2 (norm_unitCirclePoint t).le)
  have hb := hnear ρ hρ ((le_max_right _ _).trans_lt hρl) t
  change (ENNReal.ofReal ‖G z‖) ^ p ≤ (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal ‖f z‖) ^ p
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp.le
  rw [hfac z hz, norm_mul, ← mul_assoc]
  apply le_mul_of_one_le_left (norm_nonneg _)
  linarith

/-- Every smaller disk has a larger interior circle free of zeros of a nonzero holomorphic
function. -/
private theorem exists_radius_forall_radial_ne_zero {B : ℂ → ℂ} (hB : DifferentiableOn ℂ B D)
    (hne : ∃ w ∈ D, B w ≠ 0) {r : ℝ} (hr : r ∈ Ico 0 1) :
    ∃ ρ ∈ Ico (0 : ℝ) 1, r < ρ ∧ ∀ t, B ((ρ : ℂ) * unitCirclePoint t) ≠ 0 := by
  let s := (r + 1) / 2
  have hrs : r < s := by dsimp [s]; linarith [hr.2]
  have hs : s < 1 := by dsimp [s]; linarith [hr.2]
  let K := closedBall (0 : ℂ) s
  have hK : K ⊆ D := closedBall_subset_ball hs
  obtain ⟨w, hw, hBw⟩ := hne
  have hdis : {z | B z ≠ 0} ∈ codiscreteWithin D :=
    ((hB.analyticOnNhd isOpen_ball).eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left (fun h ↦ hBw (h hw))
  have hfin := ((isCompact_closedBall (0 : ℂ) s).finite_sdiff_of_mem_codiscreteWithin
    (codiscreteWithin_mono hK hdis)).image (fun z ↦ ‖z‖)
  obtain ⟨ρ, hρ, hn⟩ := (Ioo_infinite hrs).exists_notMem_finite hfin
  have hρ₀ : 0 ≤ ρ := hr.1.trans hρ.1.le
  refine ⟨ρ, ⟨hρ₀, hρ.2.trans hs⟩, hρ.1, fun t h ↦ hn ?_⟩
  let z := (ρ : ℂ) * unitCirclePoint t
  have hz : ‖z‖ = ρ := by
    simp [z, Real.norm_of_nonneg hρ₀, norm_unitCirclePoint]
  exact ⟨z, ⟨mem_closedBall_zero_iff.2 (hz.trans_le hρ.2.le), fun h' ↦ h' h⟩, hz⟩

/-- Fatou's lemma passes a uniform radial mean bound to a pointwise limit on a fixed circle. -/
private theorem hardyRadialMean_le_of_tendsto_radial {p : ℝ}
    {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {r : ℝ} (hr : r ∈ Ico 0 1)
    (hG : ∀ n, DifferentiableOn ℂ (G n) D)
    (ht : ∀ t : ℝ, Tendsto (fun n ↦ G n ((r : ℂ) * unitCirclePoint t)) atTop
      (𝓝 (g ((r : ℂ) * unitCirclePoint t))))
    {C : ℝ≥0∞} (hC : ∀ n, hardyRadialMean p (G n) r ≤ C) :
    hardyRadialMean p g r ≤ C := by
  let F (n : ℕ) (t : ℝ) : ℝ≥0∞ := (ENNReal.ofReal ‖G n ((r : ℂ) * unitCirclePoint t)‖) ^ p
  have hlim (t : ℝ) : liminf (fun n ↦ F n t) atTop =
      (ENNReal.ofReal ‖g ((r : ℂ) * unitCirclePoint t)‖) ^ p := by
    exact ((ENNReal.continuous_rpow_const.tendsto _).comp
      (ENNReal.continuous_ofReal.tendsto _ |>.comp (ht t).norm)).liminf_eq
  rw [hardyRadialMean_def]
  simp_rw [← hlim]
  have hm (n : ℕ) : Measurable (F n) :=
    (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp
      (continuous_radial_of_differentiableOn (hG n) hr).norm)).measurable
  refine (lintegral_liminf_le hm).trans ?_
  exact liminf_le_of_frequently_le (Frequently.of_forall hC) (by isBoundedDefault)

end CKMA

namespace CKMA

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal BigOperators

local notation "D" => complexUnitDisk

/-- A finite initial product has zero orders bounded by those of the full zero list. -/
private theorem analyticOrderAt_finiteBlaschkeProduct_le_of_counting {a : ℕ → Option ℂ}
    (ha : IsBlaschkeZeroList a) {f : ℂ → ℂ}
    (hcount : ∀ z ∈ D, ∃ I : Finset ℕ, (∀ i, i ∈ I ↔ a i = some z) ∧
      I.card = analyticOrderNatAt f z) (n : ℕ) {z : ℂ} (hz : z ∈ D)
    (htop : analyticOrderAt f z ≠ ⊤) :
    analyticOrderAt (finiteBlaschkeProduct a (Finset.range n)) z ≤ analyticOrderAt f z := by
  classical
  obtain ⟨I, hI, hc⟩ := hcount z hz
  have hsub : ((Finset.range n).filter fun i ↦ a i = some z) ⊆ I :=
    fun i hi ↦ (hI i).2 (Finset.mem_filter.1 hi).2
  rw [analyticOrderAt_finiteBlaschkeProduct ha _ hz, ← ENat.natCast_toNat htop]
  exact_mod_cast (Finset.card_le_card hsub).trans_eq hc

/-- Division by finite initial Blaschke products has a radial bound independent of
the number of factors. -/
private theorem exists_bounded_finiteBlaschkeQuotient {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf : MemHardyClass p f) (hne : ∃ w ∈ D, f w ≠ 0) {a : ℕ → Option ℂ}
    (ha : IsBlaschkeZeroList a)
    (hcount : ∀ z ∈ D, ∃ I : Finset ℕ, (∀ i, i ∈ I ↔ a i = some z) ∧
      I.card = analyticOrderNatAt f z) (n : ℕ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G D ∧
      (∀ z ∈ D, f z = finiteBlaschkeProduct a (Finset.range n) z * G z) ∧
      ∀ r ∈ Ico (0 : ℝ) 1, hardyRadialMean p G r ≤ (2 : ℝ≥0∞) ^ p * hardyGauge p f ^ p := by
  have hB := analyticOnNhd_finiteBlaschkeProduct ha (Finset.range n)
  obtain ⟨G, hG, hprod, _⟩ := exists_differentiableOn_eq_mul_of_analyticOrderAt_le hf.1
    (hB.differentiableOn.mono ball_subset_closedBall) hne
    (fun z hz ↦ analyticOrderAt_finiteBlaschkeProduct_le_of_counting ha hcount n hz
      (analyticOrderAt_ne_top_of_nonzero_disk hf.1 hne hz))
  exact ⟨G, hG, hprod, fun r hr ↦ hardyRadialMean_le_of_mul_of_norm_eq_one hp hB.continuousOn
    (fun z hz ↦ norm_finiteBlaschkeProduct_eq_one ha _ hz) hG hprod hr⟩

/-- The quotients by partial Blaschke products converge wherever the limiting product
is nonzero. -/
private theorem tendsto_blaschkeQuotient {a : ℕ → Option ℂ} (ha : IsBlaschkeZeroList a)
    {f G : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {z : ℂ} (hz : z ∈ D) (hne : blaschkeProduct a z ≠ 0)
    (hfac : f z = blaschkeProduct a z * G z)
    (hg : ∀ n, f z = finiteBlaschkeProduct a (Finset.range n) z * g n z) :
    Tendsto (fun n ↦ g n z) atTop (𝓝 (G z)) := by
  have ht := tendsto_finiteBlaschkeProduct ha hz
  have hd : Tendsto (fun n ↦ f z / finiteBlaschkeProduct a (Finset.range n) z) atTop
      (𝓝 (f z / blaschkeProduct a z)) := tendsto_const_nhds.div ht hne
  have hlim : f z / blaschkeProduct a z = G z := by
    rw [hfac, mul_comm, mul_div_cancel_right₀ _ hne]
  rw [hlim] at hd
  refine hd.congr' ?_
  filter_upwards [ht.eventually_ne hne] with n hn
  rw [hg n, mul_comm, mul_div_cancel_right₀ _ hn]

/-- Every nonzero finite Hardy function is the product of its Blaschke zero list and
a zero-free Hardy function with the same exponent. -/
theorem exists_isBlaschkeZeroList_mul_memHardyClass {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf : MemHardyClass p f) (hne : ∃ w ∈ D, f w ≠ 0) :
    ∃ (a : ℕ → Option ℂ) (G : ℂ → ℂ), IsBlaschkeZeroList a ∧ MemHardyClass p G ∧
      (∀ z ∈ D, G z ≠ 0) ∧ ∀ z ∈ D, f z = blaschkeProduct a z * G z := by
  obtain ⟨a, ha, hc⟩ := exists_isBlaschkeZeroList_of_memHardyClass hp hf hne
  have ho (z : ℂ) (hz : z ∈ D) : analyticOrderAt (blaschkeProduct a) z = analyticOrderAt f z := by
    obtain ⟨I, hI, hcard⟩ := hc z hz
    rw [analyticOrderAt_blaschkeProduct ha hz hI, hcard, analyticOrderNatAt,
      ENat.natCast_toNat (analyticOrderAt_ne_top_of_nonzero_disk hf.1 hne hz)]
  have hB := differentiableOn_blaschkeProduct ha
  obtain ⟨G, hG, hfac, hg⟩ := exists_differentiableOn_eq_mul_of_analyticOrderAt_le hf.1 hB hne
    (fun z hz ↦ (ho z hz).le)
  refine ⟨a, G, ha, ⟨hG, ?_⟩, fun z hz ↦ hg z hz (ho z hz), hfac⟩
  choose g hgd hgfac hgb using exists_bounded_finiteBlaschkeQuotient hp hf hne ha hc
  let C := (2 : ℝ≥0∞) ^ p * hardyGauge p f ^ p
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le (by norm_num))
    (ENNReal.rpow_ne_top_of_nonneg hp.le hf.2)
  have hbound (r : ℝ) (hr : 0 ≤ r ∧ r < 1) : hardyRadialMean p G r ≤ C := by
    have hBne : ∃ w ∈ D, blaschkeProduct a w ≠ 0 := by
      obtain ⟨w, hw, hn⟩ := hne
      exact ⟨w, hw, fun he ↦ hn (by rw [hfac w hw, he, zero_mul])⟩
    obtain ⟨ρ, hρ, hrρ, hz⟩ := exists_radius_forall_radial_ne_zero hB hBne hr
    apply (monotoneOn_hardyRadialMean_of_differentiableOn hp hG hr hρ hrρ.le).trans
    apply hardyRadialMean_le_of_tendsto_radial hρ hgd _ (fun n ↦ hgb n ρ hρ)
    intro t
    have ht := mul_mem_complexUnitDisk_of_mem_closedBall hρ
      (mem_closedBall_zero_iff.2 (norm_unitCirclePoint t).le)
    exact tendsto_blaschkeQuotient ha ht (hz t) (hfac _ ht) (fun n ↦ hgfac n _ ht)
  rw [hardyGauge_def]
  exact ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hp).le
    (ne_top_of_le_ne_top hC (iSup_le fun r ↦ iSup_le (hbound r)))

end CKMA
