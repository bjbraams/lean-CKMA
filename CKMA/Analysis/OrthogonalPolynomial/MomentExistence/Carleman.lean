/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.OrthogonalPolynomial.Basic

import CKMA.Analysis.Inequalities.Carleman
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Carleman uniqueness for real moment problems

For the Hamburger problem, absolute moments of the sum of two representing measures
bound the derivatives of the difference of their characteristic functions. The
first-crossing argument of Bang's quasianalyticity proof and Carleman's inequality
force that difference to vanish. A symmetric square-root pushforward reduces the
Stieltjes problem to the Hamburger problem.

## Main results

* `CKMA.measure_eq_of_hamburgerCarleman` (**48.36**): Hamburger uniqueness.
* `CKMA.measure_eq_of_stieltjesCarleman`: Stieltjes uniqueness on the half-line.

## References

* F. Nazarov, M. Sodin, and A. Volberg, *Lower bounds for quasianalytic functions, I.
  How to control smooth functions*, Math. Scand. 95 (2004), §2.
-/

public section

noncomputable section

namespace CKMA

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-- Hamburger's Carleman divergence criterion. Extended powers give value `∞` at a zero moment,
so degenerate measures are included rather than excluded by real inverse conventions. -/
@[expose]
def HamburgerCarlemanCondition (s : ℕ → ℝ) : Prop :=
  (∑' n : ℕ, (ENNReal.ofReal (s (2 * (n + 1)))) ^ (-1 / (2 * (n + 1) : ℝ))) = ∞

/-- Stieltjes's corresponding Carleman condition using all positive moments. -/
@[expose]
def StieltjesCarlemanCondition (s : ℕ → ℝ) : Prop :=
  (∑' n : ℕ, (ENNReal.ofReal (s (n + 1))) ^ (-1 / (2 * (n + 1) : ℝ))) = ∞

/-- Unfolding lemma for `HamburgerCarlemanCondition`. -/
theorem hamburgerCarlemanCondition_iff {s : ℕ → ℝ} :
    HamburgerCarlemanCondition s ↔
      (∑' n : ℕ, (ENNReal.ofReal (s (2 * (n + 1)))) ^ (-1 / (2 * (n + 1) : ℝ))) = ∞ :=
  Iff.rfl

/-- Unfolding lemma for `StieltjesCarlemanCondition`. -/
theorem stieltjesCarlemanCondition_iff {s : ℕ → ℝ} :
    StieltjesCarlemanCondition s ↔
      (∑' n : ℕ, (ENNReal.ofReal (s (n + 1))) ^ (-1 / (2 * (n + 1) : ℝ))) = ∞ :=
  Iff.rfl

private theorem exists_first_level {B : ℝ → ℝ} (hB : Continuous B) {c : ℝ}
    (h0 : B 0 < c) (h1 : c ≤ B 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, B t = c ∧
      (∀ u ∈ Icc (0 : ℝ) 1, c ≤ B u → t ≤ u) ∧ (∀ u ∈ Icc (0 : ℝ) t, B u ≤ c) := by
  let S := Icc (0 : ℝ) 1 ∩ B ⁻¹' Ici c
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage hB)
  obtain ⟨t, ht, htmin⟩ := hS.exists_isMinOn ⟨1, right_mem_Icc.mpr zero_le_one, h1⟩
    continuous_id.continuousOn
  have hmin (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (huB : c ≤ B u) : t ≤ u :=
    htmin ⟨hu, huB⟩
  have hbound (u : ℝ) (hu : u ∈ Icc (0 : ℝ) t) : B u ≤ c := by
    by_contra! h
    obtain ⟨v, hv, hvB⟩ := intermediate_value_Icc hu.1 hB.continuousOn ⟨h0.le, h.le⟩
    have hvle := hmin v ⟨hv.1, hv.2.trans (hu.2.trans ht.1.2)⟩ hvB.ge
    have hEq : v = u := le_antisymm hv.2 (hu.2.trans hvle)
    exact h.ne' (hEq ▸ hvB)
  exact ⟨t, ht.1, le_antisymm (hbound t (right_mem_Icc.mpr ht.1.1)) ht.2, hmin, hbound⟩

/-- If a normalized derivative envelope rises from zero to a positive value,
the intervals between its first dyadic level crossings have total length bounded
by the length of the segment. This forces the derivative-bound ratios to be summable. -/
private theorem summable_ratio_of_nonzero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℕ → ℝ → E} {M : ℕ → ℝ} (hpos : ∀ n, 0 < M n)
    (hmono : Monotone fun n ↦ M (n + 1) / M n)
    (hderiv : ∀ n t, HasDerivAt (F n) (F (n + 1) t) t)
    (h0 : ∀ n, F n 0 = 0) (hM : ∀ n t, ‖F n t‖ ≤ M n)
    {x : ℝ} (hx : F 0 x ≠ 0) : Summable (fun n ↦ M n / M (n + 1)) := by
  let G (j : ℕ) (t : ℝ) := ((2 : ℝ) ^ j * M j)⁻¹ • F j (t * x)
  let a : ℝ := 1 / 2
  have ha0 : 0 < a := by norm_num [a]
  have ha1 : a < 1 := by norm_num [a]
  have hGderiv (j : ℕ) (t : ℝ) :
      HasDerivAt (G j) ((2 * x * (M (j + 1) / M j)) • G (j + 1) t) t := by
    have ht : HasDerivAt (fun u : ℝ ↦ u * x) x t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const x
    have hh := (hderiv j (t * x)).scomp t ht
    have h := hh.const_smul (((2 : ℝ) ^ j * M j)⁻¹)
    have hEq : (2 * x * (M (j + 1) / M j)) • G (j + 1) t =
        ((2 : ℝ) ^ j * M j)⁻¹ • (x • F (j + 1) (t * x)) := by
      dsimp only [G]
      simp only [smul_smul, pow_succ]
      congr 1
      field_simp [ne_of_gt (hpos j), ne_of_gt (hpos (j + 1))]
    rw [hEq]
    exact h
  have hG0 (j : ℕ) : G j 0 = 0 := by simp [G, h0]
  have hGa (j : ℕ) (t : ℝ) : ‖G j t‖ ≤ a ^ j := by
    dsimp only [G]
    have hden : 0 ≤ (((2 : ℝ) ^ j * M j)⁻¹) :=
      inv_nonneg.mpr (mul_nonneg (by positivity) (hpos j).le)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hden]
    calc
      _ ≤ ((2 : ℝ) ^ j * M j)⁻¹ * M j :=
        mul_le_mul_of_nonneg_left (hM j (t * x)) hden
      _ = a ^ j := by
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ (hpos j).ne', mul_one, ← inv_pow]
        norm_num [a]
  have hG1 : 0 < ‖G 0 1‖ := by
    dsimp only [G]
    rw [one_mul, norm_smul, pow_zero, one_mul]
    exact mul_pos (norm_pos_iff.mpr (inv_ne_zero (hpos 0).ne')) (norm_pos_iff.mpr hx)
  obtain ⟨q, hq⟩ : ∃ q : ℕ, a ^ q ≤ ‖G 0 1‖ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).eventually (gt_mem_nhds hG1)).exists.imp
      fun _ h ↦ h.le
  apply (summable_nat_add_iff (f := fun n ↦ M n / M (n + 1)) q).mp
  apply summable_of_sum_range_le (c := 4 * |x|) fun n ↦
    div_nonneg (hpos (n + q)).le (hpos (n + q + 1)).le
  intro m
  let N := m + q + 1
  let T := Finset.range (N + 1)
  have hT : T.Nonempty := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)
  let B (t : ℝ) := T.sup' hT (fun j ↦ ‖G j t‖)
  have hB : Continuous B :=
    Continuous.finset_sup'_apply hT fun j _ ↦ (continuous_iff_continuousAt.mpr fun t ↦
      (hGderiv j t).continuousAt).norm
  have hGB {j : ℕ} (hj : j ≤ N) (t : ℝ) : ‖G j t‖ ≤ B t :=
    Finset.le_sup' (fun i ↦ ‖G i t‖) (show j ∈ T from
      Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hB0 : B 0 = 0 := by simp [B, hG0]
  have hevery (k : ℕ) : ∃ t ∈ Icc (0 : ℝ) 1, B t = a ^ (k + q) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, a ^ (k + q) ≤ B u → t ≤ u) ∧
      (∀ u ∈ Icc (0 : ℝ) t, B u ≤ a ^ (k + q)) := by
    refine exists_first_level hB (by rw [hB0]; exact pow_pos ha0 _) ?_
    have hpow : a ^ (k + q) ≤ a ^ q := by
      by_cases hk : k = 0
      · simp [hk]
      · exact (pow_lt_pow_right_of_lt_one₀ ha0 ha1 (by omega)).le
    exact hpow.trans (hq.trans (hGB (Nat.zero_le _) 1))
  choose t ht htB htmin htbound using hevery
  have hgap (k : ℕ) (hk : k ∈ Finset.range m) :
      M (k + q) / M (k + q + 1) ≤ 4 * |x| * (t k - t (k + 1)) := by
    let l := k + q
    have hkl : k + 1 + q = l + 1 := by dsimp [l]; omega
    have hNext := htB (k + 1)
    rw [hkl, pow_succ] at hNext
    have htk : t (k + 1) ≤ t k := by
      apply htmin (k + 1) (t k) (ht k)
      rw [hkl, htB, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg ha0.le _) ha1.le
    obtain ⟨j, hjT, hj⟩ := Finset.exists_mem_eq_sup' hT (fun i ↦ ‖G i (t k)‖)
    change B (t k) = ‖G j (t k)‖ at hj
    have hjl : j ≤ l := by
      by_contra! hjl
      have hh := (hGa j (t k)).trans_lt (pow_lt_pow_right_of_lt_one₀ ha0 ha1 hjl)
      rw [← hj, htB] at hh
      exact lt_irrefl _ hh
    have hjN : j + 1 ≤ N := by
      dsimp [l] at hjl
      dsimp [N]
      have := Finset.mem_range.mp hk
      omega
    let R := M (l + 1) / M l
    have hR : 0 < R := div_pos (hpos (l + 1)) (hpos l)
    have hbound (u : ℝ) (hu : u ∈ Ico (t (k + 1)) (t k)) :
        ‖(2 * x * (M (j + 1) / M j)) • G (j + 1) u‖ ≤ 2 * |x| * R * a ^ l := by
      have hB' := htbound k u ⟨(ht (k + 1)).1.trans hu.1, hu.2.le⟩
      have hGu := (hGB hjN u).trans hB'
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (div_nonneg (hpos (j + 1)).le (hpos j).le)]
      have hjR : M (j + 1) / M j ≤ R := hmono hjl
      gcongr
    have hs := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u _ ↦ (hGderiv j u).hasDerivWithinAt) hbound (t k) (right_mem_Icc.mpr htk)
    have hdiff : a ^ l - a ^ l * a ≤ ‖G j (t k) - G j (t (k + 1))‖ := by
      rw [← hNext, ← htB k, hj]
      exact (sub_le_sub_left (hGB (by omega) _) _).trans (norm_sub_norm_le _ _)
    have hh : a ^ l * (1 - a) ≤ a ^ l * (2 * |x| * R * (t k - t (k + 1))) := by
      calc
        _ = a ^ l - a ^ l * a := by ring
        _ ≤ _ := hdiff.trans (hs.trans_eq (by ring))
    have hh' := le_of_mul_le_mul_left hh (pow_pos ha0 _)
    change M l / M (l + 1) ≤ _
    rw [← inv_div, ← show R = M (l + 1) / M l from rfl, inv_eq_one_div, div_le_iff₀ hR]
    dsimp [a] at hh'
    linarith only [hh']
  calc
    _ ≤ ∑ k ∈ Finset.range m, 4 * |x| * (t k - t (k + 1)) :=
      Finset.sum_le_sum hgap
    _ = 4 * |x| * (t 0 - t m) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ 4 * |x| := by
      have h := (ht 0).2
      have h' := (ht m).1
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (show t 0 - t m ≤ 1 by linarith) (by positivity : 0 ≤ 4 * |x|)

private theorem carleman_ratio_not_summable {s M : ℕ → ℝ} (hpos : ∀ n, 0 < M n)
    (hM : ∀ n : ℕ, M (2 * (n + 1)) = 2 * s (2 * (n + 1))) (hs : HamburgerCarlemanCondition s) :
    ¬ Summable (fun n ↦ M n / M (n + 1)) := by
  intro hsum
  let a (n : ℕ) := M n / M (n + 1)
  have hnonneg (n : ℕ) : 0 ≤ a n := div_nonneg (hpos n).le (hpos (n + 1)).le
  have hg := (carleman hnonneg hsum).1
  have hprod (n : ℕ) : (∏ k ∈ Finset.range n, a k) = M 0 / M n := by
    induction n with
    | zero => simp [div_self (hpos 0).ne']
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      dsimp only [a]
      field_simp [(hpos n).ne', (hpos (n + 1)).ne']
  have hspos (n : ℕ) : 0 < s (2 * (n + 1)) := by
    have h := hpos (2 * (n + 1))
    rw [hM] at h
    linarith
  let c := 2 / M 0
  have hc : 0 < c := div_pos (by norm_num) (hpos 0)
  let p (n : ℕ) : ℝ := 1 / (2 * (n + 1) : ℝ)
  let b (n : ℕ) := s (2 * (n + 1)) ^ (-p n)
  have hb (n : ℕ) : b n = c ^ p n * prefixGeometricMean a (2 * n + 1) := by
    rw [prefixGeometricMean, hprod, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, hM]
    have hcast : 1 / ((↑(2 * n + 1 : ℕ) : ℝ) + 1) = p n := by
      dsimp only [p]
      push_cast
      congr 1
      ring
    rw [hcast, ← Real.mul_rpow hc.le (div_nonneg (hpos 0).le (by positivity [hspos n]))]
    have hEq : c * (M 0 / (2 * s (2 * (n + 1)))) = (s (2 * (n + 1)))⁻¹ := by
      dsimp only [c]
      field_simp [(hpos 0).ne', (hspos n).ne']
    rw [hEq, Real.inv_rpow (hspos n).le, ← Real.rpow_neg (hspos n).le]
  have hcBound (n : ℕ) : c ^ p n ≤ max 1 c := by
    have hp : 0 ≤ p n := by dsimp [p]; positivity
    have hp1 : p n ≤ 1 := by
      dsimp [p]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rcases le_or_gt c 1 with h | h
    · exact (Real.rpow_le_one hc.le h hp).trans (le_max_left _ _)
    · exact (Real.rpow_le_self_of_one_le h.le hp1).trans (le_max_right _ _)
  have hi : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := by
    intro i j h
    change 2 * i + 1 = 2 * j + 1 at h
    omega
  have hg' := (hg.comp_injective hi).mul_left (max 1 c)
  have hbnonneg (n : ℕ) : 0 ≤ b n := Real.rpow_nonneg (hspos n).le _
  have hbSum : Summable b := hg'.of_nonneg_of_le hbnonneg fun n ↦ by
    rw [hb]
    exact mul_le_mul_of_nonneg_right (hcBound n) (prefixGeometricMean_nonneg hnonneg _)
  let bNN (n : ℕ) : ℝ≥0 := ⟨b n, hbnonneg n⟩
  have hbNN : Summable bNN := NNReal.summable_coe.mp hbSum
  have hne := ENNReal.tsum_coe_ne_top_iff_summable.mpr hbNN
  have hC (n : ℕ) : (bNN n : ℝ≥0∞) =
      (ENNReal.ofReal (s (2 * (n + 1)))) ^ (-1 / (2 * (n + 1) : ℝ)) := by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos (hspos n), neg_div]
    rfl
  simp_rw [hC] at hne
  exact hne hs

private theorem HasFiniteMoments.memLp_id_nat {μ : Measure ℝ} (hm : HasFiniteMoments μ) (n : ℕ) :
    MemLp id (n : ℝ≥0∞) μ := by
  by_cases hn : n = 0
  · subst n
    rw [Nat.cast_zero, memLp_zero_iff_aestronglyMeasurable]
    fun_prop
  have h := (hm n).norm
  simp only [norm_pow] at h
  refine (integrable_norm_rpow_iff (by fun_prop) (by exact_mod_cast hn)
    (ENNReal.natCast_ne_top n)).mp ?_
  simpa only [id_eq, ENNReal.toReal_natCast, Real.rpow_natCast] using h

private theorem absMoment_integrable {μ : Measure ℝ} (hm : HasFiniteMoments μ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ n) μ := by
  simpa only [norm_pow, Real.norm_eq_abs] using (hm n).norm

private theorem absMoment_logConvex {μ : Measure ℝ} (hm : HasFiniteMoments μ)
    (n : ℕ) (u : ℝ) :
    0 ≤ u ^ 2 * (∫ x, |x| ^ n ∂μ) - 2 * u * (∫ x, |x| ^ (n + 1) ∂μ) +
      (∫ x, |x| ^ (n + 2) ∂μ) := by
  have h0 := absMoment_integrable hm n
  have h1 := absMoment_integrable hm (n + 1)
  have h2 := absMoment_integrable hm (n + 2)
  let f (x : ℝ) := u ^ 2 * |x| ^ n
  let g (x : ℝ) := 2 * u * |x| ^ (n + 1)
  let w (x : ℝ) := |x| ^ (n + 2)
  have hf : Integrable f μ := h0.const_mul _
  have hg : Integrable g μ := h1.const_mul _
  have hin : 0 ≤ ∫ x, ((f - g) + w) x ∂μ := by
    apply integral_nonneg
    intro x
    simp only [Pi.add_apply, Pi.sub_apply, f, g, w, pow_succ (|x|) (n + 1), pow_succ (|x|) n]
    calc
      _ = (u - |x|) ^ 2 * |x| ^ n := by ring
      _ ≥ 0 := mul_nonneg (sq_nonneg _) (by positivity)
  have hw : Integrable w μ := h2
  change 0 ≤ ∫ x, (f - g) x + w x ∂μ at hin
  rw [integral_add (hf.sub hg) hw] at hin
  change 0 ≤ (∫ x, f x - g x ∂μ) + ∫ x, w x ∂μ at hin
  rw [integral_sub hf hg] at hin
  simpa only [f, g, w, integral_const_mul] using hin

private theorem norm_iteratedDeriv_charFun_le_absMoment {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hm : HasFiniteMoments μ) (n : ℕ) (t : ℝ) :
    ‖iteratedDeriv n (charFun μ) t‖ ≤ ∫ x, |x| ^ n ∂μ := by
  rw [iteratedDeriv_charFun (hm.memLp_id_nat n), norm_mul, norm_pow, Complex.norm_I,
    one_pow, one_mul]
  have hnorm (x : ℝ) : ‖(x : ℂ) ^ n * Complex.exp (t * x * Complex.I)‖ = |x| ^ n := by
    rw [← Complex.ofReal_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow,
      Complex.norm_real, Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall hnorm))

private theorem charFun_eq_of_absMoment_eq_zero {μ ν : Measure ℝ}
    (hμ : HasFiniteMoments μ) (hν : HasFiniteMoments ν) (hmass : μ.real univ = ν.real univ)
    {n : ℕ} (h : (∫ x, |x| ^ n ∂(μ + ν)) = 0) : charFun μ = charFun ν := by
  have hAE : (fun x : ℝ ↦ |x| ^ n) =ᵐ[μ + ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity)
      ((absMoment_integrable hμ n).add_measure (absMoment_integrable hν n))).mp h
  have hz : ∀ᵐ x ∂(μ + ν), x = 0 := hAE.mono fun x hx ↦ by
    change |x| ^ n = 0 at hx
    by_contra xne
    exact (pow_pos (abs_pos.mpr xne) n).ne' hx
  obtain ⟨hzμ, hzν⟩ := ae_add_measure_iff.mp hz
  funext t
  have hEq {η : Measure ℝ} (hη : ∀ᵐ x ∂η, x = (0 : ℝ)) :
      charFun η t = (η.real univ : ℂ) := by
    have hexp : (fun x : ℝ ↦ Complex.exp (t * x * Complex.I)) =ᵐ[η] fun _ ↦ 1 :=
      hη.mono fun x hx ↦ by simp [hx]
    rw [charFun_apply_real, integral_congr_ae hexp, integral_const]
    simp
  rw [hEq hzμ, hEq hzν, hmass]

/-- **48.36**: Hamburger Carleman divergence gives uniqueness among all real representing
measures. -/
theorem measure_eq_of_hamburgerCarleman {s : ℕ → ℝ}
    (hs : HamburgerCarlemanCondition s)
    {μ ν : Measure ℝ} (hμ : RepresentsRealMoments μ s) (hν : RepresentsRealMoments ν s) :
    μ = ν := by
  have : IsFiniteMeasure μ := hμ.1.isFiniteMeasure
  have : IsFiniteMeasure ν := hν.1.isFiniteMeasure
  have hmass : μ.real univ = ν.real univ := by
    have h := (hμ.2 0).trans (hν.2 0).symm
    simpa [integral_const] using h
  let M (n : ℕ) := ∫ x, |x| ^ n ∂(μ + ν)
  have hMs (n : ℕ) : M (2 * (n + 1)) = 2 * s (2 * (n + 1)) := by
    change (∫ x, |x| ^ (2 * (n + 1)) ∂(μ + ν)) = _
    rw [integral_add_measure (absMoment_integrable hμ.1 _) (absMoment_integrable hν.1 _)]
    have he (x : ℝ) : |x| ^ (2 * (n + 1)) = x ^ (2 * (n + 1)) := by
      rw [pow_mul, pow_mul _ 2, sq_abs]
    simp_rw [he, hμ.2, hν.2, two_mul]
  by_cases hpos : ∀ n, 0 < M n
  swap
  · push Not at hpos
    obtain ⟨n, hn⟩ := hpos
    have hnonneg : 0 ≤ M n := integral_nonneg fun _ ↦ by positivity
    exact Measure.ext_of_charFun
      (charFun_eq_of_absMoment_eq_zero hμ.1 hν.1 hmass (le_antisymm hn hnonneg))
  have hmono : Monotone fun n ↦ M (n + 1) / M n := by
    apply monotone_nat_of_le_succ
    intro n
    have hMoment : HasFiniteMoments (μ + ν) := fun k ↦ (hμ.1 k).add_measure (hν.1 k)
    have h := absMoment_logConvex hMoment n (M (n + 1) / M n)
    change 0 ≤ (M (n + 1) / M n) ^ 2 * M n -
      2 * (M (n + 1) / M n) * M (n + 1) + M (n + 2) at h
    apply (div_le_div_iff₀ (hpos n) (hpos (n + 1))).mpr
    have hEq : (M (n + 1) / M n) ^ 2 * M n - 2 * (M (n + 1) / M n) * M (n + 1) +
        M (n + 2) = (M (n + 2) * M n - M (n + 1) * M (n + 1)) / M n := by
      field_simp [(hpos n).ne']
      ring
    rw [hEq] at h
    have hh := (le_div_iff₀ (hpos n)).mp h
    exact sub_nonneg.mp (by simpa only [zero_mul] using hh)
  let F (n : ℕ) (t : ℝ) := iteratedDeriv n (charFun μ) t - iteratedDeriv n (charFun ν) t
  have hμd : ContDiff ℝ (⊤ : ℕ∞) (charFun μ) := contDiff_charFun' hμ.1.memLp_id_nat
  have hνd : ContDiff ℝ (⊤ : ℕ∞) (charFun ν) := contDiff_charFun' hν.1.memLp_id_nat
  have hderiv (n : ℕ) (t : ℝ) : HasDerivAt (F n) (F (n + 1) t) t := by
    have h (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
        HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f t) t := by
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv n
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) t).hasDerivAt
    exact (h _ hμd).sub (h _ hνd)
  have h0 (n : ℕ) : F n 0 = 0 := by
    dsimp only [F]
    rw [iteratedDeriv_charFun_zero (hμ.1.memLp_id_nat n),
      iteratedDeriv_charFun_zero (hν.1.memLp_id_nat n)]
    rw [hμ.2, hν.2, sub_self]
  have hF (n : ℕ) (t : ℝ) : ‖F n t‖ ≤ M n := by
    change ‖iteratedDeriv n (charFun μ) t - iteratedDeriv n (charFun ν) t‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    change _ ≤ ∫ x, |x| ^ n ∂(μ + ν)
    rw [integral_add_measure (absMoment_integrable hμ.1 n) (absMoment_integrable hν.1 n)]
    exact add_le_add (norm_iteratedDeriv_charFun_le_absMoment hμ.1 n t)
      (norm_iteratedDeriv_charFun_le_absMoment hν.1 n t)
  apply Measure.ext_of_charFun
  funext t
  have hZ : F 0 t = 0 := by
    by_contra ht
    exact (carleman_ratio_not_summable hpos hMs hs)
      (summable_ratio_of_nonzero hpos hmono hderiv h0 hF ht)
  simpa only [F, iteratedDeriv_zero, sub_eq_zero] using hZ

private def symmetricSqrtMeasure (μ : Measure ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (μ.map Real.sqrt + μ.map (fun x ↦ -Real.sqrt x))

private theorem ae_nonneg_of_carry_halfLine {μ : Measure ℝ} (hμ : μ (Ici (0 : ℝ))ᶜ = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x :=
  mem_ae_iff.mpr hμ

private theorem represents_symmetricSqrtMeasure {μ : Measure ℝ} {s : ℕ → ℝ}
    (hμ : RepresentsRealMoments μ s) (hSupp : μ (Ici (0 : ℝ))ᶜ = 0) :
    RepresentsRealMoments (symmetricSqrtMeasure μ)
      (fun n ↦ if n % 2 = 0 then s (n / 2) else 0) := by
  have : IsFiniteMeasure μ := hμ.1.isFiniteMeasure
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ x := ae_nonneg_of_carry_halfLine hSupp
  have hS : Measurable Real.sqrt := Real.continuous_sqrt.measurable
  have hNS : Measurable (fun x ↦ -Real.sqrt x) := hS.neg
  have hPow (n : ℕ) : Integrable (fun x ↦ Real.sqrt x ^ n) μ := by
    have h := integrable_norm_rpow_of_le (μ := μ) (f := id) (by fun_prop)
      (show 0 ≤ (n : ℝ) / 2 by positivity) (show 0 ≤ (n : ℝ) by positivity)
      (show (n : ℝ) / 2 ≤ n by linarith [Nat.cast_nonneg (α := ℝ) n]) (by
        simpa [Real.rpow_natCast] using (hμ.1 n).norm)
    refine h.congr (hnonneg.mono fun x hx ↦ ?_)
    change ‖x‖ ^ ((n : ℝ) / 2) = Real.sqrt x ^ n
    rw [Real.norm_of_nonneg hx, ← Real.rpow_natCast, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hx]
    congr 1
    ring
  have hNeg (n : ℕ) (x : ℝ) : (-Real.sqrt x) ^ n = (-1 : ℝ) ^ n * Real.sqrt x ^ n := by
    rw [← mul_pow, neg_one_mul]
  have hPowNeg (n : ℕ) : Integrable (fun x ↦ (-Real.sqrt x) ^ n) μ := by
    simpa only [hNeg] using (hPow n).const_mul ((-1 : ℝ) ^ n)
  have hMap (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) (μ.map Real.sqrt) :=
    (integrable_map_measure (by fun_prop) hS.aemeasurable).mpr (hPow n)
  have hMapNeg (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) (μ.map (fun x ↦ -Real.sqrt x)) :=
    (integrable_map_measure (by fun_prop) hNS.aemeasurable).mpr (hPowNeg n)
  constructor
  · intro n
    exact (hMap n).add_measure (hMapNeg n) |>.smul_measure (by simp)
  · intro n
    unfold symmetricSqrtMeasure
    rw [integral_smul_measure, integral_add_measure (hMap n) (hMapNeg n),
      integral_map hS.aemeasurable (by fun_prop),
      integral_map hNS.aemeasurable (by fun_prop)]
    simp_rw [hNeg, integral_const_mul]
    rw [ENNReal.toReal_inv]
    norm_num
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have hEven : n = 2 * (n / 2) := by omega
      have hPowEq : (fun x : ℝ ↦ Real.sqrt x ^ n) =ᵐ[μ] fun x ↦ x ^ (n / 2) :=
        hnonneg.mono fun x hx ↦ by
          change Real.sqrt x ^ n = x ^ (n / 2)
          calc
            _ = Real.sqrt x ^ (2 * (n / 2)) := congrArg (fun k : ℕ ↦ Real.sqrt x ^ k) hEven
            _ = _ := by rw [pow_mul, Real.sq_sqrt hx]
      have hsign : (-1 : ℝ) ^ n = 1 := by
        rw [hEven, pow_mul]
        norm_num
      rw [ite_eq_left he, hsign, integral_congr_ae hPowEq, hμ.2]
      ring
    · have hOdd : n = 2 * (n / 2) + 1 := by omega
      have hsign : (-1 : ℝ) ^ n = -1 := by
        rw [hOdd, pow_succ, pow_mul]
        norm_num
      rw [ite_eq_right (by omega), hsign]
      ring

private theorem map_sq_symmetricSqrtMeasure {μ : Measure ℝ} (hSupp : μ (Ici (0 : ℝ))ᶜ = 0) :
    (symmetricSqrtMeasure μ).map (fun x ↦ x ^ 2) = μ := by
  have hS : Measurable Real.sqrt := Real.continuous_sqrt.measurable
  have hNS : Measurable (fun x ↦ -Real.sqrt x) := hS.neg
  let sq (x : ℝ) := x ^ 2
  have hsq : Measurable sq := by fun_prop
  have h₁ : μ.map (sq ∘ Real.sqrt) = μ :=
    (Measure.map_congr ((ae_nonneg_of_carry_halfLine hSupp).mono fun x hx ↦
      Real.sq_sqrt hx : (sq ∘ Real.sqrt) =ᵐ[μ] id)).trans Measure.map_id
  have h₂ : μ.map (sq ∘ fun x ↦ -Real.sqrt x) = μ := by
    have he : (sq ∘ fun x ↦ -Real.sqrt x) = sq ∘ Real.sqrt := by
      funext x
      exact neg_sq (Real.sqrt x)
    rwa [he]
  change (symmetricSqrtMeasure μ).map sq = μ
  rw [symmetricSqrtMeasure, Measure.map_smul _ hsq.aemeasurable, Measure.map_add _ _ hsq,
    Measure.map_map hsq hS, Measure.map_map hsq hNS, h₁, h₂, ← two_smul ℝ≥0∞ μ, smul_smul,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]

/-- Stieltjes Carleman divergence gives uniqueness among half-line representing measures. -/
theorem measure_eq_of_stieltjesCarleman {s : ℕ → ℝ}
    (hs : StieltjesCarlemanCondition s)
    {μ ν : Measure ℝ} (hμ : RepresentsRealMoments μ s) (hν : RepresentsRealMoments ν s)
    (hμ_support : μ (Ici (0 : ℝ))ᶜ = 0) (hν_support : ν (Ici (0 : ℝ))ᶜ = 0) : μ = ν := by
  let sEven (n : ℕ) := if n % 2 = 0 then s (n / 2) else 0
  have hEven (n : ℕ) : sEven (2 * (n + 1)) = s (n + 1) := by simp [sEven]
  have hC : HamburgerCarlemanCondition sEven := by
    simpa only [HamburgerCarlemanCondition, StieltjesCarlemanCondition, hEven] using hs
  have h := measure_eq_of_hamburgerCarleman hC
    (represents_symmetricSqrtMeasure hμ hμ_support)
    (represents_symmetricSqrtMeasure hν hν_support)
  have hm := congrArg (Measure.map (fun x : ℝ ↦ x ^ 2)) h
  rwa [map_sq_symmetricSqrtMeasure hμ_support, map_sq_symmetricSqrtMeasure hν_support] at hm

end CKMA
