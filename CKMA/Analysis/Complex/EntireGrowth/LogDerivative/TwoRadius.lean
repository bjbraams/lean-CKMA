/-
Copyright (c) 2026 Stefan Kebekus and CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus, CKMA contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction

import CKMA.Analysis.Complex.EntireGrowth.LogDerivative.CircleEstimate
import CKMA.Analysis.Complex.EntireGrowth.LogDerivative.Poisson
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem

/-!
# Two-radius logarithmic derivative estimates

Choose a circle between the two prescribed radii avoiding the divisor points. The
differentiated Poisson formula bounds the logarithmic derivative on the inner circle, and
the first main theorem bounds the two terms by the characteristic at the outer radius.

* `CKMA.exists_proximity_logDeriv_le` bounds the proximity of the logarithmic derivative.

The counting and two-radius estimates adapt LogDerivTwoRadius in
[ProjectVD](https://github.com/kebekus/ProjectVD),
revision f79f01e5ee817e2f30145c2fd05cfc9256c11f4d.
-/

public noncomputable section

open Complex Filter Function MeromorphicOn Metric Real Set Topology ValueDistribution
open scoped BigOperators

namespace CKMA

/-- The norms of the nonzero divisor points in a fixed closed disk form a finite set. Every open
interval of radii inside that disk therefore contains a radius with zero boundary divisor. -/
theorem exists_radius_of_order_eq_zero_on_sphere {f : ℂ → ℂ} {R l u : ℝ}
    (hf : MeromorphicOn f (closedBall 0 R)) (hlu : l < u) (huR : u ≤ R)
    (hfin : ∀ z ∈ closedBall (0 : ℂ) R, meromorphicOrderAt f z ≠ ⊤) :
    ∃ ρ ∈ Ioo l u, ∀ z ∈ sphere (0 : ℂ) ρ, meromorphicOrderAt f z = 0 := by
  let D := divisor f (closedBall 0 R)
  have hD : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  have hN : (norm '' D.support).Finite := hD.image _
  obtain ⟨ρ, hρ⟩ := ((Set.Ioo_infinite hlu).sdiff hN).nonempty
  refine ⟨ρ, hρ.1, fun z hz ↦ ?_⟩
  have hn := mem_sphere_zero_iff_norm.1 hz
  have hzc : z ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.2
    (hn ▸ hρ.1.2.le.trans huR)
  have hz0 : D z = 0 := by
    by_contra hne
    exact hρ.2 ⟨z, mem_support.2 hne, hn⟩
  have h := hfin z hzc
  rw [divisor_apply hf hzc] at hz0
  lift meromorphicOrderAt f z to ℤ using h with n hn
  simpa only [WithTop.untop₀_coe, WithTop.coe_eq_zero] using hz0

/-- The sum of the proximity functions of `f` and `f⁻¹` for the value `⊤` is the circle average of
`|log ‖f ·‖|`. Companion of `proximity_sub_proximity_inv_eq_circleAverage`. -/
theorem proximity_add_proximity_inv_eq_circleAverage {f : ℂ → ℂ} (hf : Meromorphic f) :
    proximity f ⊤ + proximity f⁻¹ ⊤ = circleAverage (|Real.log ‖f ·‖|) 0 := by
  ext R
  rw [Pi.add_apply, proximity_top, proximity_top, ← circleAverage_add
    hf.meromorphicOn.circleIntegrable_posLog_norm hf.inv.meromorphicOn.circleIntegrable_posLog_norm]
  simp [Pi.add_def, abs_log_eq_posLog_add_posLog_inv]

/-- For `1 ≤ r`, the proximity function is bounded by the characteristic function. -/
theorem proximity_le_characteristic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {a : WithTop E} {r : ℝ} (hr : 1 ≤ r) :
    proximity f a r ≤ characteristic f a r :=
  le_add_of_nonneg_right (logCounting_nonneg hr)

/-- The logarithmic counting function is bounded by the characteristic function. -/
theorem logCounting_le_characteristic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {a : WithTop E} {r : ℝ} :
    logCounting f a r ≤ characteristic f a r :=
  le_add_of_nonneg_left (proximity_nonneg r)

/-!
## Counting Zeros and Poles in a Ball
-/

/-- The zeros and poles of a meromorphic function `f` in `ball 0 ρ`, counted with multiplicity and
weighted by `log (R / ρ)`, are bounded by the logarithmic counting functions of `f` for the values
`0` and `⊤` at any larger radius `R`. This is
`Function.locallyFinsuppWithin.sum_toClosedBall_le_logCounting`, applied to the divisor `D⁺ + D⁻`,
where `D` is the divisor of `f` on the plane. -/
theorem finsum_abs_divisor_ball_mul_log_le {f : ℂ → ℂ} {ρ R : ℝ} (hf : Meromorphic f)
    (hρ : 1 ≤ ρ) (hρR : ρ < R) :
    (∑ᶠ a, (|divisor f (ball 0 ρ) a| : ℝ)) * Real.log (R / ρ)
      ≤ logCounting f 0 R + logCounting f ⊤ R := by
  -- The comparison divisor: positive plus negative part of the divisor of `f` on the plane
  set E := (divisor f univ)⁺ + (divisor f univ)⁻ with hE_def
  have hE₀ : 0 ≤ E := add_nonneg (posPart_nonneg _) (negPart_nonneg _)
  -- Term-wise comparison: `|divisor f (ball 0 ρ) a| ≤ E.toClosedBall ρ a`
  have key : ∀ a : ℂ, (|divisor f (ball 0 ρ) a| : ℝ) ≤ (E.toClosedBall ρ a : ℝ) := by
    intro a
    have hEa : E a = |divisor f univ a| := by
      rw [hE_def, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
        Function.locallyFinsuppWithin.posPart_apply, Function.locallyFinsuppWithin.negPart_apply,
        posPart_add_negPart]
    rw [← hf.meromorphicOn.divisor_restrict (subset_univ _),
      Function.locallyFinsuppWithin.toClosedBall_apply,
      Function.locallyFinsuppWithin.restrict_apply, Function.locallyFinsuppWithin.restrict_apply]
    split_ifs with h₁ h₂
    · rw [hEa, Int.cast_abs]
    · exact absurd
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_abs_self ρ)) h₁) h₂
    · simpa using Function.locallyFinsuppWithin.le_def.1 hE₀ a
    · simp
  -- Compare the two finite sums
  have hsum : (∑ᶠ a, (|divisor f (ball 0 ρ) a| : ℝ)) ≤ ∑ᶠ z, (E.toClosedBall ρ z : ℝ) := by
    have hd_fin : (divisor f (ball 0 ρ)).support.Finite :=
      hf.meromorphicOn.divisor_ball_support_finite
    refine finsum_le_finsum ?_ ?_ key
    · refine hd_fin.subset fun a ha ↦ ?_
      simpa only [mem_support, ne_eq, abs_eq_zero, Int.cast_eq_zero] using ha
    · refine (Function.locallyFinsuppWithin.finiteSupport (E.toClosedBall ρ)
        (isCompact_closedBall 0 |ρ|)).subset fun a ha ↦ ?_
      simpa only [mem_support, ne_eq, Int.cast_eq_zero] using ha
  -- The counting function of `E` splits as `N(R, 0) + N(R, ∞)`
  have hsplit : Function.locallyFinsuppWithin.logCounting E R
      = logCounting f 0 R + logCounting f ⊤ R := by
    rw [hE_def, map_add, logCounting_zero, logCounting_top]
    rfl
  have hlog₀ : 0 ≤ Real.log (R / ρ) := Real.log_nonneg ((one_le_div₀ (by linarith)).2 hρR.le)
  calc (∑ᶠ a, (|divisor f (ball 0 ρ) a| : ℝ)) * Real.log (R / ρ)
      ≤ (∑ᶠ z, (E.toClosedBall ρ z : ℝ)) * Real.log (R / ρ) :=
        mul_le_mul_of_nonneg_right hsum hlog₀
    _ ≤ Function.locallyFinsuppWithin.logCounting E R :=
        Function.locallyFinsuppWithin.sum_toClosedBall_le_logCounting hE₀ hρ hρR
    _ = logCounting f 0 R + logCounting f ⊤ R := hsplit

private lemma circleAverage_abs_log_norm_le {f : ℂ → ℂ} {ρ R : ℝ} (hf : Meromorphic f)
    (hρ : 1 ≤ ρ) (hρR : ρ ≤ R) :
    circleAverage (fun ζ ↦ |Real.log ‖f ζ‖|) 0 ρ
      ≤ 2 * characteristic f ⊤ R
        + max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have h₁ := congrFun (proximity_add_proximity_inv_eq_circleAverage hf) ρ
  have h₂ := proximity_le_characteristic (f := f) (a := ⊤) hρ
  have h₃ := proximity_le_characteristic (f := f⁻¹) (a := ⊤) hρ
  have h₄ := (abs_le.1 (characteristic_sub_characteristic_inv_le hf (R := ρ))).1
  have h₅ : characteristic f ⊤ ρ ≤ characteristic f ⊤ R :=
    characteristic_monotoneOn hf (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) hρR
  simp only [Pi.add_apply] at h₁
  linarith

/-!
## The Divisor Mass

The total mass of the divisor of `f` on `ball 0 ρ`, weighted by `R - ρ`, is bounded by the
characteristic function at radius `R`, using the counting estimate and the First Main Theorem.
-/

private lemma finsum_abs_divisor_le {f : ℂ → ℂ} {ρ R : ℝ} (hf : Meromorphic f)
    (hρ : 1 ≤ ρ) (hρR : ρ < R) :
    (∑ᶠ a, (|divisor f (ball 0 ρ) a| : ℝ)) * (R - ρ)
      ≤ R * (2 * characteristic f ⊤ R
        + max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) := by
  have hρ₀ : (0 : ℝ) < ρ := by linarith
  have hR₀ : (0 : ℝ) < R := by linarith
  have hN₀ : 0 ≤ ∑ᶠ a, (|divisor f (ball 0 ρ) a| : ℝ) := finsum_nonneg fun a ↦ abs_nonneg _
  -- The counting estimate
  have h₁ := finsum_abs_divisor_ball_mul_log_le hf hρ hρR
  -- `(R - ρ) / R ≤ log (R / ρ)`
  have h₂ : R - ρ ≤ Real.log (R / ρ) * R := by
    rw [← div_le_iff₀ hR₀, sub_div, div_self hR₀.ne']
    simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos hR₀ hρ₀)
  -- The First Main Theorem
  have h₃ : logCounting f ⊤ R ≤ characteristic f ⊤ R := logCounting_le_characteristic
  have h₄ : logCounting f 0 R ≤ characteristic f ⊤ R
      + max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
    have h₅ : logCounting f⁻¹ ⊤ R ≤ characteristic f⁻¹ ⊤ R := logCounting_le_characteristic
    have h₆ := (abs_le.1 (characteristic_sub_characteristic_inv_le hf (R := R))).1
    rw [← logCounting_inv]
    linarith
  calc (∑ᶠ a, (|divisor f (ball 0 ρ) a| : ℝ)) * (R - ρ)
      ≤ (∑ᶠ a, (|divisor f (ball 0 ρ) a| : ℝ)) * (Real.log (R / ρ) * R) := by gcongr
    _ = (∑ᶠ a, (|divisor f (ball 0 ρ) a| : ℝ)) * Real.log (R / ρ) * R := by ring
    _ ≤ (logCounting f 0 R + logCounting f ⊤ R) * R := by gcongr
    _ ≤ (2 * characteristic f ⊤ R
        + max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) * R := by
        gcongr ?_ * _
        linarith
    _ = R * (2 * characteristic f ⊤ R
        + max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) := mul_comm _ _

/-!
## The Degenerate Case

If `f` vanishes away from a discrete set, then so does `logDeriv f`, and its proximity function
vanishes.
-/

private lemma proximity_logDeriv_eq_zero {f : ℂ → ℂ} {r : ℝ} (hf : Meromorphic f)
    (hdeg : ∃ u, meromorphicOrderAt f u = ⊤) (hr : r ≠ 0) :
    proximity (logDeriv f) ⊤ r = 0 := by
  have h₁ : logDeriv f =ᶠ[codiscrete ℂ] logDeriv (fun _ ↦ (0 : ℂ)) :=
    logDeriv_congr_codiscrete (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.1 hdeg)
  rw [proximity_congr_codiscrete h₁ hr, logDeriv_const, Pi.zero_def, proximity_const]
  simp

/-!
## The Two-Radius Estimate (Theorem T1)
-/

/-- The angular logarithmic mass in the differentiated Poisson formula. -/
private def circleLogNormMass (f : ℂ → ℂ) (ρ : ℝ) : ℝ :=
  circleAverage (fun ζ ↦ |Real.log ‖f ζ‖|) 0 ρ

/-- The total variation of the divisor in the open disk. -/
private def diskDivisorMass (f : ℂ → ℂ) (ρ : ℝ) : ℝ :=
  ∑ᶠ a, (|divisor f (ball 0 ρ) a| : ℝ)

/-- The boundary logarithmic mass and interior divisor control the proximity. -/
private theorem proximity_logDeriv_le_of_circle {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : ∀ u, meromorphicOrderAt f u ≠ ⊤) {r ρ : ℝ} (hr : 1 ≤ r) (hrρ : r < ρ)
    (hb : ∀ z ∈ sphere (0 : ℂ) ρ, meromorphicOrderAt f z = 0) :
    proximity (logDeriv f) ⊤ r ≤
      log⁺ (2 * ρ / (ρ - r) ^ 2 * circleLogNormMass f ρ + diskDivisorMass f ρ * (ρ - r)⁻¹) +
        2 * log⁺ (diskDivisorMass f ρ) + 8 * Real.log 2 := by
  let K := 2 * ρ / (ρ - r) ^ 2 * circleLogNormMass f ρ
  let β := (ρ - r)⁻¹
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hρ₀ : 0 < ρ := hr₀.trans hrρ
  have hd_fin : (divisor f (ball 0 ρ)).support.Finite :=
    hf.meromorphicOn.divisor_ball_support_finite
  let s := hd_fin.toFinset
  let m (a : ℂ) := (|divisor f (ball 0 ρ) a| : ℝ)
  let N := ∑ a ∈ s, m a
  have hN : diskDivisorMass f ρ = N := by
    unfold diskDivisorMass
    refine finsum_eq_sum_of_support_subset _ fun a ha ↦ ?_
    rw [Finite.coe_toFinset]
    simpa only [mem_support, ne_eq, abs_eq_zero, Int.cast_eq_zero] using ha
  have hpoint : ∀ᶠ w in codiscreteWithin (sphere (0 : ℂ) r),
      ‖logDeriv f w‖ ≤ (K + N * β) + ∑ a ∈ s, m a * ‖w - a‖⁻¹ := by
    filter_upwards [eventually_norm_logDeriv_le (hf.meromorphicOn (s := closedBall 0 ρ))
      (fun u _ ↦ hord u) hb hrρ] with w hw
    have hsupp : support (fun a ↦ m a * (‖w - a‖⁻¹ + β)) ⊆ ↑s := by
      rw [Finite.coe_toFinset]
      intro a ha
      exact mem_support.2 fun h₀ ↦ (mem_support.1 ha) (by simp [m, h₀])
    calc ‖logDeriv f w‖
        ≤ K + ∑ᶠ a, m a * (‖w - a‖⁻¹ + β) := hw
      _ = (K + N * β) + ∑ a ∈ s, m a * ‖w - a‖⁻¹ := by
          rw [finsum_eq_sum_of_support_subset _ hsupp]
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, N]
          ring
  have hK : 0 ≤ K := mul_nonneg (by positivity)
    (circleAverage_nonneg_of_nonneg fun z _ ↦ abs_nonneg _)
  have hN₀ : 0 ≤ N := Finset.sum_nonneg fun a _ ↦ abs_nonneg _
  have hβ : 0 ≤ β := inv_nonneg.2 (sub_nonneg.2 hrρ.le)
  rw [proximity_top, hN]
  have h := circleAverage_posLog_norm_le_of_le_add_sum_inv_norm_sub hr₀
    (add_nonneg hK (mul_nonneg hN₀ hβ)) (s := s) (m := m)
    (fun a ha ↦ by
      dsimp only [m]
      exact_mod_cast Int.one_le_abs (mem_support.1 (hd_fin.mem_toFinset.1 ha)))
    hf.logDeriv.meromorphicOn.circleIntegrable_posLog_norm hpoint
  have hZero : log⁺ r⁻¹ = 0 := by
    rw [posLog_eq_zero_iff, abs_of_pos (inv_pos.2 hr₀)]
    exact inv_le_one_of_one_le₀ hr
  rwa [hZero, add_zero] at h

/-- The logarithm of the inverse gap between the chosen intermediate and inner radii
is controlled by the original gap. -/
private theorem posLog_inverse_radiusGap_le {r ρ R : ℝ} (hrR : r < R)
    (hgap : (R - r) / 4 ≤ ρ - r) :
    log⁺ (ρ - r)⁻¹ ≤ 2 * Real.log 2 + log⁺ (R - r)⁻¹ := by
  have hβ₀ : 0 ≤ (ρ - r)⁻¹ := inv_nonneg.2 (by linarith)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h₁ : (ρ - r)⁻¹ ≤ 4 * (R - r)⁻¹ := by
    rw [← div_eq_mul_inv, ← inv_div]
    exact inv_anti₀ (by positivity) hgap
  have h₂ := posLog_le_posLog (neg_one_lt_zero.le.trans hβ₀) h₁
  have h₃ := posLog_nat_mul (n := 4) (x := (R - r)⁻¹)
  norm_num at h₃
  linarith

/-- The logarithm of the kernel constant is controlled by the outer characteristic
and the inverse radius gap. -/
private theorem posLog_kernel_le {ρ r R A T c_f : ℝ} (hρ : 0 < ρ)
    (hR : 1 ≤ R) (hρR : ρ ≤ R) (hA : 0 ≤ A) (hAle : A ≤ 2 * T + c_f)
    (hlogβ : log⁺ (ρ - r)⁻¹ ≤ 2 * Real.log 2 + log⁺ (R - r)⁻¹) :
    log⁺ (2 * ρ / (ρ - r) ^ 2 * A) ≤
      7 * Real.log 2 + Real.log R + 2 * log⁺ (R - r)⁻¹ + log⁺ T + log⁺ c_f := by
  have two_mul_le (x : ℝ) : log⁺ (2 * x) ≤ Real.log 2 + log⁺ x := by
    simpa using posLog_nat_mul (n := 2) (x := x)
  have hlogA : log⁺ A ≤ 2 * Real.log 2 + log⁺ T + log⁺ c_f := by
    have h₁ : log⁺ A ≤ Real.log 2 + log⁺ (2 * T) + log⁺ c_f :=
      (posLog_le_posLog (neg_one_lt_zero.le.trans hA) hAle).trans posLog_add
    linarith [two_mul_le T]
  let β := (ρ - r)⁻¹
  have h₁ : 2 * ρ / (ρ - r) ^ 2 * A = 2 * ρ * β ^ 2 * A := by
    dsimp only [β]
    rw [div_eq_mul_inv, ← inv_pow]
  have h₂ : log⁺ (2 * ρ) ≤ Real.log 2 + Real.log R := by
    have h₃ : log⁺ ρ ≤ Real.log R :=
      (posLog_le_posLog (by linarith) hρR).trans_eq
        (posLog_eq_log (by rw [abs_of_pos (zero_lt_one.trans_le hR)]; exact hR))
    linarith [two_mul_le ρ]
  have h₄ : log⁺ (β ^ 2) = 2 * log⁺ β := by rw [posLog_pow]; norm_num
  calc log⁺ (2 * ρ / (ρ - r) ^ 2 * A) = log⁺ (2 * ρ * β ^ 2 * A) := by rw [h₁]
    _ ≤ log⁺ (2 * ρ * β ^ 2) + log⁺ A := posLog_mul
    _ ≤ log⁺ (2 * ρ) + log⁺ (β ^ 2) + log⁺ A := by
        linarith [posLog_mul (x := 2 * ρ) (y := β ^ 2)]
    _ ≤ 7 * Real.log 2 + Real.log R + 2 * log⁺ (R - r)⁻¹ + log⁺ T + log⁺ c_f := by
        rw [h₄]
        exact by dsimp only [β]; linarith

/-- The logarithm of the total divisor mass is controlled by the outer characteristic
and the inverse radius gap. -/
private theorem posLog_divisorMass_le {r R N T c_f : ℝ} (hR : 1 ≤ R)
    (hN₀ : 0 ≤ N) (hN_le : N ≤ (2 * T + c_f) * (4 * R * (R - r)⁻¹)) :
    log⁺ N ≤ 4 * Real.log 2 + Real.log R + log⁺ (R - r)⁻¹ + log⁺ T + log⁺ c_f := by
  have two_mul_le (x : ℝ) : log⁺ (2 * x) ≤ Real.log 2 + log⁺ x := by
    simpa using posLog_nat_mul (n := 2) (x := x)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h₁ : log⁺ (2 * T + c_f) ≤ 2 * Real.log 2 + log⁺ T + log⁺ c_f := by
    linarith [posLog_add (x := 2 * T) (y := c_f), two_mul_le T]
  have h₂ : log⁺ (4 * R * (R - r)⁻¹) ≤ 2 * Real.log 2 + Real.log R + log⁺ (R - r)⁻¹ := by
    have h₃ : log⁺ (4 * R) ≤ 2 * Real.log 2 + Real.log R := by
      have h₄ := posLog_nat_mul (n := 4) (x := R)
      norm_num at h₄
      rwa [hlog4, posLog_eq_log (x := R) (by rw [abs_of_pos (zero_lt_one.trans_le hR)]; exact hR)]
        at h₄
    linarith [posLog_mul (x := 4 * R) (y := (R - r)⁻¹)]
  calc log⁺ N ≤ log⁺ ((2 * T + c_f) * (4 * R * (R - r)⁻¹)) :=
        posLog_le_posLog (neg_one_lt_zero.le.trans hN₀) hN_le
    _ ≤ log⁺ (2 * T + c_f) + log⁺ (4 * R * (R - r)⁻¹) := posLog_mul
    _ ≤ _ := by linarith

/-- An intermediate radius with zero boundary divisor yields a two-radius bound. -/
private theorem proximity_logDeriv_le_of_intermediate_circle {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : ∀ u, meromorphicOrderAt f u ≠ ⊤) {r R : ℝ} (hr : 1 ≤ r) (hrR : r < R) :
    proximity (logDeriv f) ⊤ r ≤
      4 * log⁺ (characteristic f ⊤ R) + 4 * Real.log R + 6 * log⁺ (R - r)⁻¹ +
        (30 * Real.log 2 +
          4 * log⁺ (max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|)) := by
  have h₀ : r + (R - r) / 4 < R - (R - r) / 4 := by linarith
  obtain ⟨ρ, ⟨hρl, hρu⟩, hB⟩ := exists_radius_of_order_eq_zero_on_sphere (R := R)
    hf.meromorphicOn h₀ (by linarith) (fun u _ ↦ hord u)
  have hρ : r < ρ := by linarith
  have hρR : ρ < R := by linarith
  let c_f := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  let T := characteristic f ⊤ R
  let N := diskDivisorMass f ρ
  let A := circleLogNormMass f ρ
  let K := 2 * ρ / (ρ - r) ^ 2 * A
  let β := (ρ - r)⁻¹
  have hR : 1 ≤ R := hr.trans hrR.le
  have hN : 0 ≤ N := finsum_nonneg fun a ↦ abs_nonneg _
  have hNle : N ≤ (2 * T + c_f) * (4 * R * (R - r)⁻¹) := by
    have hh := finsum_abs_divisor_le hf (by linarith : 1 ≤ ρ) hρR
    have hq : N * ((R - r) / 4) ≤ R * (2 * T + c_f) :=
      (mul_le_mul_of_nonneg_left (by linarith : (R - r) / 4 ≤ R - ρ) hN).trans hh
    calc N ≤ R * (2 * T + c_f) / ((R - r) / 4) := (le_div_iff₀ (by positivity)).2 hq
      _ = _ := by rw [div_div_eq_mul_div, div_eq_mul_inv]; ring
  have hβ : log⁺ β ≤ 2 * Real.log 2 + log⁺ (R - r)⁻¹ :=
    posLog_inverse_radiusGap_le hrR (by linarith)
  have hA : A ≤ 2 * T + c_f := circleAverage_abs_log_norm_le hf (by linarith) hρR.le
  have hA₀ : 0 ≤ A := circleAverage_nonneg_of_nonneg fun z _ ↦ abs_nonneg _
  have hK := posLog_kernel_le (by linarith) hR hρR.le hA₀ hA hβ
  have hlogN := posLog_divisorMass_le hR hN hNle
  have hS : log⁺ (K + N * β) ≤ Real.log 2 + log⁺ K + log⁺ N + log⁺ β := by
    linarith [posLog_add (x := K) (y := N * β), posLog_mul (x := N) (y := β)]
  have h : proximity (logDeriv f) ⊤ r ≤ log⁺ (K + N * β) + 2 * log⁺ N + 8 * Real.log 2 :=
    proximity_logDeriv_le_of_circle hf hord hr hρ hB
  change _ ≤ 4 * log⁺ T + 4 * Real.log R + 6 * log⁺ (R - r)⁻¹ + (30 * Real.log 2 + 4 * log⁺ c_f)
  exact by linarith

/-- Two-radius logarithmic derivative estimate, uniform in 1 ≤ r < R. -/
theorem exists_proximity_logDeriv_le {f : ℂ → ℂ} (hf : Meromorphic f) :
    ∃ c, 0 ≤ c ∧ ∀ r R : ℝ, 1 ≤ r → r < R →
      proximity (logDeriv f) ⊤ r
        ≤ c * (log⁺ (characteristic f ⊤ R) + Real.log R + log⁺ (R - r)⁻¹ + 1) := by
  by_cases hdeg : ∃ u, meromorphicOrderAt f u = ⊤
  · refine ⟨1, zero_le_one, fun r R hr hrR ↦ ?_⟩
    rw [proximity_logDeriv_eq_zero hf hdeg (by linarith), one_mul]
    exact add_nonneg (add_nonneg (add_nonneg posLog_nonneg
      (Real.log_nonneg (hr.trans hrR.le))) posLog_nonneg) zero_le_one
  push Not at hdeg
  let C := 30 * Real.log 2 +
    4 * log⁺ (max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|)
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg one_le_two))
    (mul_nonneg (by norm_num) posLog_nonneg)
  refine ⟨6 + C, by positivity, fun r R hr hrR ↦ ?_⟩
  have h := proximity_logDeriv_le_of_intermediate_circle hf hdeg hr hrR
  have h₁ : 0 ≤ log⁺ (characteristic f ⊤ R) := posLog_nonneg
  have h₂ : 0 ≤ log⁺ (R - r)⁻¹ := posLog_nonneg
  have h₃ : 0 ≤ Real.log R := Real.log_nonneg (hr.trans hrR.le)
  exact h.trans (by nlinarith [mul_nonneg hC h₁, mul_nonneg hC h₂, mul_nonneg hC h₃])

end CKMA
