/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.SpecialFunctions.BesselAiryMittagLeffler.Airy.Oscillatory
public import CKMA.Analysis.SpecialFunctions.BesselAiryMittagLeffler.BesselY
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Bessel, Airy and Mittag–Leffler functions

This module reexports the Bessel second solution and the Airy function and proves
that the positive-order two-parameter Mittag–Leffler series is entire for every
complex second parameter. At parameters `(1,1)` it agrees with the exponential.

The radius estimate uses TauCeti's sectorial bound
`TauCeti.abs_log_norm_Gamma_sub_stirling_le`. The exponential specialization uses
Mathlib's Gamma factorial values and exponential series.

## Main results

* `CKMA.hasSum_mittagLeffler`, `CKMA.differentiable_mittagLeffler`, `CKMA.mittagLeffler_one_one`:
  convergence, entireness, and the exponential specialization (GAPS 49.76).
-/
public section

noncomputable section

namespace CKMA

open Filter Topology
open scoped BigOperators

/-- The two-parameter Mittag–Leffler series, with positive real first parameter in its theorems.
Reciprocals of Gamma at its poles use Mathlib's totalized value zero, as required by `1/Γ`. -/
@[expose]
def mittagLeffler (α : ℝ) (β z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / Complex.Gamma ((α : ℂ) * n + β)

/-- Unfolding lemma for `mittagLeffler`. -/
theorem mittagLeffler_def (α : ℝ) (β z : ℂ) :
    mittagLeffler α β z = ∑' n : ℕ, z ^ n / Complex.Gamma ((α : ℂ) * n + β) :=
  rfl

/-- Stirling bound for the ratio `Γ(s) / Γ(s + α)` on the half-plane `1 ≤ re s`. -/
private lemma log_norm_Gamma_div_le {α : ℝ} (hα : 0 < α) {s : ℂ} (hs : 1 ≤ s.re) :
    Real.log (‖Complex.Gamma s‖ / ‖Complex.Gamma (s + α)‖) ≤
      -α * Real.log ‖s + (α : ℂ)‖ + |s.im| * Real.pi + α + 4 := by
  let Φ : ℂ → ℝ := fun w =>
    (w.re - 1 / 2) * Real.log ‖w‖ - w.im * w.arg - w.re + Real.log (2 * Real.pi) / 2
  let t : ℂ := s + α
  have ht : 1 ≤ t.re := by
    dsimp [t]
    linarith
  have hnorm_le : ‖s‖ ≤ ‖t‖ := by
    have hsq : ‖s‖ ^ 2 ≤ ‖t‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [t, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [sq_nonneg α]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have herr (w : ℂ) (hw : 1 ≤ w.re) : |Real.log ‖Complex.Gamma w‖ - Φ w| ≤ 2 / ‖w‖ := by
    have hw0 : w ≠ 0 := by
      intro hz
      simp [hz] at hw
      linarith
    have harg : |w.arg| ≤ Real.pi / 2 :=
      (Complex.abs_arg_le_pi_div_two_iff).2 (by linarith : 0 ≤ w.re)
    have hsector : |w.arg| ≤ Real.pi - Real.pi / 2 := by
      rwa [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    have hbound := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := w) (δ := Real.pi / 2)
      (div_pos Real.pi_pos zero_lt_two) (half_lt_self Real.pi_pos) hsector hw0
    simpa [Φ, Real.cos_pi_div_two, sub_zero, one_pow, mul_one] using hbound
  have hGs : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hGt : Complex.Gamma t ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hs1 : 1 ≤ ‖s‖ := (le_trans hs (Complex.re_le_norm s))
  have ht1 : 1 ≤ ‖t‖ := (le_trans ht (Complex.re_le_norm t))
  have hlog := herr s hs
  have hlogt := herr t ht
  rw [abs_le] at hlog hlogt
  have hΦ : Φ s - Φ t =
      (s.re - 1 / 2) * (Real.log ‖s‖ - Real.log ‖t‖) - α * Real.log ‖t‖ +
        s.im * (t.arg - s.arg) + α := by
    simp only [Φ, t, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im]
    ring
  have hΔ : Φ s - Φ t ≤ -α * Real.log ‖t‖ + |s.im| * Real.pi + α := by
    rw [hΦ]
    have hlogle : Real.log ‖s‖ - Real.log ‖t‖ ≤ 0 := by
      rw [sub_nonpos]
      exact Real.log_le_log (by positivity) hnorm_le
    have hmul : (s.re - 1 / 2) * (Real.log ‖s‖ - Real.log ‖t‖) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hlogle
    have harg : s.im * (t.arg - s.arg) ≤ |s.im| * Real.pi := by
      have hsarg : |s.arg| ≤ Real.pi / 2 :=
        (Complex.abs_arg_le_pi_div_two_iff).2 (by linarith : 0 ≤ s.re)
      have htarg : |t.arg| ≤ Real.pi / 2 :=
        (Complex.abs_arg_le_pi_div_two_iff).2 (by linarith : 0 ≤ t.re)
      have hdiff : |t.arg - s.arg| ≤ Real.pi := by
        calc
          |t.arg - s.arg| ≤ |t.arg - 0| + |0 - s.arg| := abs_sub_le _ _ _
          _ = |t.arg| + |s.arg| := by simp [sub_zero, zero_sub, abs_neg]
          _ ≤ Real.pi / 2 + Real.pi / 2 := by gcongr
          _ = Real.pi := by ring
      calc
        s.im * (t.arg - s.arg) ≤ |s.im * (t.arg - s.arg)| := le_abs_self _
        _ = |s.im| * |t.arg - s.arg| := abs_mul _ _
        _ ≤ |s.im| * Real.pi := by gcongr
    linarith
  have herrs : 2 / ‖s‖ ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have herrt : 2 / ‖t‖ ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc
    Real.log (‖Complex.Gamma s‖ / ‖Complex.Gamma t‖) =
        Real.log ‖Complex.Gamma s‖ - Real.log ‖Complex.Gamma t‖ :=
      Real.log_div (norm_ne_zero_iff.mpr hGs) (norm_ne_zero_iff.mpr hGt)
    _ ≤ Φ s + 2 / ‖s‖ - (Φ t - 2 / ‖t‖) := by linarith
    _ = Φ s - Φ t + 2 / ‖s‖ + 2 / ‖t‖ := by ring
    _ ≤ -α * Real.log ‖t‖ + |s.im| * Real.pi + α + 4 := by linarith

/-- The ratio `|Γ(αn + β) / Γ(αn + β + α)|` tends to zero, for `α > 0`. -/
private lemma tendsto_norm_Gamma_div_Gamma_add {α : ℝ} (hα : 0 < α) (β : ℂ) :
    Tendsto (fun n : ℕ => ‖Complex.Gamma ((α : ℂ) * n + β)‖ /
        ‖Complex.Gamma ((α : ℂ) * n + β + α)‖) atTop (𝓝 0) := by
  have hre : Tendsto (fun n : ℕ => ((α : ℂ) * n + β).re) atTop atTop := by
    have hmul : Tendsto (fun n : ℕ => α * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hα
    have hadd : Tendsto (fun n : ℕ => α * (n : ℝ) + β.re) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop β.re hmul
    refine hadd.congr fun n => ?_
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im]
  set C : ℝ := Real.exp (|β.im| * Real.pi + α + 4)
  have hC : 0 < C := Real.exp_pos _
  have hupper : Tendsto (fun n : ℕ =>
      C / (((α : ℂ) * n + β + α).re) ^ α) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => ((α : ℂ) * n + β + α).re) atTop atTop := by
      refine Filter.tendsto_atTop_add_const_right atTop α ?_
      simpa [Complex.add_re, Complex.ofReal_re] using hre
    have hpow : Tendsto (fun n : ℕ => (((α : ℂ) * n + β + α).re) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα).comp ht
    simpa [div_eq_mul_inv] using hpow.inv_tendsto_atTop.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ => div_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  filter_upwards [hre.eventually_ge_atTop 1] with n hn
  set s : ℂ := (α : ℂ) * n + β
  have hsre : 1 ≤ s.re := hn
  have hlog := log_norm_Gamma_div_le hα hsre
  have him : s.im = β.im := by
    simp [s, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.natCast_im,
      Complex.ofReal_re]
  have hpos : 0 < ‖Complex.Gamma s‖ / ‖Complex.Gamma (s + α)‖ := by
    apply div_pos
    · exact norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
    · exact norm_pos_iff.mpr
        (Complex.Gamma_ne_zero_of_re_pos (by
          rw [Complex.add_re, Complex.ofReal_re]; linarith))
  have htpos : 0 < ‖s + (α : ℂ)‖ :=
    norm_pos_iff.mpr <| by
      intro hzero
      have : (s + (α : ℂ)).re = 0 := by simp [hzero]
      rw [Complex.add_re, Complex.ofReal_re] at this
      linarith
  rw [him] at hlog
  have hle_exp : ‖Complex.Gamma s‖ / ‖Complex.Gamma (s + α)‖ ≤
      C / ‖s + (α : ℂ)‖ ^ α := by
    rw [← Real.log_le_log_iff hpos (div_pos hC (Real.rpow_pos_of_pos htpos α))]
    rw [Real.log_div hC.ne' (Real.rpow_pos_of_pos htpos α).ne', Real.log_exp,
      Real.log_rpow htpos]
    linarith
  have hre_le : s.re + α ≤ ‖s + (α : ℂ)‖ := by
    simpa [Complex.add_re, Complex.ofReal_re] using Complex.re_le_norm (s + (α : ℂ))
  have hrpow : (s.re + α) ^ α ≤ ‖s + (α : ℂ)‖ ^ α :=
    Real.rpow_le_rpow (by linarith) hre_le hα.le
  have hden : 0 < (s.re + α) ^ α := Real.rpow_pos_of_pos (by linarith) _
  calc
    ‖Complex.Gamma s‖ / ‖Complex.Gamma (s + α)‖ ≤ C / ‖s + (α : ℂ)‖ ^ α := hle_exp
    _ ≤ C / (s.re + α) ^ α := div_le_div_of_nonneg_left hC.le hden hrpow
    _ = C / (((α : ℂ) * n + β + α).re) ^ α := by
      congr 1

/-- For `α > 0` and every complex `β`, the Mittag–Leffler function is the sum of its power series
`∑ zⁿ / Γ(αn + β)` on the whole plane. -/
theorem hasFPowerSeriesOnBall_mittagLeffler {α : ℝ} (hα : 0 < α) (β : ℂ) :
    HasFPowerSeriesOnBall (mittagLeffler α β)
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ (Complex.Gamma ((α : ℂ) * n + β))⁻¹)
      0 ⊤ := by
  let c : ℕ → ℂ := fun n => (Complex.Gamma ((α : ℂ) * n + β))⁻¹
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hre : Tendsto (fun n : ℕ => ((α : ℂ) * n + β).re) atTop atTop := by
    have hmul : Tendsto (fun n : ℕ => α * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hα
    refine (Filter.tendsto_atTop_add_const_right atTop β.re hmul).congr fun n => ?_
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im]
  have hne : ∀ᶠ n in atTop, c n ≠ 0 := by
    filter_upwards [hre.eventually_gt_atTop 0] with n hn
    exact by simp [c, inv_eq_zero, Complex.Gamma_ne_zero_of_re_pos hn]
  have hratio : Tendsto (fun n => ‖c n.succ‖ / ‖c n‖) atTop (𝓝 0) := by
    refine (tendsto_norm_Gamma_div_Gamma_add hα β).congr fun n => ?_
    simp only [c, Nat.succ_eq_add_one, norm_inv]
    have harg : (α : ℂ) * ((n + 1 : ℕ) : ℂ) + β = (α : ℂ) * n + β + α := by
      simp [Nat.cast_add, mul_add, add_left_comm, add_comm]
    rw [harg, inv_div_inv]
  have hrad : p.radius = ⊤ :=
    FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℂ c hne hratio
  have hpos : 0 < p.radius := by simp [hrad]
  have hfun : mittagLeffler α β = p.sum := by
    ext z
    rw [mittagLeffler]
    simp only [p]
    rw [← FormalMultilinearSeries.ofScalarsSum,
      FormalMultilinearSeries.ofScalars_sum_eq c z]
    simp [c, div_eq_mul_inv, smul_eq_mul, mul_comm]
  rw [hfun, ← hrad]
  exact p.hasFPowerSeriesOnBall hpos

/-- **49.76**: for `α > 0` and every complex `β`, the Mittag–Leffler series converges at every
point. -/
theorem hasSum_mittagLeffler {α : ℝ} (hα : 0 < α) (β z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n / Complex.Gamma ((α : ℂ) * n + β)) (mittagLeffler α β z) := by
  have hs := (hasFPowerSeriesOnBall_mittagLeffler hα β).hasSum
    (y := z) (by simp : z ∈ Metric.eball (0 : ℂ) ⊤)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_eq_mul_inv, mul_comm]
    using hs

/-- **49.76**: for `α > 0` and every complex `β`, the Mittag–Leffler function is entire. -/
theorem differentiable_mittagLeffler {α : ℝ} (hα : 0 < α) (β : ℂ) :
    Differentiable ℂ (mittagLeffler α β) := by
  rw [← differentiableOn_univ, ← Metric.eball_top_eq_univ (0 : ℂ)]
  exact (hasFPowerSeriesOnBall_mittagLeffler hα β).differentiableOn

/-- The exponential is the Mittag–Leffler function with parameters `(1,1)`. -/
theorem mittagLeffler_one_one (z : ℂ) : mittagLeffler 1 1 z = Complex.exp z := by
  simp only [mittagLeffler, Complex.ofReal_one, one_mul, Complex.Gamma_nat_eq_factorial]
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

end CKMA
