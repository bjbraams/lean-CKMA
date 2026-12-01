/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Airy power series

The Airy series with prescribed initial data converges on the whole complex plane.
The three-step coefficient recurrence yields Airy's equation by termwise differentiation.
The Gamma-normalized initial data define `CKMA.airyAi`.

## Main definitions

* `CKMA.airySeriesCoefficient`, `CKMA.airySeries`: power series with given initial data.
* `CKMA.airyAi`: the Airy function with its standard Gamma normalization.

## Main results

* `CKMA.hasFPowerSeriesOnBall_airySeries`, `CKMA.hasSum_airySeries`: convergence on the whole plane.
* `CKMA.airySeries_ode`, `CKMA.airySeries_zero`, `CKMA.deriv_airySeries_zero`: the equation and
  initial values.

The termwise derivative API is `HasFPowerSeriesOnBall.deriv_ofScalars` from TauCeti.
-/

public section

noncomputable section

namespace CKMA

open Filter Topology
open scoped BigOperators

/-- Coefficients for the Airy initial-value problem `y''=zy`, with `y(0)=a₀`, `y'(0)=a₁`. -/
@[expose]
def airySeriesCoefficient (a₀ a₁ : ℂ) (n : ℕ) : ℂ :=
  if n % 3 = 0 then a₀ /
    ∏ k ∈ Finset.range (n / 3), ((3 * k + 3 : ℕ) : ℂ) * ((3 * k + 2 : ℕ) : ℂ)
  else if n % 3 = 1 then a₁ /
    ∏ k ∈ Finset.range (n / 3), ((3 * k + 4 : ℕ) : ℂ) * ((3 * k + 3 : ℕ) : ℂ)
  else 0

/-- The canonical Airy power-series solution with specified initial data. -/
@[expose]
def airySeries (a₀ a₁ z : ℂ) : ℂ := ∑' n, airySeriesCoefficient a₀ a₁ n * z ^ n

/-- The decaying Airy function with the standard Gamma normalization at zero. -/
@[expose]
def airyAi (z : ℂ) : ℂ :=
  airySeries ((3 : ℂ) ^ (-(2 : ℂ) / 3) / Complex.Gamma (2 / 3))
    (-((3 : ℂ) ^ (-(1 : ℂ) / 3)) / Complex.Gamma (1 / 3)) z

/-- Unfolding lemma for `airySeriesCoefficient`. -/
theorem airySeriesCoefficient_def (a₀ a₁ : ℂ) (n : ℕ) :
    airySeriesCoefficient a₀ a₁ n =
      if n % 3 = 0 then a₀ /
        ∏ k ∈ Finset.range (n / 3), ((3 * k + 3 : ℕ) : ℂ) * ((3 * k + 2 : ℕ) : ℂ)
      else if n % 3 = 1 then a₁ /
        ∏ k ∈ Finset.range (n / 3), ((3 * k + 4 : ℕ) : ℂ) * ((3 * k + 3 : ℕ) : ℂ)
      else 0 :=
  rfl

/-- Unfolding lemma for `airySeries`. -/
theorem airySeries_def (a₀ a₁ z : ℂ) :
    airySeries a₀ a₁ z = ∑' n, airySeriesCoefficient a₀ a₁ n * z ^ n :=
  rfl

/-- Unfolding lemma for `airyAi`: the Airy series with initial data
`Ai(0) = 3^{-2/3} / Γ(2/3)` and `Ai'(0) = -3^{-1/3} / Γ(1/3)`. -/
theorem airyAi_def (z : ℂ) :
    airyAi z = airySeries ((3 : ℂ) ^ (-(2 : ℂ) / 3) / Complex.Gamma (2 / 3))
      (-((3 : ℂ) ^ (-(1 : ℂ) / 3)) / Complex.Gamma (1 / 3)) z :=
  rfl

/-- The constant Airy coefficient is the initial value `a₀`. -/
@[simp]
theorem airySeriesCoefficient_zero (a₀ a₁ : ℂ) :
    airySeriesCoefficient a₀ a₁ 0 = a₀ := by
  have hmod : 0 % 3 = 0 := by decide
  have hdiv : 0 / 3 = 0 := by decide
  simp [airySeriesCoefficient, hmod, hdiv, div_one]

/-- The linear Airy coefficient is the initial slope `a₁`. -/
@[simp]
theorem airySeriesCoefficient_one (a₀ a₁ : ℂ) :
    airySeriesCoefficient a₀ a₁ 1 = a₁ := by
  have hmod : 1 % 3 = 1 := by decide
  have hdiv : 1 / 3 = 0 := by decide
  simp [airySeriesCoefficient, hmod, hdiv, div_one]

/-- The Airy coefficients are bounded by `(‖a₀‖ + ‖a₁‖) / ⌊n/3⌋!`. -/
private lemma airySeriesCoefficient_norm_le (a₀ a₁ : ℂ) (n : ℕ) :
    ‖airySeriesCoefficient a₀ a₁ n‖ ≤ (‖a₀‖ + ‖a₁‖) / ((n / 3).factorial : ℝ) := by
  have htri : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
    have := Nat.mod_lt n (by decide : 0 < 3)
    omega
  have hpair {k a b : ℕ} (ha : k + 1 ≤ a) (hb : 1 ≤ b) :
      (k + 1 : ℝ) ≤ ((a * b : ℕ) : ℝ) := by
    have hmul : (k + 1 : ℝ) * 1 ≤ (a : ℝ) * (b : ℝ) :=
      mul_le_mul (by exact_mod_cast ha) (by exact_mod_cast hb) zero_le_one
        (by exact_mod_cast (Nat.zero_le a))
    simpa [Nat.cast_mul] using hmul
  rcases htri with hmod | hmod | hmod
  · rw [airySeriesCoefficient, ite_eq_left hmod, norm_div, norm_prod]
    have hge : ((n / 3).factorial : ℝ) ≤
        ∏ k ∈ Finset.range (n / 3), (((3 * k + 3) * (3 * k + 2) : ℕ) : ℝ) := by
      rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun k _ => ?_
      simp only [Nat.cast_add, Nat.cast_one]
      have ha : k + 1 ≤ 3 * k + 3 := by omega
      have hb : 1 ≤ 3 * k + 2 := by omega
      exact hpair ha hb
    have hnorm : ∀ k ∈ Finset.range (n / 3),
        ‖((3 * k + 3 : ℕ) : ℂ) * ((3 * k + 2 : ℕ) : ℂ)‖ =
          (((3 * k + 3) * (3 * k + 2) : ℕ) : ℝ) := by
      intro k _
      rw [norm_mul, norm_natCast, norm_natCast, Nat.cast_mul]
    rw [Finset.prod_congr rfl hnorm]
    calc
      ‖a₀‖ / ∏ k ∈ Finset.range (n / 3), (((3 * k + 3) * (3 * k + 2) : ℕ) : ℝ) ≤
          ‖a₀‖ / ((n / 3).factorial : ℝ) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hge
      _ ≤ (‖a₀‖ + ‖a₁‖) / ((n / 3).factorial : ℝ) := by
        gcongr
        exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [airySeriesCoefficient, ite_eq_right (by omega), ite_eq_left hmod, norm_div, norm_prod]
    have hge : ((n / 3).factorial : ℝ) ≤
        ∏ k ∈ Finset.range (n / 3), (((3 * k + 4) * (3 * k + 3) : ℕ) : ℝ) := by
      rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun k _ => ?_
      simp only [Nat.cast_add, Nat.cast_one]
      have ha : k + 1 ≤ 3 * k + 4 := by omega
      have hb : 1 ≤ 3 * k + 3 := by omega
      exact hpair ha hb
    have hnorm : ∀ k ∈ Finset.range (n / 3),
        ‖((3 * k + 4 : ℕ) : ℂ) * ((3 * k + 3 : ℕ) : ℂ)‖ =
          (((3 * k + 4) * (3 * k + 3) : ℕ) : ℝ) := by
      intro k _
      rw [norm_mul, norm_natCast, norm_natCast, Nat.cast_mul]
    rw [Finset.prod_congr rfl hnorm]
    calc
      ‖a₁‖ / ∏ k ∈ Finset.range (n / 3), (((3 * k + 4) * (3 * k + 3) : ℕ) : ℝ) ≤
          ‖a₁‖ / ((n / 3).factorial : ℝ) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hge
      _ ≤ (‖a₀‖ + ‖a₁‖) / ((n / 3).factorial : ℝ) := by
        gcongr
        exact le_add_of_nonneg_left (norm_nonneg _)
  · rw [airySeriesCoefficient]
    split_ifs with h0 h1
    · omega
    · omega
    · rw [norm_zero]
      positivity

/-- A sequence is summable if its restrictions to the three residue classes modulo `3` are. -/
theorem summable_of_summable_three_mul_add {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] {f : ℕ → α}
    (h0 : Summable fun m => f (3 * m)) (h1 : Summable fun m => f (3 * m + 1))
    (h2 : Summable fun m => f (3 * m + 2)) : Summable f := by
  classical
  let e0 : ℕ → ℕ := fun m => 3 * m
  let e1 : ℕ → ℕ := fun m => 3 * m + 1
  let e2 : ℕ → ℕ := fun m => 3 * m + 2
  have i0 : Function.Injective e0 := mul_right_injective₀ three_ne_zero
  have i1 : Function.Injective e1 := fun a b hab => by
    dsimp [e1] at hab
    exact mul_right_injective₀ three_ne_zero (Nat.add_right_cancel hab)
  have i2 : Function.Injective e2 := fun a b hab => by
    dsimp [e2] at hab
    exact mul_right_injective₀ three_ne_zero (Nat.add_right_cancel hab)
  have hsum := ((summable_extend_zero i0).mpr h0).add
    (((summable_extend_zero i1).mpr h1).add ((summable_extend_zero i2).mpr h2))
  refine Summable.congr hsum fun n => ?_
  generalize hq : n / 3 = q
  have htri : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
    have := Nat.mod_lt n (by decide : 0 < 3)
    omega
  rcases htri with h | h | h
  · have hn : n = e0 q := by dsimp [e0]; omega
    have ho1 : e0 q ∉ Set.range e1 := by rintro ⟨m, hm⟩; dsimp [e0, e1] at hm; omega
    have ho2 : e0 q ∉ Set.range e2 := by rintro ⟨m, hm⟩; dsimp [e0, e2] at hm; omega
    rw [hn, i0.extend_apply, Function.extend_apply' _ _ _ ho1, Function.extend_apply' _ _ _ ho2]
    simp [e0]
  · have hn : n = e1 q := by dsimp [e1]; omega
    have ho0 : e1 q ∉ Set.range e0 := by rintro ⟨m, hm⟩; dsimp [e0, e1] at hm; omega
    have ho2 : e1 q ∉ Set.range e2 := by rintro ⟨m, hm⟩; dsimp [e1, e2] at hm; omega
    rw [hn, i1.extend_apply, Function.extend_apply' _ _ _ ho0, Function.extend_apply' _ _ _ ho2]
    simp [e1]
  · have hn : n = e2 q := by dsimp [e2]; omega
    have ho0 : e2 q ∉ Set.range e0 := by rintro ⟨m, hm⟩; dsimp [e0, e2] at hm; omega
    have ho1 : e2 q ∉ Set.range e1 := by rintro ⟨m, hm⟩; dsimp [e1, e2] at hm; omega
    rw [hn, i2.extend_apply, Function.extend_apply' _ _ _ ho0, Function.extend_apply' _ _ _ ho1]
    simp [e2]

/-- The Airy coefficients are dominated by `(‖a₀‖ + ‖a₁‖) / ⌊n/3⌋!`, so their power series
converges absolutely for every radius. -/
private lemma summable_norm_airySeriesCoefficient_mul_pow (a₀ a₁ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    Summable fun n => ‖airySeriesCoefficient a₀ a₁ n‖ * r ^ n := by
  refine summable_of_summable_three_mul_add ?_ ?_ ?_
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
      ((Real.summable_pow_div_factorial (r ^ 3)).mul_left (‖a₀‖ + ‖a₁‖))
    have hdiv : (3 * m) / 3 = m := by omega
    have hle := airySeriesCoefficient_norm_le a₀ a₁ (3 * m)
    rw [hdiv] at hle
    calc
      ‖airySeriesCoefficient a₀ a₁ (3 * m)‖ * r ^ (3 * m) ≤
          ((‖a₀‖ + ‖a₁‖) / (m.factorial : ℝ)) * (r ^ 3) ^ m := by
        rw [pow_mul]
        exact mul_le_mul_of_nonneg_right hle (pow_nonneg (pow_nonneg hr 3) m)
      _ = (‖a₀‖ + ‖a₁‖) * ((r ^ 3) ^ m / m.factorial) := by
        rw [div_mul_eq_mul_div, ← mul_div_assoc]
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
      ((Real.summable_pow_div_factorial (r ^ 3)).mul_left ((‖a₀‖ + ‖a₁‖) * r))
    have hdiv : (3 * m + 1) / 3 = m := by omega
    have hle := airySeriesCoefficient_norm_le a₀ a₁ (3 * m + 1)
    rw [hdiv] at hle
    calc
      ‖airySeriesCoefficient a₀ a₁ (3 * m + 1)‖ * r ^ (3 * m + 1) ≤
          ((‖a₀‖ + ‖a₁‖) / (m.factorial : ℝ)) * (r * (r ^ 3) ^ m) := by
        rw [pow_succ', pow_mul]
        exact mul_le_mul_of_nonneg_right hle (mul_nonneg hr (pow_nonneg (pow_nonneg hr 3) m))
      _ = (‖a₀‖ + ‖a₁‖) * r * ((r ^ 3) ^ m / m.factorial) := by
        rw [div_mul_eq_mul_div, ← mul_assoc, ← mul_div_assoc]
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) summable_zero
    have hmod : (3 * m + 2) % 3 = 2 := by omega
    simp [airySeriesCoefficient, hmod]

/-- The Airy power series converges at every point. -/
private lemma summable_airySeries_term (a₀ a₁ z : ℂ) :
    Summable fun n => airySeriesCoefficient a₀ a₁ n * z ^ n := by
  refine Summable.of_norm_bounded
      (summable_norm_airySeriesCoefficient_mul_pow a₀ a₁ (norm_nonneg z)) fun n => ?_
  rw [norm_mul, norm_pow]

/-- The three-step recurrence `c_{n+3}(n+3)(n+2) = c_n` built into the Airy coefficients. -/
theorem airySeriesCoefficient_recurrence (a₀ a₁ : ℂ) (n : ℕ) :
    airySeriesCoefficient a₀ a₁ (n + 3) * ((n + 3 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) =
      airySeriesCoefficient a₀ a₁ n := by
  have hmod : (n + 3) % 3 = n % 3 := by omega
  have hdiv : (n + 3) / 3 = n / 3 + 1 := by omega
  have htri : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
    have := Nat.mod_lt n (by decide : 0 < 3)
    omega
  rcases htri with h0 | h1 | h2
  · have hlast : 3 * (n / 3) + 3 = n + 3 := by omega
    have hprev : 3 * (n / 3) + 2 = n + 2 := by omega
    rw [airySeriesCoefficient, hmod, ite_eq_left h0, airySeriesCoefficient, ite_eq_left h0, hdiv,
      Finset.prod_range_succ]
    set P : ℂ := ∏ k ∈ Finset.range (n / 3), ((3 * k + 3 : ℕ) : ℂ) * ((3 * k + 2 : ℕ) : ℂ)
    set L : ℂ := ((3 * (n / 3) + 3 : ℕ) : ℂ) * ((3 * (n / 3) + 2 : ℕ) : ℂ)
    have hL : L = ((n + 3 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) := by
      simp [L, hlast, hprev]
    have hL0 : L ≠ 0 := by
      rw [hL]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    calc
      a₀ / (P * L) * ((n + 3 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)
          = a₀ * (((n + 3 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)) / (P * L) := by
            rw [mul_assoc, div_mul_eq_mul_div]
      _ = a₀ * L / (P * L) := by rw [← hL]
      _ = a₀ / P := mul_div_mul_right a₀ P hL0
  · have hlast : 3 * (n / 3) + 4 = n + 3 := by omega
    have hprev : 3 * (n / 3) + 3 = n + 2 := by omega
    rw [airySeriesCoefficient, hmod, ite_eq_right (by omega), ite_eq_left h1,
      airySeriesCoefficient, ite_eq_right (by omega), ite_eq_left h1, hdiv, Finset.prod_range_succ]
    set P : ℂ := ∏ k ∈ Finset.range (n / 3), ((3 * k + 4 : ℕ) : ℂ) * ((3 * k + 3 : ℕ) : ℂ)
    set L : ℂ := ((3 * (n / 3) + 4 : ℕ) : ℂ) * ((3 * (n / 3) + 3 : ℕ) : ℂ)
    have hL : L = ((n + 3 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) := by
      simp [L, hlast, hprev]
    have hL0 : L ≠ 0 := by
      rw [hL]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    calc
      a₁ / (P * L) * ((n + 3 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)
          = a₁ * (((n + 3 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)) / (P * L) := by
            rw [mul_assoc, div_mul_eq_mul_div]
      _ = a₁ * L / (P * L) := by rw [← hL]
      _ = a₁ / P := mul_div_mul_right a₁ P hL0
  · simp [airySeriesCoefficient, h2, hmod]

/-- The Airy series is the sum of the scalar power series with the Airy coefficients. -/
theorem airySeries_eq_ofScalarsSum (a₀ a₁ : ℂ) :
    airySeries a₀ a₁ =
      FormalMultilinearSeries.ofScalarsSum (E := ℂ) (airySeriesCoefficient a₀ a₁) := by
  ext z
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  simp [airySeries, smul_eq_mul]

/-- The Airy power series has infinite radius of convergence. -/
theorem radius_ofScalars_airySeriesCoefficient (a₀ a₁ : ℂ) :
    (FormalMultilinearSeries.ofScalars ℂ (airySeriesCoefficient a₀ a₁)).radius = ⊤ :=
  FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ by
    simpa only [FormalMultilinearSeries.ofScalars_norm] using
      summable_norm_airySeriesCoefficient_mul_pow a₀ a₁ r.coe_nonneg

/-- The Airy series is the sum of its power series on the whole plane. -/
theorem hasFPowerSeriesOnBall_airySeries (a₀ a₁ : ℂ) :
    HasFPowerSeriesOnBall (airySeries a₀ a₁)
      (FormalMultilinearSeries.ofScalars ℂ (airySeriesCoefficient a₀ a₁)) 0 ⊤ := by
  rw [airySeries_eq_ofScalarsSum, ← radius_ofScalars_airySeriesCoefficient a₀ a₁]
  exact (FormalMultilinearSeries.ofScalars ℂ (airySeriesCoefficient a₀ a₁)).hasFPowerSeriesOnBall
    (by rw [radius_ofScalars_airySeriesCoefficient]; exact ENNReal.zero_lt_top)

/-- The Airy power series converges to the Airy series at every point. -/
theorem hasSum_airySeries (a₀ a₁ z : ℂ) :
    HasSum (fun n ↦ airySeriesCoefficient a₀ a₁ n * z ^ n) (airySeries a₀ a₁ z) :=
  (summable_airySeries_term a₀ a₁ z).hasSum

/-- The Airy series takes the initial value `a₀` at the origin. -/
@[simp]
theorem airySeries_zero (a₀ a₁ : ℂ) : airySeries a₀ a₁ 0 = a₀ := by
  rw [airySeries_eq_ofScalarsSum, FormalMultilinearSeries.ofScalarsSum_zero,
    airySeriesCoefficient_zero, smul_eq_mul, mul_one]

/-- The Airy series has derivative `a₁` at the origin. -/
@[simp]
theorem deriv_airySeries_zero (a₀ a₁ : ℂ) : deriv (airySeries a₀ a₁) 0 = a₁ := by
  rw [(hasFPowerSeriesOnBall_airySeries a₀ a₁).hasFPowerSeriesAt.deriv,
    FormalMultilinearSeries.ofScalars_apply_eq, airySeriesCoefficient_one, one_pow,
    smul_eq_mul, mul_one]

/-- The normalized power series solves Airy's equation `y'' = z y` everywhere. -/
theorem airySeries_ode (a₀ a₁ z : ℂ) :
    deriv (deriv (airySeries a₀ a₁)) z = z * airySeries a₀ a₁ z := by
  set c := airySeriesCoefficient a₀ a₁
  have h := hasFPowerSeriesOnBall_airySeries a₀ a₁
  have hz : z ∈ Metric.eball (0 : ℂ) ⊤ := by simp
  have h2 : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * (((n + 1 : ℕ) : ℂ) + 1) * c (n + 2) * z ^ n)
      (deriv (deriv (airySeries a₀ a₁)) z) := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm, mul_left_comm, mul_assoc]
      using h.deriv_ofScalars.deriv_ofScalars.hasSum hz
  have h0 : c 2 = 0 := by simp [c, airySeriesCoefficient]
  have hshift := (hasSum_nat_add_iff' 1).mpr h2
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, h0, mul_zero, zero_mul,
    sub_zero] at hshift
  refine hshift.unique ?_
  convert (hasSum_airySeries a₀ a₁ z).mul_left z using 1
  ext k
  rw [← airySeriesCoefficient_recurrence a₀ a₁ k]
  push_cast
  ring

end CKMA
