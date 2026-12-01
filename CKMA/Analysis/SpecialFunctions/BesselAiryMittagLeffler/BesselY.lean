/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Bessel functions of the second kind

The connection formula for the second-kind Bessel function extends at integer orders.
For fixed nonzero argument, the reciprocal Gamma coefficients give normal convergence
of the first-kind series in its order. The connection numerator and denominator both
vanish at integers and the denominator has a simple zero.

On the slit plane the limit in the order is locally uniform in the argument. This
uses joint analyticity and continuity of the desingularized order slope. The Bessel
ODE and the Wronskian then pass to integer orders by locally uniform convergence
of derivatives. For noninteger orders, Abel's identity reduces the Wronskian to
a constant, evaluated at the origin through the regularized series and Gamma reflection.

## Main definitions

* `CKMA.besselYConnection`, `CKMA.besselY`: second-kind Bessel function and connection formula.
* `CKMA.hankelOne`, `CKMA.hankelTwo`: the two corresponding Hankel functions.

## Main results

* `CKMA.tendsto_besselYConnection_int`: the order limit at each integer (GAPS 49.26).
* `CKMA.besselY_ode`: Bessel's equation on the principal slit plane.
* `CKMA.besselJ_besselY_wronskian`: the normalized Wronskian on the same branch.
-/

public section

noncomputable section

namespace CKMA

open Complex Filter FormalMultilinearSeries Set Topology
open scoped Nat

/-- The nonintegral-order connection formula for the Bessel function of the second kind. -/
@[expose]
def besselYConnection (ν z : ℂ) : ℂ :=
  (Complex.cos (Real.pi * ν) * Complex.besselJ ν z - Complex.besselJ (-ν) z) /
    Complex.sin (Real.pi * ν)

/-- The second Bessel solution, using the order-limit at integers.
`limUnder` is a totalized limit; `tendsto_besselYConnection_int` states that it is the limit of
the connection formula at every `z ≠ 0`. -/
@[expose]
def besselY (ν z : ℂ) : ℂ := by
  classical
  exact if ∃ n : ℤ, ν = (n : ℂ) then
    Filter.limUnder (𝓝[≠] ν) (fun μ ↦ besselYConnection μ z) else besselYConnection ν z

/-- At an integer order, `besselY` is the totalized order-limit of the connection formula. -/
theorem besselY_intCast (n : ℤ) (z : ℂ) :
    besselY n z = Filter.limUnder (𝓝[≠] (n : ℂ)) (fun μ ↦ besselYConnection μ z) := by
  classical
  simp [besselY]

/-- The outgoing Hankel function. -/
@[expose]
def hankelOne (ν z : ℂ) : ℂ := Complex.besselJ ν z + Complex.I * besselY ν z

/-- The incoming Hankel function. -/
@[expose]
def hankelTwo (ν z : ℂ) : ℂ := Complex.besselJ ν z - Complex.I * besselY ν z

/-- Unfolding lemma for `besselYConnection`. -/
theorem besselYConnection_def (ν z : ℂ) :
    besselYConnection ν z =
      (Complex.cos (Real.pi * ν) * Complex.besselJ ν z - Complex.besselJ (-ν) z) /
        Complex.sin (Real.pi * ν) :=
  rfl

/-- Unfolding lemma for `hankelOne`: `H_ν^{(1)} = J_ν + i Y_ν`. -/
theorem hankelOne_def (ν z : ℂ) : hankelOne ν z = Complex.besselJ ν z + Complex.I * besselY ν z :=
  rfl

/-- Unfolding lemma for `hankelTwo`: `H_ν^{(2)} = J_ν - i Y_ν`. -/
theorem hankelTwo_def (ν z : ℂ) : hankelTwo ν z = Complex.besselJ ν z - Complex.I * besselY ν z :=
  rfl

/-- **49.26**, nonintegral-order connection formula, directly from the definition. -/
theorem besselY_of_noninteger {ν z : ℂ} (hν : ¬ ∃ n : ℤ, ν = (n : ℂ)) :
    besselY ν z = besselYConnection ν z := by
  classical
  simp [besselY, hν]

/-- Reciprocal Gamma is uniformly bounded on the nonnegative integer shifts of a small disk. -/
private lemma exists_gamma_inv_bound_closedBall_add_nat (b : ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ Metric.closedBall b 1, ∀ n : ℕ,
      ‖(Complex.Gamma (w + n))⁻¹‖ ≤ M := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 + ‖b‖)
  have hk : IsCompact (Metric.closedBall b 1 ×ˢ Set.Iic N) :=
    (isCompact_closedBall _ _).prod (Set.finite_Iic N).isCompact
  have hc : Continuous (fun p : ℂ × ℕ ↦ p.1 + (p.2 : ℂ)) :=
    continuous_fst.add
      ((continuous_of_discreteTopology : Continuous (fun n : ℕ ↦ (n : ℂ))).comp continuous_snd)
  obtain ⟨M, hM⟩ := (hk.image hc).exists_bound_of_continuousOn
    Complex.differentiable_one_div_Gamma.continuous.continuousOn
  have hMn (w : ℂ) (hw : w ∈ Metric.closedBall b 1) (n : ℕ) (hn : n ≤ N) :
      ‖(Complex.Gamma (w + n))⁻¹‖ ≤ M := hM _ ⟨(w, n), ⟨hw, hn⟩, rfl⟩
  refine ⟨M, (norm_nonneg _).trans (hMn b (Metric.mem_closedBall_self zero_le_one) 0 N.zero_le),
    fun w hw n ↦ ?_⟩
  rcases le_total n N with hle | hle
  · exact hMn w hw n hle
  have hre : 1 ≤ (w + (N : ℂ)).re := by
    have hwb : |w.re - b.re| ≤ 1 := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (by simpa [dist_eq_norm] using hw)
    rw [Complex.add_re, Complex.natCast_re]
    linarith [(abs_le.mp hwb).1, (abs_le.mp (Complex.abs_re_le_norm b)).1]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  push_cast
  rw [← add_assoc]
  calc
    _ ≤ ‖(Complex.Gamma (w + N))⁻¹‖ / (k ! : ℝ) :=
      Complex.norm_inv_Gamma_add_natCast_le hre k
    _ ≤ ‖(Complex.Gamma (w + N))⁻¹‖ :=
      div_le_self (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos k)
    _ ≤ M := hMn w hw N le_rfl

/-- The regularized `₀F₁` series with a single lower parameter. -/
private lemma regularizedHGFun_zero_singleton_eq_tsum (b z : ℂ) :
    regularizedHGFun 0 {b} z = ∑' n : ℕ, z ^ n / ((n ! : ℂ) * Gamma (b + n)) := by
  rw [regularizedHGFun, regularizedHGFunSeries, ← FormalMultilinearSeries.ofScalarsSum,
    FormalMultilinearSeries.ofScalars_sum_eq]
  congr 1
  funext n
  simp [regularizedHGFunCoeff, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The regularized series is entire in its lower parameter for a fixed argument. -/
private lemma differentiable_regularizedHGFun_zero_singleton_param (z : ℂ) :
    Differentiable ℂ (fun b : ℂ ↦ regularizedHGFun 0 {b} z) := by
  intro b
  obtain ⟨M, hM, hb⟩ := exists_gamma_inv_bound_closedBall_add_nat b
  simp_rw [regularizedHGFun_zero_singleton_eq_tsum]
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦
      ∑' n : ℕ, z ^ n / ((n ! : ℂ) * Gamma (w + n))) (Metric.ball b 1) := by
    refine differentiableOn_tsum_of_summable_norm
      ((Real.summable_pow_div_factorial ‖z‖).mul_left M) ?_ Metric.isOpen_ball ?_
    · intro n
      simp_rw [div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_comm (z ^ n)]
      have h := ((Complex.differentiable_one_div_Gamma.comp
        (differentiable_id.add_const (n : ℂ))).mul_const ((n ! : ℂ)⁻¹)).const_mul (z ^ n)
      convert h.differentiableOn (s := Metric.ball b 1) using 1
      funext w
      simp only [Function.comp_apply, id_eq]
      ring
    · intro n w hw
      rw [div_eq_mul_inv, mul_inv_rev, ← mul_assoc, norm_mul, norm_mul, norm_pow,
        norm_inv (n ! : ℂ), Complex.norm_natCast]
      calc
        _ ≤ ‖z‖ ^ n * M * (n ! : ℝ)⁻¹ := by
          gcongr
          exact hb w (Metric.ball_subset_closedBall hw) n
        _ = _ := by rw [div_eq_mul_inv]; ring
  exact hdiff.differentiableAt (Metric.ball_mem_nhds b zero_lt_one)

/-- For a fixed nonzero argument, `J` is entire in its order. -/
private theorem differentiable_besselJ_order {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ (fun ν : ℂ ↦ besselJ ν z) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz (by norm_num)
  simp_rw [besselJ_def, Complex.cpow_def_of_ne_zero hz2]
  refine (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).mul ?_
  exact (differentiable_regularizedHGFun_zero_singleton_param _).comp
    (differentiable_id.add_const 1)

/-- The sign in the connection formula at an integral order. -/
private theorem cos_pi_mul_intCast (n : ℤ) :
    cos (Real.pi * (n : ℂ)) = (-1 : ℂ) ^ n := by
  rw [mul_comm, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
      Real.cos_int_mul_pi]
  change Complex.ofRealHom ((-1 : ℝ) ^ n) = (-1 : ℂ) ^ n
  exact (map_zpow₀ Complex.ofRealHom (-1) n).trans
      (congrArg (fun a : ℂ ↦ a ^ n) ((map_neg Complex.ofRealHom 1).trans
        (congrArg Neg.neg (map_one Complex.ofRealHom))))

/-- The derivative of the denominator in the connection formula. -/
private theorem hasDerivAt_sin_pi_mul (ν : ℂ) :
    HasDerivAt (fun u : ℂ ↦ sin (Real.pi * u)) (cos (Real.pi * ν) * Real.pi) ν := by
  have hlinear : HasDerivAt (fun u : ℂ ↦ (Real.pi : ℂ) * u) (Real.pi : ℂ) ν := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id ν).const_mul (Real.pi : ℂ)
  exact (Complex.hasDerivAt_sin _).comp _ hlinear

/-- The denominator vanishes to first order at the integer orders. -/
private theorem sin_pi_mul_intCast_deriv_ne_zero (n : ℤ) :
    cos (Real.pi * (n : ℂ)) * Real.pi ≠ 0 := by
  rw [cos_pi_mul_intCast]
  exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (by exact_mod_cast Real.pi_ne_zero)

/-- The order limit of the connection formula exists at each integer for every nonzero
argument. The principal power of a fixed nonzero base is entire in the order. -/
theorem tendsto_besselYConnection_int (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun ν ↦ besselYConnection ν z) (𝓝[≠] (n : ℂ)) (𝓝 (besselY n z)) := by
  let f (ν : ℂ) := cos (Real.pi * ν) * besselJ ν z - besselJ (-ν) z
  let g (ν : ℂ) := sin (Real.pi * ν)
  have hcos := cos_pi_mul_intCast n
  have hf0 : f n = 0 := by simp [f, hcos, besselJ_neg_int]
  have hg0 : g n = 0 := by simpa only [g, mul_comm] using Complex.sin_int_mul_pi n
  have hf : Differentiable ℂ f := by
    exact ((Complex.differentiable_cos.comp (differentiable_id.const_mul _)).mul
      (differentiable_besselJ_order hz)).sub
      ((differentiable_besselJ_order hz).comp differentiable_neg)
  have hg := hasDerivAt_sin_pi_mul (n : ℂ)
  have hg' := sin_pi_mul_intCast_deriv_ne_zero n
  have hlim := (hf (n : ℂ)).hasDerivAt.tendsto_slope.div hg.tendsto_slope hg'
  have hlim' : Tendsto (fun ν ↦ besselYConnection ν z) (𝓝[≠] (n : ℂ))
      (𝓝 (deriv f (n : ℂ) / (cos (Real.pi * (n : ℂ)) * Real.pi))) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ν hν
    have hν' : ν ≠ (n : ℂ) := hν
    simp [slope_def_field, hf0, hg0, div_div_div_cancel_right₀ (sub_ne_zero.mpr hν'),
      f, g, besselYConnection_def]
  rwa [besselY_intCast, hlim'.limUnder_eq]

/-- Differentiating regularized `₀F₁` increases its lower parameter by one. -/
private lemma hasDerivAt_regularizedHGFun_zero_singleton (b z : ℂ) :
    HasDerivAt (regularizedHGFun 0 {b}) (regularizedHGFun 0 {b + 1} z) z := by
  have hseries (c : ℂ) : HasFPowerSeriesOnBall (regularizedHGFun 0 {c})
      (FormalMultilinearSeries.ofScalars ℂ (regularizedHGFunCoeff 0 {c})) 0 ⊤ := by
    have h := (regularizedHGFunSeries 0 {c}).hasFPowerSeriesOnBall
      (by simp : 0 < (regularizedHGFunSeries 0 {c}).radius)
    rw [radius_regularizedHGFunSeries_zero_eq_top] at h
    have heq : regularizedHGFun 0 {c} = (regularizedHGFunSeries 0 {c}).sum := by
      funext u
      rw [regularizedHGFun]
    rw [heq, ← regularizedHGFunSeries]
    exact h
  have hshift (n : ℕ) : ((n : ℂ) + 1) * regularizedHGFunCoeff 0 {b} (n + 1) =
      regularizedHGFunCoeff 0 {b + 1} n := by
    simp only [regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton,
      Multiset.prod_singleton, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hN : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [show b + ((n : ℂ) + 1) = b + 1 + n by ring]
    simp only [div_eq_mul_inv, one_mul, mul_inv_rev]
    calc
      _ = ((n : ℂ) + 1) * ((n : ℂ) + 1)⁻¹ *
          ((Gamma (b + 1 + n))⁻¹ * (n ! : ℂ)⁻¹) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel₀ hN, one_mul]
  have hderiv := (hseries b).deriv_ofScalars
  simp_rw [hshift] at hderiv
  have heq : deriv (regularizedHGFun 0 {b}) z = regularizedHGFun 0 {b + 1} z := by
    simpa only [zero_add] using
      ((hderiv.hasSum (by simp : z ∈ Metric.eball (0 : ℂ) ⊤)).unique
        ((hseries (b + 1)).hasSum (by simp)))
  rw [← heq]
  exact ((analyticAt_regularizedHGFun_zero z).differentiableAt).hasDerivAt

/-- The classical first-derivative relation for `J_ν` on the slit plane. -/
private theorem hasDerivAt_besselJ_order_shift (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselJ ν) (ν / z * besselJ ν z - besselJ (ν + 1) z) z := by
  have hz0 := slitPlane_ne_zero hz
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz0 (by norm_num)
  have hslit : z / 2 ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hz ⊢
    simpa [div_re, div_im] using hz
  have hl : HasDerivAt (fun w : ℂ ↦ w / 2) (1 / 2) z := by
    simpa only [id_eq] using (hasDerivAt_id z).div_const (2 : ℂ)
  have hq : HasDerivAt (fun w : ℂ ↦ -(w / 2) ^ 2) (-(z / 2)) z := by
    convert (hl.pow 2).neg using 1
    ring
  have hp := hl.cpow_const (c := ν) hslit
  have hr := (hasDerivAt_regularizedHGFun_zero_singleton (ν + 1) (-(z / 2) ^ 2)).comp z hq
  convert hp.mul hr using 1
  · simp only [besselJ_def]
    rfl
  · simp only [besselJ_def, Function.comp_apply]
    rw [Complex.cpow_sub _ _ hz2, Complex.cpow_one, Complex.cpow_add _ _ hz2, Complex.cpow_one]
    field_simp
    ring

/-- The first-kind solution satisfies Bessel's equation. -/
private theorem besselJ_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (besselJ ν)) z + z * deriv (besselJ ν) z +
      (z ^ 2 - ν ^ 2) * besselJ ν z = 0 := by
  have hz0 := slitPlane_ne_zero hz
  have hνz := hasDerivAt_besselJ_order_shift ν hz
  have hν1z := hasDerivAt_besselJ_order_shift (ν + 1) hz
  have hdiv := (hasDerivAt_const z ν).div (hasDerivAt_id z) hz0
  have h2 := (hdiv.mul hνz).sub hν1z
  have h2' : HasDerivAt (deriv (besselJ ν)) _ z := h2.congr_of_eventuallyEq (by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact (hasDerivAt_besselJ_order_shift ν hw).deriv)
  rw [h2'.deriv, hνz.deriv]
  have hrec := two_mul_self_mul_besselJ (ν + 1) z
  rw [add_sub_cancel_right] at hrec
  simp only [Pi.div_apply, id_eq, zero_mul, zero_sub, mul_one]
  field_simp
  linear_combination -z * hrec

/-- The regularized series converges locally uniformly in both variables. -/
private theorem continuous_regularizedHGFun_zero_singleton_pair :
    Continuous (fun p : ℂ × ℂ ↦ regularizedHGFun 0 {p.1} p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨M, hM, hb⟩ := exists_gamma_inv_bound_closedBall_add_nat p.1
  let R := ‖p.2‖ + 1
  let S := Metric.closedBall p.1 1 ×ˢ Metric.closedBall p.2 1
  let term (n : ℕ) (q : ℂ × ℂ) :=
    q.2 ^ n / ((n ! : ℂ) * Gamma (q.1 + n))
  have hterm (n : ℕ) : Continuous (term n) := by
    have hc : Continuous (fun q : ℂ × ℂ ↦ q.1 + (n : ℂ)) :=
      continuous_fst.add_const _
    have h := Complex.differentiable_one_div_Gamma.continuous.comp hc
    have heq (q : ℂ × ℂ) :
        term n q = q.2 ^ n * ((n ! : ℂ)⁻¹ * (Gamma (q.1 + n))⁻¹) := by
      simp only [term, div_eq_mul_inv, mul_inv_rev, mul_comm ((n ! : ℂ)⁻¹)]
    simp only [show term n = _ from funext heq]
    exact (continuous_snd.pow n).mul (continuous_const.mul h)
  have hnorm (n : ℕ) (q : ℂ × ℂ) (hq : q ∈ S) :
      ‖term n q‖ ≤ M * (R ^ n / (n ! : ℝ)) := by
    have hq2 : ‖q.2‖ ≤ R := by
      have htr := dist_triangle q.2 p.2 0
      simp only [dist_zero_right] at htr
      exact htr.trans (by linarith [Metric.mem_closedBall.1 hq.2])
    simp only [term, div_eq_mul_inv, mul_inv_rev]
    rw [← mul_assoc, norm_mul, norm_mul, norm_pow, norm_inv (n ! : ℂ), Complex.norm_natCast]
    calc
      _ ≤ R ^ n * M * (n ! : ℝ)⁻¹ := by
        gcongr
        exact hb q.1 hq.1 n
      _ = _ := by ring
  have hUnif := tendstoUniformlyOn_tsum ((Real.summable_pow_div_factorial R).mul_left M) hnorm
  have hcont := hUnif.continuousOn (.of_forall fun s ↦
    (continuous_finsetSum s fun n _ ↦ hterm n).continuousOn)
  have hS : S ∈ 𝓝 p := prod_mem_nhds (Metric.closedBall_mem_nhds _ zero_lt_one)
    (Metric.closedBall_mem_nhds _ zero_lt_one)
  simpa only [regularizedHGFun_zero_singleton_eq_tsum, term] using hcont.continuousAt hS

/-- Separate entireness and joint continuity imply joint analyticity of the series. -/
private theorem analyticAt_regularizedHGFun_zero_singleton_pair (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ regularizedHGFun 0 {p.1} p.2) p := by
  let e := ContinuousLinearEquiv.finTwoArrow ℂ ℂ
  have he : Continuous (fun b : Fin 2 → ℂ ↦ (b 0, b 1)) := by fun_prop
  have hc : ContinuousOn (fun b : Fin 2 → ℂ ↦ regularizedHGFun 0 {b 0} (b 1)) univ :=
    (continuous_regularizedHGFun_zero_singleton_pair.comp he).continuousOn
  have hs := hc.analyticAt_of_differentiableAt_update
    (univ_mem : univ ∈ 𝓝 (e.symm p))
  have ha := hs (fun b _ i ↦ by
    fin_cases i
    · simpa [Function.update] using
        (differentiable_regularizedHGFun_zero_singleton_param (b 1)) (b 0)
    · simpa [Function.update] using
        (analyticAt_regularizedHGFun_zero (b := {b 0}) (b 1)).differentiableAt)
  convert ha.comp (x := p) (e.symm.analyticAt p) using 1
  funext q
  rfl

/-- The first-kind function is locally analytic jointly in order and slit-plane argument. -/
private theorem analyticAt_besselJ_pair {p : ℂ × ℂ} (hp : p.2 ∈ slitPlane) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ besselJ p.1 p.2) p := by
  have hslit : p.2 / 2 ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hp ⊢
    simpa [div_re, div_im] using hp
  have hbase : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ q.2 / 2) p := analyticAt_snd.div_const
  have hpow := hbase.cpow analyticAt_fst hslit
  have hpar : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ (q.1 + 1, -(q.2 / 2) ^ 2)) p :=
    (analyticAt_fst.add analyticAt_const).prod ((hbase.pow 2).neg)
  have hF := (analyticAt_regularizedHGFun_zero_singleton_pair (p.1 + 1, -(p.2 / 2) ^ 2))
  convert hpow.mul (hF.comp (x := p) hpar) using 1
  funext q
  exact congrFun (congrFun besselJ_def q.1) q.2

/-- The numerator of the second-kind connection formula, as a joint function. -/
private noncomputable def besselNumerator (p : ℂ × ℂ) : ℂ :=
  cos (Real.pi * p.1) * besselJ p.1 p.2 - besselJ (-p.1) p.2

/-- The connection numerator is jointly analytic near slit-plane arguments. -/
private theorem analyticAt_besselNumerator {p : ℂ × ℂ} (hp : p.2 ∈ slitPlane) :
    AnalyticAt ℂ besselNumerator p := by
  have hcos : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ cos (Real.pi * q.1)) p :=
    Complex.analyticAt_cos.comp (x := p) (analyticAt_const.mul analyticAt_fst)
  have hpair : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ (-q.1, q.2)) p :=
    analyticAt_fst.neg.prod analyticAt_snd
  have h := (hcos.mul (analyticAt_besselJ_pair hp)).sub
    ((analyticAt_besselJ_pair (p := (-p.1, p.2)) hp).comp (x := p) hpair)
  convert h using 1
  funext q
  rfl

/-- The desingularized slope in one variable is jointly continuous at the fixed fibre. -/
private theorem continuousAt_dslope_first_of_analyticOn {F : ℂ × ℂ → ℂ} {s : Set ℂ}
    (hs : IsOpen s) (hF : ∀ p : ℂ × ℂ, p.2 ∈ s → AnalyticAt ℂ F p)
    (c : ℂ) {z : ℂ} (hz : z ∈ s) :
    ContinuousAt (fun p : ℂ × ℂ ↦ dslope (fun v ↦ F (v, p.2)) c p.1) (c, z) := by
  let G (p : ℂ × ℂ) := fderiv ℂ F p (1, 0)
  have hG : ContinuousAt G (c, z) :=
    (ContinuousLinearMap.apply ℂ ℂ (1, 0)).continuous.continuousAt.comp
      (hF (c, z) hz).fderiv.continuousAt
  have hderiv (v w : ℂ) (hw : w ∈ s) : HasDerivAt (fun u ↦ F (u, w)) (G (v, w)) v := by
    have he : HasDerivAt (fun u : ℂ ↦ (u, w)) ((1, 0) : ℂ × ℂ) v :=
      (hasFDerivAt_prodMk_left v w).hasDerivAt
    exact (hF (v, w) hw).differentiableAt.hasFDerivAt.comp_hasDerivAt v he
  have hvalue : dslope (fun v ↦ F (v, z)) c c = G (c, z) := by
    rw [dslope_same, (hderiv c z hz).deriv]
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hevent : ∀ᶠ p : ℂ × ℂ in 𝓝 (c, z), p.2 ∈ s ∧ dist (G p) (G (c, z)) < ε / 2 := by
    exact (continuousAt_snd.eventually (hs.mem_nhds hz)).and
      (hG.eventually (Metric.ball_mem_nhds _ (half_pos hε)))
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhds_iff.mp hevent
  refine ⟨δ, hδ, fun p hp ↦ ?_⟩
  change p ∈ Metric.ball (c, z) δ at hp
  have hp' := hp
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp'
  have hsub (v : ℂ) (hv : v ∈ Metric.ball c δ) : (v, p.2) ∈ Metric.ball (c, z) δ := by
    simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hv hp'.2
  have hw := (hnear hp).1
  change dist (dslope (fun v ↦ F (v, p.2)) c p.1) (dslope (fun v ↦ F (v, z)) c c) < ε
  rw [hvalue]
  by_cases hpc : p.1 = c
  · rw [hpc, dslope_same, (hderiv c p.2 hw).deriv]
    exact ((hnear (hsub c (Metric.mem_ball_self hδ))).2).trans (half_lt_self hε)
  let f (v : ℂ) := F (v, p.2) - G (c, z) * (v - c)
  have hf (v : ℂ) : HasDerivAt f (G (v, p.2) - G (c, z)) v := by
    convert (hderiv v p.2 hw).sub (((hasDerivAt_id v).sub_const c).const_mul (G (c, z)))
      using 1
    · rfl
    · rw [mul_one]
  have hb (v : ℂ) (hv : v ∈ Metric.ball c δ) : ‖deriv f v‖ ≤ ε / 2 := by
    rw [(hf v).deriv, ← dist_eq_norm]
    exact (hnear (hsub v hv)).2.le
  have hbound := (convex_ball c δ).norm_image_sub_le_of_norm_deriv_le
    (fun v _ ↦ (hf v).differentiableAt) hb (Metric.mem_ball_self hδ) hp'.1
  rw [dist_eq_norm, dslope_of_ne _ hpc, slope_def_field]
  have heq : (F (p.1, p.2) - F (c, p.2)) / (p.1 - c) - G (c, z) =
      (f p.1 - f c) / (p.1 - c) := by
    dsimp only [f]
    field_simp [sub_ne_zero.mpr hpc]
    ring
  rw [heq, norm_div]
  exact ((div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hpc))).mpr hbound).trans_lt
    (half_lt_self hε)

/-- Order convergence at integers is locally uniform in the slit-plane argument. -/
private theorem tendstoLocallyUniformlyOn_besselYConnection_int (n : ℤ) :
    TendstoLocallyUniformlyOn besselYConnection (besselY n) (𝓝[≠] (n : ℂ)) slitPlane := by
  let c : ℂ := n
  let g (ν : ℂ) := sin (Real.pi * ν)
  let A (ν z : ℂ) := dslope (fun a ↦ besselNumerator (a, z)) c ν / dslope g c ν
  have hzero (z : ℂ) : besselNumerator (c, z) = 0 := by
    simp [besselNumerator, c, cos_pi_mul_intCast, besselJ_neg_int]
  have hg0 : g c = 0 := by simpa only [g, c, mul_comm] using Complex.sin_int_mul_pi n
  have hgc : ContinuousAt (dslope g c) c :=
    continuousAt_dslope_same.mpr (hasDerivAt_sin_pi_mul c).differentiableAt
  have hgn : dslope g c c ≠ 0 := by
    rw [dslope_same, (hasDerivAt_sin_pi_mul c).deriv]
    exact sin_pi_mul_intCast_deriv_ne_zero n
  have hA (z : ℂ) (hz : z ∈ slitPlane) : ContinuousAt (Function.uncurry A) (c, z) := by
    have hgcomp : ContinuousAt (fun p : ℂ × ℂ ↦ dslope g c p.1) (c, z) :=
      hgc.comp (f := Prod.fst) continuousAt_fst
    exact (continuousAt_dslope_first_of_analyticOn isOpen_slitPlane
      (fun _ ↦ analyticAt_besselNumerator) c hz).div hgcomp hgn
  have heq (ν : ℂ) (hν : ν ≠ c) (z : ℂ) : A ν z = besselYConnection ν z := by
    dsimp only [A]
    rw [dslope_of_ne _ hν, dslope_of_ne _ hν, slope_def_field, slope_def_field, hg0]
    change ((besselNumerator (ν, z) - besselNumerator (c, z)) / (ν - c)) /
      ((g ν - 0) / (ν - c)) = _
    rw [hzero, sub_zero, sub_zero, div_div_div_cancel_right₀ (sub_ne_zero.mpr hν)]
    rfl
  have hval (z : ℂ) (hz : z ∈ slitPlane) : A c z = besselY n z := by
    have hlim : Tendsto (fun ν : ℂ ↦ A ν z) (𝓝[≠] c) (𝓝 (A c z)) :=
      ((hA z hz).comp (f := fun ν : ℂ ↦ (ν, z))
      (continuousAt_id.prodMk continuousAt_const)).mono_left nhdsWithin_le_nhds
    have hlim' : Tendsto (fun ν ↦ besselYConnection ν z) (𝓝[≠] c) (𝓝 (A c z)) :=
      hlim.congr' (by
        filter_upwards [self_mem_nhdsWithin] with ν hν
        exact heq ν hν z)
    exact tendsto_nhds_unique hlim' (tendsto_besselYConnection_int n (slitPlane_ne_zero hz))
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_slitPlane).2 ?_
  intro K hKs hK
  have hunif : TendstoUniformlyOn A (A c) (𝓝[≠] c) K := fun u hu ↦
    (hK.tendstoUniformlyOn_of_continuousAt (fun z hz ↦ hA z (hKs hz)) u hu).filter_mono
      nhdsWithin_le_nhds
  refine (hunif.congr ?_).congr_right fun z hz ↦ hval z (hKs hz)
  filter_upwards [self_mem_nhdsWithin] with ν hν z _
  exact heq ν hν z

/-- The connection formula is a scalar linear combination of opposite-order first solutions. -/
private theorem besselYConnection_eq_const_mul_sub (ν : ℂ) :
    besselYConnection ν = fun z ↦
      (cos (Real.pi * ν) / sin (Real.pi * ν)) * besselJ ν z -
        (sin (Real.pi * ν))⁻¹ * besselJ (-ν) z := by
  funext z
  rw [besselYConnection_def, sub_div, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- For fixed order, the connection formula is analytic in the slit plane. -/
private theorem analyticAt_besselYConnection (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (besselYConnection ν) z := by
  rw [besselYConnection_eq_const_mul_sub]
  exact (analyticAt_const.mul (analyticAt_besselJ ν hz)).sub
    (analyticAt_const.mul (analyticAt_besselJ (-ν) hz))

/-- The derivative in the argument is the same linear combination of the derivatives. -/
private theorem deriv_besselYConnection (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselYConnection ν) z =
      (cos (Real.pi * ν) / sin (Real.pi * ν)) * deriv (besselJ ν) z -
        (sin (Real.pi * ν))⁻¹ * deriv (besselJ (-ν)) z := by
  rw [besselYConnection_eq_const_mul_sub]
  exact ((((analyticAt_besselJ ν hz).differentiableAt.hasDerivAt).const_mul _).sub
    (((analyticAt_besselJ (-ν) hz).differentiableAt.hasDerivAt).const_mul _)).deriv

/-- The connection formula satisfies the ODE by linearity. -/
private theorem besselYConnection_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (besselYConnection ν)) z + z * deriv (besselYConnection ν) z +
      (z ^ 2 - ν ^ 2) * besselYConnection ν z = 0 := by
  let a := cos (Real.pi * ν) / sin (Real.pi * ν)
  let b := (sin (Real.pi * ν))⁻¹
  have ha := ((analyticAt_besselJ ν hz).deriv.differentiableAt.hasDerivAt).const_mul a
  have hb := ((analyticAt_besselJ (-ν) hz).deriv.differentiableAt.hasDerivAt).const_mul b
  have hd := (ha.sub hb).congr_of_eventuallyEq (by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact deriv_besselYConnection ν hw)
  rw [hd.deriv, deriv_besselYConnection ν hz, besselYConnection_eq_const_mul_sub ν]
  linear_combination a * besselJ_ode ν hz - b * besselJ_ode (-ν) hz

/-- The second-kind solution satisfies Bessel's equation on the principal branch. -/
theorem besselY_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (besselY ν)) z + z * deriv (besselY ν) z +
      (z ^ 2 - ν ^ 2) * besselY ν z = 0 := by
  by_cases h : ∃ n : ℤ, ν = (n : ℂ)
  · obtain ⟨n, rfl⟩ := h
    have hc := tendstoLocallyUniformlyOn_besselYConnection_int n
    have hdiff (u : ℂ) : DifferentiableOn ℂ (besselYConnection u) slitPlane :=
      fun _ hw ↦ (analyticAt_besselYConnection u hw).differentiableAt.differentiableWithinAt
    have hdiff' (u : ℂ) : DifferentiableOn ℂ (deriv (besselYConnection u)) slitPlane :=
      fun _ hw ↦ (analyticAt_besselYConnection u hw).deriv.differentiableAt.differentiableWithinAt
    have hc' := hc.deriv (.of_forall hdiff) isOpen_slitPlane
    have hc'' := hc'.deriv (.of_forall hdiff') isOpen_slitPlane
    have hlimit := (((hc''.tendsto_at hz).const_mul (z ^ 2)).add
      ((hc'.tendsto_at hz).const_mul z)).add <|
        ((tendsto_const_nhds (x := z ^ 2)).sub
          ((tendsto_id.mono_left nhdsWithin_le_nhds :
            Tendsto (fun u : ℂ ↦ u) (𝓝[≠] (n : ℂ)) (𝓝 (n : ℂ))).pow 2)).mul
          (hc.tendsto_at hz)
    have hzero : Tendsto (fun u : ℂ ↦
        z ^ 2 * deriv (deriv (besselYConnection u)) z + z * deriv (besselYConnection u) z +
          (z ^ 2 - u ^ 2) * besselYConnection u z)
        (𝓝[≠] (n : ℂ)) (𝓝 0) := by
      exact tendsto_const_nhds.congr (fun u ↦ (besselYConnection_ode u hz).symm)
    exact tendsto_nhds_unique hlimit hzero
  · rw [show besselY ν = besselYConnection ν from funext fun _ ↦ besselY_of_noninteger h]
    exact besselYConnection_ode ν hz

/-- The Wronskian of opposite-order first solutions multiplied by the argument. -/
private noncomputable def besselJ_wronskianScaled (ν z : ℂ) : ℂ :=
  z * (besselJ ν z * deriv (besselJ (-ν)) z - deriv (besselJ ν) z * besselJ (-ν) z)

/-- Abel's identity gives a zero derivative for the scaled Wronskian. -/
private theorem hasDerivAt_besselJ_wronskianScaled (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselJ_wronskianScaled ν) 0 z := by
  have hp := (analyticAt_besselJ ν hz).differentiableAt.hasDerivAt
  have hm := (analyticAt_besselJ (-ν) hz).differentiableAt.hasDerivAt
  have hp' := (analyticAt_besselJ ν hz).deriv.differentiableAt.hasDerivAt
  have hm' := (analyticAt_besselJ (-ν) hz).deriv.differentiableAt.hasDerivAt
  have hw := (hasDerivAt_id z).mul ((hp.mul hm').sub (hp'.mul hm))
  convert hw using 1
  · funext w
    rfl
  · simp only [id_eq, Pi.sub_apply, Pi.mul_apply, one_mul]
    apply mul_left_cancel₀ (slitPlane_ne_zero hz)
    rw [mul_zero]
    linear_combination besselJ (-ν) z * besselJ_ode ν hz -
      besselJ ν z * besselJ_ode (-ν) hz

/-- The product factors extend to zero and the Gamma reflection formula gives the constant. -/
private theorem besselJ_wronskianScaled_eq (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ_wronskianScaled ν z = -2 * sin (Real.pi * ν) / Real.pi := by
  let F (a w : ℂ) := regularizedHGFun 0 {a + 1} (-(w / 2) ^ 2)
  let G (w : ℂ) := -2 * ν * (F ν w * F (-ν) w) +
    w ^ 2 / 2 * (F (ν + 1) w * F (-ν) w - F ν w * F (-ν + 1) w)
  have hG (w : ℂ) (hw : w ∈ slitPlane) : besselJ_wronskianScaled ν w = G w := by
    have hw0 := slitPlane_ne_zero hw
    have hw2 : w / 2 ≠ 0 := div_ne_zero hw0 (by norm_num)
    have hprod (a b : ℂ) :
        besselJ a w * besselJ b w = (w / 2) ^ (a + b) * (F a w * F b w) := by
      simp only [besselJ_def, F]
      rw [Complex.cpow_add _ _ hw2]
      ring
    rw [besselJ_wronskianScaled, (hasDerivAt_besselJ_order_shift ν hw).deriv,
      (hasDerivAt_besselJ_order_shift (-ν) hw).deriv]
    calc
      _ = -2 * ν * (besselJ ν w * besselJ (-ν) w) +
          w * (besselJ (ν + 1) w * besselJ (-ν) w - besselJ ν w * besselJ (-ν + 1) w) := by
        field_simp
        ring
      _ = _ := by
        rw [hprod, hprod, hprod, add_neg_cancel,
          show ν + 1 + -ν = 1 by ring, show ν + (-ν + 1) = 1 by ring, cpow_zero, cpow_one]
        dsimp only [G]
        ring
  have hConnected :=
    (Complex.starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected
  have hC (w : ℂ) (hw : w ∈ slitPlane) :
      besselJ_wronskianScaled ν w = besselJ_wronskianScaled ν 1 :=
    isOpen_slitPlane.is_const_of_deriv_eq_zero
      hConnected.isPreconnected
      (fun _ hx ↦ (hasDerivAt_besselJ_wronskianScaled ν hx).differentiableAt.differentiableWithinAt)
      (fun _ hx ↦ (hasDerivAt_besselJ_wronskianScaled ν hx).deriv) hw one_mem_slitPlane
  have hF (a : ℂ) : Continuous (F a) := by
    have hcont : Continuous (regularizedHGFun 0 {a + 1}) :=
      continuous_iff_continuousAt.2 fun u ↦ (analyticAt_regularizedHGFun_zero u).continuousAt
    exact hcont.comp (by fun_prop : Continuous (fun w : ℂ ↦ -(w / 2) ^ 2))
  have hGcont : Continuous G :=
    ((hF ν).mul (hF (-ν))).const_mul (-2 * ν) |>.add
      (((continuous_pow 2).div_const 2).mul
        (((hF (ν + 1)).mul (hF (-ν))).sub ((hF ν).mul (hF (-ν + 1)))))
  have hlim0 : Tendsto (fun t : ℝ ↦ G t) (𝓝[>] 0) (𝓝 (G 0)) := by
    have h := (hGcont.comp Complex.continuous_ofReal).continuousAt (x := (0 : ℝ))
    simpa only [Function.comp_def, Complex.ofReal_zero] using h.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun t : ℝ ↦ G t) (𝓝[>] 0) (𝓝 (besselJ_wronskianScaled ν 1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hts : (t : ℂ) ∈ slitPlane := by
      rw [mem_slitPlane_iff, ofReal_re]
      exact Or.inl ht
    exact (hC t hts).symm.trans (hG t hts)
  have hG0 : G 0 = -2 * sin (Real.pi * ν) / Real.pi := by
    simp only [G, F, zero_div, zero_pow (show 2 ≠ 0 by decide), neg_zero,
      regularizedHGFun_zero, regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
      Multiset.map_singleton, Multiset.prod_singleton, Nat.factorial_zero, Nat.cast_one,
      Nat.cast_zero, add_zero, one_mul, one_div, zero_mul]
    rw [add_comm (-ν) 1, ← sub_eq_add_neg]
    calc
      _ = -2 * (ν * (Gamma (ν + 1))⁻¹) * (Gamma (1 - ν))⁻¹ := by ring
      _ = -2 * (Gamma ν * Gamma (1 - ν))⁻¹ := by
        rw [← Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one, mul_inv]
        ring
      _ = _ := by rw [Gamma_mul_Gamma_one_sub, inv_div, ← mul_div_assoc]
  exact (hC z hz).trans ((tendsto_nhds_unique hlim1 hlim0).trans hG0)

/-- The connection formula gives the normalized Wronskian at noninteger orders. -/
private theorem besselJ_besselYConnection_wronskian (ν : ℂ)
    (hν : sin (Real.pi * ν) ≠ 0) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * deriv (besselYConnection ν) z -
      deriv (besselJ ν) z * besselYConnection ν z = 2 / (Real.pi * z) := by
  rw [deriv_besselYConnection ν hz, besselYConnection_eq_const_mul_sub ν]
  have hJ : besselJ ν z * deriv (besselJ (-ν)) z -
      deriv (besselJ ν) z * besselJ (-ν) z = (-2 * sin (Real.pi * ν) / Real.pi) / z :=
    (eq_div_iff (slitPlane_ne_zero hz)).2 (by
      rw [mul_comm]
      exact besselJ_wronskianScaled_eq ν hz)
  calc
    _ = -(sin (Real.pi * ν))⁻¹ *
        (besselJ ν z * deriv (besselJ (-ν)) z - deriv (besselJ ν) z * besselJ (-ν) z) := by ring
    _ = _ := by
      rw [hJ]
      field_simp

/-- The connection denominator has no other zeros near an integer order. -/
private theorem eventually_sin_pi_mul_ne_zero (n : ℤ) :
    ∀ᶠ ν : ℂ in 𝓝[≠] (n : ℂ), sin (Real.pi * ν) ≠ 0 := by
  let c : ℂ := n
  let g (ν : ℂ) := sin (Real.pi * ν)
  have hg0 : g c = 0 := by simpa only [g, c, mul_comm] using Complex.sin_int_mul_pi n
  have hc : ContinuousAt (dslope g c) c :=
    continuousAt_dslope_same.mpr (hasDerivAt_sin_pi_mul c).differentiableAt
  have hne : dslope g c c ≠ 0 := by
    rw [dslope_same, (hasDerivAt_sin_pi_mul c).deriv]
    exact sin_pi_mul_intCast_deriv_ne_zero n
  have hds : ∀ᶠ ν in 𝓝 c, dslope g c ν ≠ 0 :=
    hc.eventually (isClosed_singleton.isOpen_compl.mem_nhds hne)
  filter_upwards [hds.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with ν hν hνc
  have hνc' : ν ≠ c := hνc
  rw [dslope_of_ne _ hνc', slope_def_field, hg0, sub_zero] at hν
  exact fun h0 ↦ hν (by simp [g, h0])

/-- The Wronskian of the first- and second-kind solutions is `2 / (π z)`. -/
theorem besselJ_besselY_wronskian (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * deriv (besselY ν) z - deriv (besselJ ν) z * besselY ν z =
      2 / (Real.pi * z) := by
  by_cases h : ∃ n : ℤ, ν = (n : ℂ)
  · obtain ⟨n, rfl⟩ := h
    have hc := tendstoLocallyUniformlyOn_besselYConnection_int n
    have hdiff (u : ℂ) : DifferentiableOn ℂ (besselYConnection u) slitPlane :=
      fun _ hw ↦ (analyticAt_besselYConnection u hw).differentiableAt.differentiableWithinAt
    have hc' := hc.deriv (.of_forall hdiff) isOpen_slitPlane
    have hJ := (differentiable_besselJ_order (slitPlane_ne_zero hz)).continuous
    have hJ' : Continuous (fun u : ℂ ↦ deriv (besselJ u) z) := by
      simp_rw [(hasDerivAt_besselJ_order_shift _ hz).deriv]
      exact ((continuous_id.div_const z).mul hJ).sub (hJ.comp (continuous_id.add_const 1))
    have hJlim := (hJ.tendsto (n : ℂ)).mono_left (nhdsWithin_le_nhds (s := {(n : ℂ)}ᶜ))
    have hJlim' := (hJ'.tendsto (n : ℂ)).mono_left (nhdsWithin_le_nhds (s := {(n : ℂ)}ᶜ))
    have hW := (hJlim.mul (hc'.tendsto_at hz)).sub (hJlim'.mul (hc.tendsto_at hz))
    refine tendsto_nhds_unique hW (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_sin_pi_mul_ne_zero n] with u hu
    exact (besselJ_besselYConnection_wronskian u hu hz).symm
  · rw [show besselY ν = besselYConnection ν from funext fun _ ↦ besselY_of_noninteger h]
    apply besselJ_besselYConnection_wronskian _ _ hz
    intro hsin
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact h ⟨k, mul_right_cancel₀ hpi (by simpa only [mul_comm] using hk)⟩

end CKMA
