/-
Copyright (c) 2026 Bastiaan J. Braams and CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams, CKMA contributors
-/
module

public import CKMA.Analysis.SpecialFunctions.BesselAiryMittagLeffler.Airy
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Airy's real oscillatory integral

Rotating the truncated cubic oscillatory integral by π/6 gives a decaying Airy ray.
The arc integral is bounded by `π / R²` for sufficiently large radius. The two
conjugate rays, with opposite orientations, solve Airy's equation by differentiation
under the integral. The Gamma integral and reflection formula give their initial
values, which identify the contour with the Airy power series.

The primitive and arc arguments adapt the corresponding proofs in
`DLMF.Airy.IntegralRepresentations.Oscillatory` from the sibling lean-DLMF project.

## Main result

* `CKMA.airyAi_eq_oscillatory_integral` (GAPS 49.36).
-/

public section

noncomputable section

namespace CKMA

open Complex Filter MeasureTheory Set Topology
open scoped Real Nat

/-- The exponentially decaying cubic kernel along a ray. -/
private noncomputable def airyCubicKernel (u z : ℂ) (t : ℝ) : ℂ :=
  exp (-(t : ℂ) ^ 3 / 3 - z * u * t)

/-- The kernel with its polynomial moment weight. -/
private noncomputable def airyCubicMomentIntegrand (u : ℂ) (m : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ m * airyCubicKernel u z t

/-- The integral of a polynomial moment along the radial variable. -/
private noncomputable def airyCubicMoment (u : ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), airyCubicMomentIntegrand u m z t

/-- Cubic decay dominates a polynomial factor and a bounded linear exponential rate. -/
private lemma airyCubic_majorant_integrable (m : ℕ) (C : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (C * t - t ^ 3 / 3)) (Ioi 0) := by
  let A : ℝ := |C| + 2
  let R : ℝ := Real.sqrt (3 * A)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = 3 * A := Real.sq_sqrt (by positivity)
  have hint : IntegrableOn (fun t : ℝ ↦ (m.factorial * Real.exp (A * R)) * Real.exp (-t))
      (Ioi 0) := (integrableOn_exp_neg_Ioi 0).const_mul _
  refine hint.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, norm_pow, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpow : t ^ m ≤ m.factorial * Real.exp t := by
    have := Real.pow_div_factorial_le_exp t ht.le m
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hC : C * t ≤ (A - 2) * t := by
    exact mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith [le_abs_self C]) ht.le
  have hexp : C * t - t ^ 3 / 3 ≤ A * R - t - t := by
    rcases le_or_gt R t with h | h
    · have hsq : R ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hR0 h 2
      have hmul := mul_le_mul_of_nonneg_right hsq ht.le
      rw [hR2] at hmul
      nlinarith [mul_nonneg hA hR0]
    · have hmul := mul_le_mul_of_nonneg_left h.le hA
      nlinarith [pow_nonneg ht.le 3]
  calc
    _ ≤ (m.factorial * Real.exp t) * Real.exp (A * R - t - t) :=
      mul_le_mul hpow (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      ring_nf

/-- The moment integrand is bounded by the positive cubic majorant. -/
private lemma norm_airyCubicMomentIntegrand_le {u z : ℂ} (hu : ‖u‖ = 1) {C : ℝ}
    (hC : ‖z‖ ≤ C) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖airyCubicMomentIntegrand u m z t‖ ≤ t ^ m * Real.exp (C * t - t ^ 3 / 3) := by
  rw [airyCubicMomentIntegrand, airyCubicKernel, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ht, norm_exp]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht _)
  apply Real.exp_le_exp.mpr
  rw [sub_re, ← Complex.ofReal_pow, div_ofNat_re, neg_re, ofReal_re, re_mul_ofReal]
  have hre : -(z * u).re ≤ C := calc
    -(z * u).re ≤ |(z * u).re| := neg_le_abs _
    _ ≤ ‖z * u‖ := abs_re_le_norm _
    _ = ‖z‖ := by rw [norm_mul, hu, mul_one]
    _ ≤ C := hC
  linarith [mul_le_mul_of_nonneg_right hre ht]

/-- Each moment is absolutely integrable along a decaying ray. -/
private lemma airyCubicMomentIntegrand_integrable {u : ℂ} (hu : ‖u‖ = 1) (m : ℕ) (z : ℂ) :
    IntegrableOn (airyCubicMomentIntegrand u m z) (Ioi (0 : ℝ)) := by
  refine (airyCubic_majorant_integrable m ‖z‖).mono' (Continuous.aestronglyMeasurable ?_) ?_
  · unfold airyCubicMomentIntegrand airyCubicKernel
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact norm_airyCubicMomentIntegrand_le hu le_rfl m ht.le

/-- Differentiation in the Airy argument inserts a factor of the radial variable. -/
private lemma hasDerivAt_airyCubicMomentIntegrand (u : ℂ) (m : ℕ) (z : ℂ) (r : ℝ) :
    HasDerivAt (fun w : ℂ ↦ airyCubicMomentIntegrand u m w r)
      (-u * airyCubicMomentIntegrand u (m + 1) z r) z := by
  have h := (hasDerivAt_const z (-(r : ℂ) ^ 3 / 3)).sub
    (((hasDerivAt_id z).mul_const u).mul_const (r : ℂ))
  convert h.cexp.const_mul ((r : ℂ) ^ m) using 1
  · rfl
  · simp only [airyCubicMomentIntegrand, airyCubicKernel, Pi.sub_apply, id_eq, zero_sub,
      one_mul, pow_succ]
    ring

/-- Dominated differentiation gives the next cubic moment. -/
private lemma hasDerivAt_airyCubicMoment {u : ℂ} (hu : ‖u‖ = 1) (m : ℕ) (z : ℂ) :
    HasDerivAt (airyCubicMoment u m) (-u * airyCubicMoment u (m + 1) z) z := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hmeas (w : ℂ) : AEStronglyMeasurable (airyCubicMomentIntegrand u m w) μ := by
    apply Continuous.aestronglyMeasurable
    unfold airyCubicMomentIntegrand airyCubicKernel
    fun_prop
  have hmeas' : AEStronglyMeasurable
      (fun r ↦ -u * airyCubicMomentIntegrand u (m + 1) z r) μ := by
    apply Continuous.aestronglyMeasurable
    unfold airyCubicMomentIntegrand airyCubicKernel
    fun_prop
  have hmaj : Integrable (fun r : ℝ ↦ r ^ (m + 1) *
      Real.exp ((‖z‖ + 1) * r - r ^ 3 / 3)) μ := airyCubic_majorant_integrable _ _
  have hbound : ∀ᵐ r ∂μ, ∀ w ∈ Metric.ball z 1,
      ‖-u * airyCubicMomentIntegrand u (m + 1) w r‖ ≤
        r ^ (m + 1) * Real.exp ((‖z‖ + 1) * r - r ^ 3 / 3) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    intro w hw
    have hnorm := dist_triangle w z 0
    rw [dist_zero_right, dist_zero_right] at hnorm
    have hw' : ‖w‖ ≤ ‖z‖ + 1 := by linarith [Metric.mem_ball.1 hw]
    rw [norm_mul, norm_neg, hu, one_mul]
    exact norm_airyCubicMomentIntegrand_le hu hw' _ hr.le
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z zero_lt_one) (.of_forall hmeas)
    (airyCubicMomentIntegrand_integrable hu m z) hmeas' hbound hmaj
    (.of_forall fun r w _ ↦ hasDerivAt_airyCubicMomentIntegrand u m w r)).2
  have h := hdiff
  rw [integral_const_mul] at h
  convert h using 1 <;> rfl

/-- Cubic decay sends the integrand to zero at the far endpoint. -/
private lemma tendsto_airyCubicKernel {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    Tendsto (airyCubicKernel u z) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun r : ℝ ↦ Real.exp (-r)) ?_
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  filter_upwards [eventually_ge_atTop (3 * (‖z‖ + 1) + 1)] with r hr
  have hr1 : 1 ≤ r := by linarith [norm_nonneg z]
  have hsq : 3 * (‖z‖ + 1) ≤ r ^ 2 := by nlinarith
  have he := mul_le_mul_of_nonneg_right hsq (zero_le_one.trans hr1)
  have h := norm_airyCubicMomentIntegrand_le hu (C := ‖z‖) le_rfl 0 (zero_le_one.trans hr1)
  simp only [airyCubicMomentIntegrand, pow_zero, one_mul] at h
  exact h.trans (Real.exp_le_exp.mpr (by nlinarith))

/-- The derivative along the ray is a quadratic polynomial times the kernel. -/
private lemma hasDerivAt_airyCubicKernel_real (u z : ℂ) (r : ℝ) :
    HasDerivAt (airyCubicKernel u z)
      ((-(r : ℂ) ^ 2 - z * u) * airyCubicKernel u z r) r := by
  have h (w : ℂ) : HasDerivAt (fun v : ℂ ↦ -v ^ 3 / 3 - z * u * v)
      (-w ^ 2 - z * u) w := by
    convert (((hasDerivAt_id w).pow 3).neg.div_const (3 : ℂ)).sub
      ((hasDerivAt_id w).const_mul (z * u)) using 1
    · rfl
    · simp only [id_eq, mul_one]
      ring
  have h' := (h (r : ℂ)).cexp.comp_ofReal
  convert h' using 1
  · rfl
  · exact mul_comm _ _

/-- Integrating the radial derivative relates the second and zeroth moments. -/
private lemma airyCubicMoment_two {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    airyCubicMoment u 2 z = 1 - z * u * airyCubicMoment u 0 z := by
  let E := airyCubicKernel u z
  let F (r : ℝ) := (-(r : ℂ) ^ 2 - z * u) * E r
  have hF (r : ℝ) : F r = -airyCubicMomentIntegrand u 2 z r -
      (z * u) * airyCubicMomentIntegrand u 0 z r := by
    simp only [F, E, airyCubicMomentIntegrand, pow_zero, one_mul]
    ring
  have hi2 : IntegrableOn (fun t ↦ -airyCubicMomentIntegrand u 2 z t) (Ioi (0 : ℝ)) :=
    (airyCubicMomentIntegrand_integrable hu 2 z).neg
  have hi0 : IntegrableOn (fun t ↦ (z * u) * airyCubicMomentIntegrand u 0 z t) (Ioi (0 : ℝ)) :=
    (airyCubicMomentIntegrand_integrable hu 0 z).const_mul _
  have hFint : IntegrableOn F (Ioi (0 : ℝ)) := by
    rw [show F = _ from funext hF]
    exact hi2.sub hi0
  have hseg (r : ℝ) : ∫ t in (0 : ℝ)..r, F t = E r - 1 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t (_ : t ∈ uIcc (0 : ℝ) r) ↦ hasDerivAt_airyCubicKernel_real u z t)
      (Continuous.intervalIntegrable (by
        unfold airyCubicKernel
        fun_prop) _ _)
    -- Fold the primitive and its derivative to use the endpoint values.
    change (∫ t in (0 : ℝ)..r, F t) = E r - 1
    rw [show (1 : ℂ) = E 0 from by simp [E, airyCubicKernel]]
    exact h
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hFint tendsto_id
  have hlim' := (tendsto_airyCubicKernel hu z).sub_const (1 : ℂ)
  have hI : (∫ t in Ioi (0 : ℝ), F t) = -1 :=
    tendsto_nhds_unique (by simpa only [id_eq] using hlim) (by
      simpa only [zero_sub] using hlim'.congr (fun r ↦ (hseg r).symm))
  simp_rw [hF] at hI
  rw [integral_sub hi2 hi0, integral_neg, integral_const_mul] at hI
  -- Fold the two restricted integrals into the corresponding moments.
  change -airyCubicMoment u 2 z - z * u * airyCubicMoment u 0 z = -1 at hI
  linear_combination -hI

/-- The cubic ray integral includes the line element. -/
private noncomputable def airyCubicRay (u z : ℂ) : ℂ := u * airyCubicMoment u 0 z

/-- The derivative of the cubic ray integral is its first moment. -/
private lemma hasDerivAt_airyCubicRay {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    HasDerivAt (airyCubicRay u) (-u ^ 2 * airyCubicMoment u 1 z) z := by
  convert (hasDerivAt_airyCubicMoment hu 0 z).const_mul u using 1
  · rfl
  · ring

/-- The cubic ray integral satisfies the inhomogeneous Airy equation. -/
private lemma airyCubicRay_ode {u : ℂ} (hu : ‖u‖ = 1) (hu3 : u ^ 3 = -1) (z : ℂ) :
    deriv (deriv (airyCubicRay u)) z = z * airyCubicRay u z - 1 := by
  rw [show deriv (airyCubicRay u) = fun w ↦ -u ^ 2 * airyCubicMoment u 1 w from
    funext fun w ↦ (hasDerivAt_airyCubicRay hu w).deriv]
  rw [((hasDerivAt_airyCubicMoment hu 1 z).const_mul (-u ^ 2)).deriv]
  calc
    _ = u ^ 3 * airyCubicMoment u 2 z := by ring
    _ = _ := by rw [hu3, airyCubicMoment_two hu z, airyCubicRay]; ring

/-- The unit direction of the upper decaying ray. -/
private noncomputable def airyRayPlus : ℂ := exp (((π / 3 : ℝ) : ℂ) * I)

/-- The unit direction of the lower decaying ray. -/
private noncomputable def airyRayMinus : ℂ := (starRingEnd ℂ) airyRayPlus

/-- The upper ray direction has unit modulus. -/
private theorem norm_airyRayPlus : ‖airyRayPlus‖ = 1 := norm_exp_ofReal_mul_I _

/-- The lower ray direction has unit modulus. -/
private theorem norm_airyRayMinus : ‖airyRayMinus‖ = 1 := by
  rw [airyRayMinus, norm_conj, norm_airyRayPlus]

/-- Cubing the upper ray direction gives the negative real unit. -/
private theorem airyRayPlus_cube : airyRayPlus ^ 3 = -1 := by
  rw [airyRayPlus, ← exp_nat_mul,
    show ((3 : ℕ) : ℂ) * (((π / 3 : ℝ) : ℂ) * I) = π * I by push_cast; ring, exp_pi_mul_I]

/-- Cubing the lower ray direction gives the negative real unit. -/
private theorem airyRayMinus_cube : airyRayMinus ^ 3 = -1 := by
  rw [airyRayMinus, ← map_pow, airyRayPlus_cube, map_neg, map_one]

/-- The real part of the upper ray direction. -/
private theorem airyRayPlus_re : airyRayPlus.re = 1 / 2 := by
  rw [airyRayPlus, exp_ofReal_mul_I_re, Real.cos_pi_div_three]

/-- The imaginary part of the upper ray direction. -/
private theorem airyRayPlus_im : airyRayPlus.im = Real.sqrt 3 / 2 := by
  rw [airyRayPlus, exp_ofReal_mul_I_im, Real.sin_pi_div_three]

/-- The difference of the two ray directions determines the zeroth moment. -/
private theorem airyRayPlus_sub_minus : airyRayPlus - airyRayMinus = (Real.sqrt 3 : ℂ) * I := by
  apply Complex.ext <;>
    simp [airyRayMinus, airyRayPlus_im, mul_re, mul_im]

/-- The sum of the two ray directions is one. -/
private theorem airyRayPlus_add_minus : airyRayPlus + airyRayMinus = 1 := by
  apply Complex.ext
  · norm_num [airyRayMinus, airyRayPlus_re]
  · simp [airyRayMinus]

/-- The difference of the squared ray directions determines the first moment. -/
private theorem airyRayPlus_sq_sub_minus_sq :
    airyRayPlus ^ 2 - airyRayMinus ^ 2 = (Real.sqrt 3 : ℂ) * I := by
  rw [sq_sub_sq, airyRayPlus_sub_minus, airyRayPlus_add_minus, one_mul]

/-- The Airy contour is the normalized difference of its two rays. -/
private noncomputable def airyContourAi (z : ℂ) : ℂ :=
  (airyCubicRay airyRayPlus z - airyCubicRay airyRayMinus z) / (2 * π * I)

/-- The difference of the ray integrals defines an entire function. -/
private theorem analyticAt_airyContourAi (z : ℂ) : AnalyticAt ℂ airyContourAi z := by
  have hp : Differentiable ℂ (airyCubicRay airyRayPlus) :=
    fun w ↦ (hasDerivAt_airyCubicRay norm_airyRayPlus w).differentiableAt
  have hm : Differentiable ℂ (airyCubicRay airyRayMinus) :=
    fun w ↦ (hasDerivAt_airyCubicRay norm_airyRayMinus w).differentiableAt
  exact ((hp.analyticAt z).sub (hm.analyticAt z)).div_const

/-- The first derivative differentiates the two rays. -/
private theorem deriv_airyContourAi (z : ℂ) :
    deriv airyContourAi z =
      (deriv (airyCubicRay airyRayPlus) z - deriv (airyCubicRay airyRayMinus) z) /
        (2 * π * I) := by
  have hp := (hasDerivAt_airyCubicRay norm_airyRayPlus z).differentiableAt.hasDerivAt
  have hm := (hasDerivAt_airyCubicRay norm_airyRayMinus z).differentiableAt.hasDerivAt
  exact ((hp.sub hm).div_const _).deriv

/-- The boundary terms from the two rays cancel in Airy's equation. -/
private theorem airyContourAi_ode (z : ℂ) :
    deriv (deriv airyContourAi) z = z * airyContourAi z := by
  have h (u : ℂ) (hu : ‖u‖ = 1) :
      DifferentiableAt ℂ (deriv (airyCubicRay u)) z := by
    have hu' : Differentiable ℂ (airyCubicRay u) :=
      fun w ↦ (hasDerivAt_airyCubicRay hu w).differentiableAt
    exact (hu'.analyticAt z).deriv.differentiableAt
  rw [funext deriv_airyContourAi]
  have hD := (((h _ norm_airyRayPlus).hasDerivAt).sub
    ((h _ norm_airyRayMinus).hasDerivAt)).div_const (2 * (π : ℂ) * I)
  have hd := hD.deriv
  simp only [Pi.sub_apply] at hd
  rw [hd, airyCubicRay_ode norm_airyRayPlus airyRayPlus_cube,
    airyCubicRay_ode norm_airyRayMinus airyRayMinus_cube, airyContourAi]
  ring

/-- The cubic moment at zero reduces to Euler's Gamma integral. -/
private theorem airyCubicMoment_zero (u : ℂ) (m : ℕ) :
    airyCubicMoment u m 0 = (3 : ℂ) ^ (((m : ℂ) - 2) / 3) * Gamma (((m : ℂ) + 1) / 3) := by
  have hrw (t : ℝ) :
      t ^ m * Real.exp (-(t ^ 3 / 3)) = t ^ (m : ℝ) * Real.exp (-(1 / 3) * t ^ (3 : ℝ)) := by
    rw [Real.rpow_natCast t m, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    congr 2
    ring
  have hreal : (∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-(t ^ 3 / 3))) =
      (3 : ℝ) ^ (((m : ℝ) - 2) / 3) * Real.Gamma (((m : ℝ) + 1) / 3) := by
    simp_rw [hrw]
    rw [_root_.integral_rpow_mul_exp_neg_mul_rpow (by norm_num)
      (by linarith [m.cast_nonneg (α := ℝ)]) (by norm_num)]
    congr 1
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      show (3 : ℝ)⁻¹ = (3 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hcomplex : airyCubicMoment u m 0 =
      Complex.ofReal (∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-(t ^ 3 / 3))) := by
    rw [airyCubicMoment, ← integral_complex_ofReal]
    congr 1
    funext t
    simp only [airyCubicMomentIntegrand, airyCubicKernel, zero_mul, sub_zero,
      ofReal_mul, ofReal_pow, ofReal_exp, ofReal_neg, ofReal_div, ofReal_ofNat, neg_div]
  rw [hcomplex, hreal, ofReal_mul, ofReal_cpow (by norm_num), ← Complex.Gamma_ofReal]
  push_cast
  ring

/-- Euler reflection at one third gives the product of the two normalization factors. -/
private theorem airy_gamma_reflection :
    Gamma (1 / 3) * Gamma (2 / 3) = 2 * π / Real.sqrt 3 := by
  have h := Complex.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show (1 : ℂ) - 1 / 3 = 2 / 3 by norm_num] at h
  have hs : Complex.sin (π * (1 / 3)) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [show (π : ℂ) * (1 / 3) = ((π / 3 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_pi_div_three]
  rw [h, hs]
  push_cast
  field_simp

/-- The quotients from the ray directions are reciprocals of the Gamma factors. -/
private theorem airy_gamma_quotient {a b : ℂ} (hb : b ≠ 0)
    (hprod : a * b = 2 * π / Real.sqrt 3) : (Real.sqrt 3 : ℂ) * a / (2 * π) = b⁻¹ := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  apply mul_right_cancel₀ hb
  calc
    _ = a * b * (Real.sqrt 3 : ℂ) / (2 * π) := by ring
    _ = 1 := by rw [hprod, div_mul_cancel₀ _ h3, div_self (mul_ne_zero (by norm_num) hπ)]
    _ = _ := (inv_mul_cancel₀ hb).symm

/-- The Airy contour has the standard value at zero. -/
private theorem airyContourAi_zero : airyContourAi 0 = airyAi 0 := by
  rw [airyAi_def, airySeries_zero, airyContourAi, airyCubicRay, airyCubicRay,
    airyCubicMoment_zero, airyCubicMoment_zero]
  norm_num only [Nat.cast_zero, zero_sub, zero_add]
  rw [← sub_mul, airyRayPlus_sub_minus]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hγ : Gamma (2 / 3) ≠ 0 := Gamma_ne_zero (fun n ↦ by
    have h := Nat.cast_nonneg (α := ℝ) n
    intro he
    have hre := congrArg Complex.re he
    simp at hre
    linarith)
  calc
    _ = (3 : ℂ) ^ (-(2 : ℂ) / 3) * ((Real.sqrt 3 : ℂ) * Gamma (1 / 3) / (2 * π)) := by
      field_simp
    _ = _ := by
      rw [airy_gamma_quotient hγ airy_gamma_reflection]
      simp only [div_eq_mul_inv, neg_mul]

/-- The Airy contour has the standard first derivative at zero. -/
private theorem deriv_airyContourAi_zero : deriv airyContourAi 0 = deriv airyAi 0 := by
  have hAi : airyAi = airySeries ((3 : ℂ) ^ (-(2 : ℂ) / 3) / Gamma (2 / 3))
      (-((3 : ℂ) ^ (-(1 : ℂ) / 3)) / Gamma (1 / 3)) := funext airyAi_def
  rw [hAi, deriv_airySeries_zero, deriv_airyContourAi,
    (hasDerivAt_airyCubicRay norm_airyRayPlus 0).deriv,
    (hasDerivAt_airyCubicRay norm_airyRayMinus 0).deriv,
    airyCubicMoment_zero, airyCubicMoment_zero]
  norm_num only [Nat.cast_one, show (1 : ℂ) - 2 = -1 by norm_num,
    show (1 : ℂ) + 1 = 2 by norm_num]
  rw [← sub_mul, show -(airyRayPlus ^ 2) - -(airyRayMinus ^ 2) =
    -(airyRayPlus ^ 2 - airyRayMinus ^ 2) by ring, airyRayPlus_sq_sub_minus_sq]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hγ : Gamma (1 / 3) ≠ 0 := Gamma_ne_zero (fun n ↦ by
    have h := Nat.cast_nonneg (α := ℝ) n
    intro he
    have hre := congrArg Complex.re he
    simp at hre
    linarith)
  have hG : Gamma (2 / 3) * Gamma (1 / 3) = 2 * π / Real.sqrt 3 := by
    rw [mul_comm, airy_gamma_reflection]
  calc
    _ = -((3 : ℂ) ^ (-(1 : ℂ) / 3)) * ((Real.sqrt 3 : ℂ) * Gamma (2 / 3) / (2 * π)) := by
      field_simp
    _ = _ := by
      rw [airy_gamma_quotient hγ hG]
      simp only [div_eq_mul_inv, neg_mul]

/-- An entire solution of Airy's equation with zero initial data is identically zero. -/
private theorem airySolution_eq_zero {f : ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) (hODE : ∀ z, deriv (deriv f) z = z * f z)
    (h0 : f 0 = 0) (h1 : deriv f 0 = 0) : ∀ z, f z = 0 := by
  have hd (n : ℕ) : iteratedDeriv n f 0 = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      obtain (_ | _ | k) := n
      · simpa only [iteratedDeriv_zero] using h0
      · change iteratedDeriv 1 f 0 = 0
        rwa [iteratedDeriv_one]
      · rw [iteratedDeriv_succ', iteratedDeriv_succ', funext hODE,
          iteratedDeriv_fun_mul (by fun_prop) (hf 0).contDiffAt]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ih (k - j) (by omega), mul_zero]
  have hp : HasFPowerSeriesAt f (0 : FormalMultilinearSeries ℂ ℂ ℂ) (0 : ℂ) := by
    convert (hf 0).hasFPowerSeriesAt using 1
    ext n
    simp [hd]
  have ha : AnalyticOnNhd ℂ f univ := fun w _ ↦ hf w
  exact fun z ↦ ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ 0) hp.eventually_eq_zero (mem_univ z)

/-- Uniqueness for the entire Airy equation identifies the contour with the power series. -/
private theorem airyContourAi_eq_airyAi : airyContourAi = airyAi := by
  let f (z : ℂ) := airyContourAi z - airyAi z
  have he : airyAi = airySeries ((3 : ℂ) ^ (-(2 : ℂ) / 3) / Gamma (2 / 3))
      (-((3 : ℂ) ^ (-(1 : ℂ) / 3)) / Gamma (1 / 3)) := funext airyAi_def
  have hAi (z : ℂ) : AnalyticAt ℂ airyAi z := by
    rw [he]
    exact (hasFPowerSeriesOnBall_airySeries _ _).analyticAt_of_mem (by simp)
  have hD (z : ℂ) : deriv f z = deriv airyContourAi z - deriv airyAi z :=
    (((analyticAt_airyContourAi z).differentiableAt.hasDerivAt).sub
      ((hAi z).differentiableAt.hasDerivAt)).deriv
  have hODE (z : ℂ) : deriv (deriv f) z = z * f z := by
    rw [funext hD]
    have h := (((analyticAt_airyContourAi z).deriv.differentiableAt.hasDerivAt).sub
      ((hAi z).deriv.differentiableAt.hasDerivAt)).deriv
    -- The pointwise subtraction from `HasDerivAt.sub` is used as a lambda.
    change deriv (fun w ↦ deriv airyContourAi w - deriv airyAi w) z =
      deriv (deriv airyContourAi) z - deriv (deriv airyAi) z at h
    rw [h, airyContourAi_ode, he, airySeries_ode]
    unfold f
    rw [he]
    ring
  have h0 : f 0 = 0 := sub_eq_zero.mpr airyContourAi_zero
  have h1 : deriv f 0 = 0 := (hD 0).trans (sub_eq_zero.mpr deriv_airyContourAi_zero)
  exact funext fun z ↦ sub_eq_zero.mp (airySolution_eq_zero
    (fun w ↦ (analyticAt_airyContourAi w).sub (hAi w)) hODE h0 h1 z)

/-- Derivative of a primitive along the line `r ↦ r c`. -/
private theorem hasDerivAt_primitive_ray {f g : ℂ → ℂ} (hg : ∀ w, HasDerivAt g (f w) w)
    (c : ℂ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => g (r * c)) (c * f (r * c)) r := by
  have h := (hg ((r : ℂ) * c)).comp (r : ℂ) ((hasDerivAt_id (r : ℂ)).mul_const c)
  simp only [Function.comp_def, id, one_mul] at h
  rw [mul_comm]
  exact h.comp_ofReal

/-- Derivative of a primitive along the circle `y ↦ R e^{iy}`. -/
private theorem hasDerivAt_primitive_arc {f g : ℂ → ℂ}
    (hg : ∀ w, HasDerivAt g (f w) w) (R y : ℝ) :
    HasDerivAt (fun y : ℝ => g (R * exp (y * I)))
        (I * R * exp (y * I) * f (R * exp (y * I))) y := by
  have h1 : HasDerivAt (fun w : ℂ => (R : ℂ) * exp (w * I)) (R * (exp (y * I) * I)) (y : ℂ) :=
    ((hasDerivAt_id (y : ℂ)).mul_const I).cexp.const_mul (R : ℂ) |>.congr_deriv (by simp)
  have h2 : HasDerivAt (fun w : ℂ => g (R * exp (w * I)))
      (f (R * exp (y * I)) * (R * (exp (y * I) * I))) (y : ℂ) := (hg _).comp (y : ℂ) h1
  have h := h2.comp_ofReal
  rw [show I * R * exp (y * I) * f (R * exp (y * I)) =
    f (R * exp (y * I)) * (R * (exp (y * I) * I)) by ring]
  exact h

/-- Integral of an entire function along a segment of the line `r ↦ r c`, via a primitive. -/
private theorem integral_primitive_ray {f g : ℂ → ℂ} (hg : ∀ w, HasDerivAt g (f w) w)
    (hf : Continuous f) (c : ℂ) (a b : ℝ) :
    ∫ r in a..b, c * f (r * c) = g (b * c) - g (a * c) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hasDerivAt_primitive_ray hg c r)
    ((continuous_const.mul
        (hf.comp (continuous_ofReal.mul continuous_const))).intervalIntegrable _ _)

/-- Integral of an entire function along an arc of the circle of radius `R`, via a primitive. -/
private theorem integral_primitive_arc {f g : ℂ → ℂ} (hg : ∀ w, HasDerivAt g (f w) w)
    (hf : Continuous f) (R α β : ℝ) :
    ∫ y in α..β, I * R * exp (y * I) * f (R * exp (y * I)) =
      g (R * exp (β * I)) - g (R * exp (α * I)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hasDerivAt_primitive_arc hg R y)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- The oscillatory integrand `exp(i(t³/3 + x t))`. -/
private noncomputable def airyOscillatory (x : ℝ) (t : ℂ) : ℂ :=
    exp (I * (t ^ 3 / 3 + (x : ℂ) * t))

/-- The oscillatory integrand is continuous. -/
private theorem continuous_airyOscillatory (x : ℝ) : Continuous
    (airyOscillatory x) := by
  unfold airyOscillatory; fun_prop

/-- `(e^{iπ/6})³ = i`. -/
private theorem airy_exp_sixth_cube : exp (((π / 6 : ℝ) : ℂ) * I) ^ 3 = I := by
  rw [← exp_nat_mul, show ((3 : ℕ) : ℂ) * (((π / 6 : ℝ) : ℂ) * I) = π / 2 * I by push_cast; ring,
    exp_pi_div_two_mul_I]

/-- `e^{-iπ/3} = -i e^{iπ/6}`. -/
private theorem airy_exp_neg_third : exp (((-π / 3 : ℝ) : ℂ) * I) = -I *
    exp (((π / 6 : ℝ) : ℂ) * I) := by
  rw [show (((-π / 3 : ℝ) : ℂ) * I) = ((π / 6 : ℝ) : ℂ) * I - π / 2 * I by push_cast; ring,
    exp_sub, exp_pi_div_two_mul_I, div_I]
  ring

/-- `∫₀^b e^{-ay} dy ≤ 1/a`. -/
private theorem airy_integral_exp_neg_le {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ y in (0 : ℝ)..b, Real.exp (-(a * y)) ≤ 1 / a := by
  have hd : ∀ y ∈ uIcc 0 b,
      HasDerivAt (fun y => -Real.exp (-(a * y)) / a) (Real.exp (-(a * y))) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => -(a * y)) (-(a * 1)) y :=
        ((hasDerivAt_id' y).const_mul a).neg
    have := (h1.exp.neg).div_const a
    refine this.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have := Real.exp_pos (-(a * b))
  simp only [mul_zero, neg_zero, Real.exp_zero]
  rw [div_sub_div_same, div_le_div_iff_of_pos_right ha]
  linarith

/-- The norm of the oscillatory integrand on the arc. -/
private theorem norm_airyOscillatory_arc (x R y : ℝ) :
    ‖I * R * exp (y * I) * airyOscillatory x (R * exp (y * I))‖ =
      |R| * Real.exp (-(R ^ 3 * Real.sin (3 * y) / 3 + x * R * Real.sin y)) := by
  rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
    norm_exp_ofReal_mul_I, mul_one, airyOscillatory, norm_exp]
  congr 2
  have h3 : ((R : ℂ) * exp (y * I)) ^ 3 = ((R ^ 3 : ℝ) : ℂ) * exp (((3 * y : ℝ) : ℂ) * I) := by
    rw [mul_pow, ← exp_nat_mul]; push_cast; ring_nf
  rw [h3]
  simp only [mul_re, I_re, I_im, add_im, div_ofNat_im, mul_im, ofReal_re, ofReal_im,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, zero_mul, one_mul, add_re, div_ofNat_re]
  ring

/-- Jordan-type bound for the arc `0 ≤ arg t ≤ π/6`, `|t| = R`. -/
private theorem airy_arc_bound (x : ℝ) {R : ℝ} (hR : 1 ≤ R) (hRx : 6 * |x| ≤ R ^ 2) :
    ‖∫ y in (0 : ℝ)..(π / 6), I * R * exp (y * I) *
        airyOscillatory x (R * exp (y * I))‖ ≤
      π / R ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hpi := Real.pi_pos
  set a := R ^ 3 / π with ha
  have ha0 : 0 < a := by positivity
  have hbound : ∀ y ∈ Ioc (0 : ℝ) (π / 6),
      ‖I * R * exp (y * I) * airyOscillatory x (R * exp (y * I))‖ ≤ R *
          Real.exp (-(a * y)) := by
    intro y hy
    rw [norm_airyOscillatory_arc, abs_of_pos hR0]
    gcongr
    have hy0 : 0 ≤ y := hy.1.le
    have hs : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [hy.2])
    have hs2 : Real.sin y ≤ 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hy.2
    have h3 : Real.sin y ≤ Real.sin (3 * y) := by
      have hsq : Real.sin y ^ 2 ≤ 1 / 4 := by nlinarith
      rw [Real.sin_three_mul];
          nlinarith [mul_nonneg hs (by linarith : (0 : ℝ) ≤ 1 / 4 - Real.sin y ^ 2)]
    have hj : 2 / π * (3 * y) ≤ Real.sin (3 * y) :=
        Real.mul_le_sin (by linarith) (by linarith [hy.2])
    have hxr : -(x * R * Real.sin y) ≤ R ^ 3 / 6 * Real.sin (3 * y) := by
      have h1 : -(x * R * Real.sin y) ≤ |x| * R * Real.sin (3 * y) := by
        have : -(x * R * Real.sin y) ≤ |x| * R * Real.sin y := by
          have := neg_abs_le x
          nlinarith [mul_nonneg hR0.le hs]
        refine this.trans ?_
        gcongr
      refine h1.trans ?_
      have hs3 : 0 ≤ Real.sin (3 * y) := hs.trans h3
      have : |x| * R ≤ R ^ 3 / 6 := by nlinarith
      nlinarith
    have : a * y = R ^ 3 / 6 * (2 / π * (3 * y)) := by rw [ha]; field_simp; ring
    rw [this]
    nlinarith [pow_pos hR0 3]
  calc _ ≤ ∫ y in (0 : ℝ)..(π / 6), R * Real.exp (-(a * y)) :=
        intervalIntegral.norm_integral_le_of_norm_le (by positivity)
          (Eventually.of_forall hbound) (Continuous.intervalIntegrable (by fun_prop) _ _)
    _ = R * ∫ y in (0 : ℝ)..(π / 6), Real.exp (-(a * y)) := intervalIntegral.integral_const_mul _ _
    _ ≤ R * (1 / a) := by gcongr; exact airy_integral_exp_neg_le ha0 _
    _ = π / R ^ 2 := by rw [ha]; field_simp

/-- The oscillatory integrand on the real axis. -/
private theorem airyOscillatory_ofReal (x t : ℝ) :
    airyOscillatory x t = exp (((t ^ 3 / 3 + x * t : ℝ) : ℂ) * I) := by
  rw [airyOscillatory]; congr 1; push_cast; ring

/-- The lower direction is the exponential at negative angle π/3. -/
private theorem airyRayMinus_eq_exp : airyRayMinus = exp (((-π / 3 : ℝ) : ℂ) * I) := by
  rw [airyRayMinus, airyRayPlus, ← exp_conj, map_mul, conj_ofReal, conj_I]
  congr 1
  push_cast
  ring

/-- Rotation by π/6 transforms the oscillatory kernel into the lower Airy ray. -/
private theorem airyOscillatory_rotate (x r : ℝ) :
    exp (((π / 6 : ℝ) : ℂ) * I) *
        airyOscillatory x (r * exp (((π / 6 : ℝ) : ℂ) * I)) =
      I * (airyRayMinus * airyCubicKernel airyRayMinus x r) := by
  let u := exp (((π / 6 : ℝ) : ℂ) * I)
  have hu3 : u ^ 3 = I := airy_exp_sixth_cube
  have hm : airyRayMinus = -I * u := airyRayMinus_eq_exp.trans airy_exp_neg_third
  -- Keep the rotated direction fixed while expanding the exponent.
  change u * airyOscillatory x (r * u) = I * (airyRayMinus * airyCubicKernel airyRayMinus x r)
  rw [hm, airyOscillatory, airyCubicKernel]
  have h : I * (((r : ℂ) * u) ^ 3 / 3 + (x : ℂ) * (r * u)) =
      -(r : ℂ) ^ 3 / 3 - (x : ℂ) * (-I * u) * (r : ℂ) := by
    rw [mul_pow, hu3]
    linear_combination (r : ℂ) ^ 3 / 3 * I_sq
  rw [h]
  linear_combination (u * exp (-(r : ℂ) ^ 3 / 3 - (x : ℂ) * (-I * u) * (r : ℂ))) * I_sq

/-- The connecting arc tends to zero and the radial integral converges absolutely. -/
private theorem tendsto_airyOscillatory (x : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, airyOscillatory x t) atTop
      (𝓝 (I * airyCubicRay airyRayMinus x)) := by
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, ∀ w, HasDerivAt G (airyOscillatory x w) w := by
    have hd : Differentiable ℂ (airyOscillatory x) := by
      unfold airyOscillatory
      fun_prop
    obtain ⟨g, hg⟩ := hd.isExactOn_univ
    exact ⟨g, fun w ↦ hg w (mem_univ w)⟩
  let u := exp (((π / 6 : ℝ) : ℂ) * I)
  have hsplit (R : ℝ) : ∫ t in (0 : ℝ)..R, airyOscillatory x t =
      (∫ r in (0 : ℝ)..R, u * airyOscillatory x (r * u)) -
        ∫ y in (0 : ℝ)..(π / 6), I * R * exp (y * I) *
            airyOscillatory x (R * exp (y * I)) := by
    have h1 := integral_primitive_ray hG (continuous_airyOscillatory x) 1 0 R
    have h2 := integral_primitive_ray hG (continuous_airyOscillatory x) u 0 R
    have h3 := integral_primitive_arc hG (continuous_airyOscillatory x) R 0 (π / 6)
    simp only [one_mul, mul_one, ofReal_zero, zero_mul] at h1 h2 h3
    rw [h1, h2, h3, exp_zero, mul_one]
    ring
  have hkernel (r : ℝ) : u * airyOscillatory x (r * u) =
      (I * airyRayMinus) * airyCubicMomentIntegrand airyRayMinus 0 (x : ℂ) r := by
    rw [airyCubicMomentIntegrand, pow_zero, one_mul, mul_assoc]
    exact airyOscillatory_rotate x r
  have hint : IntegrableOn (fun r : ℝ ↦ u * airyOscillatory x (r * u)) (Ioi 0) := by
    simp_rw [hkernel]
    exact (airyCubicMomentIntegrand_integrable norm_airyRayMinus 0 (x : ℂ)).const_mul _
  have hseg := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hval : (∫ r in Ioi (0 : ℝ), u * airyOscillatory x (r * u)) =
      I * airyCubicRay airyRayMinus x := by
    simp_rw [hkernel]
    rw [integral_const_mul, ← airyCubicMoment, mul_assoc, ← airyCubicRay]
  rw [hval] at hseg
  have harc : Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..(π / 6),
      I * R * exp (y * I) * airyOscillatory x (R * exp (y * I))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ π / R ^ 2) ?_
      ((tendsto_const_nhds (x := π)).div_atTop (tendsto_pow_atTop two_ne_zero))
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (6 * |x| + 1)] with R hR hR'
    refine airy_arc_bound x hR ?_
    nlinarith [abs_nonneg x]
  simpa only [id_eq, sub_zero, hsplit] using hseg.sub harc

/-- For real arguments the two cubic ray integrals are conjugates. -/
private theorem airyCubicRay_conj (x : ℝ) :
    (starRingEnd ℂ) (airyCubicRay airyRayMinus x) = airyCubicRay airyRayPlus x := by
  have hdir : (starRingEnd ℂ) airyRayMinus = airyRayPlus := by simp [airyRayMinus]
  rw [airyCubicRay, airyCubicRay, map_mul, hdir]
  apply congrArg (fun w : ℂ ↦ airyRayPlus * w)
  rw [airyCubicMoment, airyCubicMoment, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  simp only [airyCubicMomentIntegrand, airyCubicKernel, pow_zero, one_mul, ← exp_conj,
    map_sub, map_div₀, map_neg, map_pow, conj_ofReal, map_ofNat, map_mul, hdir]

/-- The real part of the rotated oscillatory integral gives the contour solution. -/
private theorem re_airyRotated_eq_airyAi (x : ℝ) :
    π⁻¹ * (I * airyCubicRay airyRayMinus x).re = (airyAi x).re := by
  rw [← airyContourAi_eq_airyAi, airyContourAi, ← airyCubicRay_conj]
  let w := airyCubicRay airyRayMinus x
  have hdiff : (starRingEnd ℂ) w - w = -2 * I * (w.im : ℂ) := by
    calc
      _ = -(I * (w.im : ℂ)) - I * (w.im : ℂ) := by
        apply Complex.ext <;> simp [mul_re, mul_im]
      _ = _ := by ring
  -- Use one symbol for the ray integral when simplifying the conjugate difference.
  change π⁻¹ * (I * w).re = (((starRingEnd ℂ) w - w) / (2 * π * I)).re
  rw [hdiff]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hquot : (-2 * I * (w.im : ℂ)) / (2 * π * I) = ((-w.im / π : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [hquot, ofReal_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
  ring

/-- **49.36**. The truncated real cosine integrals converge to `Ai(x)`. -/
theorem airyAi_eq_oscillatory_integral (x : ℝ) :
    Tendsto (fun T : ℝ ↦ Real.pi⁻¹ * ∫ t in (0 : ℝ)..T, Real.cos (t ^ 3 / 3 + x * t))
      atTop (𝓝 ((airyAi x).re)) := by
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_airyOscillatory x)
  have hl := h.const_mul Real.pi⁻¹
  rw [re_airyRotated_eq_airyAi] at hl
  refine hl.congr fun R ↦ ?_
  have hi := intervalIntegral.intervalIntegral_re (μ := volume) (a := 0) (b := R)
    (f := fun t : ℝ ↦ airyOscillatory x t)
    (((continuous_airyOscillatory x).comp continuous_ofReal).intervalIntegrable _ _)
  simp only [RCLike.re_to_complex] at hi
  simp only [Function.comp_apply, ← hi]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [airyOscillatory_ofReal, exp_ofReal_mul_I_re]

end CKMA
