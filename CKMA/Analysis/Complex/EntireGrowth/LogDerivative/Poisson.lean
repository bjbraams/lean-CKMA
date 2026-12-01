/-
Copyright (c) 2026 Stefan Kebekus and CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus, CKMA contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.CanonicalDecomposition
public import Mathlib.MeasureTheory.Integral.CircleAverage

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Meromorphic.LogDeriv

/-!
# The differentiated Poisson formula and the logarithmic derivative

For a meromorphic function on a closed disk whose boundary contains no divisor point,
the canonical factors have unit norm on the circle. The logarithmic derivative is the
differentiated Poisson integral of the boundary logarithmic modulus corrected by the
interior divisor. The pointwise estimate separates the two contributions.

* `CKMA.logDeriv_eventuallyEq_circleAverage_sub_finsum` gives the differentiated formula.
* `CKMA.eventually_norm_logDeriv_le` bounds the logarithmic derivative on an interior circle.

The estimates adapt the LLD and differentiated Poisson formula modules of
[ProjectVD](https://github.com/kebekus/ProjectVD), revisions
f79f01e5ee817e2f30145c2fd05cfc9256c11f4d and 256d74cbb08269bb7122fbd08784b6932ae51205.
-/

public noncomputable section

open Complex Filter Function MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped BigOperators ComplexConjugate

namespace CKMA

/-- The derivative of the Herglotz–Riesz kernel with respect to the interior point. -/
def derivHerglotzRieszKernel (w ζ : ℂ) : ℂ := 2 * ζ / (ζ - w) ^ 2

/-- The derivative kernel is a rational function of the two arguments. -/
theorem derivHerglotzRieszKernel_def (w ζ : ℂ) :
    derivHerglotzRieszKernel w ζ = 2 * ζ / (ζ - w) ^ 2 := by rw [derivHerglotzRieszKernel]

/-- At each interior point the kernel is continuous on the boundary circle. -/
theorem continuousOn_derivHerglotzRieszKernel {w : ℂ} {R : ℝ} (hw : w ∈ ball 0 R) :
    ContinuousOn (derivHerglotzRieszKernel w) (sphere (0 : ℂ) |R|) := by
  rw [funext (derivHerglotzRieszKernel_def w)]
  have hn : Continuous (fun z : ℂ ↦ 2 * z) := continuous_const.mul continuous_id
  have hd : Continuous (fun z : ℂ ↦ (z - w) ^ 2) := (continuous_id.sub continuous_const).pow 2
  exact hn.continuousOn.div hd.continuousOn fun z hz ↦ pow_ne_zero _ (sub_ne_zero.2 fun he ↦ by
    have hlt : ‖w‖ < R := mem_ball_zero_iff.1 hw
    have hEq : ‖z‖ = |R| := mem_sphere_zero_iff_norm.1 hz
    rw [← he, hEq] at hlt
    exact (not_lt_of_ge (le_abs_self R)) hlt)

/-- The derivative kernel against the logarithmic modulus of a meromorphic function is
circle integrable. -/
theorem circleIntegrable_derivHerglotzRieszKernel_smul_log_norm {f : ℂ → ℂ} {w : ℂ} {R : ℝ}
    (hf : MeromorphicOn f (closedBall 0 R)) (hw : w ∈ ball 0 R) :
    CircleIntegrable (fun ζ ↦ derivHerglotzRieszKernel w ζ • (Real.log ‖f ζ‖ : ℂ)) 0 R := by
  have hr : 0 < R := pos_of_mem_ball hw
  have hlog : CircleIntegrable (fun ζ ↦ Real.log ‖f ζ‖) 0 R :=
    (hf.mono_set (by rw [abs_of_pos hr]; exact sphere_subset_closedBall)).circleIntegrable_log_norm
  have hc : CircleIntegrable (fun ζ ↦ (Real.log ‖f ζ‖ : ℂ)) 0 R :=
    ⟨hlog.1.ofReal, hlog.2.ofReal⟩
  exact hc.continuousOn_smul (continuousOn_derivHerglotzRieszKernel hw)

/-- Holomorphic functions with the same norm near a point have the same logarithmic derivative. -/
theorem logDeriv_eq_of_eventually_norm_eq {f g : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (hg : AnalyticAt ℂ g x) (h : ∀ᶠ z in 𝓝 x, ‖f z‖ = ‖g z‖) :
    logDeriv f x = logDeriv g x := by
  have hx : ‖f x‖ = ‖g x‖ := h.self_of_nhds
  obtain hgx | hgx := eq_or_ne (g x) 0
  · simp_all [logDeriv_apply]
  have hfx : f x ≠ 0 := by rwa [← norm_ne_zero_iff, hx, norm_ne_zero_iff]
  have h₁ : (fun _ ↦ 1) =ᶠ[𝓝 x] norm ∘ (f / g) := by
    filter_upwards [h, hg.continuousAt.eventually_ne hgx] with z h₁z h₂z
    simp [h₁z, h₂z]
  have h₂ := Complex.eventually_eq_of_isLocalMax_norm
    ((hf.div hg hgx).eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
    (isLocalMax_const.congr h₁)
  rw [← sub_eq_zero, ← logDeriv_div x hfx hgx hf.differentiableAt hg.differentiableAt,
    (logDeriv_congr_nhds h₂).self_of_nhds]
  simp

/-- For a function holomorphic and zero-free on the closed ball, differentiating the
Herglotz representation of its logarithmic modulus gives its logarithmic derivative. -/
theorem logDeriv_eq_circleAverage_of_analyticOnNhd {f : ℂ → ℂ} {R : ℝ} {w : ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hne : ∀ z ∈ closedBall 0 R, f z ≠ 0) (hw : w ∈ ball 0 R) :
    logDeriv f w =
      circleAverage (fun ζ ↦ derivHerglotzRieszKernel w ζ • (Real.log ‖f ζ‖ : ℂ)) 0 R := by
  have hR : 0 < R := pos_of_mem_ball hw
  have hball {z : ℂ} (hz : z ∈ ball 0 R) : z ∉ sphere 0 |R| := by
    grind [mem_sphere, mem_ball, le_abs_self R]
  have hreal : CircleIntegrable (fun ζ ↦ Real.log ‖f ζ‖) 0 R :=
    (hf.meromorphicOn.mono_set
      (by rw [abs_of_pos hR]; exact sphere_subset_closedBall)).circleIntegrable_log_norm
  have hc : CircleIntegrable (fun ζ ↦ (Real.log ‖f ζ‖ : ℂ)) 0 R :=
    ⟨hreal.1.ofReal, hreal.2.ofReal⟩
  let F (z : ℂ) :=
    circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • (Real.log ‖f ζ‖ : ℂ)) 0 R
  have hF : ∀ᶠ z in 𝓝 w, ‖f z‖ = ‖Complex.exp (F z)‖ := by
    have hh : InnerProductSpace.HarmonicOnNhd (fun ζ ↦ Real.log ‖f ζ‖) (closedBall 0 R) :=
      fun z hz ↦ (hf z hz).harmonicAt_log_norm (hne z hz)
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    dsimp only [F]
    rw [Complex.norm_exp, re_circleAverage_herglotzRieszKernel_smul hreal (hball hz)]
    have hP := hh.circleAverage_re_herglotzRieszKernel_smul hz
    change circleAverage ((Complex.re ∘ herglotzRieszKernel 0 z) • _) 0 R = _ at hP
    rw [hP, Real.exp_log (norm_pos_iff.2 (hne z (ball_subset_closedBall hz)))]
  have he := logDeriv_eq_of_eventually_norm_eq (hf w (ball_subset_closedBall hw))
    (analyticOnNhd_circleAverage_herglotzRieszKernel_smul hc w (hball hw)).cexp' hF
  rw [he, logDeriv_apply,
    (hasDerivAt_circleAverage_herglotzRieszKernel_smul hc (hball hw)).cexp.deriv,
    mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  rfl

/-- A disk meromorphic divisor contributes one canonical factor per point and order. -/
private def canonicalDivisorFactor {R : ℝ} (D : locallyFinsuppWithin (ball (0 : ℂ) R) ℤ) :
    ℂ → ℂ := ∏ᶠ u, canonicalFactor R u ^ (-D u)

/-- The finite canonical divisor product has unit modulus on the enclosing circle. -/
private theorem norm_canonicalDivisorFactor_eq_one {R : ℝ}
    {D : locallyFinsuppWithin (ball (0 : ℂ) R) ℤ} (hD : D.support.Finite) {z : ℂ}
    (hz : z ∈ sphere 0 R) : ‖canonicalDivisorFactor D z‖ = 1 := by
  classical
  have hsup : (fun u ↦ canonicalFactor R u ^ (-D u)).mulSupport ⊆ ↑hD.toFinset := by
    rw [Finite.coe_toFinset]
    intro u hu
    by_contra hn
    simp only [mem_support, not_not] at hn
    simp [hn] at hu
  rw [canonicalDivisorFactor, finprod_eq_prod_of_mulSupport_subset _ hsup]
  simp only [Finset.prod_apply, Pi.pow_apply, norm_prod, norm_zpow]
  exact Finset.prod_eq_one fun u hu ↦ by
    rw [norm_canonicalFactor_eval_circle_eq_one (D.supportWithinDomain
      (hD.mem_toFinset.1 hu)) hz, one_zpow]

/-- The canonical divisor product has finite meromorphic order throughout the disk. -/
private theorem meromorphicOrderAt_canonicalDivisorFactor_ne_top {R : ℝ} (hR : 0 < R)
    {D : locallyFinsuppWithin (ball (0 : ℂ) R) ℤ} (hD : D.support.Finite) (x : ℂ) :
    meromorphicOrderAt (canonicalDivisorFactor D) x ≠ ⊤ := by
  classical
  have hsup : (fun u ↦ canonicalFactor R u ^ (-D u)).mulSupport ⊆ ↑hD.toFinset := by
    rw [Finite.coe_toFinset]
    intro u hu
    by_contra hn
    simp only [mem_support, not_not] at hn
    simp [hn] at hu
  rw [canonicalDivisorFactor, finprod_eq_prod_of_mulSupport_subset _ hsup,
    meromorphicOrderAt_prod (fun u _ ↦ (meromorphic_canonicalFactor _ _ _).zpow _),
    WithTop.sum_ne_top]
  intro u _
  rw [meromorphicOrderAt_zpow (meromorphic_canonicalFactor _ _ _)]
  exact WithTop.mul_ne_top WithTop.coe_ne_top (meromorphicOrderAt_canonicalFactor_ne_top u hR)

/-- Differentiated Poisson–Jensen on any disk whose boundary contains no divisor point. -/
theorem logDeriv_eventuallyEq_circleAverage_sub_finsum {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : MeromorphicOn f (closedBall 0 R))
    (horder : ∀ u ∈ closedBall (0 : ℂ) R, meromorphicOrderAt f u ≠ ⊤)
    (hboundary : ∀ u ∈ sphere (0 : ℂ) R, meromorphicOrderAt f u = 0) :
    logDeriv f =ᶠ[codiscreteWithin (ball 0 R)]
      fun w ↦ circleAverage (fun ζ ↦ derivHerglotzRieszKernel w ζ • (Real.log ‖f ζ‖ : ℂ)) 0 R
        - ∑ᶠ a, (divisor f (ball 0 R) a) • logDeriv (canonicalFactor R a) w := by
  obtain ⟨h, D⟩ := hf.exists_ecanonicalDecomp fun u ↦ horder u u.property
  have hB (x : ℂ) : divisor f (sphere 0 R) x = 0 := by
    by_cases hx : x ∈ sphere 0 R
    · rw [(hf.mono_set sphere_subset_closedBall).divisor_apply hx, hboundary x hx]
      rfl
    · exact (divisor f (sphere 0 R)).apply_eq_zero_of_notMem hx
  let p := canonicalDivisorFactor (divisor f (ball 0 R))
  have hs : (divisor f (ball 0 R)).support.Finite := hf.divisor_ball_support_finite
  have heq : f =ᶠ[codiscreteWithin (closedBall 0 R)] p * h := by
    simpa only [p, canonicalDivisorFactor, hB, zpow_zero, finprod_one, mul_one,
      Pi.smul_apply', smul_eq_mul] using D.eventuallyEq
  have hpm : MeromorphicOn p (ball 0 R) := by
    dsimp only [p, canonicalDivisorFactor]
    fun_prop [meromorphic_canonicalFactor]
  have hhm := (D.analyticOnNhd.mono ball_subset_closedBall).meromorphicOn
  have hho (x : ℂ) (hx : x ∈ ball 0 R) : meromorphicOrderAt h x ≠ ⊤ := by
    have hxc := ball_subset_closedBall hx
    rw [(D.analyticOnNhd x hxc).meromorphicOrderAt_eq,
      (D.analyticOnNhd x hxc).analyticOrderAt_eq_zero.2 (D.ne_zero x hxc)]
    decide
  have hsplit := (logDeriv_congr_codiscreteWithin isOpen_ball
    (heq.filter_mono (codiscreteWithin_mono ball_subset_closedBall))).trans
      (hpm.logDeriv_mul_eventuallyEq hhm
        (fun x _ ↦ meromorphicOrderAt_canonicalDivisorFactor_ne_top hR hs x) hho)
  have hp : logDeriv p =ᶠ[codiscreteWithin (ball 0 R)]
      fun w ↦ ∑ᶠ a, (-divisor f (ball 0 R) a) • logDeriv (canonicalFactor R a) w := by
    dsimp only [p, canonicalDivisorFactor]
    exact logDeriv_finprod_zpow_eventuallyEq
      (hs.subset fun u hu ↦ mem_support.2 (neg_ne_zero.1 (mem_support.1 hu)))
      (fun a z _ ↦ meromorphic_canonicalFactor _ _ _)
      (fun a z _ ↦ meromorphicOrderAt_canonicalFactor_ne_top a hR)
  have hcircle (w : ℂ) (hw : w ∈ ball 0 R) :
      logDeriv h w =
        circleAverage (fun ζ ↦ derivHerglotzRieszKernel w ζ • (Real.log ‖f ζ‖ : ℂ)) 0 R := by
    rw [logDeriv_eq_circleAverage_of_analyticOnNhd D.analyticOnNhd D.ne_zero hw]
    apply circleAverage_congr_codiscreteWithin _ hR.ne'
    rw [abs_of_pos hR]
    filter_upwards [heq.filter_mono (codiscreteWithin_mono sphere_subset_closedBall),
      self_mem_codiscreteWithin (sphere (0 : ℂ) R)] with ζ hζ hζs
    rw [hζ, Pi.mul_apply, norm_mul, norm_canonicalDivisorFactor_eq_one hs hζs, one_mul]
  filter_upwards [hsplit, hp, self_mem_codiscreteWithin (ball (0 : ℂ) R)] with w hw hpw hwb
  rw [hw, Pi.add_apply, hpw, hcircle w hwb]
  simp only [neg_smul, finsum_neg_distrib, sub_eq_add_neg, add_comm]

/-- The logarithmic derivative of the canonical factor, away from its zero and pole. -/
theorem logDeriv_canonicalFactor {R : ℝ} {w z : ℂ} (hR : R ≠ 0) (h₁z : z ≠ w)
    (h₂z : R ^ 2 - conj w * z ≠ 0) :
    logDeriv (canonicalFactor R w) z = -((z - w)⁻¹ + conj w / (R ^ 2 - conj w * z)) := by
  have h₁ : HasDerivAt (fun x : ℂ ↦ R ^ 2 - conj w * x) (-conj w) z := by
    simpa using ((hasDerivAt_id z).const_mul (conj w)).const_sub ((R : ℂ) ^ 2)
  have h₂ : HasDerivAt (fun x : ℂ ↦ R * (x - w)) (R * 1) z :=
    ((hasDerivAt_id z).sub_const w).const_mul _
  have h₃ : (R : ℂ) * (z - w) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hR) (sub_ne_zero.2 h₁z)
  rw [canonicalFactor_def,
    logDeriv_fun_div z h₂z h₃ h₁.differentiableAt h₂.differentiableAt,
    logDeriv_const_mul z _ (Complex.ofReal_ne_zero.2 hR)]
  have h₄ : HasDerivAt (· - w) 1 z := by
    simpa using (hasDerivAt_id z).sub_const w
  rw [logDeriv_apply, logDeriv_apply, h₁.deriv, h₄.deriv, neg_div]
  field_simp [sub_ne_zero.2 h₁z]
  ring

/--
Norm bound for the logarithmic derivative of the canonical factor on interior circles: for `‖w‖ < R`
and `‖z‖ = r < R`, we have `‖logDeriv (canonicalFactor R w) z‖ ≤ ‖z - w‖⁻¹ + (R - r)⁻¹`.
-/
theorem norm_logDeriv_canonicalFactor_le {R r : ℝ} {w z : ℂ}
    (hw : ‖w‖ < R) (hz : ‖z‖ = r) (hr : r < R) :
    ‖logDeriv (canonicalFactor R w) z‖ ≤ ‖z - w‖⁻¹ + (R - r)⁻¹ := by
  have hr₀ : 0 ≤ r := hz ▸ norm_nonneg z
  have hR : 0 < R := lt_of_le_of_lt hr₀ hr
  rcases eq_or_ne z w with rfl | h₁z
  · rw [logDeriv_apply, canonicalFactor_apply_self, div_zero, norm_zero]
    exact add_nonneg (inv_nonneg.2 (norm_nonneg _)) (inv_nonneg.2 (by linarith))
  · have h₂z : (R : ℂ) ^ 2 - conj w * z ≠ 0 := by
      intro hcon
      have h₁ : ‖((R : ℂ) ^ 2)‖ = ‖conj w * z‖ := by rw [sub_eq_zero.1 hcon]
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_mul,
        Complex.norm_conj, hz] at h₁
      nlinarith
    rw [logDeriv_canonicalFactor hR.ne' h₁z h₂z, norm_neg]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_inv]
    gcongr
    -- ‖conj w / (R² - conj w * z)‖ ≤ (R - r)⁻¹
    rw [norm_div, Complex.norm_conj]
    have hD : R ^ 2 - ‖w‖ * r ≤ ‖(R : ℂ) ^ 2 - conj w * z‖ := by
      have h₁ := norm_sub_norm_le ((R : ℂ) ^ 2) (conj w * z)
      rwa [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_mul,
        Complex.norm_conj, hz] at h₁
    have hD₀ : 0 < R ^ 2 - ‖w‖ * r := by nlinarith [norm_nonneg w]
    calc ‖w‖ / ‖(R : ℂ) ^ 2 - conj w * z‖
        ≤ ‖w‖ / (R ^ 2 - ‖w‖ * r) := by gcongr
      _ ≤ (R - r)⁻¹ := by
          rw [← one_div, div_le_div_iff₀ hD₀ (by linarith)]
          nlinarith [norm_nonneg w]

/-- Norm bound for the derived Herglotz–Riesz kernel for `‖ζ‖ = ρ` and `‖w‖ = r < ρ`. -/
private lemma norm_derivHerglotzRieszKernel_le {ζ w : ℂ} {r ρ : ℝ} (hζ : ‖ζ‖ = ρ) (hw : ‖w‖ = r)
    (hrρ : r < ρ) :
    ‖derivHerglotzRieszKernel w ζ‖ ≤ 2 * ρ / (ρ - r) ^ 2 := by
  have hρ₀ : 0 < ρ := by linarith [norm_nonneg w]
  have hρr : 0 < ρ - r := by linarith
  have h₁ : ρ - r ≤ ‖ζ - w‖ := by linarith [hζ ▸ hw ▸ norm_sub_norm_le ζ w]
  have h₂ : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [derivHerglotzRieszKernel_def, norm_div, norm_mul, norm_pow, hζ, h₂]
  gcongr

/-- The kernel part of the logarithmic derivative is controlled by the boundary mean. -/
private theorem norm_circleAverage_derivHerglotzRieszKernel_smul_log_norm_le
    {f : ℂ → ℂ} {r ρ : ℝ} (h₁f : MeromorphicOn f (closedBall 0 ρ))
    {w : ℂ} (hw₂ : ‖w‖ = r) (hrρ : r < ρ) (hwball : w ∈ ball 0 ρ) :
    ‖circleAverage (fun ζ ↦ derivHerglotzRieszKernel w ζ • (Real.log ‖f ζ‖ : ℂ)) 0 ρ‖ ≤
      2 * ρ / (ρ - r) ^ 2 * circleAverage (|Real.log ‖f ·‖|) 0 ρ := by
  have hρ₀ : 0 < ρ := pos_of_mem_ball hwball
  have hlog_int : CircleIntegrable (fun ζ ↦ |Real.log ‖f ζ‖|) 0 ρ :=
    (MeromorphicOn.circleIntegrable_log_norm
      (h₁f.mono_set (by rw [abs_of_pos hρ₀]; exact sphere_subset_closedBall))).abs
  have hint₁ : CircleIntegrable
      (fun ζ ↦ ‖derivHerglotzRieszKernel w ζ • (Real.log ‖f ζ‖ : ℂ)‖) 0 ρ :=
    IntervalIntegrable.norm (circleIntegrable_derivHerglotzRieszKernel_smul_log_norm h₁f hwball)
  have hint₂ : CircleIntegrable (fun ζ ↦ 2 * ρ / (ρ - r) ^ 2 * |Real.log ‖f ζ‖|) 0 ρ := by
    fun_prop
  calc ‖circleAverage (fun ζ ↦ derivHerglotzRieszKernel w ζ • (Real.log ‖f ζ‖ : ℂ)) 0 ρ‖
      ≤ circleAverage (fun ζ ↦ ‖derivHerglotzRieszKernel w ζ • (Real.log ‖f ζ‖ : ℂ)‖) 0 ρ :=
        norm_circleAverage_le_circleAverage_norm
    _ ≤ circleAverage (fun ζ ↦ 2 * ρ / (ρ - r) ^ 2 * |Real.log ‖f ζ‖|) 0 ρ := by
        refine circleAverage_mono hint₁ hint₂ fun ζ hζ ↦ ?_
        rw [mem_sphere_zero_iff_norm, abs_of_pos hρ₀] at hζ
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
        exact norm_derivHerglotzRieszKernel_le hζ hw₂ hrρ
    _ = 2 * ρ / (ρ - r) ^ 2 * circleAverage (|Real.log ‖f ·‖|) 0 ρ :=
        by simpa only [smul_eq_mul] using
          (circleAverage_fun_smul (𝕜 := ℝ) (a := 2 * ρ / (ρ - r) ^ 2)
            (f := fun ζ : ℂ ↦ |Real.log ‖f ζ‖|) (c := 0) (R := ρ))

/-- **Pointwise estimate for the logarithmic derivative on interior circles.** Let `f` be
meromorphic on `closedBall 0 ρ` with finite order and zero boundary divisor. Away from a discrete
subset of the circle `|w| = r < ρ`, the logarithmic derivative of `f` is bounded by the circle
average of `|log ‖f ·‖|` at radius `ρ`, with the kernel constant `2ρ/(ρ - r)²`, plus a sum of
simple poles `|D a| * (‖w - a‖⁻¹ + (ρ - r)⁻¹)` over the zeros and poles `a` of `f` in `ball 0 ρ`,
counted with multiplicity. This is the differentiated Poisson–Jensen formula
`logDeriv_eventuallyEq_circleAverage_sub_finsum` combined with the bound
`norm_logDeriv_canonicalFactor_le` for the canonical factors. -/
theorem eventually_norm_logDeriv_le {f : ℂ → ℂ} {r ρ : ℝ}
    (h₁f : MeromorphicOn f (closedBall 0 ρ))
    (h₂f : ∀ u ∈ closedBall (0 : ℂ) ρ, meromorphicOrderAt f u ≠ ⊤)
    (hb : ∀ u ∈ sphere (0 : ℂ) ρ, meromorphicOrderAt f u = 0) (hrρ : r < ρ) :
    ∀ᶠ w in codiscreteWithin (sphere (0 : ℂ) r),
      ‖logDeriv f w‖ ≤ 2 * ρ / (ρ - r) ^ 2 * circleAverage (|Real.log ‖f ·‖|) 0 ρ
        + ∑ᶠ a, (|divisor f (ball 0 ρ) a| : ℝ) * (‖w - a‖⁻¹ + (ρ - r)⁻¹) := by
  have hsub : sphere (0 : ℂ) r ⊆ ball 0 ρ := fun z hz ↦
    mem_ball_zero_iff.2 (mem_sphere_zero_iff_norm.1 hz ▸ hrρ)
  have hd_fin : (divisor f (ball 0 ρ)).support.Finite := h₁f.divisor_ball_support_finite
  by_cases h : 0 < ρ
  case neg =>
    filter_upwards [self_mem_codiscreteWithin (sphere (0 : ℂ) r)] with z hz
    exact False.elim (h (pos_of_mem_ball (hsub hz)))
  filter_upwards [(logDeriv_eventuallyEq_circleAverage_sub_finsum h h₁f h₂f hb).filter_mono
    (codiscreteWithin_mono hsub), self_mem_codiscreteWithin (sphere (0 : ℂ) r)] with w hw₁ hw₂
  rw [mem_sphere_zero_iff_norm] at hw₂
  have hwball : w ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 (hw₂ ▸ hrρ)
  rw [hw₁]
  grw [norm_sub_le]
  gcongr
  · exact norm_circleAverage_derivHerglotzRieszKernel_smul_log_norm_le h₁f hw₂ hrρ hwball
  -- The divisor term
  · have hsupp₁ : support (fun a ↦ (divisor f (ball 0 ρ) a) • logDeriv (canonicalFactor ρ a) w)
        ⊆ ↑hd_fin.toFinset := fun a ha ↦ by
      rw [Finite.coe_toFinset]
      exact mem_support.2 fun h₀ ↦ (mem_support.1 ha) (by simp [h₀])
    have hsupp₂ : support (fun a ↦ (|divisor f (ball 0 ρ) a| : ℝ) * (‖w - a‖⁻¹ + (ρ - r)⁻¹))
        ⊆ ↑hd_fin.toFinset := fun a ha ↦ by
      rw [Finite.coe_toFinset]
      exact mem_support.2 fun h₀ ↦ (mem_support.1 ha) (by simp [h₀])
    rw [finsum_eq_sum_of_support_subset _ hsupp₁, finsum_eq_sum_of_support_subset _ hsupp₂]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
    have haball : a ∈ ball (0 : ℂ) ρ :=
      (divisor f (ball 0 ρ)).supportWithinDomain (hd_fin.mem_toFinset.1 ha)
    rw [← Int.cast_smul_eq_zsmul ℂ, norm_smul, Complex.norm_intCast]
    gcongr
    exact norm_logDeriv_canonicalFactor_le (mem_ball_zero_iff.1 haball) hw₂ hrρ

end CKMA
