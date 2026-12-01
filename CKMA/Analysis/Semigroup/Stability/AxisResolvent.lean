/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.MetricSpace.Perfect
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
public import TauCeti.Analysis.Semigroups.Resolvent.Complex

/-!
# Resolvents of isometric semigroups

A strongly continuous isometric semigroup with countable spectrum on the imaginary axis
has a shifted generator with nondense range. The lower bound in the left half-plane follows
by differentiating the norm of an exponentially weighted orbit at zero. The two-sided
resolvent estimate then controls isolated singularities on the axis.
-/

noncomputable section

namespace CKMA

open Filter MeasureTheory Metric Set Topology TauCeti.Semigroups
open scoped NNReal

section AxisEstimate

/-- On a circle centered on the imaginary axis, the polynomial vanishing at the
two points of the axis has modulus `2 * r * |z.re|`. -/
private theorem norm_sub_sq_add_radius_sq_of_mem_sphere {c z : ℂ} {r : ℝ}
    (hc : c.re = 0) (hz : z ∈ sphere c r) :
    ‖(z - c) ^ 2 + (r : ℂ) ^ 2‖ = 2 * r * |z.re| := by
  let w := z - c
  have hw : ‖w‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hz
  have hre : w.re = z.re := by simp [w, hc]
  have hsq : w.re ^ 2 + w.im ^ 2 = r ^ 2 := by
    rw [← hw, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have he : w ^ 2 + (r : ℂ) ^ 2 = ((2 * w.re : ℝ) : ℂ) * w := by
    apply Complex.ext
    · simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      nlinarith only [hsq]
    · simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, add_zero]
      ring
  rw [← show w = z - c from rfl, he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hre, hw]
  ring

/-- At horizontal displacement from its center, the same polynomial is bounded below
by the square of the radius in modulus. -/
private theorem radius_sq_le_norm_sub_sq_add_radius_sq {c z : ℂ} {r : ℝ}
    (hi : z.im = c.im) :
    r ^ 2 ≤ ‖(z - c) ^ 2 + (r : ℂ) ^ 2‖ := by
  have h : z - c = ((z.re - c.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, hi]
  rw [h, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact le_add_of_nonneg_left (sq_nonneg _)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The factor vanishing on the vertical diameter cancels the bound on the boundary.
The maximum modulus principle transfers that bound to the horizontal diameter. -/
private theorem norm_resolvent_le_of_axis_disk (A : X →ₗ.[ℂ] X)
    (hBound : ∀ z ∈ A.resolventSet, z.re ≠ 0 → ‖A.resolvent z‖ ≤ |z.re|⁻¹)
    {c z : ℂ} (hc : c.re = 0) (hi : z.im = c.im) {r : ℝ} (hr : 0 < r)
    (hRes : closedBall c r ⊆ A.resolventSet) (hz : z ∈ closedBall c r) :
    ‖A.resolvent z‖ ≤ 2 / r := by
  let p (w : ℂ) := (w - c) ^ 2 + (r : ℂ) ^ 2
  let g (w : ℂ) := p w • A.resolvent w
  have hdiff : DifferentiableOn ℂ g (closedBall c r) := by
    have hp : Differentiable ℂ p := by unfold p; fun_prop
    exact hp.differentiableOn.smul (A.analyticOnNhd_resolvent.differentiableOn.mono hRes)
  have hFront (w : ℂ) (hw : w ∈ frontier (ball c r)) : ‖g w‖ ≤ 2 * r := by
    have hSphere : w ∈ sphere c r := frontier_ball_subset_sphere hw
    have hPoly : ‖p w‖ = 2 * r * |w.re| := norm_sub_sq_add_radius_sq_of_mem_sphere hc hSphere
    dsimp only [g]
    rw [norm_smul, hPoly]
    by_cases h : w.re = 0
    · simp only [h, abs_zero, mul_zero, zero_mul]
      positivity
    · calc
        _ ≤ 2 * r * |w.re| * |w.re|⁻¹ :=
          mul_le_mul_of_nonneg_left (hBound w (hRes (sphere_subset_closedBall hSphere)) h)
            (by positivity)
        _ = _ := by rw [mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr h), mul_one]
  have hz' : z ∈ closure (ball c r) := by rw [closure_ball c hr.ne']; exact hz
  have hg := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hdiff.diffContOnCl_ball subset_rfl) hFront hz'
  have hq : r ^ 2 ≤ ‖p z‖ := radius_sq_le_norm_sub_sq_add_radius_sq hi
  have h := (mul_le_mul_of_nonneg_right hq (norm_nonneg (A.resolvent z))).trans
    (by simpa only [g, norm_smul] using hg)
  apply (le_div_iff₀ hr).mpr
  apply le_of_mul_le_mul_left _ hr
  nlinarith only [h]

/-- A nonzero Banach space cannot have an everywhere defined resolvent with this
two-sided estimate off the imaginary axis. -/
private theorem spectrum_nonempty_of_axis_resolvent_bound [Nontrivial X] (A : X →ₗ.[ℂ] X)
    (hBound : ∀ z ∈ A.resolventSet, z.re ≠ 0 → ‖A.resolvent z‖ ≤ |z.re|⁻¹) :
    A.spectrum.Nonempty := by
  by_contra! h
  have hAll (z : ℂ) : z ∈ A.resolventSet := by
    by_contra hn
    have hm := (LinearPMap.mem_spectrum_iff A z).mpr hn
    rw [h] at hm
    exact hm
  have hr₀ : A.resolvent 0 ≠ 0 := by
    intro he
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    have hEq := LinearPMap.smul_sub_apply_resolvent (hAll (0 : ℂ)) x
    have hz : (⟨A.resolvent 0 x, LinearPMap.resolvent_mem_domain (hAll (0 : ℂ)) x⟩ : A.domain) =
        0 := Subtype.ext (by simp [he])
    simp only [zero_smul, hz, LinearPMap.map_zero, sub_zero] at hEq
    exact hx hEq.symm
  let C := ‖A.resolvent 0‖
  have hC : 0 < C := norm_pos_iff.mpr hr₀
  let r := 2 / C + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : C ≤ 2 / r :=
    norm_resolvent_le_of_axis_disk A hBound Complex.zero_re rfl hr
      (fun z _ ↦ hAll z) (mem_closedBall_self hr.le)
  have he : C * r = 2 + C := by dsimp only [r]; field_simp
  have hh := (le_div_iff₀ hr).mp hR
  linarith only [hh, he, hC]

/-- A nonempty closed countable set has an isolated point. Otherwise the perfect-set
construction would embed Cantor space into a countable set. -/
private theorem exists_ball_inter_subset_singleton_of_isClosed_countable {s : Set ℂ}
    (hs : IsClosed s) (hC : s.Countable) (hne : s.Nonempty) :
    ∃ z ∈ s, ∃ r : ℝ, 0 < r ∧ ball z r ∩ s ⊆ {z} := by
  by_contra! h
  have hp : Perfect s := ⟨hs, preperfect_iff_nhds.mpr fun z hz U hU ↦ by
    obtain ⟨r, hr, hUr⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨w, hw, hne⟩ := not_subset.mp (h z hz r hr)
    exact ⟨w, ⟨hUr hw.1, hw.2⟩, hne⟩⟩
  obtain ⟨f, hf, _, hi⟩ := hp.exists_nat_bool_injection hne
  have hr : (f '' (univ : Set (ℕ → Bool))).Countable := by
    simpa only [image_univ] using hC.mono hf
  let _ : Countable (ℕ → Bool) :=
    countable_univ_iff.mp (countable_of_injective_of_countable_image hi.injOn hr)
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg (fun i ↦ !(g i i))
  have he := congrFun hn n
  cases hgn : g n n <;> simp [hgn] at he

/-- The norm of a purely horizontal complex displacement is the absolute real displacement. -/
private theorem norm_sub_eq_abs_re_sub_of_eq_im {z c : ℂ} (h : z.im = c.im) :
    ‖z - c‖ = |z.re - c.re| := by
  have he : z - c = ((z.re - c.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, h]
  rw [he, Complex.norm_real, Real.norm_eq_abs]

/-- The norm of a purely vertical complex displacement is the absolute imaginary displacement. -/
private theorem norm_sub_eq_abs_im_sub_of_eq_re {z c : ℂ} (h : z.re = c.re) :
    ‖z - c‖ = |z.im - c.im| := by
  have he : z - c = ((z.im - c.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, h]
  rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Around an isolated spectral point of the imaginary axis, the two-sided
resolvent estimate implies a bound by the reciprocal distance to the point. -/
private theorem norm_sub_smul_resolvent_le_of_axis_isolated (A : X →ₗ.[ℂ] X)
    (hBound : ∀ z ∈ A.resolventSet, z.re ≠ 0 → ‖A.resolvent z‖ ≤ |z.re|⁻¹)
    {v : ℂ} (hv : v.re = 0) {δ : ℝ} (hδ : 0 < δ)
    (hIso : ball v δ \ {v} ⊆ A.resolventSet) :
    ∀ z ∈ ball v (δ / 2) \ {v}, ‖(z - v) • A.resolvent z‖ ≤ 8 := by
  intro z hz
  let s := |z.im - v.im|
  have hs : s ≤ ‖z - v‖ := by
    simpa only [s, Complex.sub_im] using Complex.abs_im_le_norm (z - v)
  have hn : ‖z - v‖ ≤ |z.re| + s := by
    simpa only [s, Complex.sub_re, hv, sub_zero, Complex.sub_im] using
      Complex.norm_le_abs_re_add_abs_im (z - v)
  have hzρ : z ∈ A.resolventSet :=
    hIso ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  rw [norm_smul]
  by_cases h : s ≤ 4 * |z.re|
  · have hre : z.re ≠ 0 := by
      intro he
      simp only [he, abs_zero, mul_zero] at h hn
      have hh := hn.trans (add_nonpos le_rfl h)
      exact hz.2 (sub_eq_zero.mp (norm_le_zero_iff.mp hh))
    calc
      _ ≤ (5 * |z.re|) * |z.re|⁻¹ := mul_le_mul (hn.trans (by linarith)) (hBound z hzρ hre)
        (norm_nonneg _) (by positivity)
      _ = 5 := by rw [mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hre), mul_one]
      _ ≤ _ := by norm_num
  · have hs₀ : 0 < s := (abs_nonneg z.re).trans_lt (by linarith [lt_of_not_ge h])
    let c : ℂ := (z.im : ℂ) * Complex.I
    have hc : c.re = 0 := by simp [c, Complex.mul_re]
    have hci : c.im = z.im := by simp [c, Complex.mul_im]
    have hdist : dist c v = s := by
      rw [dist_eq_norm, norm_sub_eq_abs_im_sub_of_eq_re (hc.trans hv.symm), hci]
    have hRes : closedBall c (s / 2) ⊆ A.resolventSet := by
      intro w hw
      have hwc : dist w c ≤ s / 2 := hw
      have hsδ : s < δ / 2 := hs.trans_lt (by simpa only [mem_ball, dist_eq_norm] using hz.1)
      apply hIso
      refine ⟨?_, ?_⟩
      · exact (dist_triangle w c v).trans_lt (by rw [hdist]; linarith)
      · intro he
        change w = v at he
        rw [he, dist_comm v c, hdist] at hwc
        linarith
    have hzc : z ∈ closedBall c (s / 2) := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_eq_abs_re_sub_of_eq_im hci.symm, hc, sub_zero]
      linarith [lt_of_not_ge h]
    have hR := norm_resolvent_le_of_axis_disk A hBound hc hci.symm (half_pos hs₀) hRes hzc
    have hN : ‖z - v‖ ≤ 2 * s := hn.trans (by linarith [lt_of_not_ge h])
    calc
      _ ≤ (2 * s) * (2 / (s / 2)) := mul_le_mul hN hR (norm_nonneg _) (by positivity)
      _ = _ := by field_simp; norm_num

omit [CompleteSpace X] in
/-- The extension of the renormalized resolvent annihilates the range of the
spectral parameter minus the operator. -/
private theorem limit_sub_smul_resolvent_apply_eq_zero (A : X →ₗ.[ℂ] X) (v : ℂ)
    {P : X →L[ℂ] X}
    (hP : Tendsto (fun z : ℂ ↦ (z - v) • A.resolvent z) (𝓝[≠] v) (𝓝 P))
    (hρ : ∀ᶠ z : ℂ in 𝓝[≠] v, z ∈ A.resolventSet) (x : A.domain) :
    P (v • (x : X) - A x) = 0 := by
  let g (z : ℂ) := (z - v) • A.resolvent z
  have hEval (y : X) : Tendsto (fun z ↦ g z y) (𝓝[≠] v) (𝓝 (P y)) :=
    ((ContinuousLinearMap.apply ℂ X y).continuous.tendsto P).comp hP
  have hSub : Tendsto (fun z : ℂ ↦ z - v) (𝓝[≠] v) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ ↦ z - v) := by fun_prop
    simpa only [sub_self] using
      (hc.tendsto v).mono_left (nhdsWithin_le_nhds (s := ({v} : Set ℂ)ᶜ))
  apply tendsto_nhds_unique (hEval (v • (x : X) - A x))
  have hZero := hSub.smul ((tendsto_const_nhds (x := (x : X))).sub (hEval (x : X)))
  simp only [zero_smul] at hZero
  apply hZero.congr'
  filter_upwards [hρ] with z hz
  have he : v • (x : X) - A x = (z • (x : X) - A x) - (z - v) • (x : X) := by
    rw [sub_smul]
    abel
  change (z - v) • ((x : X) - g z x) = (((z - v) • A.resolvent z) : X →L[ℂ] X) (v • (x : X) - A x)
  rw [he]
  simp only [smul_apply]
  rw [map_sub, LinearPMap.resolvent_smul_sub_apply hz, map_smul]
  rfl

/-- An isolated spectral point on the axis has nondense range for the shifted
operator under the two-sided resolvent estimate. -/
private theorem not_dense_range_of_axis_spectrum_isolated (A : X →ₗ.[ℂ] X)
    (hBound : ∀ z ∈ A.resolventSet, z.re ≠ 0 → ‖A.resolvent z‖ ≤ |z.re|⁻¹)
    {v : ℂ} (hv : v.re = 0) (hvA : v ∈ A.spectrum) {δ : ℝ} (hδ : 0 < δ)
    (hIso : ball v δ \ {v} ⊆ A.resolventSet) :
    ¬ Dense (range fun x : A.domain ↦ v • (x : X) - A x) := by
  intro hdense
  let g (z : ℂ) := (z - v) • A.resolvent z
  let P := limUnder (𝓝[≠] v) g
  let F := Function.update g v P
  let U := ball v (δ / 2)
  have hU : U ∈ 𝓝 v := ball_mem_nhds _ (half_pos hδ)
  have hUR : U \ {v} ⊆ A.resolventSet :=
    fun z hz ↦ hIso ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  have hdiff : DifferentiableOn ℂ g (U \ {v}) := by
    have hsub : Differentiable ℂ (fun z : ℂ ↦ z - v) := differentiable_id.sub_const v
    exact hsub.differentiableOn.smul (A.analyticOnNhd_resolvent.differentiableOn.mono hUR)
  have hB : BddAbove (norm ∘ g '' (U \ {v})) :=
    ⟨8, by
      rintro _ ⟨z, hz, rfl⟩
      exact norm_sub_smul_resolvent_le_of_axis_isolated A hBound hv hδ hIso z hz⟩
  have hF : DifferentiableAt ℂ F v :=
    (Complex.differentiableOn_update_limUnder_of_bddAbove hU hdiff hB).differentiableAt hU
  have hlim : Tendsto g (𝓝[≠] v) (𝓝 P) := by
    have hc : Tendsto F (𝓝[≠] v) (𝓝 (F v)) :=
      hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [show F v = P by simp [F]] at hc
    apply hc.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact Function.update_of_ne (show z ≠ v from hz) P g
  have hU' : ∀ᶠ z in 𝓝[≠] v, z ∈ U \ {v} := by
    filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with z hz hne
    exact ⟨hz, hne⟩
  have hρ : ∀ᶠ z in 𝓝[≠] v, z ∈ A.resolventSet := hU'.mono hUR
  have hP : P = 0 := by
    apply DFunLike.ext'
    apply Continuous.ext_on hdense P.continuous continuous_zero
    rintro _ ⟨x, rfl⟩
    exact limit_sub_smul_resolvent_apply_eq_zero A v hlim hρ x
  have hD : Tendsto (fun z ↦ A.resolvent z) (𝓝[≠] v) (𝓝 (deriv F v)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hF.hasDerivAt
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hne : z ≠ v := hz
    simp only [slope, F, Function.update_of_ne hne, Function.update_self, hP, sub_zero, g,
      vsub_eq_sub, inv_smul_smul₀ (sub_ne_zero.mpr hne)]
  have hSmall : ∀ᶠ z in 𝓝[≠] v, ‖v - z‖ * ‖A.resolvent z‖ < 1 := by
    have hdist : Tendsto (fun z : ℂ ↦ ‖v - z‖) (𝓝[≠] v) (𝓝 0) := by
      have hc : Continuous (fun z : ℂ ↦ ‖v - z‖) := by fun_prop
      simpa only [sub_self, norm_zero] using
        (hc.tendsto v).mono_left (nhdsWithin_le_nhds (s := ({v} : Set ℂ)ᶜ))
    have h := hdist.mul hD.norm
    simp only [zero_mul] at h
    exact h (Iio_mem_nhds zero_lt_one)
  obtain ⟨z, hz, hsmall⟩ := (hρ.and hSmall).exists
  exact ((LinearPMap.mem_spectrum_iff A v).mp hvA)
    (TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one hz hsmall)

/-- A partial operator with a countable spectrum on the imaginary axis and
a reciprocal-distance resolvent bound off the axis must have a nondense shifted range. -/
private theorem exists_not_dense_range_of_axis_spectrum [Nontrivial X] (A : X →ₗ.[ℂ] X)
    (hSpec : A.spectrum ⊆ {z | z.re = 0}) (hcount : A.spectrum.Countable)
    (hBound : ∀ z ∈ A.resolventSet, z.re ≠ 0 → ‖A.resolvent z‖ ≤ |z.re|⁻¹) :
    ∃ v : ℂ, v.re = 0 ∧ ¬ Dense (range fun x : A.domain ↦ v • (x : X) - A x) := by
  have hclosed : IsClosed A.spectrum := by
    have he : A.spectrum = A.resolventSetᶜ := Set.ext fun z ↦ LinearPMap.mem_spectrum_iff A z
    rw [he]
    exact A.isOpen_resolventSet.isClosed_compl
  obtain ⟨v, hv, δ, hδ, hIso⟩ := exists_ball_inter_subset_singleton_of_isClosed_countable
    hclosed hcount (spectrum_nonempty_of_axis_resolvent_bound A hBound)
  have hvre : v.re = 0 := hSpec hv
  refine ⟨v, hvre, not_dense_range_of_axis_spectrum_isolated A hBound hvre hv hδ ?_⟩
  intro z hz
  by_contra hn
  exact hz.2 (hIso ⟨hz.1, (LinearPMap.mem_spectrum_iff A z).mpr hn⟩)

end AxisEstimate


section IsometricSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X}

omit [CompleteSpace X] in
/-- Isometric orbits give a lower bound for the shifted generator on the left half-plane.
Compare the norm of the exponentially weighted orbit with its initial norm and pass to
right derivatives at zero. -/
private theorem neg_re_mul_norm_le_norm_sub_generator (hS : S.IsComplexLinear)
    (hiso : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖S.realOperator t x‖ = ‖x‖)
    (z : ℂ) (x : (S.complexGenerator hS).domain) :
    -z.re * ‖(x : X)‖ ≤ ‖z • (x : X) - S.complexGenerator hS x‖ := by
  let g (t : ℝ) : X := Complex.exp (-z * (t : ℂ)) • S.realOperator t (x : X)
  let f (t : ℝ) : ℝ := Real.exp (-z.re * t)
  have hg0 : g 0 = (x : X) := by simp [g]
  have hf0 : f 0 = 1 := by simp [f]
  have hnorm (t : ℝ) (ht : 0 ≤ t) : ‖g t‖ = f t * ‖(x : X)‖ := by
    dsimp only [g, f]
    rw [norm_smul, hiso t ht, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re]
  have hL : Tendsto (fun t ↦ slope f 0 t * ‖(x : X)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 (-z.re * ‖(x : X)‖)) := by
    have h : HasDerivAt f (-z.re) 0 := by
      simpa [f] using (hasDerivAt_id (0 : ℝ)).const_mul (-z.re) |>.exp
    have hf : Tendsto (slope f 0) (𝓝[>] (0 : ℝ)) (𝓝 (-z.re)) :=
      (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsWithin_mono _ (by aesop))
    exact hf.mul tendsto_const_nhds
  have hR : Tendsto (fun t ↦ ‖slope g 0 t‖) (𝓝[>] (0 : ℝ))
      (𝓝 ‖S.complexGenerator hS x - z • (x : X)‖) := by
    have hExp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))) (-z) 0 := by
      have hc : HasDerivAt (fun ζ : ℂ ↦ Complex.exp (-z * ζ)) (-z) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-z) |>.cexp
      simpa only [Complex.ofReal_zero] using hc.comp_ofReal (z := (0 : ℝ))
    have hx : (x : X) ∈ S.domain := by
      rw [← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS]
      exact x.property
    have hO : HasDerivWithinAt (fun t : ℝ ↦ S.realOperator t (x : X))
        (S.complexGenerator hS x) (Ici 0) 0 := by
      rw [S.complexGenerator_apply hS]
      exact S.realOperator_hasDerivWithinAt_zero ⟨x, hx⟩
    have hg : HasDerivWithinAt g (S.complexGenerator hS x - z • (x : X)) (Ici 0) 0 := by
      have h := hExp.hasDerivWithinAt.smul hO
      change HasDerivWithinAt g _ (Ici 0) 0 at h
      simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, S.realOperator_zero_apply,
        one_smul, neg_smul, sub_eq_add_neg] using h
    simpa using (hasDerivWithinAt_iff_tendsto_slope.mp hg).norm
  rw [← norm_sub_rev]
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hdiff : f t * ‖(x : X)‖ - ‖(x : X)‖ ≤ ‖g t - (x : X)‖ := by
    rw [← hnorm t ht.le]
    exact norm_sub_norm_le _ _
  rw [slope, slope, sub_zero, vsub_eq_sub, vsub_eq_sub, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), hg0, hf0]
  rw [mul_assoc, sub_mul, one_mul]
  exact mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht.le)

/-- The generator of an isometric semigroup satisfies the reciprocal real-part resolvent
bound at every resolvent point off the imaginary axis. -/
private theorem norm_resolvent_le_inv_abs_re_of_isometric (hS : S.IsComplexLinear)
    (hiso : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖S.realOperator t x‖ = ‖x‖)
    (z : ℂ) (hz : z ∈ (S.complexGenerator hS).resolventSet) (hre : z.re ≠ 0) :
    ‖(S.complexGenerator hS).resolvent z‖ ≤ |z.re|⁻¹ := by
  rcases hre.lt_or_gt with hneg | hpos
  · rw [abs_of_neg hneg]
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (neg_nonneg.mpr hneg.le))
    intro y
    let x : (S.complexGenerator hS).domain :=
      ⟨(S.complexGenerator hS).resolvent z y, LinearPMap.resolvent_mem_domain hz y⟩
    have h := neg_re_mul_norm_le_norm_sub_generator hS hiso z x
    rw [LinearPMap.smul_sub_apply_resolvent hz] at h
    exact (le_inv_mul_iff₀ (neg_pos.mpr hneg)).2 h
  · have hb : S.HasGrowthBound 0 1 := S.hasGrowthBound_of_bound le_rfl (fun t ht ↦ by
      rw [zero_mul, Real.exp_zero, mul_one]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [hiso t ht, one_mul])
    simpa only [sub_zero, one_div, abs_of_pos hpos] using
      S.norm_resolvent_complexGenerator_le hS hb hpos

/-- Countability leaves a resolvent point on the axis. The left resolvent set is
relatively closed in the left half-plane by the reciprocal real-part bound,
so the entire left half-plane lies in the resolvent set. -/
private theorem mem_resolventSet_of_re_lt_zero_of_isometric_countable (hS : S.IsComplexLinear)
    (hiso : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖S.realOperator t x‖ = ‖x‖)
    (hc : ((S.complexGenerator hS).spectrum ∩ {z | z.re = 0}).Countable) :
    {z : ℂ | z.re < 0} ⊆ (S.complexGenerator hS).resolventSet := by
  let A := S.complexGenerator hS
  let H := {z : ℂ | z.re < 0}
  let axis (t : ℝ) : ℂ := (t : ℂ) * Complex.I
  have hai (t : ℝ) : (axis t).im = t := by simp [axis, Complex.mul_im]
  have har (t : ℝ) : (axis t).re = 0 := by simp [axis, Complex.mul_re]
  obtain ⟨t, ht⟩ : ∃ t, axis t ∈ A.resolventSet := by
    by_contra! h
    have himage : (axis '' (univ : Set ℝ)).Countable := by
      apply hc.mono
      rintro _ ⟨t, -, rfl⟩
      exact ⟨(LinearPMap.mem_spectrum_iff A _).mpr (h t), har t⟩
    have haxis : Function.Injective axis := by
      intro a b hab
      simpa only [hai] using congrArg Complex.im hab
    exact Set.not_countable_univ (countable_of_injective_of_countable_image haxis.injOn himage)
  have hopen : IsOpen (H ∩ A.resolventSet) :=
    (isOpen_lt Complex.continuous_re continuous_const).inter A.isOpen_resolventSet
  have hconn : IsPreconnected H :=
    ((convex_Iio (𝕜 := ℝ) (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  apply Subset.trans (hconn.subset_of_closure_inter_subset hopen ?_ ?_) inter_subset_right
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (A.isOpen_resolventSet.mem_nhds ht)
    let w : ℂ := axis t - (r / 2 : ℝ)
    have hw : w ∈ H := by
      change w.re < 0
      simp only [w, Complex.sub_re, har, Complex.ofReal_re, zero_sub, neg_lt_zero]
      exact half_pos hr
    refine ⟨w, hw, hw, hball ?_⟩
    rw [mem_ball, dist_eq_norm, show w - axis t = -((r / 2 : ℝ) : ℂ) by dsimp [w]; ring,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  · rintro z ⟨hz, hzre⟩
    change z.re < 0 at hzre
    obtain ⟨w, ⟨hwre, hw⟩, hdist⟩ := Metric.mem_closure_iff.mp hz (-z.re / 2)
      (half_pos (neg_pos.mpr hzre))
    change w.re < 0 at hwre
    have hdist' : ‖z - w‖ < -z.re / 2 := by simpa only [dist_eq_norm] using hdist
    have hRe : w.re - z.re ≤ ‖z - w‖ := by
      rw [← norm_neg, neg_sub]
      simpa only [Complex.sub_re] using (le_abs_self (w - z).re).trans (Complex.abs_re_le_norm (w - z))
    have hclose : ‖z - w‖ < -w.re := by linarith
    have hR : ‖A.resolvent w‖ ≤ (-w.re)⁻¹ := by
      simpa only [abs_of_neg hwre] using
        norm_resolvent_le_inv_abs_re_of_isometric hS hiso w hw hwre.ne
    refine ⟨hzre, TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one hw ?_⟩
    calc
      _ ≤ ‖z - w‖ * (-w.re)⁻¹ := mul_le_mul_of_nonneg_left hR (norm_nonneg _)
      _ < 1 := by rw [← div_eq_mul_inv]; exact (div_lt_one (neg_pos.mpr hwre)).mpr hclose

public section

/-- A nonzero Banach space carrying a strongly continuous isometric semigroup with countable
generator spectrum on the imaginary axis has a parameter on that axis for which the shifted generator has
nondense range. -/
theorem exists_not_dense_range_complexGenerator_of_isometric_countable [Nontrivial X]
    (hS : S.IsComplexLinear)
    (hiso : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖S.realOperator t x‖ = ‖x‖)
    (hc : ((S.complexGenerator hS).spectrum ∩ {z | z.re = 0}).Countable) :
    ∃ v : ℂ, v.re = 0 ∧
      ¬ Dense (range fun x : (S.complexGenerator hS).domain ↦
        v • (x : X) - S.complexGenerator hS x) := by
  have hb : S.HasGrowthBound 0 1 := S.hasGrowthBound_of_bound le_rfl (fun t ht ↦ by
    rw [zero_mul, Real.exp_zero, mul_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [hiso t ht, one_mul])
  have hsub : (S.complexGenerator hS).spectrum ⊆ {z | z.re = 0} := by
    intro z hz
    change z.re = 0
    rcases lt_trichotomy z.re 0 with hneg | he | hpos
    · exact False.elim (((LinearPMap.mem_spectrum_iff _ _).mp hz)
        (mem_resolventSet_of_re_lt_zero_of_isometric_countable hS hiso hc hneg))
    · exact he
    · exact False.elim (((LinearPMap.mem_spectrum_iff _ _).mp hz)
        (S.mem_resolventSet_complexGenerator hS hb hpos))
  have hcount : (S.complexGenerator hS).spectrum.Countable :=
    hc.mono (subset_inter (Subset.rfl) hsub)
  exact exists_not_dense_range_of_axis_spectrum (S.complexGenerator hS) hsub hcount
    (norm_resolvent_le_inv_abs_re_of_isometric hS hiso)

end

end IsometricSemigroup

end CKMA
