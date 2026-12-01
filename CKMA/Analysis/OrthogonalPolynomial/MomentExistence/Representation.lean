/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Positive polynomial functionals and representing measures

A nonnegative real polynomial is a sum of two squares. A positive linear functional on real
polynomials extends by the M. Riesz theorem to functions bounded in absolute value by a
polynomial. The Riesz–Markov–Kakutani theorem on compactly supported continuous functions
then gives a Borel measure. Increasing cutoffs give integrability and recover the functional
on every polynomial.

## Main results

* `CKMA.exists_eq_square_add_square_of_eval_nonneg`: sum of two squares for a nonnegative
  real polynomial.
* `CKMA.exists_measure_integral_eval_of_nonneg`: representation of a positive polynomial
  functional by a Borel measure.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Polynomial Filter Topology
open scoped ENNReal

/-- A real zero of a nonnegative polynomial has multiplicity at least two. -/
private theorem sq_X_sub_C_dvd_of_eval_nonneg {p : ℝ[X]} {r : ℝ}
    (hr : p.IsRoot r) (hn : ∀ x, 0 ≤ p.eval x) : (X - C r) ^ 2 ∣ p := by
  obtain ⟨q, hpq⟩ := dvd_iff_isRoot.mpr hr
  have hmin : IsLocalMin (fun x ↦ p.eval x) r :=
    Filter.Eventually.of_forall fun x ↦ by simpa only [hr.eq_zero] using hn x
  have hd : p.derivative.eval r = 0 := (p.hasDerivAt r).deriv.symm.trans hmin.deriv_eq_zero
  have hq : q.IsRoot r := by
    rwa [hpq, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
  obtain ⟨q', hqeq⟩ := dvd_iff_isRoot.mpr hq
  exact ⟨q', by rw [hpq, hqeq, pow_two, mul_assoc]⟩

/-- A nonconstant nonnegative polynomial factors as two squares times a nonnegative
polynomial of lower degree. -/
private theorem exists_square_add_square_mul_of_natDegree_pos {p : ℝ[X]}
    (hp : 0 < p.natDegree) (hn : ∀ x, 0 ≤ p.eval x) :
    ∃ a b q : ℝ[X], p = (a ^ 2 + b ^ 2) * q ∧
      q.natDegree < p.natDegree ∧ ∀ x, 0 ≤ q.eval x := by
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp
  have hdeg : p.degree ≠ 0 := by
    rw [degree_eq_natDegree hp0]
    exact_mod_cast hp.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p hdeg
  by_cases him : z.im = 0
  · have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using him)
    have hroot : p.IsRoot z.re := by
      rw [hz', ← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval,
        Complex.coe_algebraMap, Complex.ofReal_eq_zero] at hz
      exact hz
    obtain ⟨q', heq⟩ := sq_X_sub_C_dvd_of_eval_nonneg hroot hn
    refine ⟨X - C z.re, 0, q', by simpa using heq, ?_, ?_⟩
    · have hq' : q' ≠ 0 := fun h ↦ hp0 (by simp [heq, h])
      rw [heq, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hq',
        natDegree_pow, natDegree_X_sub_C]
      omega
    · have hle {x : ℝ} (hx : x ≠ z.re) : 0 ≤ q'.eval x := by
        have hh := hn x
        rw [heq, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hh
        exact nonneg_of_mul_nonneg_right hh (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
      have hclosed : IsClosed {x | 0 ≤ q'.eval x} := isClosed_le continuous_const q'.continuous
      have hsub := closure_minimal (s := ({z.re}ᶜ : Set ℝ))
        (fun x hx ↦ hle (by simpa using hx)) hclosed
      rw [(dense_compl_singleton z.re).closure_eq] at hsub
      exact fun x ↦ hsub (Set.mem_univ x)
  · obtain ⟨q, hpq⟩ := p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz him
    have hquad : X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) =
        (X - C z.re) ^ 2 + C z.im ^ 2 := by
      have h := Complex.sq_norm_sub_sq_re z
      have hh : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by linarith
      rw [hh, map_add, map_mul, map_ofNat, map_pow, map_pow]
      ring
    refine ⟨X - C z.re, C z.im, q, hpq.trans (congrArg (· * q) hquad), ?_, ?_⟩
    · have hlinear : (C (2 * z.re) * X).natDegree < 2 := by
        have h := natDegree_C_mul_X_pow_le (2 * z.re) 1
        rw [pow_one] at h
        omega
      have hquadDegree : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)).natDegree = 2 := by
        rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_sub_eq_left_of_natDegree_lt]
        · simp
        · simpa only [natDegree_X_pow] using hlinear
        · rw [natDegree_C, natDegree_sub_eq_left_of_natDegree_lt]
          · simp
          · simpa only [natDegree_X_pow] using hlinear
      have hq0 : q ≠ 0 := fun h ↦ hp0 (by simp [hpq, h])
      have hquad0 : X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) ≠ 0 := fun h ↦ by
        rw [h, natDegree_zero] at hquadDegree
        omega
      rw [hpq, natDegree_mul hquad0 hq0, hquadDegree]
      omega
    · intro x
      have hh := hn x
      rw [hpq, hquad, eval_mul, eval_add, eval_pow, eval_pow, eval_sub, eval_X, eval_C, eval_C] at hh
      exact nonneg_of_mul_nonneg_right hh
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero him))

/-- Every real polynomial nonnegative on the real line is a sum of two polynomial squares. -/
theorem exists_eq_square_add_square_of_eval_nonneg (p : ℝ[X]) (hp : ∀ x, 0 ≤ p.eval x) :
    ∃ a b : ℝ[X], p = a ^ 2 + b ^ 2 := by
  induction p using (measure natDegree).wf.induction with
  | h p ih =>
    by_cases hd : p.natDegree = 0
    · have hh : 0 ≤ p.coeff 0 := by simpa only [coeff_zero_eq_eval_zero] using hp 0
      refine ⟨C (Real.sqrt (p.coeff 0)), 0, ?_⟩
      nth_rw 1 [eq_C_of_natDegree_eq_zero hd]
      simp only [zero_pow (by decide : 2 ≠ 0), add_zero, ← map_pow, Real.sq_sqrt hh]
    · obtain ⟨a, b, q, heq, hqdeg, hqpos⟩ :=
        exists_square_add_square_mul_of_natDegree_pos (Nat.pos_of_ne_zero hd) hp
      obtain ⟨c, e, rfl⟩ := ih q hqdeg hqpos
      refine ⟨a * c - b * e, a * e + b * c, heq.trans ?_⟩
      ring


open scoped CompactlySupported

/-- The submodule of functions whose absolute values are bounded by a real polynomial. -/
private def polynomialGrowthFunctions : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ p : ℝ[X], ∀ x, |f x| ≤ p.eval x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨p + q, fun x ↦ ?_⟩
    simpa only [Pi.add_apply, eval_add] using (abs_add_le (f x) (g x)).trans (add_le_add (hp x) (hq x))
  smul_mem' := by
    rintro a f ⟨p, hp⟩
    refine ⟨C |a| * p, fun x ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, eval_mul, eval_C]
    exact mul_le_mul_of_nonneg_left (hp x) (abs_nonneg _)

/-- A polynomial as a function of polynomial growth. -/
private def evalPolynomialGrowth : ℝ[X] →ₗ[ℝ] polynomialGrowthFunctions where
  toFun p := ⟨fun x ↦ p.eval x, ⟨1 + p ^ 2, fun x ↦ by
    simp only [eval_add, eval_one, eval_pow]
    nlinarith [sq_abs (p.eval x), sq_nonneg (|p.eval x| - 1 / 2)]⟩⟩
  map_add' p q := Subtype.ext (funext fun x ↦ by simp)
  map_smul' c p := Subtype.ext (funext fun x ↦ by simp)

/-- A continuous compactly supported function is bounded and hence has polynomial growth. -/
private def compactlySupportedPolynomialGrowth : C_c(ℝ, ℝ) →ₗ[ℝ] polynomialGrowthFunctions where
  toFun f := ⟨f, ⟨C ‖f.toBoundedContinuousFunction‖, fun x ↦ by
    rw [eval_C, ← Real.norm_eq_abs]
    exact f.toBoundedContinuousFunction.norm_coe_le_norm x⟩⟩
  map_add' f g := Subtype.ext rfl
  map_smul' c p := Subtype.ext rfl

/-- Over the real numbers evaluation determines a polynomial. -/
private theorem injective_evalPolynomialGrowth : Function.Injective evalPolynomialGrowth := by
  intro p q h
  apply Polynomial.funext
  intro x
  exact congrArg (fun f : polynomialGrowthFunctions ↦ f.1 x) h

/-- The M. Riesz extension of a positive polynomial functional to functions of polynomial growth. -/
private theorem exists_positive_extension_polynomialGrowth (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ p : ℝ[X], (∀ x, 0 ≤ p.eval x) → 0 ≤ L p) :
    ∃ M : polynomialGrowthFunctions →ₗ[ℝ] ℝ,
      (∀ p, M (evalPolynomialGrowth p) = L p) ∧
      (∀ f : polynomialGrowthFunctions, (∀ x, 0 ≤ f.1 x) → 0 ≤ M f) := by
  let e := LinearEquiv.ofInjective evalPolynomialGrowth injective_evalPolynomialGrowth
  let fd : polynomialGrowthFunctions →ₗ.[ℝ] ℝ :=
    ⟨evalPolynomialGrowth.range, L.comp e.symm.toLinearMap⟩
  let cone : PointedCone ℝ polynomialGrowthFunctions :=
    (PointedCone.positive ℝ (ℝ → ℝ)).comap polynomialGrowthFunctions.subtype
  have hnonneg : ∀ x : fd.domain, (x : polynomialGrowthFunctions) ∈ cone → 0 ≤ fd x := by
    intro x hx
    apply hL
    intro t
    have h : evalPolynomialGrowth (e.symm x) = x.1 :=
      congrArg Subtype.val (e.apply_symm_apply x)
    have heq : (e.symm x).eval t = x.1.1 t :=
      congrArg (fun f : polynomialGrowthFunctions ↦ f.1 t) h
    have hxt : 0 ≤ x.1.1 t := hx t
    exact hxt.trans heq.ge
  have hdominated : ∀ y : polynomialGrowthFunctions, ∃ x : fd.domain, (x : _) + y ∈ cone := by
    rintro ⟨y, p, hp⟩
    refine ⟨e p, ?_⟩
    intro t
    have ht := (neg_le_abs (y t)).trans (hp t)
    exact neg_le_iff_add_nonneg.mp ht
  obtain ⟨M, hM, hpos⟩ := riesz_extension cone fd hnonneg hdominated
  refine ⟨M, fun p ↦ ?_, hpos⟩
  exact (hM (e p)).trans (congrArg L (e.symm_apply_apply p))

/-- A continuous cutoff equal to one on the interval of radius `n` and zero outside radius `n+1`. -/
private def momentCutoff (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 ((n : ℝ) + 1 - |x|))

/-- The cutoff is nonnegative. -/
private theorem momentCutoff_nonneg (n : ℕ) (x : ℝ) : 0 ≤ momentCutoff n x := le_max_left _ _

/-- The cutoff is bounded by one. -/
private theorem momentCutoff_le_one (n : ℕ) (x : ℝ) : momentCutoff n x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- On the interval of radius `n`, the cutoff equals one. -/
private theorem momentCutoff_eq_one {n : ℕ} {x : ℝ} (hx : |x| ≤ (n : ℝ)) : momentCutoff n x = 1 := by
  rw [momentCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The cutoffs are increasing in the radius. -/
private theorem momentCutoff_monotone (x : ℝ) : Monotone (fun n ↦ momentCutoff n x) := by
  intro n m h
  have hn : (n : ℝ) ≤ m := Nat.cast_le.mpr h
  exact max_le_max_left _ (min_le_min_left _ (by linarith))

/-- Truncation of a continuous function by the cutoff at radius `n`. -/
private def truncatePolynomialGrowth (u : ℝ → ℝ) (hu : Continuous u) (n : ℕ) :
    C_c(ℝ, ℝ) where
  toFun x := momentCutoff n x * u x
  continuous_toFun := by
    unfold momentCutoff
    fun_prop
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)) fun x hx ↦ ?_
    by_contra h
    apply hx
    have hlarge : (n : ℝ) + 1 < |x| := lt_of_not_ge fun hx' ↦ h (abs_le.mp hx')
    have hnonpos : (n : ℝ) + 1 - |x| ≤ 0 := sub_nonpos.mpr hlarge.le
    simp only [momentCutoff, min_eq_right (hnonpos.trans zero_le_one),
      max_eq_left hnonpos, zero_mul]

/-- A positive functional on polynomially bounded functions is monotone for pointwise order. -/
private theorem positiveExtension_mono {M : polynomialGrowthFunctions →ₗ[ℝ] ℝ}
    (hM : ∀ f : polynomialGrowthFunctions, (∀ x, 0 ≤ f.1 x) → 0 ≤ M f)
    {f g : polynomialGrowthFunctions} (h : ∀ x, f.1 x ≤ g.1 x) : M f ≤ M g := by
  have hle := hM (g - f) (fun x ↦ sub_nonneg.mpr (h x))
  rwa [map_sub, sub_nonneg] at hle

/-- Restricting to continuous compactly supported functions gives a positive functional for RMK. -/
private def polynomialGrowthRieszFunctional (M : polynomialGrowthFunctions →ₗ[ℝ] ℝ)
    (hM : ∀ f : polynomialGrowthFunctions, (∀ x, 0 ≤ f.1 x) → 0 ≤ M f) :
    C_c(ℝ, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (M.comp compactlySupportedPolynomialGrowth)
    (fun f hf ↦ hM (compactlySupportedPolynomialGrowth f) hf)

/-- Continuous functions of polynomial growth are integrable for the representing measure. -/
private theorem integrable_rieszMeasure_polynomialGrowth
    (M : polynomialGrowthFunctions →ₗ[ℝ] ℝ)
    (hM : ∀ f : polynomialGrowthFunctions, (∀ x, 0 ≤ f.1 x) → 0 ≤ M f)
    (u : polynomialGrowthFunctions) (hu : Continuous u.1) :
    Integrable u.1 (RealRMK.rieszMeasure (polynomialGrowthRieszFunctional M hM)) := by
  let μ := RealRMK.rieszMeasure (polynomialGrowthRieszFunctional M hM)
  let v : polynomialGrowthFunctions := ⟨fun x ↦ |u.1 x|, by
    obtain ⟨p, hp⟩ := u.2
    exact ⟨p, fun x ↦ (abs_abs _).trans_le (hp x)⟩⟩
  let f := fun n ↦ truncatePolynomialGrowth v.1 hu.abs n
  have hf (n : ℕ) (x : ℝ) : f n x = momentCutoff n x * |u.1 x| := rfl
  have hbound (n : ℕ) (x : ℝ) : f n x ≤ v.1 x := by
    rw [hf]
    exact mul_le_of_le_one_left (abs_nonneg _) (momentCutoff_le_one n x)
  have hmono (x : ℝ) : Monotone (fun n ↦ ENNReal.ofReal (f n x)) := by
    intro n m h
    apply ENNReal.ofReal_le_ofReal
    rw [hf, hf]
    exact mul_le_mul_of_nonneg_right (momentCutoff_monotone x h) (abs_nonneg _)
  have hsu (x : ℝ) : ENNReal.ofReal |u.1 x| = ⨆ n, ENNReal.ofReal (f n x) := by
    refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hbound n x))
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    apply le_iSup_of_le n
    rw [hf, momentCutoff_eq_one hn, one_mul]
  refine ⟨hu.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_eq_abs, hsu]
  have hmeas (n : ℕ) : Measurable (fun x ↦ ENNReal.ofReal (f n x)) :=
    (f n).continuous.measurable.ennreal_ofReal
  rw [lintegral_iSup hmeas]
  · refine (iSup_le fun n ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := M v))
    rw [← ofReal_integral_eq_lintegral_ofReal (f n).integrable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [hf]
        exact mul_nonneg (momentCutoff_nonneg n x) (abs_nonneg _)),
      RealRMK.integral_rieszMeasure]
    exact ENNReal.ofReal_le_ofReal (positiveExtension_mono hM (hbound n))
  · exact fun n m h x ↦ hmono x h


/-- Truncation loses at most a polynomial bound times the inverse radius. -/
private theorem abs_sub_truncatePolynomialGrowth_le (u : ℝ → ℝ) (hu : Continuous u)
    {p : ℝ[X]} (hp : ∀ x, |u x| ≤ p.eval x) (n : ℕ) (x : ℝ) :
    |u x - truncatePolynomialGrowth u hu n x| ≤
      ((n : ℝ) + 1)⁻¹ * ((x ^ 2 + 2) * p.eval x) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hpx : 0 ≤ p.eval x := (abs_nonneg _).trans (hp x)
  have hval : truncatePolynomialGrowth u hu n x = momentCutoff n x * u x := rfl
  by_cases hball : |x| ≤ (n : ℝ)
  · rw [hval, momentCutoff_eq_one hball, one_mul, sub_self, abs_zero]
    positivity
  · have h1 : 0 ≤ 1 - momentCutoff n x := sub_nonneg.mpr (momentCutoff_le_one n x)
    have h2 : 1 - momentCutoff n x ≤ 1 := sub_le_self _ (momentCutoff_nonneg n x)
    have heq : u x - truncatePolynomialGrowth u hu n x = (1 - momentCutoff n x) * u x := by
      rw [hval]
      ring
    rw [heq, abs_mul, abs_of_nonneg h1]
    refine ((mul_le_of_le_one_left (abs_nonneg _) h2).trans (hp x)).trans ?_
    have hx : (n : ℝ) + 1 ≤ x ^ 2 + 2 := by
      have habs : |x| ≤ x ^ 2 + 1 := by
        nlinarith [sq_abs x, sq_nonneg (|x| - 1 / 2)]
      linarith [lt_of_not_ge hball]
    rw [inv_mul_eq_div, le_div_iff₀ hn]
    exact (mul_comm (p.eval x) _).le.trans (mul_le_mul_of_nonneg_right hx hpx)

/-- A pointwise bound on the absolute difference controls the corresponding functional values. -/
private theorem abs_map_sub_le_of_polynomialGrowth_le
    {M : polynomialGrowthFunctions →ₗ[ℝ] ℝ}
    (hM : ∀ f : polynomialGrowthFunctions, (∀ x, 0 ≤ f.1 x) → 0 ≤ M f)
    (u v q : polynomialGrowthFunctions) (hle : ∀ x, |u.1 x - v.1 x| ≤ q.1 x) :
    |M u - M v| ≤ M q := by
  rw [← map_sub]
  refine abs_le.mpr ⟨?_, positiveExtension_mono hM (fun x ↦ (le_abs_self _).trans (hle x))⟩
  rw [← map_neg]
  exact positiveExtension_mono hM fun x ↦ (abs_le.mp (hle x)).1

/-- The representing measure agrees with the functional on every continuous function of
polynomial growth. -/
private theorem integral_rieszMeasure_polynomialGrowth
    (M : polynomialGrowthFunctions →ₗ[ℝ] ℝ)
    (hM : ∀ f : polynomialGrowthFunctions, (∀ x, 0 ≤ f.1 x) → 0 ≤ M f)
    (u : polynomialGrowthFunctions) (hu : Continuous u.1) :
    (∫ x, u.1 x ∂(RealRMK.rieszMeasure (polynomialGrowthRieszFunctional M hM))) = M u := by
  let μ := RealRMK.rieszMeasure (polynomialGrowthRieszFunctional M hM)
  let f := fun n ↦ truncatePolynomialGrowth u.1 hu n
  have hf (n : ℕ) (x : ℝ) : f n x = momentCutoff n x * u.1 x := rfl
  have hbound (n : ℕ) (x : ℝ) : ‖f n x‖ ≤ ‖u.1 x‖ := by
    rw [hf, norm_mul, Real.norm_eq_abs (momentCutoff n x), abs_of_nonneg (momentCutoff_nonneg n x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (momentCutoff_le_one n x)
  have hconv (x : ℝ) : Tendsto (fun n ↦ f n x) atTop (𝓝 (u.1 x)) := by
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    simp only [hf, momentCutoff_eq_one (hN.trans (Nat.cast_le.mpr hn)), one_mul]
  have hint : Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, u.1 x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖u.1 x‖)
      (fun n ↦ (f n).continuous.aestronglyMeasurable)
      (integrable_rieszMeasure_polynomialGrowth M hM u hu).norm
      (fun n ↦ Filter.Eventually.of_forall (hbound n))
      (Filter.Eventually.of_forall hconv)
  obtain ⟨p, hp⟩ := u.2
  let q := evalPolynomialGrowth ((X ^ 2 + C 2) * p)
  have hq (x : ℝ) : q.1 x = (x ^ 2 + 2) * p.eval x := by
    simp [q, evalPolynomialGrowth]
  have herror (n : ℕ) : |M u - M (compactlySupportedPolynomialGrowth (f n))| ≤
      ((n : ℝ) + 1)⁻¹ * M q := by
    rw [← smul_eq_mul, ← map_smul]
    apply abs_map_sub_le_of_polynomialGrowth_le hM
    intro x
    exact (abs_sub_truncatePolynomialGrowth_le u.1 hu hp n x).trans_eq
      (congrArg (((n : ℝ) + 1)⁻¹ * ·) (hq x)).symm
  have hdecay : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * M q) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_apply, zero_mul] using h.mul_const (M q)
  have hlimit : Tendsto (fun n ↦ M (compactlySupportedPolynomialGrowth (f n))) atTop (𝓝 (M u)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ by rw [dist_comm, Real.dist_eq]; exact herror n) hdecay)
  have heq (n : ℕ) : (∫ x, f n x ∂μ) = M (compactlySupportedPolynomialGrowth (f n)) :=
    RealRMK.integral_rieszMeasure (polynomialGrowthRieszFunctional M hM) (f n)
  simp_rw [heq] at hint
  exact tendsto_nhds_unique hint hlimit


/-- A linear functional nonnegative on pointwise nonnegative real polynomials is represented
by a positive Borel measure integrating every polynomial. -/
theorem exists_measure_integral_eval_of_nonneg (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ p : ℝ[X], (∀ x, 0 ≤ p.eval x) → 0 ≤ L p) :
    ∃ μ : Measure ℝ, ∀ p : ℝ[X], Integrable (fun x ↦ p.eval x) μ ∧
      (∫ x, p.eval x ∂μ) = L p := by
  obtain ⟨M, hM, hpos⟩ := exists_positive_extension_polynomialGrowth L hL
  refine ⟨RealRMK.rieszMeasure (polynomialGrowthRieszFunctional M hpos), fun p ↦ ?_⟩
  exact ⟨integrable_rieszMeasure_polynomialGrowth M hpos (evalPolynomialGrowth p) p.continuous,
    (integral_rieszMeasure_polynomialGrowth M hpos (evalPolynomialGrowth p) p.continuous).trans
      (hM p)⟩

end CKMA
