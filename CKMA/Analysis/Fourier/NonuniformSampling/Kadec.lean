/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Fourier.NonuniformSampling.Basic
public import CKMA.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CKMA.Analysis.Fourier.NonuniformSampling.Kadec.Series
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Kadec's one-quarter theorem

The equally spaced exponentials form a complete orthonormal family on the
frequency interval, by Mathlib's character orthogonality and TauCeti's
interval Fourier uniqueness theorem. The sine-coordinate coefficient series
bounds finite synthesis perturbations by a constant strictly below one.
The Riesz estimates follow from the norm comparison. Completeness follows by
extending the pairing bound from the dense span of the equally spaced family.

## Main result

* `CKMA.kadec_oneQuarter`: the Riesz basis theorem for sampling points within
  one quarter of their integer locations after normalization by the bandwidth.
-/

public section

noncomputable section

namespace CKMA

open Filter MeasureTheory Set Topology Real
open scoped BigOperators ComplexConjugate ENNReal Real

/-- Lebesgue measure restricted to the symmetric frequency interval. -/
private def kadecBandMeasure (B : ℝ) : Measure ℝ := volume.restrict (Icc (-B) B)

/-- Changing the left endpoint convention preserves the measure. -/
private theorem kadecBandMeasure_eq_Ioc (B : ℝ) :
    kadecBandMeasure B = volume.restrict (Ioc (-B) B) :=
  Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

/-- Removing the two endpoints preserves the measure. -/
private theorem kadecBandMeasure_eq_Ioo (B : ℝ) :
    kadecBandMeasure B = volume.restrict (Ioo (-B) B) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc.symm

/-- Express the exponent as a real phase times the imaginary unit. -/
private theorem samplingExponential_as_exp (B l ξ : ℝ) :
    samplingExponential B l ξ =
      (Real.sqrt (2 * B) : ℂ)⁻¹ * Complex.exp (((-2 * π * l * ξ : ℝ) : ℂ) * Complex.I) := by
  rw [samplingExponential_def]
  push_cast
  ring_nf

/-- The normalized exponential is continuous. -/
private theorem continuous_samplingExponential (B l : ℝ) :
    Continuous (samplingExponential B l) := by
  unfold samplingExponential
  fun_prop

/-- The normalized exponential has constant modulus. -/
private theorem norm_samplingExponential (B l ξ : ℝ) :
    ‖samplingExponential B l ξ‖ = (Real.sqrt (2 * B))⁻¹ := by
  rw [samplingExponential_as_exp, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Each normalized exponential is square integrable on the band. -/
private theorem memLp_samplingExponential (B l : ℝ) :
    MemLp (samplingExponential B l) 2 (kadecBandMeasure B) := by
  let : IsFiniteMeasure (kadecBandMeasure B) := by
    unfold kadecBandMeasure
    infer_instance
  exact MemLp.of_bound (continuous_samplingExponential B l).aestronglyMeasurable
    (Real.sqrt (2 * B))⁻¹ (ae_of_all _ fun ξ ↦ (norm_samplingExponential B l ξ).le)

/-- The normalized exponential at an equally spaced sampling point. -/
private def kadecRegularFunction (B : ℝ) (k : ℤ) := samplingExponential B (k / (2 * B))

/-- Each equally spaced exponential is square integrable. -/
private theorem memLp_kadecRegularFunction (B : ℝ) (k : ℤ) :
    MemLp (kadecRegularFunction B k) 2 (kadecBandMeasure B) :=
  memLp_samplingExponential B (k / (2 * B))

/-- The square-integrable class of an equally spaced exponential. -/
private def kadecRegularVector (B : ℝ) (k : ℤ) : Lp ℂ 2 (kadecBandMeasure B) :=
  (memLp_kadecRegularFunction B k).toLp (kadecRegularFunction B k)

/-- The regular exponential is a normalized Fourier character. -/
private theorem kadecRegularFunction_eq_fourier (B : ℝ) {k : ℤ} {ξ : ℝ} :
    kadecRegularFunction B k ξ =
      (Real.sqrt (2 * B) : ℂ)⁻¹ * fourier (-k) (ξ : AddCircle (2 * B)) := by
  rw [kadecRegularFunction, samplingExponential_def, fourier_coe_apply]
  push_cast
  ring_nf

/-- The conjugate regular exponential has the opposite character index. -/
private theorem conj_kadecRegularFunction_eq_fourier (B : ℝ) {k : ℤ} {ξ : ℝ} :
    conj (kadecRegularFunction B k ξ) =
      (Real.sqrt (2 * B) : ℂ)⁻¹ * fourier k (ξ : AddCircle (2 * B)) := by
  rw [kadecRegularFunction_eq_fourier, map_mul, ← fourier_neg, neg_neg, ← Complex.ofReal_inv]
  rw [Complex.conj_ofReal, Complex.ofReal_inv]

/-- The squared normalizing factor is the reciprocal of the band length. -/
private theorem kadec_normalization_square {B : ℝ} (hB : 0 < B) :
    (((Real.sqrt (2 * B) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (2 * B) : ℝ) : ℂ)⁻¹) =
      ((1 / (2 * B) : ℝ) : ℂ) := by
  rw [← sq, ← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow,
    Real.sq_sqrt (by positivity), one_div]

/-- An inner product of two regular vectors equals a Fourier coefficient. -/
private theorem inner_kadecRegularVector {B : ℝ} [Fact (0 < 2 * B)] (hB : 0 < B) (k j : ℤ) :
    inner ℂ (kadecRegularVector B k) (kadecRegularVector B j) =
      fourierCoeff (fourier (-j) : C(AddCircle (2 * B), ℂ)) (-k) := by
  have hPair : inner ℂ (kadecRegularVector B k) (kadecRegularVector B j) =
      ∫ x, conj (kadecRegularFunction B k x) * kadecRegularFunction B j x
        ∂kadecBandMeasure B := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(memLp_kadecRegularFunction B k).coeFn_toLp,
      (memLp_kadecRegularFunction B j).coeFn_toLp] with x hx hy
    dsimp only [kadecRegularVector]
    rw [hx, hy, RCLike.inner_apply, mul_comm]
  rw [hPair, fourierCoeff_eq_intervalIntegral _ _ (-B), show -B + 2 * B = B by ring,
    intervalIntegral.integral_of_le (by linarith), kadecBandMeasure_eq_Ioc,
    Complex.real_smul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [conj_kadecRegularFunction_eq_fourier, kadecRegularFunction_eq_fourier,
    neg_neg, smul_eq_mul, ← kadec_normalization_square hB]
  ring

/-- The regular sampling vectors are orthonormal. -/
private theorem orthonormal_kadecRegularVector {B : ℝ} (hB : 0 < B) :
    Orthonormal ℂ (kadecRegularVector B) := by
  let hfact : Fact (0 < 2 * B) := ⟨by positivity⟩
  rw [orthonormal_iff_ite]
  intro k j
  rw [inner_kadecRegularVector hB, fourierCoeff_fourier]
  by_cases he : k = j
  · subst j
    simp
  · simp [he]

/-- Pairing against a regular vector gives an interval Fourier coefficient. -/
private theorem fourierCoeffOn_eq_const_mul_regularPair {B : ℝ} (hB : 0 < B) (u : ℝ → ℂ)
    (n : ℤ) {h : -B < B} :
    fourierCoeffOn h u n = (Real.sqrt (2 * B) : ℂ)⁻¹ *
      ∫ x, conj (kadecRegularFunction B (-n) x) * u x ∂kadecBandMeasure B := by
  rw [fourierCoeffOn_eq_integral _ _ h, show B - (-B) = 2 * B by ring,
    intervalIntegral.integral_of_le h.le, kadecBandMeasure_eq_Ioc,
    Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [conj_kadecRegularFunction_eq_fourier, smul_eq_mul, ← kadec_normalization_square hB]
  ring

/-- Interval Fourier uniqueness gives completeness of the regular family. -/
private theorem isL2CompleteFamily_kadecRegularFunction {B : ℝ} (hB : 0 < B) :
    IsL2CompleteFamily (kadecBandMeasure B) (kadecRegularFunction B) := by
  intro u hu
  let : IsFiniteMeasure (kadecBandMeasure B) := by
    unfold kadecBandMeasure
    infer_instance
  let g : ℝ → ℂ := u
  have hInt' : Integrable g (kadecBandMeasure B) :=
    (Lp.memLp u).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hInt : IntegrableOn g (Ioc (-B) B) := by
    rwa [kadecBandMeasure_eq_Ioc] at hInt'
  have hab : -B < B := by linarith
  have hae := hInt.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero hab fun n ↦ by
    rw [fourierCoeffOn_eq_const_mul_regularPair hB, hu (-n), mul_zero]
  have hae' : g =ᵐ[kadecBandMeasure B] 0 := by
    rwa [kadecBandMeasure_eq_Ioc]
  exact Lp.ext (hae'.trans (Lp.coeFn_zero _ _ _).symm)

/-- The regular sampling vectors span a dense subspace. -/
private theorem dense_span_kadecRegularVector {B : ℝ} (hB : 0 < B) :
    (Submodule.span ℂ (range (kadecRegularVector B))).topologicalClosure = ⊤ := by
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  rw [Submodule.eq_bot_iff]
  intro u hu
  apply isL2CompleteFamily_kadecRegularFunction hB u
  intro k
  have hk : inner ℂ (kadecRegularVector B k) u = 0 :=
    (Submodule.mem_orthogonal _ u).mp hu _ (Submodule.subset_span (mem_range_self k))
  exact (inner_l2FamilyVectors (kadecRegularFunction B)
    (memLp_kadecRegularFunction B) k u).symm.trans hk

/-- The square-integrable class at an arbitrary sampling point. -/
private def kadecSamplingVector (B : ℝ) (l : ℝ) : Lp ℂ 2 (kadecBandMeasure B) :=
  (memLp_samplingExponential B l).toLp (samplingExponential B l)

/-- A finite synthesis sum of band exponentials in the Hilbert space. -/
private def kadecSynthesis (B : ℝ) (l : ℤ → ℝ) (s : Finset ℤ) (a : ℤ → ℂ) :
    Lp ℂ 2 (kadecBandMeasure B) := ∑ k ∈ s, a k • kadecSamplingVector B (l k)

/-- The pointwise formula for a finite synthesis sum. -/
private def kadecSynthesisFun (B : ℝ) (l : ℤ → ℝ) (s : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ s, a k * samplingExponential B (l k) x

/-- Finite synthesis agrees with its pointwise formula almost everywhere. -/
private theorem kadecSynthesis_ae_eq_fun (B : ℝ) (l : ℤ → ℝ) (s : Finset ℤ) (a : ℤ → ℂ) :
    (kadecSynthesis B l s a : ℝ → ℂ) =ᵐ[kadecBandMeasure B] kadecSynthesisFun B l s a := by
  let v (k : ℤ) := kadecSamplingVector B (l k)
  have hp : ∀ᵐ x ∂kadecBandMeasure B, ∀ k ∈ (s : Set ℤ),
      (a k • v k : Lp ℂ 2 (kadecBandMeasure B)) x = a k * samplingExponential B (l k) x := by
    rw [ae_ball_iff s.countable_toSet]
    intro k hk
    filter_upwards [Lp.coeFn_smul (a k) (v k), (memLp_samplingExponential B (l k)).coeFn_toLp]
      with x h₁ h₂
    rw [h₁]
    simp only [Pi.smul_apply, smul_eq_mul, v, kadecSamplingVector, h₂]
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun k ↦ a k • v k), hp] with x hx hp'
  simp only [kadecSynthesis, kadecSynthesisFun]
  rw [hx]
  exact Finset.sum_congr rfl fun k hk ↦ hp' k hk

/-- Equally spaced sampling locations for the chosen band. -/
private def kadecRegularLocations (B : ℝ) (k : ℤ) : ℝ := k / (2 * B)

/-- The regular synthesis norm is the coefficient square sum. -/
private theorem norm_sq_kadecRegularSynthesis {B : ℝ} (hB : 0 < B) (s : Finset ℤ) (a : ℤ → ℂ) :
    ‖kadecSynthesis B (kadecRegularLocations B) s a‖ ^ 2 = ∑ k ∈ s, ‖a k‖ ^ 2 := by
  have he : kadecSynthesis B (kadecRegularLocations B) s a =
      ∑ k ∈ s, a k • kadecRegularVector B k := rfl
  rw [he, ← inner_self_eq_norm_sq (𝕜 := ℂ),
    (orthonormal_kadecRegularVector hB).inner_sum a a s, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [RCLike.inner_apply, mul_comm] using inner_self_eq_norm_sq (𝕜 := ℂ) (a k)

/-- A coefficient multiplier is bounded by its maximum modulus. -/
private theorem norm_kadecRegularSynthesis_mul_le {B : ℝ} (hB : 0 < B) (s : Finset ℤ)
    (a c : ℤ → ℂ) {d : ℝ} (hd : 0 ≤ d) (hc : ∀ k ∈ s, ‖c k‖ ≤ d) :
    ‖kadecSynthesis B (kadecRegularLocations B) s (fun k ↦ a k * c k)‖ ≤
      d * ‖kadecSynthesis B (kadecRegularLocations B) s a‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).mp ?_
  rw [mul_pow, norm_sq_kadecRegularSynthesis hB, norm_sq_kadecRegularSynthesis hB,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [norm_mul, mul_pow, mul_comm (d ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc k hk) 2) (sq_nonneg _)

/-- The band variable scaled to the half-period of sine. -/
private def kadecAngle (B x : ℝ) : ℝ := π * x / (2 * B)

/-- The frequency perturbation expressed in the sine-coordinate phase. -/
private def kadecFrequencyShift (B l : ℝ) (k : ℤ) : ℝ := -2 * (2 * B * l - k)

/-- Points in the open band give angles in the open half-period. -/
private theorem kadecAngle_mem {B x : ℝ} (hB : 0 < B) (hx : x ∈ Ioo (-B) B) :
    kadecAngle B x ∈ Ioo (-(π / 2)) (π / 2) := by
  have hB2 : 0 < 2 * B := by positivity
  unfold kadecAngle
  refine ⟨(lt_div_iff₀ hB2).2 ?_, (div_lt_iff₀ hB2).2 ?_⟩
  · have h := mul_lt_mul_of_pos_left hx.1 Real.pi_pos
    linarith
  · have h := mul_lt_mul_of_pos_left hx.2 Real.pi_pos
    linarith

/-- The perturbed and regular exponentials differ by a phase multiplier. -/
private theorem kadecSampling_difference {B : ℝ} (hB : 0 < B) (l : ℝ) (k : ℤ) (x : ℝ) :
    samplingExponential B l x - kadecRegularFunction B k x =
      (Complex.exp (((kadecFrequencyShift B l k * kadecAngle B x : ℝ) : ℂ) * Complex.I) - 1) *
        kadecRegularFunction B k x := by
  have hp : -2 * π * l * x = -2 * π * ((k : ℝ) / (2 * B)) * x +
      kadecFrequencyShift B l k * kadecAngle B x := by
    unfold kadecFrequencyShift kadecAngle
    field_simp [hB.ne']
    ring
  simp only [kadecRegularFunction, samplingExponential_as_exp, hp, Complex.ofReal_add, add_mul,
    Complex.exp_add]
  ring

/-- Multiply a band vector by a power of the sine of the scaled angle. -/
private def kadecMultiplierVector (B : ℝ) (n : ℕ) (u : Lp ℂ 2 (kadecBandMeasure B)) :
    Lp ℂ 2 (kadecBandMeasure B) :=
  let f (x : ℝ) := (Real.sin (kadecAngle B x) : ℂ) ^ n * u x
  have hf : MemLp f 2 (kadecBandMeasure B) := by
    apply (Lp.memLp u).mono ((Complex.continuous_ofReal.comp
      (Real.continuous_sin.comp (by unfold kadecAngle; fun_prop : Continuous (kadecAngle B)))).pow n
        |>.aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable)
    refine ae_of_all _ fun x ↦ ?_
    have hsin : ‖(Real.sin (kadecAngle B x) : ℂ)‖ ≤ 1 := by
      exact Complex.norm_real _ ▸ Real.abs_sin_le_one _
    change ‖(Real.sin (kadecAngle B x) : ℂ) ^ n * u x‖ ≤ ‖u x‖
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hsin)
  hf.toLp f

/-- The band multiplier is represented by pointwise multiplication. -/
private theorem kadecMultiplierVector_ae_eq (B : ℝ) (n : ℕ)
    (u : Lp ℂ 2 (kadecBandMeasure B)) :
    (kadecMultiplierVector B n u : ℝ → ℂ) =ᵐ[kadecBandMeasure B]
      fun x ↦ (Real.sin (kadecAngle B x) : ℂ) ^ n * u x := by
  unfold kadecMultiplierVector
  exact MemLp.coeFn_toLp _

/-- Each sine-power multiplier is a contraction. -/
private theorem norm_kadecMultiplierVector_le (B : ℝ) (n : ℕ)
    (u : Lp ℂ 2 (kadecBandMeasure B)) :
    ‖kadecMultiplierVector B n u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [kadecMultiplierVector_ae_eq B n u] with x hx
  rw [hx, norm_mul, norm_pow]
  have hsin : ‖(Real.sin (kadecAngle B x) : ℂ)‖ ≤ 1 := by
    exact Complex.norm_real _ ▸ Real.abs_sin_le_one _
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hsin)

/-- The scalar series yields the pointwise perturbation of finite synthesis. -/
private theorem hasSum_kadecSynthesis_shift {B : ℝ} (hB : 0 < B) (l : ℤ → ℝ)
    (s : Finset ℤ) (a : ℤ → ℂ) (c : ℤ → ℕ → ℂ) {x : ℝ}
    (hSeries : ∀ k ∈ s, HasSum (fun n ↦ c k n * (Real.sin (kadecAngle B x) : ℂ) ^ n)
      (Complex.exp (((kadecFrequencyShift B (l k) k * kadecAngle B x : ℝ) : ℂ) * Complex.I)
        - 1)) :
    HasSum (fun n ↦ (Real.sin (kadecAngle B x) : ℂ) ^ n *
      kadecSynthesisFun B (kadecRegularLocations B) s (fun k ↦ a k * c k n) x)
      (kadecSynthesisFun B l s a x - kadecSynthesisFun B (kadecRegularLocations B) s a x) := by
  let w (k : ℤ) (n : ℕ) :=
    (Real.sin (kadecAngle B x) : ℂ) ^ n * ((a k * c k n) * kadecRegularFunction B k x)
  let t (k : ℤ) := a k * (samplingExponential B (l k) x - kadecRegularFunction B k x)
  have ht (k : ℤ) (hk : k ∈ s) : HasSum (w k) (t k) := by
    have H := (hSeries k hk).mul_left (a k * kadecRegularFunction B k x)
    convert H using 1
    · funext n
      dsimp only [w]
      ring
    · dsimp only [t]
      rw [kadecSampling_difference hB]
      ring
  convert hasSum_sum ht using 1
  · funext n
    simp only [kadecSynthesisFun, Finset.mul_sum, w, kadecRegularFunction, kadecRegularLocations]
  · simp only [kadecSynthesisFun, ← Finset.sum_sub_distrib, t, mul_sub, kadecRegularLocations,
      kadecRegularFunction]

/-- A coefficient majorant bounds the perturbation of finite synthesis. -/
private theorem kadecSynthesis_perturbation_of_series {B : ℝ} (hB : 0 < B) (l : ℤ → ℝ)
    (d : ℕ → ℝ) (hd : ∀ n : ℕ, 0 ≤ d n) (hds : Summable d) (c : ℤ → ℕ → ℂ)
    (hc : ∀ k n, ‖c k n‖ ≤ d n)
    (hSeries : ∀ k : ℤ, ∀ t ∈ Ioo (-(π / 2)) (π / 2),
      HasSum (fun n ↦ c k n * (Real.sin t : ℂ) ^ n)
        (Complex.exp (((kadecFrequencyShift B (l k) k * t : ℝ) : ℂ) * Complex.I) - 1))
    (s : Finset ℤ) (a : ℤ → ℂ) :
    ‖kadecSynthesis B l s a - kadecSynthesis B (kadecRegularLocations B) s a‖ ≤
      (∑' n, d n) * ‖kadecSynthesis B (kadecRegularLocations B) s a‖ := by
  let e := kadecSynthesis B (kadecRegularLocations B) s a
  let f := kadecSynthesis B l s a
  let u (n : ℕ) := kadecSynthesis B (kadecRegularLocations B) s (fun k ↦ a k * c k n)
  let v (n : ℕ) := kadecMultiplierVector B n (u n)
  have hNorm (n : ℕ) : ‖v n‖ ≤ d n * ‖e‖ :=
    (norm_kadecMultiplierVector_le B n (u n)).trans
      (norm_kadecRegularSynthesis_mul_le hB s a _ (hd n) (fun k _ ↦ hc k n))
  have hs : Summable fun n ↦ ‖v n‖ :=
    (hds.mul_right ‖e‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hNorm
  have hen : (∑' n, ‖v n‖ₑ) ≠ ∞ :=
    ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr hs
  have huv (n : ℕ) : (v n : ℝ → ℂ) =ᵐ[kadecBandMeasure B]
      fun x ↦ (Real.sin (kadecAngle B x) : ℂ) ^ n *
        kadecSynthesisFun B (kadecRegularLocations B) s (fun k ↦ a k * c k n) x := by
    filter_upwards [kadecMultiplierVector_ae_eq B n (u n),
      kadecSynthesis_ae_eq_fun B (kadecRegularLocations B) s (fun k ↦ a k * c k n)] with x hx hx'
    rw [hx, hx']
  have hI : ∀ᵐ x ∂kadecBandMeasure B, x ∈ Ioo (-B) B := by
    rw [kadecBandMeasure_eq_Ioo]
    exact ae_restrict_mem measurableSet_Ioo
  have he : (∑' n, v n) = f - e := by
    apply Lp.ext
    filter_upwards [Lp.hasSum_coeFn_tsum hen, ae_all_iff.2 huv, hI, Lp.coeFn_sub f e,
      kadecSynthesis_ae_eq_fun B l s a, kadecSynthesis_ae_eq_fun B (kadecRegularLocations B) s a]
      with x hx hvx hIx hsub hf he
    have h := hasSum_kadecSynthesis_shift hB l s a c
      (fun k _ ↦ hSeries k _ (kadecAngle_mem hB hIx))
    have hpt : (fun n ↦ v n x) = fun n ↦ (Real.sin (kadecAngle B x) : ℂ) ^ n *
        kadecSynthesisFun B (kadecRegularLocations B) s (fun k ↦ a k * c k n) x :=
      funext hvx
    rw [← hpt] at h
    rw [hsub]
    dsimp only [Pi.sub_apply, f, e]
    rw [hf, he]
    exact hx.unique h
  calc
    ‖f - e‖ = ‖∑' n, v n‖ := congrArg norm he.symm
    _ ≤ ∑' n, ‖v n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n, d n * ‖e‖ := hs.tsum_le_tsum hNorm (hds.mul_right ‖e‖)
    _ = _ := tsum_mul_right

/-- A synthesis perturbation gives two-sided norm bounds. -/
private theorem kadecSynthesis_norm_bounds {B : ℝ} (l : ℤ → ℝ) (s : Finset ℤ) (a : ℤ → ℂ)
    {L : ℝ} (h : ‖kadecSynthesis B l s a - kadecSynthesis B (kadecRegularLocations B) s a‖ ≤
      L * ‖kadecSynthesis B (kadecRegularLocations B) s a‖) :
    (1 - L) * ‖kadecSynthesis B (kadecRegularLocations B) s a‖ ≤ ‖kadecSynthesis B l s a‖ ∧
      ‖kadecSynthesis B l s a‖ ≤ (1 + L) * ‖kadecSynthesis B (kadecRegularLocations B) s a‖ := by
  let e := kadecSynthesis B (kadecRegularLocations B) s a
  let f := kadecSynthesis B l s a
  have he := norm_sub_norm_le e f
  have hf := norm_sub_norm_le f e
  rw [norm_sub_rev] at he
  constructor <;> linarith

/-- The extended norm of the pointwise synthesis equals the vector norm. -/
private theorem kadecSynthesis_eLpNorm_sq {B : ℝ} (l : ℤ → ℝ) (a : ℤ →₀ ℂ) :
    (eLpNorm (l2FunctionCombination (fun k ↦ samplingExponential B (l k)) a)
      2 (kadecBandMeasure B)) ^ 2 =
        ENNReal.ofReal (‖kadecSynthesis B l a.support a‖ ^ 2) := by
  have he : (kadecSynthesis B l a.support a : ℝ → ℂ) =ᵐ[kadecBandMeasure B]
      l2FunctionCombination (fun k ↦ samplingExponential B (l k)) a :=
    kadecSynthesis_ae_eq_fun B l a.support a
  rw [← eLpNorm_congr_ae he, ← Lp.eNorm_def, ← ofReal_norm]
  exact (ENNReal.ofReal_pow (norm_nonneg _) 2).symm

/-- Coefficient energy is the squared norm of regular synthesis. -/
private theorem finiteCoefficientEnergy_eq_ofReal_kadecRegularSynthesis_norm_sq
    {B : ℝ} (hB : 0 < B) (a : ℤ →₀ ℂ) :
    finiteCoefficientEnergy a =
      ENNReal.ofReal (‖kadecSynthesis B (kadecRegularLocations B) a.support a‖ ^ 2) := by
  rw [norm_sq_kadecRegularSynthesis hB, finiteCoefficientEnergy_def, Finsupp.sum,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]

/-- A synthesis perturbation of size below one gives Riesz bounds. -/
private theorem isL2RieszSequence_kadec_of_small_perturbation {B : ℝ} (hB : 0 < B)
    (l : ℤ → ℝ) {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hPert : ∀ (s : Finset ℤ) (a : ℤ → ℂ),
      ‖kadecSynthesis B l s a - kadecSynthesis B (kadecRegularLocations B) s a‖ ≤
        L * ‖kadecSynthesis B (kadecRegularLocations B) s a‖) :
    IsL2RieszSequence (kadecBandMeasure B) (fun k ↦ samplingExponential B (l k)) := by
  have hA : 0 < (1 - L) ^ 2 := pow_pos (sub_pos.mpr hL₁) _
  have hAB : (1 - L) ^ 2 ≤ (1 + L) ^ 2 := by
    exact pow_le_pow_left₀ (sub_nonneg.mpr hL₁.le) (by linarith) _
  refine ⟨fun k ↦ memLp_samplingExponential B (l k), (1 - L) ^ 2, (1 + L) ^ 2,
    hA, hAB, fun a ↦ ?_⟩
  have h := kadecSynthesis_norm_bounds l a.support a (hPert a.support a)
  rw [kadecSynthesis_eLpNorm_sq l a,
    finiteCoefficientEnergy_eq_ofReal_kadecRegularSynthesis_norm_sq hB]
  constructor
  · rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (mul_nonneg (sub_nonneg.mpr hL₁.le) (norm_nonneg _)) h.1 2)
  · rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h.2 2)

/-- Orthogonality to the perturbed family gives a pairing bound on the regular span. -/
private theorem inner_bound_span_kadec_ortho {B : ℝ} (l : ℤ → ℝ) {L : ℝ}
    (hPert : ∀ (s : Finset ℤ) (a : ℤ → ℂ),
      ‖kadecSynthesis B l s a - kadecSynthesis B (kadecRegularLocations B) s a‖ ≤
        L * ‖kadecSynthesis B (kadecRegularLocations B) s a‖)
    {u : Lp ℂ 2 (kadecBandMeasure B)}
    (hu : ∀ k : ℤ, inner ℂ (kadecSamplingVector B (l k)) u = 0)
    {v : Lp ℂ 2 (kadecBandMeasure B)}
    (hv : v ∈ Submodule.span ℂ (range (kadecRegularVector B))) :
    ‖inner ℂ v u‖ ≤ L * ‖v‖ * ‖u‖ := by
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  let e := kadecSynthesis B (kadecRegularLocations B) a.support a
  let f := kadecSynthesis B l a.support a
  have he : e = v := ha
  have hf : inner ℂ f u = 0 := by
    simp only [f, kadecSynthesis, sum_inner, inner_smul_left, hu, mul_zero, Finset.sum_const_zero]
  have hI : inner ℂ e u = inner ℂ (e - f) u := by rw [inner_sub_left, hf, sub_zero]
  have hNorm : ‖e - f‖ ≤ L * ‖e‖ := by
    rw [norm_sub_rev]
    exact hPert a.support a
  rw [← he, hI]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))

/-- Density of the regular span and a strict bound give completeness. -/
private theorem isL2CompleteFamily_kadec_of_small_perturbation {B : ℝ} (hB : 0 < B)
    (l : ℤ → ℝ) {L : ℝ} (hL₁ : L < 1)
    (hPert : ∀ (s : Finset ℤ) (a : ℤ → ℂ),
      ‖kadecSynthesis B l s a - kadecSynthesis B (kadecRegularLocations B) s a‖ ≤
        L * ‖kadecSynthesis B (kadecRegularLocations B) s a‖) :
    IsL2CompleteFamily (kadecBandMeasure B) (fun k ↦ samplingExponential B (l k)) := by
  intro u hu
  have hm (k : ℤ) : inner ℂ (kadecSamplingVector B (l k)) u = 0 :=
    (inner_l2FamilyVectors _ (fun j ↦ memLp_samplingExponential B (l j)) k u).trans (hu k)
  let T : Set (Lp ℂ 2 (kadecBandMeasure B)) := {v | ‖inner ℂ v u‖ ≤ L * ‖v‖ * ‖u‖}
  let S := Submodule.span ℂ (range (kadecRegularVector B))
  have hT : IsClosed T := isClosed_le (by fun_prop) (by fun_prop)
  have hST : (S : Set (Lp ℂ 2 (kadecBandMeasure B))) ⊆ T := fun _ hv ↦
    inner_bound_span_kadec_ortho l hPert hm hv
  have hClosure : closure (S : Set (Lp ℂ 2 (kadecBandMeasure B))) = univ := by
    rw [← Submodule.topologicalClosure_coe, dense_span_kadecRegularVector hB]
    rfl
  have hU : u ∈ T := (closure_minimal hST hT) (hClosure.symm ▸ mem_univ u)
  have he : ‖inner ℂ u u‖ ≤ L * ‖u‖ * ‖u‖ := hU
  rw [inner_self_eq_norm_sq_to_K, norm_pow] at he
  change ‖((‖u‖ : ℝ) : ℂ)‖ ^ 2 ≤ _ at he
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at he
  by_contra hNu
  have hpos : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hNu) _
  nlinarith [mul_pos (sub_pos.mpr hL₁) hpos]

/-- The trigonometric perturbation constant is below one at the one-quarter threshold. -/
private theorem kadec_trig_constant_lt_one {b : ℝ} (hb₀ : 0 ≤ b) (hb : b < 1 / 2) :
    1 - Real.cos (b * (π / 2)) + Real.sin (b * (π / 2)) < 1 := by
  let x := b * (π / 2)
  have hp : 0 < π := Real.pi_pos
  have hx₀ : 0 ≤ x := by dsimp only [x]; positivity
  have hx : x < π / 4 := by
    have hh := mul_lt_mul_of_pos_right hb (half_pos hp)
    dsimp only [x]
    linarith
  have hSin : Real.sin x < Real.sin (π / 4) :=
    Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hx
  have hCos : Real.cos (π / 4) ≤ Real.cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi hx₀ (by linarith) hx.le
  rw [Real.sin_pi_div_four] at hSin
  rw [Real.cos_pi_div_four] at hCos
  change 1 - Real.cos x + Real.sin x < 1
  linarith


/-- Kadec's one-quarter theorem at bandwidth `B`. If `|2B λₖ - k| ≤ δ < 1/4` for all
`k`, the normalized exponentials `exp(-2πi λₖ ξ)` form a Riesz basis of `L²[-B, B]`. -/
theorem kadec_oneQuarter {B : ℝ} (hB : 0 < B) (samples : ℤ → ℝ)
    (hsamples : ∃ δ < 1 / 4, ∀ k : ℤ, |2 * B * samples k - k| ≤ δ) :
    IsL2RieszBasis (volume.restrict (Set.Icc (-B) B))
      (fun k ↦ samplingExponential B (samples k)) := by
  obtain ⟨δ, hδ, hSamples⟩ := hsamples
  have hδ₀ : 0 ≤ δ := (abs_nonneg _).trans (hSamples 0)
  let b := 2 * δ
  have hb₀ : 0 ≤ b := by dsimp only [b]; positivity
  have hb : b < 1 / 2 := by dsimp only [b]; linarith
  obtain ⟨d, c, hd₀, hds, hd, hc, hSeries⟩ := exists_hasSum_exp_mul_I_sub_one_majorized hb₀ hb.le
  let L := ∑' n, d n
  have hL₀ : 0 ≤ L := tsum_nonneg hd₀
  have hL₁ : L < 1 := hd.trans_lt (kadec_trig_constant_lt_one hb₀ hb)
  have hα (k : ℤ) : |kadecFrequencyShift B (samples k) k| ≤ b := by
    rw [kadecFrequencyShift, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hSamples k) (by norm_num)
  have hPert := kadecSynthesis_perturbation_of_series hB samples d hd₀ hds
    (fun k ↦ c (kadecFrequencyShift B (samples k) k))
    (fun k n ↦ hc _ (hα k) n) (fun k ↦ hSeries _ (hα k))
  exact ⟨isL2RieszSequence_kadec_of_small_perturbation hB samples hL₀ hL₁ hPert,
    isL2CompleteFamily_kadec_of_small_perturbation hB samples hL₁ hPert⟩

end CKMA
