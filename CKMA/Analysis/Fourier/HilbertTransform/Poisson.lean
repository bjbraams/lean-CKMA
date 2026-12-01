/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Fourier.HilbertTransform.Basic
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.MeasureTheory.Integral.MaximalFunction
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.Distributions.Cauchy
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Poisson smoothing for the Hilbert transform

The Fourier transforms of the Poisson and conjugate Poisson kernels relate their
integrals on `L²` data. A dyadic average estimate controls the Poisson integral at
Lebesgue points. Its comparison with the symmetric truncation then gives
almost-everywhere convergence for every `1 < p < ∞`.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Filter Set Metric Complex Topology FourierTransform
open scoped ENNReal NNReal FourierTransform ComplexConjugate

/-! ## Fourier transforms of the two regularizing kernels -/

private theorem coeFn_fourierInv_toLp {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2) :
    ⇑(𝓕⁻ (hf₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕⁻ f := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hf.continuous_fourierInv.locallyIntegrable
    fun φ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hf hf₂.coeFn_toLp φ

private def halfLineExp (a : ℂ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator fun ξ ↦ Complex.exp (a * ξ)

private theorem halfLineExp_integrable {a : ℂ} (ha : a.re < 0) : Integrable (halfLineExp a) :=
  (integrableOn_exp_mul_complex_Ioi ha 0).integrable_indicator measurableSet_Ioi

private theorem halfLineExp_memLp {a : ℂ} (ha : a.re < 0) : MemLp (halfLineExp a) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (halfLineExp_integrable ha).aestronglyMeasurable).2
  have he : IntegrableOn (fun ξ : ℝ ↦ Real.exp ((2 * a.re) * ξ)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine (he.integrable_indicator measurableSet_Ioi).congr (ae_of_all _ fun ξ ↦ ?_)
  by_cases h : ξ ∈ Ioi (0 : ℝ)
  · simp only [halfLineExp, indicator_of_mem h, Complex.norm_exp, ← Real.exp_nat_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Nat.cast_ofNat]
    congr 1
    ring
  · simp [halfLineExp, indicator_of_notMem h]

private theorem fourierInv_halfLineExp {a : ℂ} (ha : a.re < 0) (y : ℝ) :
    𝓕⁻ (halfLineExp a) y = -(a + (2 * Real.pi * y : ℝ) * Complex.I)⁻¹ := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul, halfLineExp]
  calc
    _ = ∫ ξ in Ioi (0 : ℝ), Complex.exp ((a + (2 * Real.pi * y : ℝ) * Complex.I) * ξ) := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      rw [← indicator_mul_right (Ioi (0 : ℝ)) (fun v ↦ cexp (↑(-2 * Real.pi * v * -y) * I))]
      congr 1
      funext v
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [integral_exp_mul_complex_Ioi (by simpa using ha)]
      simp [div_eq_mul_inv]

private theorem fourierInv_halfLineExp_neg {a : ℂ} (ha : a.re < 0) (y : ℝ) :
    𝓕⁻ (fun ξ ↦ halfLineExp a (-ξ)) y = -(a - (2 * Real.pi * y : ℝ) * Complex.I)⁻¹ := by
  change 𝓕⁻ (halfLineExp a ∘ LinearIsometryEquiv.neg ℝ) y =
    -(a - (2 * Real.pi * y : ℝ) * Complex.I)⁻¹
  rw [Real.fourierInv_comp_linearIsometry]
  change 𝓕⁻ (halfLineExp a) (-y) = _
  rw [fourierInv_halfLineExp ha]
  congr 2
  push_cast
  ring

/-- The Poisson kernel of the upper half-plane at height `r`. -/
@[expose]
def poissonKernelLine (r z : ℝ) : ℝ := r / (Real.pi * (r ^ 2 + z ^ 2))
private def conjugatePoissonKernelLine (r z : ℝ) : ℝ := z / (Real.pi * (r ^ 2 + z ^ 2))

private theorem poisson_pair_ae (r x : ℝ) (hr : 0 < r) :
    ∃ p : Lp ℂ 2 (volume : Measure ℝ),
      (p : ℝ → ℂ) =ᵐ[volume] (fun y ↦ (poissonKernelLine r (x - y) : ℂ)) ∧
      (TauCeti.rieszTransform ℂ (1 : ℝ) p : ℝ → ℂ) =ᵐ[volume]
        (fun y ↦ (conjugatePoissonKernelLine r (y - x) : ℂ)) := by
  let a := (-(2 * Real.pi * r) : ℝ) - (2 * Real.pi * x : ℝ) * Complex.I
  let b := (-(2 * Real.pi * r) : ℝ) + (2 * Real.pi * x : ℝ) * Complex.I
  have ha : a.re < 0 := by dsimp [a]; simp [Real.pi_pos, hr]
  have hb : b.re < 0 := by dsimp [b]; simp [Real.pi_pos, hr]
  let g := halfLineExp a
  let h (ξ : ℝ) := halfLineExp b (-ξ)
  have hg1 : Integrable g := halfLineExp_integrable ha
  have hh1 : Integrable h :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
      (halfLineExp_integrable hb)
  have hg : MemLp g 2 := halfLineExp_memLp ha
  have hh : MemLp h 2 := (halfLineExp_memLp hb).comp_measurePreserving
    (Measure.measurePreserving_neg (volume : Measure ℝ))
  let G := hg.toLp g
  let H := hh.toLp h
  let p := 𝓕⁻ (G + H)
  let q := 𝓕⁻ ((-Complex.I) • (G - H))
  have hR : TauCeti.rieszTransform ℂ (1 : ℝ) p = q := by
    apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
    change 𝓕 (TauCeti.rieszTransform ℂ (1 : ℝ) p) = 𝓕 q
    rw [TauCeti.fourier_rieszTransform]
    simp only [p, q, fourier_fourierInv_eq]
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ)) (G + H),
      TauCeti.coeFn_rieszSymbolLp (1 : ℝ), hg.coeFn_toLp, hh.coeFn_toLp,
      Lp.coeFn_add G H, Lp.coeFn_sub G H, Lp.coeFn_smul (-Complex.I) (G - H)]
      with ξ hprod hsym hgξ hhξ hAdd hSub hSc
    rw [hprod]
    change TauCeti.rieszSymbolLp (1 : ℝ) ξ * (G + H : Lp ℂ 2 volume) ξ = _
    rw [hsym, hAdd, hSc, Pi.smul_apply, hSub, Pi.add_apply, Pi.sub_apply]
    change TauCeti.rieszSymbol (1 : ℝ) ξ * (G ξ + H ξ) = (-Complex.I) * (G ξ - H ξ)
    rw [show G ξ = g ξ from hgξ, show H ξ = h ξ from hhξ, TauCeti.rieszSymbol_real, one_mul]
    rcases lt_trichotomy ξ 0 with hn | rfl | hp
    · simp [g, h, halfLineExp, Real.sign_of_neg hn, neg_pos.mpr hn, not_lt.mpr hn.le]
    · simp [g, h, halfLineExp]
    · simp [g, h, halfLineExp, Real.sign_of_pos hp, hp, not_lt.mpr (neg_nonpos.mpr hp.le)]
  have hA := coeFn_fourierInv_toLp hg1 hg
  have hB := coeFn_fourierInv_toLp hh1 hh
  have hEval (y : ℝ) :
      𝓕⁻ g y = (2 * (Real.pi : ℂ) * ((r : ℂ) - (y - x : ℝ) * Complex.I))⁻¹ ∧
      𝓕⁻ h y = (2 * (Real.pi : ℂ) * ((r : ℂ) + (y - x : ℝ) * Complex.I))⁻¹ := by
    constructor
    · rw [show g = halfLineExp a from rfl, fourierInv_halfLineExp ha, ← inv_neg]
      congr 1
      dsimp [a]
      push_cast
      ring
    · change 𝓕⁻ (fun ξ ↦ halfLineExp b (-ξ)) y = _
      rw [fourierInv_halfLineExp_neg hb, ← inv_neg]
      congr 1
      dsimp [b]
      push_cast
      ring
  have hCalc (y : ℝ) :
      𝓕⁻ g y + 𝓕⁻ h y = (poissonKernelLine r (x - y) : ℂ) ∧
      (-Complex.I) * (𝓕⁻ g y - 𝓕⁻ h y) = (conjugatePoissonKernelLine r (y - x) : ℂ) := by
    obtain ⟨hg', hh'⟩ := hEval y
    rw [hg', hh']
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hm : (r : ℂ) - (y - x : ℝ) * Complex.I ≠ 0 := by
      intro hz
      have := congrArg Complex.re hz
      simp [hr.ne'] at this
    have hp : (r : ℂ) + (y - x : ℝ) * Complex.I ≠ 0 := by
      intro hz
      have := congrArg Complex.re hz
      simp [hr.ne'] at this
    have hs (z : ℝ) : (r : ℂ) ^ 2 + (z : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : r ^ 2 + z ^ 2 ≠ 0)
    have hx : (x - y : ℝ) ^ 2 = (y - x : ℝ) ^ 2 := by ring
    let z : ℂ := (y - x : ℝ)
    change (r : ℂ) - z * I ≠ 0 at hm
    change (r : ℂ) + z * I ≠ 0 at hp
    have hD : (r : ℂ) ^ 2 + z ^ 2 ≠ 0 := hs (y - x)
    have hprod : ((r : ℂ) - z * I) * ((r : ℂ) + z * I) = (r : ℂ) ^ 2 + z ^ 2 := by
      linear_combination -z ^ 2 * Complex.I_sq
    have e₁ : (2 * (Real.pi : ℂ) * ((r : ℂ) - z * I))⁻¹ =
        ((r : ℂ) + z * I) / (2 * (Real.pi : ℂ) * ((r : ℂ) ^ 2 + z ^ 2)) := by
      rw [← hprod]
      field_simp [hπ, hm, hp]
    have e₂ : (2 * (Real.pi : ℂ) * ((r : ℂ) + z * I))⁻¹ =
        ((r : ℂ) - z * I) / (2 * (Real.pi : ℂ) * ((r : ℂ) ^ 2 + z ^ 2)) := by
      rw [← hprod]
      field_simp [hπ, hm, hp]
    change (2 * (Real.pi : ℂ) * ((r : ℂ) - z * I))⁻¹ +
      (2 * (Real.pi : ℂ) * ((r : ℂ) + z * I))⁻¹ = _ ∧
        (-I) * ((2 * (Real.pi : ℂ) * ((r : ℂ) - z * I))⁻¹ -
          (2 * (Real.pi : ℂ) * ((r : ℂ) + z * I))⁻¹) = _
    rw [e₁, e₂]
    constructor
    · simp only [poissonKernelLine, hx, ofReal_div, ofReal_mul, ofReal_add, ofReal_pow]
      change _ = (r : ℂ) / ((Real.pi : ℂ) * ((r : ℂ) ^ 2 + z ^ 2))
      rw [← add_div]
      field_simp
      ring
    · simp only [conjugatePoissonKernelLine, ofReal_div, ofReal_mul, ofReal_add, ofReal_pow]
      change _ = z / ((Real.pi : ℂ) * ((r : ℂ) ^ 2 + z ^ 2))
      rw [← sub_div, ← mul_div_assoc]
      field_simp
      linear_combination -2 * z * I_sq
  refine ⟨p, ?_, ?_⟩
  · rw [show p = 𝓕⁻ G + 𝓕⁻ H by simp [p]]
    filter_upwards [Lp.coeFn_add (𝓕⁻ G) (𝓕⁻ H), hA, hB] with y hy hAy hBy
    rw [hy, Pi.add_apply, hAy, hBy, (hCalc y).1]
  · rw [hR, show q = (-Complex.I) • (𝓕⁻ G - 𝓕⁻ H) by
      simp [q, sub_eq_add_neg, fourierInv_add, fourierInv_neg]]
    filter_upwards [Lp.coeFn_smul (-Complex.I) (𝓕⁻ G - 𝓕⁻ H),
      Lp.coeFn_sub (𝓕⁻ G) (𝓕⁻ H), hA, hB] with y hSc hy hAy hBy
    rw [hSc, Pi.smul_apply, hy, Pi.sub_apply, hAy, hBy, smul_eq_mul, (hCalc y).2]

/-- The Poisson kernel is nonnegative at nonnegative height. -/
theorem poissonKernelLine_nonneg {r : ℝ} (hr : 0 ≤ r) (z : ℝ) :
    0 ≤ poissonKernelLine r z := by
  unfold poissonKernelLine
  positivity

private theorem poissonKernelLine_eq_cauchy {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) :
    poissonKernelLine r (x - y) = ProbabilityTheory.cauchyPDFReal x (⟨r, hr⟩ : ℝ≥0) y := by
  calc
    _ = Real.pi⁻¹ * r * ((y - x) ^ 2 + r ^ 2)⁻¹ := by
      rw [poissonKernelLine, show (x - y) ^ 2 = (y - x) ^ 2 by ring, add_comm (r ^ 2),
        div_eq_mul_inv, mul_inv]
      ring
    _ = _ := (ProbabilityTheory.cauchyPDFReal_def x (⟨r, hr⟩ : ℝ≥0) y).symm

/-- A translate of the Poisson kernel at positive height belongs to `L²`. -/
theorem poissonKernelLine_memLp {r : ℝ} (hr : 0 < r) (x : ℝ) :
    MemLp (fun y ↦ poissonKernelLine r (x - y)) 2 := by
  obtain ⟨p, hp, _⟩ := poisson_pair_ae r x hr
  have h := ((memLp_congr_ae hp).mp (Lp.memLp p)).norm
  refine (memLp_congr_ae (ae_of_all _ fun y ↦ ?_)).mp h
  exact Complex.norm_of_nonneg (poissonKernelLine_nonneg hr.le _)

private theorem poissonKernelLine_integrable {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    Integrable (fun y ↦ poissonKernelLine r (x - y)) := by
  simpa only [poissonKernelLine_eq_cauchy hr] using
    (ProbabilityTheory.integrable_cauchyPDFReal (γ := ⟨r, hr⟩) x)

private theorem measurable_poissonKernelLine (r : ℝ) : Measurable (poissonKernelLine r) :=
  measurable_const.div
    (measurable_const.mul (measurable_const.add (measurable_id.pow_const 2)))

private theorem measurable_conjugatePoissonKernelLine (r : ℝ) :
    Measurable (conjugatePoissonKernelLine r) :=
  measurable_id.div (measurable_const.mul (measurable_const.add (measurable_id.pow_const 2)))

private theorem memLp_of_norm_le_inv_one_add_norm {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g volume) {q : ℝ≥0∞} (hq : 1 < q) (hqt : q ≠ ∞)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ z, ‖g z‖ ≤ C / (1 + ‖z‖)) : MemLp g q := by
  have hqR : 1 < q.toReal := by
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqt).mpr hq
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  apply (integrable_norm_rpow_iff hg hq0 hqt).mp
  have hn : (Module.finrank ℝ ℝ : ℝ) < q.toReal := by simpa using hqR
  refine ((integrable_one_add_norm (μ := volume) hn).const_mul (C ^ q.toReal)).mono'
    ((Real.continuous_rpow_const ENNReal.toReal_nonneg).comp_aestronglyMeasurable hg.norm)
      (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have he : (C / (1 + ‖z‖)) ^ q.toReal =
      C ^ q.toReal * (1 + ‖z‖) ^ (-q.toReal) := by
    rw [Real.div_rpow hC (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]
  rw [← he]
  exact Real.rpow_le_rpow (norm_nonneg _) (h z) ENNReal.toReal_nonneg

private theorem poissonKernels_memLp {r : ℝ} (hr : 0 < r) (x : ℝ)
    {q : ℝ≥0∞} (hq : 1 < q) (hqt : q ≠ ∞) :
    MemLp (fun y ↦ (poissonKernelLine r (x - y) : ℂ)) q ∧
      MemLp (fun y ↦ (conjugatePoissonKernelLine r (x - y) : ℂ)) q := by
  let C := 2 * (1 + r⁻¹) / Real.pi
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h (z m : ℝ) (hm : 0 ≤ m) (hm' : m ≤ r + |z|) :
      m / (Real.pi * (r ^ 2 + z ^ 2)) ≤ C / (1 + ‖z‖) := by
    have hπ := Real.pi_pos
    have hR : 1 + |z| ≤ (1 + r⁻¹) * (r + |z|) := by
      have hh : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
      nlinarith [mul_nonneg (inv_nonneg.mpr hr.le) (abs_nonneg z)]
    have hS : (r + |z|) ^ 2 ≤ 2 * (r ^ 2 + z ^ 2) := by
      nlinarith [sq_abs z, sq_nonneg (r - |z|)]
    have hprod := mul_le_mul hm' hR (by positivity) (by positivity : 0 ≤ r + |z|)
    rw [Real.norm_eq_abs, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      m * (1 + |z|) ≤ (r + |z|) * ((1 + r⁻¹) * (r + |z|)) := hprod
      _ = (1 + r⁻¹) * (r + |z|) ^ 2 := by ring
      _ ≤ (1 + r⁻¹) * (2 * (r ^ 2 + z ^ 2)) := by gcongr
      _ = C * (Real.pi * (r ^ 2 + z ^ 2)) := by
        dsimp only [C]
        field_simp
  have hP : MemLp (fun z ↦ (poissonKernelLine r z : ℂ)) q := by
    apply memLp_of_norm_le_inv_one_add_norm
      ((Complex.continuous_ofReal.measurable.comp
        (measurable_poissonKernelLine r)).aestronglyMeasurable) hq hqt hC
    intro z
    change ‖(poissonKernelLine r z : ℂ)‖ ≤ _
    rw [Complex.norm_of_nonneg (poissonKernelLine_nonneg hr.le _)]
    exact h z r hr.le (le_add_of_nonneg_right (abs_nonneg _))
  have hQ : MemLp (fun z ↦ (conjugatePoissonKernelLine r z : ℂ)) q := by
    apply memLp_of_norm_le_inv_one_add_norm
      ((Complex.continuous_ofReal.measurable.comp
        (measurable_conjugatePoissonKernelLine r)).aestronglyMeasurable) hq hqt hC
    intro z
    change ‖(conjugatePoissonKernelLine r z : ℂ)‖ ≤ _
    have hD : 0 ≤ Real.pi * (r ^ 2 + z ^ 2) := by positivity
    rw [Complex.norm_real, Real.norm_eq_abs, conjugatePoissonKernelLine, abs_div,
      abs_of_nonneg hD]
    exact h z |z| (abs_nonneg _) (le_add_of_nonneg_left hr.le)
  exact ⟨hP.comp_measurePreserving (volume.measurePreserving_sub_left x),
    hQ.comp_measurePreserving (volume.measurePreserving_sub_left x)⟩

private theorem poissonKernelLine_mul_norm_sub_integrable {p q : ℝ≥0∞}
    [q.HolderConjugate p] {f : ℝ → ℂ} (hf : MemLp f p)
    (x : ℝ) {r : ℝ} (hr : 0 < r) (hP : MemLp (fun y ↦ poissonKernelLine r (x - y)) q) :
    Integrable (fun y ↦ poissonKernelLine r (x - y) * ‖f y - f x‖) := by
  have hL1 := poissonKernelLine_integrable hr.le x
  refine ((hP.integrable_mul hf.norm).add (hL1.mul_const ‖f x‖)).mono'
    ((hP.aestronglyMeasurable).mul (hf.aestronglyMeasurable.sub aestronglyMeasurable_const).norm) ?_
  refine ae_of_all _ fun y ↦ ?_
  dsimp only [Pi.mul_apply, Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (poissonKernelLine_nonneg hr.le _) (norm_nonneg _)),
    ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (poissonKernelLine_nonneg hr.le _)

/-! ## Poisson smoothing at Lebesgue points -/

private theorem setAverage_norm_sub_tendsto_and_bounded {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℝ → ℂ} (hf : MemLp f p) :
    ∀ᵐ x ∂volume,
      Tendsto (fun r : ℝ ↦ ⨍ y in ball x r, ‖f y - f x‖ ∂volume)
        (𝓝[>] 0) (𝓝 0) ∧
      ∃ M : ℝ, ∀ r > 0, (⨍ y in ball x r, ‖f y - f x‖ ∂volume) ≤ M := by
  have hloc : LocallyIntegrable f volume := hf.locallyIntegrable hp
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hloc 1,
    TauCeti.ae_maximalFunction_lt_top_of_eLpNorm_ne_top volume f hf.eLpNorm_ne_top hp]
    with x hDiff hMax
  constructor
  · have hEventually : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    have hc := hDiff (fun _ : ℝ ↦ x) id tendsto_id <|
      hEventually.mono fun r hr ↦ mem_closedBall_self (by simpa using hr.le)
    refine hc.congr' (hEventually.mono fun r hr ↦ ?_)
    change (⨍ y in closedBall x r, ‖f y - f x‖ ∂volume) =
      (⨍ y in ball x r, ‖f y - f x‖ ∂volume)
    simp only [setAverage_eq', Measure.restrict_congr_set
      (volume.addHaar_closedBall_ae_eq_ball_of_ne_zero x r hr.ne')]
  · refine ⟨(TauCeti.maximalFunction volume f x).toReal + ‖f x‖, ?_⟩
    intro r hr
    have hi : IntegrableOn f (ball x r) volume :=
      (hloc.integrableOn_isCompact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
    have hConst : IntegrableOn (fun _ : ℝ ↦ ‖f x‖) (ball x r) volume :=
      integrableOn_const (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top) (by simp)
    have hM := TauCeti.setLAverage_le_maximalFunction volume f x hr
    have hB : (⨍ y in ball x r, ‖f y‖ ∂volume) ≤
        (TauCeti.maximalFunction volume f x).toReal := by
      have h := ENNReal.toReal_mono hMax.ne hM
      have h0 : 0 ≤ (⨍ y in ball x r, ‖f y‖ ∂volume) := by
        rw [setAverage_eq, smul_eq_mul]
        positivity
      rw [← ENNReal.toReal_ofReal h0, ofReal_setAverage hi.norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
      simpa only [ofReal_norm, setLAverage_eq] using h
    have hc : (⨍ y in ball x r, ‖f y‖ + ‖f x‖ ∂volume) =
        (⨍ y in ball x r, ‖f y‖ ∂volume) + ‖f x‖ := by
      change (⨍ y in ball x r, (((fun z : ℝ ↦ ‖f z‖) + fun _ : ℝ ↦ ‖f x‖) : ℝ → ℝ) y ∂volume) = _
      have hVol0 : volume (ball x r) ≠ 0 := by
        rw [Real.volume_ball]
        exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      rw [setAverage_add hi.norm hConst, setAverage_const hVol0 measure_ball_lt_top.ne]
    calc
      _ ≤ (⨍ y in ball x r, ‖f y‖ + ‖f x‖ ∂volume) := by
        rw [setAverage_eq, setAverage_eq]
        have hfc : IntegrableOn (fun _ : ℝ ↦ f x) (ball x r) volume :=
          integrableOn_const measure_ball_lt_top.ne (by simp)
        exact mul_le_mul_of_nonneg_left
          (integral_mono_ae (hi.sub hfc).norm (hi.norm.add hConst)
            (ae_of_all _ fun _ ↦ norm_sub_le _ _)) (by positivity)
      _ ≤ _ := by rw [hc]; gcongr

private def poissonBallWeight (n : ℕ) : ℝ := (8 / Real.pi) * (1 / 2 : ℝ) ^ n

private theorem poissonBallWeight_nonneg (n : ℕ) : 0 ≤ poissonBallWeight n := by
  unfold poissonBallWeight
  positivity

private theorem summable_poissonBallWeight : Summable poissonBallWeight :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private theorem integral_poisson_le_tsum_average {g : ℝ → ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hLoc : LocallyIntegrable g volume) {r : ℝ} (hr : 0 < r) (x : ℝ)
    (hg : Integrable (fun y ↦ poissonKernelLine r (x - y) * g y))
    {M : ℝ} (hb : ∀ s > 0, (⨍ y in ball x s, g y ∂volume) ≤ M) :
    (∫ y, poissonKernelLine r (x - y) * g y) ≤
      ∑' n : ℕ, poissonBallWeight n * (⨍ y in ball x ((2 : ℝ) ^ n * r), g y ∂volume) := by
  let A (s : ℝ) := ⨍ y in ball x s, g y ∂volume
  have hA (s : ℝ) : 0 ≤ A s := by
    dsimp only [A]
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (by positivity) (integral_nonneg hg0)
  have hc := poissonBallWeight_nonneg
  have hcSum := summable_poissonBallWeight
  let B (n : ℕ) := ball x ((2 : ℝ) ^ n * r)
  have hCov : ⋃ n : ℕ, B n = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (dist y x / r) (by norm_num : (1 : ℝ) < 2)
    exact mem_iUnion.mpr ⟨n, (div_lt_iff₀ hr).mp hn⟩
  let D := disjointed B
  have hDCov : ⋃ n : ℕ, D n = univ := iUnion_disjointed.trans hCov
  have hDSub (n : ℕ) : D n ⊆ B n := disjointed_subset B n
  have hDm (n : ℕ) : MeasurableSet (D n) := by
    exact MeasurableSet.disjointed (fun _ ↦ measurableSet_ball) n
  have hK (n : ℕ) {y : ℝ} (hy : y ∈ D n) :
      poissonKernelLine r (x - y) ≤ poissonBallWeight n / (2 * ((2 : ℝ) ^ n * r)) := by
    have hπ := Real.pi_pos
    cases n with
    | zero =>
      dsimp [poissonBallWeight, poissonKernelLine]
      simp only [pow_zero, one_mul, mul_one]
      have hCancel : 8 / Real.pi / (2 * r) = 4 / (Real.pi * r) := by
        field_simp
        ring
      rw [hCancel, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hπ.le (sq_nonneg (x - y)),
        mul_nonneg hπ.le (sq_nonneg r)]
    | succ n =>
      have hy' : y ∉ B n := by
        change y ∈ disjointed B n.succ at hy
        rw [disjointed_eq_inter_compl] at hy
        exact mem_iInter.mp (mem_iInter.mp hy.2 n) (Nat.lt_succ_self n)
      have hdist : (2 : ℝ) ^ n * r ≤ |x - y| := by
        simpa [B, mem_ball, Real.dist_eq, abs_sub_comm] using hy'
      have hSq : ((2 : ℝ) ^ n * r) ^ 2 ≤ (x - y) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hdist 2
      have hCoef : poissonBallWeight n.succ / (2 * ((2 : ℝ) ^ n.succ * r)) =
          1 / (Real.pi * ((2 : ℝ) ^ n) ^ 2 * r) := by
        simp only [poissonBallWeight, pow_succ, one_div, inv_pow]
        field_simp
        ring
      rw [hCoef, poissonKernelLine, div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod := mul_le_mul_of_nonneg_left hSq hπ.le
      nlinarith [mul_nonneg hπ.le (sq_nonneg r)]
  let w (y : ℝ) := poissonKernelLine r (x - y) * g y
  have hsmall (n : ℕ) :
      (∫ y in D n, w y) ≤ poissonBallWeight n * A ((2 : ℝ) ^ n * r) := by
    let C := poissonBallWeight n / (2 * ((2 : ℝ) ^ n * r))
    have hi : IntegrableOn g (B n) := (hLoc.integrableOn_isCompact
      (isCompact_closedBall x ((2 : ℝ) ^ n * r))).mono_set ball_subset_closedBall
    calc
      _ ≤ ∫ y in D n, C * g y := by
        apply setIntegral_mono_on hg.integrableOn ((hi.mono_set (hDSub n)).const_mul _) (hDm n)
        intro y hy
        exact mul_le_mul_of_nonneg_right (hK n hy) (hg0 y)
      _ ≤ ∫ y in B n, C * g y :=
        setIntegral_mono_set (hi.const_mul _) (ae_of_all _ fun y ↦ by
          exact mul_nonneg (div_nonneg (hc n) (by positivity)) (hg0 y)) <|
            ae_of_all _ (hDSub n)
      _ = _ := by
        dsimp only [A, B]
        rw [integral_const_mul, setAverage_eq, Real.volume_real_ball (by positivity)]
        simp [C, div_eq_mul_inv, mul_assoc]
  have hSg : HasSum (fun n ↦ ∫ y in D n, w y) (∫ y, w y) := by
    simpa only [hDCov, Measure.restrict_univ] using
      hasSum_integral_iUnion hDm (disjoint_disjointed B) (hg.integrableOn (s := ⋃ n, D n))
  have hSb : Summable (fun n : ℕ ↦ poissonBallWeight n * A ((2 : ℝ) ^ n * r)) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hc n) (hA _))
      (fun n ↦ mul_le_mul_of_nonneg_left (hb _ (mul_pos (by positivity) hr)) (hc n))
      (hcSum.mul_right M)
  exact hSg.tsum_eq ▸ hSg.summable.tsum_le_tsum hsmall hSb

private theorem poissonKernelLine_norm_sub_tendsto {p q : ℝ≥0∞} [q.HolderConjugate p]
    (hp : 1 ≤ p) {f : ℝ → ℂ} (hf : MemLp f p) {x : ℝ}
    (hP : ∀ r > 0, MemLp (fun y ↦ poissonKernelLine r (x - y)) q)
    (h0 : Tendsto (fun r : ℝ ↦ ⨍ y in ball x r, ‖f y - f x‖ ∂volume) (𝓝[>] 0) (𝓝 0))
    {M : ℝ}
    (hb : ∀ r > 0, (⨍ y in ball x r, ‖f y - f x‖ ∂volume) ≤ M) :
    Tendsto (fun r : ℝ ↦ ∫ y, poissonKernelLine r (x - y) * ‖f y - f x‖)
      (𝓝[>] 0) (𝓝 0) := by
  let A (r : ℝ) := ⨍ y in ball x r, ‖f y - f x‖ ∂volume
  have hA (r : ℝ) : 0 ≤ A r := by
    dsimp only [A]
    rw [setAverage_eq, smul_eq_mul]
    positivity
  have hc := poissonBallWeight_nonneg
  have hcSum := summable_poissonBallWeight
  have hsum : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, poissonBallWeight n * A ((2 : ℝ) ^ n * r))
      (𝓝[>] 0) (𝓝 0) := by
    have hh := tendsto_tsum_of_dominated_convergence
      («𝓕» := 𝓝[>] (0 : ℝ)) (f := fun r n ↦ poissonBallWeight n * A ((2 : ℝ) ^ n * r))
      (g := fun _ ↦ (0 : ℝ)) (hcSum.mul_right M) ?_ ?_
    · simpa only [tsum_zero] using hh
    · intro n
      have hm : Tendsto (fun r : ℝ ↦ (2 : ℝ) ^ n * r) (𝓝[>] 0) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        have hId : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
          tendsto_id'.mpr nhdsWithin_le_nhds
        have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
        exact ⟨by simpa using hId.const_mul ((2 : ℝ) ^ n),
          hpos.mono fun r hr ↦ show (2 : ℝ) ^ n * r ∈ Ioi 0 from
            mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) n) hr⟩
      simpa using (h0.comp hm).const_mul (poissonBallWeight n)
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr n
      change 0 < r at hr
      rw [Real.norm_of_nonneg (mul_nonneg (hc n) (hA _))]
      exact mul_le_mul_of_nonneg_left (hb _ (mul_pos (by positivity) hr)) (hc n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
    exact integral_nonneg fun y ↦ mul_nonneg (poissonKernelLine_nonneg hr.le _) (norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
    change 0 < r at hr
    have hLoc : LocallyIntegrable (fun y ↦ ‖f y - f x‖) volume :=
      fun y ↦ (((hf.locallyIntegrable hp).sub (locallyIntegrable_const (f x))) y).norm
    exact integral_poisson_le_tsum_average (fun _ ↦ norm_nonneg _) hLoc hr x
      (poissonKernelLine_mul_norm_sub_integrable hf x hr (hP r hr)) hb

private theorem conjugatePoissonKernelLine_neg (r z : ℝ) :
    conjugatePoissonKernelLine r (-z) = -conjugatePoissonKernelLine r z := by
  simp [conjugatePoissonKernelLine, neg_div]

private theorem integral_poissonKernelLine {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∫ y, poissonKernelLine r (x - y) = 1 := by
  have hh : (⟨r, hr.le⟩ : ℝ≥0) ≠ 0 := by
    exact fun h ↦ hr.ne' (congrArg Subtype.val h)
  simpa only [poissonKernelLine_eq_cauchy hr.le] using
    ProbabilityTheory.integral_cauchyPDFReal_eq_one x hh

private theorem poissonIntegral_converges {p q : ℝ≥0∞} [q.HolderConjugate p]
    {f : ℝ → ℂ} (hf : MemLp f p) {x : ℝ}
    (hP : ∀ r > 0, MemLp (fun y ↦ (poissonKernelLine r (x - y) : ℂ)) q)
    (h : Tendsto (fun r : ℝ ↦ ∫ y, poissonKernelLine r (x - y) * ‖f y - f x‖)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ ∫ y, (poissonKernelLine r (x - y) : ℂ) * f y)
      (𝓝[>] 0) (𝓝 (f x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact .of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
    have hPi : Integrable (fun y ↦ (poissonKernelLine r (x - y) : ℂ)) :=
      (poissonKernelLine_integrable hr.le x).ofReal
    have hm : (∫ y, (poissonKernelLine r (x - y) : ℂ) * f x) = f x := by
      rw [integral_mul_const, integral_complex_ofReal, integral_poissonKernelLine hr x, ofReal_one,
        one_mul]
    have hproduct : Integrable (fun y ↦ (poissonKernelLine r (x - y) : ℂ) * f y) :=
      (hP r hr).integrable_mul hf
    have heq : (∫ y, (poissonKernelLine r (x - y) : ℂ) * f y) - f x =
        ∫ y, (poissonKernelLine r (x - y) : ℂ) * f y -
          (poissonKernelLine r (x - y) : ℂ) * f x := by
      rw [integral_sub hproduct (hPi.mul_const _), hm]
    rw [heq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1
    funext y
    rw [← mul_sub, norm_mul, Complex.norm_of_nonneg (poissonKernelLine_nonneg hr.le _)]

private theorem poissonIntegral_rieszTransform {r : ℝ} (hr : 0 < r) (x : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ y, (poissonKernelLine r (x - y) : ℂ) * TauCeti.rieszTransform ℂ (1 : ℝ) f y) =
      ∫ y, (conjugatePoissonKernelLine r (x - y) : ℂ) * f y := by
  let T := TauCeti.rieszTransform ℂ (1 : ℝ)
  obtain ⟨p, hp, hTp⟩ := poisson_pair_ae r x hr
  have hAdj : ContinuousLinearMap.adjoint T = -T := TauCeti.adjoint_rieszTransform 1
  have hinner := (ContinuousLinearMap.adjoint_inner_right T.adjoint p f).symm
  rw [ContinuousLinearMap.adjoint_adjoint, hAdj, neg_apply] at hinner
  calc
    _ = inner ℂ p (T f) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hp] with y hy
      rw [RCLike.inner_apply, hy]
      simp [T, mul_comm]
    _ = inner ℂ (-(T p)) f := hinner.symm
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_neg (T p), hTp] with y hN hy
      rw [RCLike.inner_apply, hN, Pi.neg_apply]
      change f y * starRingEnd ℂ (-TauCeti.rieszTransform ℂ (1 : ℝ) p y) = _
      rw [hy, map_neg, Complex.conj_ofReal, ← ofReal_neg,
        ← conjugatePoissonKernelLine_neg, neg_sub, mul_comm]

/-! ## Comparison with the symmetric truncation -/

private def hardHilbertKernel (r z : ℝ) : ℝ :=
  if r < |z| then (Real.pi * z)⁻¹ else 0

private def hilbertKernelDifference (r z : ℝ) : ℝ :=
  hardHilbertKernel r z - conjugatePoissonKernelLine r z

private theorem hilbertKernelDifference_neg (r z : ℝ) :
    hilbertKernelDifference r (-z) = -hilbertKernelDifference r z := by
  simp only [hilbertKernelDifference, conjugatePoissonKernelLine_neg, neg_sub]
  have h : hardHilbertKernel r (-z) = -hardHilbertKernel r z := by
    unfold hardHilbertKernel
    simp only [abs_neg, mul_neg, inv_neg]
    split_ifs <;> simp
  rw [h]
  ring

private theorem abs_hilbertKernelDifference_le {r : ℝ} (hr : 0 < r) (z : ℝ) :
    |hilbertKernelDifference r z| ≤ poissonKernelLine r z := by
  have hπ := Real.pi_pos
  have hD : 0 < Real.pi * (r ^ 2 + z ^ 2) := by positivity
  by_cases hz : r < |z|
  · have hz' : z ≠ 0 := by exact abs_pos.mp (hr.trans hz)
    have hE : (Real.pi * z)⁻¹ - z / (Real.pi * (r ^ 2 + z ^ 2)) =
        (r ^ 2 / z) / (Real.pi * (r ^ 2 + z ^ 2)) := by
      field_simp [hz', hπ.ne', hD.ne']
      ring
    rw [hilbertKernelDifference, hardHilbertKernel, ite_eq_left hz, conjugatePoissonKernelLine, hE,
      abs_div, abs_of_pos hD, abs_div, abs_of_nonneg (sq_nonneg r), poissonKernelLine]
    gcongr
    exact (div_le_iff₀ (hr.trans hz)).mpr (by nlinarith)
  · rw [hilbertKernelDifference, hardHilbertKernel, ite_eq_right hz, zero_sub, abs_neg,
      conjugatePoissonKernelLine, abs_div, abs_of_pos hD, poissonKernelLine]
    gcongr
    exact le_of_not_gt hz

private theorem measurable_hilbertKernelDifference (r : ℝ) :
    Measurable (hilbertKernelDifference r) := by
  unfold hilbertKernelDifference hardHilbertKernel conjugatePoissonKernelLine
  apply Measurable.sub
  · exact Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      (measurable_const.mul measurable_id).inv measurable_const
  · exact measurable_id.div
      (measurable_const.mul (measurable_const.add (measurable_id.pow_const 2)))

private theorem truncated_sub_poisson_le {p q : ℝ≥0∞} [q.HolderConjugate p]
    {r : ℝ} (hr : 0 < r) (x : ℝ) {f : ℝ → ℂ} (hf : MemLp f p)
    (hPr : MemLp (fun y ↦ poissonKernelLine r (x - y)) q)
    (hQ : MemLp (fun y ↦ (conjugatePoissonKernelLine r (x - y) : ℂ)) q) :
    ‖truncatedHilbertTransform r f x -
      ∫ y, (conjugatePoissonKernelLine r (x - y) : ℂ) * f y‖ ≤
      ∫ y, poissonKernelLine r (x - y) * ‖f y - f x‖ := by
  let E (y : ℝ) := hilbertKernelDifference r (x - y)
  have hMeas : Measurable E := (measurable_hilbertKernelDifference r).comp (by fun_prop)
  have hP : Integrable (fun y ↦ poissonKernelLine r (x - y)) := by
    simpa only [poissonKernelLine_eq_cauchy hr.le] using
      (ProbabilityTheory.integrable_cauchyPDFReal (γ := ⟨r, hr.le⟩) x)
  have hE : Integrable E := hP.mono' hMeas.aestronglyMeasurable <|
    ae_of_all _ fun y ↦ abs_hilbertKernelDifference_le hr (x - y)
  have hE0 : ∫ y, E y = 0 := by
    have hNeg (y : ℝ) : hilbertKernelDifference r (-y) = -hilbertKernelDifference r y :=
      hilbertKernelDifference_neg r y
    have hx : (∫ y, E y) = ∫ y, hilbertKernelDifference r y := by
      have h := integral_sub_right_eq_self (μ := volume)
        (fun y ↦ hilbertKernelDifference r (-y)) x
      simp only [neg_sub] at h
      change ∫ y, hilbertKernelDifference r (x - y) = _
      rw [h, integral_neg_eq_self]
    have h := integral_neg_eq_self (hilbertKernelDifference r) (volume : Measure ℝ)
    simp_rw [hNeg, integral_neg] at h
    linarith
  have hQF : Integrable (fun y ↦ (conjugatePoissonKernelLine r (x - y) : ℂ) * f y) :=
    hQ.integrable_mul hf
  have hPF := poissonKernelLine_mul_norm_sub_integrable hf x hr hPr
  have hDiffInt : Integrable (fun y ↦ (E y : ℂ) * (f y - f x)) :=
    hPF.mono' ((Complex.continuous_ofReal.measurable.comp hMeas).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.sub aestronglyMeasurable_const)) <|
        ae_of_all _ fun y ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (abs_hilbertKernelDifference_le hr _) (norm_nonneg _)
  have hEf : Integrable (fun y ↦ (E y : ℂ) * f y) := by
    refine (hDiffInt.add (hE.ofReal.mul_const (f x))).congr (ae_of_all _ fun y ↦ ?_)
    dsimp
    ring
  have hH : Integrable (fun y ↦ (hardHilbertKernel r (x - y) : ℂ) * f y) := by
    refine (hEf.add hQF).congr (ae_of_all _ fun y ↦ ?_)
    dsimp [E, hilbertKernelDifference]
    push_cast
    ring
  have htr : truncatedHilbertTransform r f x =
      ∫ y, (hardHilbertKernel r (x - y) : ℂ) * f y := by
    rw [truncatedHilbertTransform_def, ← integral_const_mul, ← integral_indicator]
    · apply integral_congr_ae
      refine ae_of_all _ fun y ↦ ?_
      by_cases hy : y ∈ {y : ℝ | r < |x - y|}
      · rw [indicator_of_mem hy]
        change r < |x - y| at hy
        change (Real.pi : ℂ)⁻¹ * (f y / ((x : ℂ) - y)) =
          (hardHilbertKernel r (x - y) : ℂ) * f y
        unfold hardHilbertKernel
        rw [ite_eq_left hy, ofReal_inv, ofReal_mul, ofReal_sub]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      · rw [indicator_of_notMem hy]
        change ¬r < |x - y| at hy
        change (0 : ℂ) = (hardHilbertKernel r (x - y) : ℂ) * f y
        simp [hardHilbertKernel, hy]
    · exact measurableSet_lt measurable_const (by fun_prop)
  rw [htr, ← integral_sub hH hQF]
  have heq : (∫ y, (hardHilbertKernel r (x - y) : ℂ) * f y -
        (conjugatePoissonKernelLine r (x - y) : ℂ) * f y) =
      ∫ y, (E y : ℂ) * (f y - f x) := by
    have hsplit : (∫ y, (E y : ℂ) * (f y - f x)) = ∫ y, (E y : ℂ) * f y := by
      simp_rw [mul_sub]
      have hint : Integrable (fun y ↦ (E y : ℂ) * f x) := hE.ofReal.mul_const _
      rw [integral_sub hEf hint, integral_mul_const, integral_complex_ofReal, hE0]
      simp
    rw [hsplit]
    apply integral_congr_ae
    refine ae_of_all _ fun y ↦ ?_
    simp only [E, hilbertKernelDifference, ofReal_sub, sub_mul]
  rw [heq]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hDiffInt.norm hPF ?_)
  refine ae_of_all _ fun y ↦ ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_hilbertKernelDifference_le hr _) (norm_nonneg _)

private theorem ae_tendsto_truncatedHilbertTransform_of_poissonIntegral_eq
    {p q : ℝ≥0∞} [q.HolderConjugate p] (hp : 1 ≤ p) (hq : 1 < q) (hqt : q ≠ ∞)
    {f g : ℝ → ℂ} (hf : MemLp f p) (hg : MemLp g p)
    (heq : ∀ r > 0, ∀ x : ℝ, (∫ y, (poissonKernelLine r (x - y) : ℂ) * g y) =
      ∫ y, (conjugatePoissonKernelLine r (x - y) : ℂ) * f y) :
    ∀ᵐ x ∂volume, Tendsto (fun r ↦ truncatedHilbertTransform r f x) (𝓝[>] 0) (𝓝 (g x)) := by
  filter_upwards [setAverage_norm_sub_tendsto_and_bounded hp hf,
    setAverage_norm_sub_tendsto_and_bounded hp hg] with x hfL hgL
  obtain ⟨hfL, Mf, hf'⟩ := hfL
  obtain ⟨hgL, Mg, hg'⟩ := hgL
  have hK (r : ℝ) (hr : 0 < r) := poissonKernels_memLp hr x hq hqt
  have hP (r : ℝ) (hr : 0 < r) : MemLp (fun y ↦ poissonKernelLine r (x - y)) q :=
    (memLp_congr_ae (ae_of_all _ fun y ↦
      Complex.norm_of_nonneg (poissonKernelLine_nonneg hr.le _))).mp (hK r hr).1.norm
  have h1 := poissonKernelLine_norm_sub_tendsto hp hf hP hfL hf'
  have h2 := poissonIntegral_converges hg (fun r hr ↦ (hK r hr).1)
    (poissonKernelLine_norm_sub_tendsto hp hg hP hgL hg')
  have h3 : Tendsto (fun r : ℝ ↦ truncatedHilbertTransform r f x -
      ∫ y, (poissonKernelLine r (x - y) : ℂ) * g y) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · exact .of_forall fun _ ↦ norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
      rw [heq r hr x]
      exact truncated_sub_poisson_le hr x hf (hP r hr) (hK r hr).2
  simpa only [sub_add_cancel, zero_add] using h3.add h2

/-- For `L²` data the symmetric truncations converge to the Fourier-multiplier transform. -/
theorem ae_tendsto_truncatedHilbertTransform_two (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ x ∂volume, Tendsto (fun r ↦ truncatedHilbertTransform r f x) (𝓝[>] 0)
      (𝓝 (TauCeti.rieszTransform ℂ (1 : ℝ) f x)) :=
  ae_tendsto_truncatedHilbertTransform_of_poissonIntegral_eq (q := 2) one_le_two
    (by norm_num) ENNReal.ofNat_ne_top (Lp.memLp f) (Lp.memLp _) fun _ hr x ↦
      poissonIntegral_rieszTransform hr x f

private theorem truncatedHilbertTransform_congr_ae {f g : ℝ → ℂ}
    (hfg : f =ᵐ[volume] g) (r x : ℝ) :
    truncatedHilbertTransform r f x = truncatedHilbertTransform r g x := by
  simp only [truncatedHilbertTransform_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hfg] with y hy
  rw [hy]

/-- The principal value exists almost everywhere for any representative in `L²`. -/
theorem ae_tendsto_truncatedHilbertTransform_of_memLp_two {f : ℝ → ℂ} (hf : MemLp f 2) :
    ∀ᵐ x ∂volume, Tendsto (fun r ↦ truncatedHilbertTransform r f x) (𝓝[>] 0)
      (𝓝 (hilbertPrincipalValue f x)) := by
  filter_upwards [ae_tendsto_truncatedHilbertTransform_two (hf.toLp f)] with x hx
  have hh := hx.congr fun r ↦ truncatedHilbertTransform_congr_ae hf.coeFn_toLp r x
  rwa [hilbertPrincipalValue_eq_of_tendsto hh]

/-- On `L²` the principal value is a.e. TauCeti's one-dimensional Riesz transform, the Fourier
multiplier with symbol `-i ξ / |ξ| = -i sign ξ` in Mathlib's Fourier convention. -/
theorem rieszTransform_ae_eq_hilbertPrincipalValue
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (TauCeti.rieszTransform ℂ (1 : ℝ) f : ℝ → ℂ) =ᵐ[volume] hilbertPrincipalValue f := by
  filter_upwards [ae_tendsto_truncatedHilbertTransform_two f] with x hx
  exact (hilbertPrincipalValue_eq_of_tendsto hx).symm

/-- The weak `(1, 1)` bound for the principal value on `L²` representatives. -/
theorem hilbertPrincipalValue_weakType_of_memLp_two : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ f : ℝ → ℂ, MemLp f 2 volume → ∀ a : ℝ, 0 < a →
      ENNReal.ofReal a * volume {x | ENNReal.ofReal a < ‖hilbertPrincipalValue f x‖ₑ} ≤
        C * ∫⁻ x, ‖f x‖ₑ := by
  obtain ⟨A, hA⟩ :=
    TauCeti.exists_mul_volume_lt_enorm_rieszTransform_le (F := ℂ) (1 : ℝ)
  refine ⟨A, ENNReal.coe_ne_top, fun f hf a _ ↦ ?_⟩
  have heq : hilbertPrincipalValue (hf.toLp f) = hilbertPrincipalValue f := by
    funext x
    simp only [hilbertPrincipalValue_def,
      truncatedHilbertTransform_congr_ae hf.coeFn_toLp]
  have hR := rieszTransform_ae_eq_hilbertPrincipalValue (hf.toLp f)
  rw [heq] at hR
  have hset : {x | ENNReal.ofReal a < ‖TauCeti.rieszTransform ℂ (1 : ℝ) (hf.toLp f) x‖ₑ} =ᵐ[volume]
      {x | ENNReal.ofReal a < ‖hilbertPrincipalValue f x‖ₑ} := by
    filter_upwards [hR] with x hx
    simp only [hx]
  have hnorm : (∫⁻ x, ‖hf.toLp f x‖ₑ) = ∫⁻ x, ‖f x‖ₑ :=
    lintegral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ congrArg ENorm.eNorm hx)
  have h := hA (hf.toLp f) (ENNReal.ofReal a)
  change _ ≤ (A : ℝ≥0∞) * ∫⁻ x, ‖hf.toLp f x‖ₑ at h
  rwa [measure_congr hset, hnorm] at h

private theorem cauchySeq_of_edist_le_mul {E F : Type*}
    [PseudoEMetricSpace E] [PseudoEMetricSpace F] {v : ℕ → E} {u : ℕ → F}
    (hu : CauchySeq u) {C : ℝ≥0} (hle : ∀ m n, edist (v m) (v n) ≤ (C : ℝ≥0∞) *
      edist (u m) (u n)) : CauchySeq v := by
  rw [EMetric.cauchySeq_iff]
  intro ε hε
  let B : ℝ≥0∞ := (C : ℝ≥0∞) + 1
  have hB0 : B ≠ 0 := by simp [B]
  have hBt : B ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩
  have hC : (C : ℝ≥0∞) ≤ B := le_self_add
  have hDiv : 0 < ε / B := (ENNReal.div_pos_iff).mpr ⟨hε.ne', hBt⟩
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hu (ε / B) hDiv
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  refine ((hle m n).trans (mul_le_mul_left hC _)).trans_lt ?_
  have h := hN m hm n hn
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hB0) (Or.inl hBt)] at h
  simpa only [mul_comm B] using h

set_option maxHeartbeats 800000 in
private theorem exists_hilbertPoissonRepresentative {p : ℝ≥0∞}
    (hp : 1 < p) (hpt : p ≠ ∞) {f : ℝ → ℂ} (hf : MemLp f p) :
    ∃ g : Lp ℂ p (volume : Measure ℝ), ∀ r > 0, ∀ x : ℝ,
      (∫ y, (poissonKernelLine r (x - y) : ℂ) * g y) =
        ∫ y, (conjugatePoissonKernelLine r (x - y) : ℂ) * f y := by
  let T := TauCeti.rieszTransform ℂ (1 : ℝ)
  let F := hf.toLp f
  let q := ENNReal.conjExponent p
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.le
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hpt.lt_top
  have hqt : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  have : Fact (1 ≤ q) := ⟨hq.le⟩
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_rieszTransform_le (E := ℝ) (F := ℂ) hp hpt
  have hb (u : Lp ℂ 2 (volume : Measure ℝ)) :
      eLpNorm (T u) p volume ≤ (C : ℝ≥0∞) * eLpNorm u p volume := by
    simpa [T] using hC (1 : ℝ) u
  have hMem (u : Lp ℂ 2 (volume : Measure ℝ)) (hu : MemLp u p volume) :
      MemLp (T u : ℝ → ℂ) p volume := by
    have hfinite : eLpNorm (T u : ℝ → ℂ) p volume < ∞ :=
      (hb u).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.eLpNorm_lt_top)
    exact hfinite
  obtain ⟨s, hs⟩ : ∃ s : ℕ → SchwartzMap ℝ ℂ,
      Tendsto (fun n ↦ (s n).toLp p) atTop (𝓝 F) := by
    have hc : F ∈ closure (Set.range (SchwartzMap.toLpCLM ℝ ℂ (μ := volume) p)) := by
      have hDense :=
        SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := p) (μ := volume) hpt
      rw [hDense.closure_range]
      exact mem_univ _
    obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hc
    choose s hs using hv
    refine ⟨s, hlim.congr fun n ↦ ?_⟩
    exact (hs n).symm
  let u (n : ℕ) := (s n).toLp 2
  have hsu (n : ℕ) : (u n : ℝ → ℂ) =ᵐ[volume] s n := SchwartzMap.coeFn_toLp (s n) 2
  have hu (n : ℕ) : MemLp (u n : ℝ → ℂ) p :=
    (memLp_congr_ae (hsu n)).mpr ((s n).memLp p volume)
  let v (n : ℕ) := (hMem (u n) (hu n)).toLp (T (u n) : ℝ → ℂ)
  have hv (n : ℕ) : (v n : ℝ → ℂ) =ᵐ[volume] T (u n) := (hMem (u n) (hu n)).coeFn_toLp
  have hLip (m n : ℕ) : edist (v m) (v n) ≤ (C : ℝ≥0∞) *
      edist ((s m).toLp p) ((s n).toLp p) := by
    have h₁ : (fun y ↦ v m y - v n y) =ᵐ[volume] (T (u m - u n) : ℝ → ℂ) := by
      rw [map_sub]
      exact ((hv m).sub (hv n)).trans (Lp.coeFn_sub _ _).symm
    have h₂ : (u m - u n : Lp ℂ 2 volume) =ᵐ[volume]
        (fun y ↦ (s m).toLp p volume y - (s n).toLp p volume y) := by
      filter_upwards [Lp.coeFn_sub (u m) (u n), hsu m, hsu n,
        SchwartzMap.coeFn_toLp (s m) p, SchwartzMap.coeFn_toLp (s n) p]
        with y hsub hm hn hm' hn'
      simp only [hsub, Pi.sub_apply, hm, hn, hm', hn']
    rw [Lp.edist_def, Lp.edist_def]
    change eLpNorm (fun y ↦ v m y - v n y) p volume ≤ (C : ℝ≥0∞) *
      eLpNorm (fun y ↦ (s m).toLp p volume y - (s n).toLp p volume y) p volume
    rw [eLpNorm_congr_ae h₁, ← eLpNorm_congr_ae h₂]
    exact hb _
  have hvC : CauchySeq v :=
    cauchySeq_of_edist_le_mul hs.cauchySeq hLip
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hvC
  refine ⟨g, fun r hr x ↦ ?_⟩
  obtain ⟨hP, hQ⟩ := poissonKernels_memLp hr x hq hqt
  let pairP := (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume q p (hP.toLp _)
  let pairQ := (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume q p (hQ.toLp _)
  have hPairP (w : Lp ℂ p (volume : Measure ℝ)) :
      pairP w = ∫ y, (poissonKernelLine r (x - y) : ℂ) * w y := by
    dsimp only [pairP]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hP.coeFn_toLp] with y hy
    simp [ContinuousLinearMap.mul_apply', hy]
  have hPairQ (w : Lp ℂ p (volume : Measure ℝ)) :
      pairQ w = ∫ y, (conjugatePoissonKernelLine r (x - y) : ℂ) * w y := by
    dsimp only [pairQ]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hQ.coeFn_toLp] with y hy
    simp [ContinuousLinearMap.mul_apply', hy]
  have hn (n : ℕ) : pairP (v n) = pairQ ((s n).toLp p) := by
    rw [hPairP, hPairQ]
    calc
      _ = ∫ y, (poissonKernelLine r (x - y) : ℂ) * T (u n) y := by
        apply integral_congr_ae
        filter_upwards [hv n] with y hy
        rw [hy]
      _ = ∫ y, (conjugatePoissonKernelLine r (x - y) : ℂ) * (u n) y :=
        poissonIntegral_rieszTransform hr x (u n)
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hsu n, SchwartzMap.coeFn_toLp (s n) p] with y hy hy'
        rw [hy, hy']
  have hl := (pairP.continuous.tendsto g).comp hg
  have hr' := (pairQ.continuous.tendsto F).comp hs
  have hEq : pairP g = pairQ F :=
    tendsto_nhds_unique (hl.congr hn) hr'
  rw [hPairP, hPairQ] at hEq
  refine hEq.trans (integral_congr_ae ?_)
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy]

/-- At each finite exponent (p > 1) the symmetric truncations converge almost everywhere. -/
theorem ae_tendsto_truncatedHilbertTransform_of_one_lt {p : ℝ≥0∞}
    (hp : 1 < p) (hpt : p < ∞) {f : ℝ → ℂ} (hf : MemLp f p) :
    ∀ᵐ x ∂volume, Tendsto (fun r ↦ truncatedHilbertTransform r f x) (𝓝[>] 0)
      (𝓝 (hilbertPrincipalValue f x)) := by
  let q := ENNReal.conjExponent p
  have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.le
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hpt
  have hqt : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  obtain ⟨g, hg⟩ := exists_hilbertPoissonRepresentative hp hpt.ne hf
  filter_upwards [ae_tendsto_truncatedHilbertTransform_of_poissonIntegral_eq hp.le hq hqt hf
    (Lp.memLp g) hg] with x hx
  rwa [hilbertPrincipalValue_eq_of_tendsto hx]

/-- The Poisson average of the norm of an `L²` function is at most sixteen times its
centered Hardy–Littlewood maximal function. -/
theorem integral_poissonKernelLine_mul_norm_le_maximalFunction
    {f : Lp ℂ 2 (volume : Measure ℝ)} (x : ℝ) (hMax : TauCeti.maximalFunction volume f x < ∞) {r : ℝ} (hr : 0 < r) :
    (∫ y, poissonKernelLine r (x - y) * ‖f y‖) ≤
      16 * (TauCeti.maximalFunction volume f x).toReal := by
  let M := (TauCeti.maximalFunction volume f x).toReal
  have hf := (Lp.memLp f).locallyIntegrable one_le_two
  have hP : Integrable fun y ↦ poissonKernelLine r (x - y) * ‖f y‖ :=
    (poissonKernelLine_memLp hr x).integrable_mul (Lp.memLp f).norm
  have hb (s : ℝ) (hs : 0 < s) : (⨍ y in ball x s, ‖f y‖ ∂volume) ≤ M := by
    have hi : IntegrableOn f (ball x s) :=
      (hf.integrableOn_isCompact (isCompact_closedBall x s)).mono_set ball_subset_closedBall
    have h := ENNReal.toReal_mono hMax.ne
      (TauCeti.setLAverage_le_maximalFunction volume f x hs)
    have h0 : 0 ≤ (⨍ y in ball x s, ‖f y‖ ∂volume) := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
    rw [← ENNReal.toReal_ofReal h0, ofReal_setAverage hi.norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
    simpa only [ofReal_norm, setLAverage_eq] using h
  have h1 := integral_poisson_le_tsum_average (fun _ ↦ norm_nonneg _)
    ((Lp.memLp f).norm.locallyIntegrable one_le_two) hr x hP hb
  refine h1.trans ?_
  have hsum : Summable (fun n : ℕ ↦ poissonBallWeight n *
      (⨍ y in ball x ((2 : ℝ) ^ n * r), ‖f y‖ ∂volume)) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (poissonBallWeight_nonneg n) (by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)))
      (fun n ↦ mul_le_mul_of_nonneg_left (hb _ (by positivity)) (poissonBallWeight_nonneg n))
      (summable_poissonBallWeight.mul_right M)
  calc
    _ ≤ ∑' n : ℕ, poissonBallWeight n * M := hsum.tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left (hb _ (by positivity)) (poissonBallWeight_nonneg n))
      (summable_poissonBallWeight.mul_right M)
    _ = (16 / Real.pi) * M := by
      rw [tsum_mul_right]
      unfold poissonBallWeight
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
      exact (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])

end CKMA
