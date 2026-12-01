/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.Schrodinger.Basic
public import TauCeti.Analysis.PDE.Schrodinger.Basic
import TauCeti.Analysis.PDE.Schrodinger.MixedNorm
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.Lp.TendstoExponentTop
import TauCeti.MeasureTheory.Function.Lp.Subtype
import TauCeti.MeasureTheory.Function.Lp.MixedNorm
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Homogeneous Schrödinger Strichartz estimates for time exponents other than two

For finite spatial exponents the Fourier-integral evolution agrees with TauCeti's
unitary propagator, and the estimate follows from its mixed-norm theorem. In
dimension one the weak estimate at the admissible spatial supremum norm is upgraded
by restricting to finite-measure balls, taking the spatial exponent to infinity,
and exhausting the space. The energy estimate includes dimension zero.

* `CKMA.homogeneous_strichartz_of_ne_endpoint` (**34.24**): all admissible pairs with `q ≠ 2`.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory FourierTransform TauCeti NNReal Filter Set Metric
open scoped FourierTransform ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

section Strichartz

variable {d : ℕ}
local notation "Space" => EuclideanSpace ℝ (Fin d)

private def schrodingerSchwartz (f : SchwartzMap Space ℂ) (t : ℝ) : SchwartzMap Space ℂ :=
  SchwartzMap.fourierMultiplierCLM ℂ (phaseSymbol (laplacianSymbol (E := Space)) t) f

private lemma schrodingerSchwartz_eq_freeSchrodinger (f : SchwartzMap Space ℂ) (t : ℝ) :
    ⇑(schrodingerSchwartz f t) = freeSchrodinger f t := by
  ext x
  rw [schrodingerSchwartz, SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq', freeSchrodinger_def]
  apply integral_congr_ae
  exact .of_forall fun ξ ↦ by
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_phaseSymbol_laplacianSymbol t),
      SchwartzMap.fourier_coe]
    simp only [smul_eq_mul, phaseSymbol_apply, laplacianSymbol_apply]
    rw [← mul_assoc, ← Complex.exp_add, real_inner_comm x ξ]
    push_cast
    ring_nf

private lemma ae_schrodingerPropagator_eq_freeSchrodinger (f : SchwartzMap Space ℂ) (t : ℝ) :
    ⇑(schrodingerPropagator ℂ t (f.toLp 2)) =ᵐ[(volume : Measure Space)] freeSchrodinger f t := by
  rw [schrodingerPropagator_def, phasePropagator_def,
    SchwartzMap.toLp_fourierMultiplierCLM_eq (hasTemperateGrowth_phaseSymbol_laplacianSymbol t)]
  rw [← schrodingerSchwartz_eq_freeSchrodinger f t]
  exact SchwartzMap.coeFn_toLp (schrodingerSchwartz f t) 2

private lemma mixedLebesgueGauge_univ_le_eLpNorm {q r : ℝ≥0∞} (hq : q ≠ 0)
    (u : ℝ → Space → ℂ) :
    mixedLebesgueGauge q r Set.univ u ≤
      eLpNorm (fun t ↦ eLpNorm (u t) r volume) q volume := by
  by_cases hm : AEStronglyMeasurable (fun t ↦ eLpNorm (u t) r volume) volume
  · rcases eq_or_ne q ∞ with rfl | hq'
    · simp [mixedLebesgueGauge, eLpNorm_exponent_top hm, eLpNormEssSup_eq_essSup_eNorm]
    · simp [mixedLebesgueGauge, hq', eLpNorm_eq_lintegral_rpow_eNorm_toReal hq hq' hm]
  · simp [eLpNorm_of_not_aestronglyMeasurable hm]

/-- Transfer a unitary-propagator estimate to the Fourier integral on Schwartz inputs. -/
theorem mixedLebesgueGauge_freeSchrodinger_le_of_propagator_le {q r C : ℝ≥0∞}
    (hq : q ≠ 0)
    (hC : ∀ F : Lp ℂ 2 (volume : Measure Space),
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t F) r volume) q volume ≤ C * ‖F‖ₑ)
    (f : SchwartzMap Space ℂ) :
    mixedLebesgueGauge q r Set.univ (freeSchrodinger f) ≤ C * eLpNorm f 2 volume := by
  let F : Lp ℂ 2 (volume : Measure Space) := f.toLp 2
  have he (t : ℝ) : eLpNorm (freeSchrodinger f t) r volume =
      eLpNorm (schrodingerPropagator ℂ t F) r volume :=
    (eLpNorm_congr_ae (p := r) (ae_schrodingerPropagator_eq_freeSchrodinger f t)).symm
  have hS : ‖F‖ₑ = eLpNorm f 2 volume := by
    have hF : (F : Space → ℂ) =ᵐ[(volume : Measure Space)] f := SchwartzMap.coeFn_toLp f 2
    exact (Lp.eNorm_def F).trans (eLpNorm_congr_ae (p := 2) hF)
  refine (mixedLebesgueGauge_univ_le_eLpNorm hq (freeSchrodinger f)).trans ?_
  simp_rw [he, ← hS]
  exact hC F

private lemma eLpNorm_freeSchrodinger_two (f : SchwartzMap Space ℂ) (t : ℝ) :
    eLpNorm (freeSchrodinger f t) 2 volume = eLpNorm f 2 volume := by
  let F : Lp ℂ 2 (volume : Measure Space) := f.toLp 2
  let U : Lp ℂ 2 (volume : Measure Space) := schrodingerPropagator ℂ t F
  have heU : (U : Space → ℂ) =ᵐ[(volume : Measure Space)] freeSchrodinger f t :=
    ae_schrodingerPropagator_eq_freeSchrodinger f t
  have heF : (F : Space → ℂ) =ᵐ[(volume : Measure Space)] f :=
    SchwartzMap.coeFn_toLp f 2
  have hU : eLpNorm (freeSchrodinger f t) 2 volume = ‖U‖ₑ := by
    rw [← eLpNorm_congr_ae (p := 2) heU, ← Lp.eNorm_def U]
  have hF : eLpNorm f 2 volume = ‖F‖ₑ := by
    rw [← eLpNorm_congr_ae (p := 2) heF, ← Lp.eNorm_def F]
  rw [hU, hF, ← ofReal_norm U, ← ofReal_norm F]
  exact congrArg ENNReal.ofReal (norm_phasePropagator_apply (laplacianSymbol (E := Space)) t F)

private lemma two_eq_of_admissible_top_of_pos {r : ℝ≥0∞} (hd : 0 < d)
    (hqr : IsSchrodingerAdmissible d ∞ r) : r = 2 := by
  have hr0 : r ≠ 0 := (zero_lt_two.trans_le hqr.2.1).ne'
  have he := hqr.2.2.1
  simp only [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, zero_add] at he
  have hD : 0 < (d : ℝ) := by exact_mod_cast hd
  have he' : (d : ℝ) * (r⁻¹).toReal = (d : ℝ) * (1 / 2) := he.trans (by ring)
  have h : (r⁻¹).toReal = ((2 : ℝ≥0∞)⁻¹).toReal :=
    (mul_left_cancel₀ hD.ne' he').trans (by norm_num)
  exact inv_injective ((ENNReal.toReal_eq_toReal_iff'
     (ENNReal.inv_ne_top.mpr hr0) (ENNReal.inv_ne_top.mpr two_ne_zero)).mp h)

private lemma eLpNorm_eq_two_dim_zero (f : EuclideanSpace ℝ (Fin 0) → ℂ) {r : ℝ≥0∞}
    (hr : r ≠ 0) : eLpNorm f r volume = eLpNorm f 2 volume := by
  let E := EuclideanSpace ℝ (Fin 0)
  have hf : f = fun _ ↦ f 0 := funext fun _ ↦ congrArg f (Subsingleton.elim _ _)
  have hvol : (volume : Measure E) Set.univ = 1 := by rw [volume_euclideanSpace_eq_dirac]; simp
  have hμ : (volume : Measure E) ≠ 0 := by
    intro he
    simp [he] at hvol
  rw [hf, eLpNorm_const _ hr hμ, eLpNorm_const _ two_ne_zero hμ, hvol]
  simp

private lemma mixedLebesgueGauge_top_freeSchrodinger_le {r : ℝ≥0∞}
    (hqr : IsSchrodingerAdmissible d ∞ r) (f : SchwartzMap Space ℂ) :
    mixedLebesgueGauge ∞ r Set.univ (freeSchrodinger f) ≤ eLpNorm f 2 volume := by
  have he (t : ℝ) : eLpNorm (freeSchrodinger f t) r volume = eLpNorm f 2 volume := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact (eLpNorm_eq_two_dim_zero (freeSchrodinger f t) (zero_lt_two.trans_le hqr.2.1).ne').trans
        (eLpNorm_freeSchrodinger_two f t)
    · rw [two_eq_of_admissible_top_of_pos hd hqr, eLpNorm_freeSchrodinger_two]
  rw [mixedLebesgueGauge_top, Measure.restrict_univ, essSup_congr_ae (.of_forall he), essSup_const']

private lemma admissible_toReal_eq {q r : ℝ≥0∞} (hqr : IsSchrodingerAdmissible d q r) :
    2 / q.toReal + (Module.finrank ℝ Space : ℝ) * (r⁻¹).toReal =
      (Module.finrank ℝ Space : ℝ) / 2 := by
  simpa only [finrank_euclideanSpace_fin, ENNReal.toReal_inv, div_eq_mul_inv]
    using hqr.2.2.1

/-- The nonendpoint homogeneous estimate for finite spatial exponents, including the energy
pair with infinite time exponent. -/
private theorem homogeneous_strichartz_of_ne_endpoint_of_lt_top {q r : ℝ≥0∞}
    (hqr : IsSchrodingerAdmissible d q r) (hq₂ : q ≠ 2) (hr : r ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap Space ℂ,
      mixedLebesgueGauge q r Set.univ (freeSchrodinger f) ≤
        ENNReal.ofReal C * eLpNorm f 2 volume := by
  rcases eq_or_ne q ∞ with rfl | hq
  · exact ⟨1, one_pos, fun f ↦ by simpa using mixedLebesgueGauge_top_freeSchrodinger_le hqr f⟩
  lift q to ℝ≥0 using hq with Q
  have hQ₂ : 2 < Q := by exact_mod_cast lt_of_le_of_ne hqr.1 (Ne.symm hq₂)
  let P := NNReal.conjExponent Q
  have hPQ : P.HolderConjugate Q := (NNReal.HolderConjugate.conjExponent (one_lt_two.trans hQ₂)).symm
  have hAdm : 2 / (Q : ℝ) + (Module.finrank ℝ Space : ℝ) * (r⁻¹).toReal =
      (Module.finrank ℝ Space : ℝ) / 2 := admissible_toReal_eq hqr
  have hr0 : r ≠ 0 := (zero_lt_two.trans_le hqr.2.1).ne'
  obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_schrodingerPropagator_le (E := Space) hQ₂ hPQ hAdm hr0 hr
  refine ⟨(C : ℝ) + 1, by positivity, fun f ↦ ?_⟩
  have hC' : (C : ℝ≥0∞) ≤ ENNReal.ofReal ((C : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  exact (mixedLebesgueGauge_freeSchrodinger_le_of_propagator_le
    (zero_lt_two.trans_le hqr.1).ne' hC f).trans (mul_le_mul' hC' le_rfl)


local notation "vol" => (volume : Measure Space)
local notation "LTwo" => Lp ℂ 2 vol

private lemma eLpNorm_extendByZeroComap_eq {s : Set Space} (hs : MeasurableSet s)
    (g : Lp ℂ 2 ((vol).comap ((↑) : s → Space))) (r : ℝ≥0∞) :
    eLpNorm (Lp.extendByZeroComapₗᵢ ℂ vol hs g) r vol =
      eLpNorm g r ((vol).comap ((↑) : s → Space)) := by
  let G := Lp.extendByZeroComapₗᵢ ℂ vol hs g
  have hOff := (ae_restrict_iff' hs.compl).mp (Lp.coeFn_extendByZeroComapₗᵢ_restrict_compl (𝕜 := ℂ) hs g)
  have he : (G : Space → ℂ) =ᵐ[vol] s.indicator G := by
    filter_upwards [hOff] with x hx
    by_cases hxs : x ∈ s
    · exact (indicator_of_mem hxs _).symm
    · rw [indicator_of_notMem hxs]
      exact hx hxs
  change eLpNorm G r vol = _
  rw [eLpNorm_congr_ae (p := r) he, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    ← eLpNorm_comp_subtypeVal hs]
  exact eLpNorm_congr_ae (Lp.coeFn_extendByZeroComapₗᵢ_comp_subtype (𝕜 := ℂ) hs g)

private lemma inner_restrictComapCLM_eq_inner_extendByZeroComap {s : Set Space} (hs : MeasurableSet s)
    (f : LTwo) (g : Lp ℂ 2 ((vol).comap ((↑) : s → Space))) :
    ⟪Lp.restrictComapCLM ℂ vol 2 hs f, g⟫_ℂ = ⟪f, Lp.extendByZeroComapₗᵢ ℂ vol hs g⟫_ℂ := by
  let G := Lp.extendByZeroComapₗᵢ ℂ vol hs g
  rw [L2.inner_def, L2.inner_def]
  change (∫ x : s, ⟪Lp.restrictComapCLM ℂ vol 2 hs f x, g x⟫_ℂ ∂((vol).comap ((↑) : s → Space))) =
    ∫ x : Space, ⟪f x, G x⟫_ℂ
  have he : (fun x : s ↦ ⟪Lp.restrictComapCLM ℂ vol 2 hs f x, g x⟫_ℂ) =ᵐ[(vol).comap ((↑) : s → Space)]
      fun x : s ↦ ⟪f x, G x⟫_ℂ := by
    filter_upwards [Lp.coeFn_restrictComapCLM (𝕜 := ℂ) hs f, Lp.coeFn_extendByZeroComapₗᵢ_comp_subtype (𝕜 := ℂ) hs g] with x hx hy
    change Lp.restrictComapCLM ℂ vol 2 hs f x = f x at hx
    change G x = g x at hy
    simp only [hx, hy]
  rw [integral_congr_ae he]
  change (∫ x : s, (fun y : Space ↦ ⟪f y, G y⟫_ℂ) x ∂((vol).comap ((↑) : s → Space))) = _
  rw [integral_subtype_comap hs (fun y : Space ↦ ⟪f y, G y⟫_ℂ)]
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  filter_upwards [(ae_restrict_iff' hs.compl).mp (Lp.coeFn_extendByZeroComapₗᵢ_restrict_compl (𝕜 := ℂ) hs g)] with x hx
  intro hxs
  have h0 : G x = 0 := hx hxs
  rw [h0, inner_zero_right]

private lemma holder_four_four_thirds : (4 : ℝ≥0∞).HolderConjugate ((4 / 3 : ℝ≥0) : ℝ≥0∞) := by
  have h : (4 : ℝ≥0).HolderConjugate (4 / 3 : ℝ≥0) := by
    rw [← NNReal.holderConjugate_coe_iff, Real.holderConjugate_iff]
    norm_num
  exact h.coe_ennreal

/-- On a finite-measure spatial set, the weak supremum estimate bounds the finite mixed norms
up to the expected power of the spatial volume. -/
private lemma eLpNorm_eLpNorm_restrict_le_of_weakSpatialTop
    {Φ : ℝ → LTwo} (hΦ : AEStronglyMeasurable Φ) {M : ℝ≥0∞}
    (hWeak : ∀ G : ℝ → LTwo, Integrable G →
      ‖∫ t, ⟪Φ t, G t⟫_ℂ‖ₑ ≤ M * eLpNorm (fun t ↦ eLpNorm (G t) 1 vol) ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume)
    {s : Set Space} (hs : MeasurableSet s) (hV : vol s ≠ ∞)
    {r : ℝ≥0∞} (hr : r ≠ ∞) (hr₂ : 2 ≤ r) :
    eLpNorm (fun t ↦ eLpNorm (Φ t) r ((vol).restrict s)) 4 volume ≤ M * (vol s) ^ (1 / r.toReal) := by
  let ν := (vol).comap ((↑) : s → Space)
  let Ψ (t : ℝ) := Lp.restrictComapCLM ℂ vol 2 hs (Φ t)
  have hΨ : AEStronglyMeasurable Ψ :=
    (Lp.restrictComapCLM ℂ vol 2 hs).continuous.comp_aestronglyMeasurable hΦ
  have hν : ν univ = vol s := by
    have hm := (measurePreserving_subtype_coe (μa := vol) hs).map_eq
    change Measure.map ((↑) : s → Space) ν = (vol).restrict s at hm
    rw [← Measure.restrict_apply_self (s := s)]
    rw [← hm, Measure.map_apply measurable_subtype_coe hs]
    congr
    ext x
    simp
  let : IsFiniteMeasure ν := ⟨by rw [hν]; exact hV.lt_top⟩
  let r' := ENNReal.conjExponent r
  let hrr : r.HolderConjugate r' := .conjExponent (one_le_two.trans hr₂)
  let : (4 : ℝ≥0∞).HolderConjugate ((4 / 3 : ℝ≥0) : ℝ≥0∞) := holder_four_four_thirds
  have hExp : 1 / (1 : ℝ≥0∞).toReal - 1 / r'.toReal = 1 / r.toReal := by
    have hf := congrArg ENNReal.toReal hrr.inv_add_inv_eq_inv
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hrr.ne_zero)
      (ENNReal.inv_ne_top.mpr hrr.symm.ne_zero), ENNReal.toReal_inv, ENNReal.toReal_inv] at hf
    simp only [inv_one, ENNReal.toReal_one] at hf
    rw [ENNReal.toReal_one, div_one, one_div, one_div]
    linarith
  have hPair (G : ℝ → Lp ℂ 2 ν) (hG : Integrable G) :
      ‖∫ t, ⟪Ψ t, G t⟫_ℂ‖ₑ ≤ (M * (vol s) ^ (1 / r.toReal)) *
        eLpNorm (fun t ↦ eLpNorm (G t) r' ν) ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume := by
    let G' (t : ℝ) := Lp.extendByZeroComapₗᵢ ℂ vol hs (G t)
    have hG' : Integrable G' := (Lp.extendByZeroComapₗᵢ (p := 2) (E := ℂ) ℂ vol hs).toContinuousLinearMap.integrable_comp hG
    have hEq : (fun t ↦ ⟪Ψ t, G t⟫_ℂ) = fun t ↦ ⟪Φ t, G' t⟫_ℂ :=
      funext fun t ↦ inner_restrictComapCLM_eq_inner_extendByZeroComap hs (Φ t) (G t)
    rw [hEq]
    refine (hWeak G' hG').trans ?_
    have hL (t : ℝ) : eLpNorm (G' t) 1 vol ≤ (vol s) ^ (1 / r.toReal) * eLpNorm (G t) r' ν := by
      rw [show G' t = Lp.extendByZeroComapₗᵢ ℂ vol hs (G t) from rfl, eLpNorm_extendByZeroComap_eq hs]
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := ν) (f := G t) hrr.symm.one_le one_pos
      simpa only [hν, hExp, mul_comm (eLpNorm (G t) r' ν)] using h
    have hW : eLpNorm (fun t ↦ eLpNorm (G' t) 1 vol) ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume ≤
        (vol s) ^ (1 / r.toReal) * eLpNorm (fun t ↦ eLpNorm (G t) r' ν) ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume := by
      rw [← eLpNorm_const_mul_ennreal (hG.aestronglyMeasurable.aemeasurable_eLpNorm_Lp .rfl r').aestronglyMeasurable]
      exact eLpNorm_mono_eNorm (hG'.aestronglyMeasurable.aemeasurable_eLpNorm_Lp .rfl 1).aestronglyMeasurable
        (fun t ↦ by simpa only [eNorm_eq_self] using hL t)
    exact (mul_le_mul' le_rfl hW).trans_eq (mul_assoc _ _ _).symm
  have hB := hΨ.eLpNorm_eLpNorm_le_of_forall_enorm_integral_inner_le
    (by norm_num : (4 : ℝ≥0∞) ≠ ∞) hr hr₂ (fun G hG _ ↦ hPair G hG)
  have he (t : ℝ) : eLpNorm (Ψ t) r ν = eLpNorm (Φ t) r ((vol).restrict s) :=
    (eLpNorm_congr_ae (Lp.coeFn_restrictComapCLM (𝕜 := ℂ) hs (Φ t))).trans (eLpNorm_comp_subtypeVal hs _ r)
  exact (congrArg (fun Z : ℝ → ℝ≥0∞ ↦ eLpNorm Z 4 volume) (funext he)).symm.trans_le hB

/-- Let the finite spatial exponent tend to infinity on a fixed set of positive finite measure. -/
private lemma eLpNorm_eLpNorm_spatialTop_restrict_le
    {Φ : ℝ → LTwo} (hΦ : AEStronglyMeasurable Φ) {M : ℝ≥0∞} {s : Set Space}
    (hV₀ : vol s ≠ 0) (hV₁ : vol s ≠ ∞)
    (hBound : ∀ r : ℝ≥0∞, 2 ≤ r → r ≠ ∞ →
      eLpNorm (fun t ↦ eLpNorm (Φ t) r ((vol).restrict s)) 4 volume ≤ M * (vol s) ^ (1 / r.toReal)) :
    eLpNorm (fun t ↦ eLpNorm (Φ t) ∞ ((vol).restrict s)) 4 volume ≤ M := by
  let ν := (vol).restrict s
  let : IsFiniteMeasure ν := ⟨by simpa [ν] using hV₁.lt_top⟩
  let A (p : ℝ≥0) (t : ℝ) := eLpNorm (Φ t) p ν
  let AInf (t : ℝ) := eLpNorm (Φ t) ∞ ν
  have hMeas (r : ℝ≥0∞) : AEMeasurable (fun t ↦ eLpNorm (Φ t) r ν) volume :=
    hΦ.aemeasurable_eLpNorm_Lp (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) r
  have he (r : ℝ≥0∞) : eLpNorm (fun t ↦ eLpNorm (Φ t) r ν) 4 volume ^ (4 : ℝ) =
      ∫⁻ t, eLpNorm (Φ t) r ν ^ (4 : ℝ) := by
    symm
    simpa only [eNorm_eq_self, ENNReal.toReal_ofNat] using lintegral_rpow_enorm_eq_eLpNorm_rpow
      (p := (4 : ℝ≥0∞)) (by norm_num) (by norm_num) (hMeas r).aestronglyMeasurable
  have hP (t : ℝ) : Tendsto (fun p : ℝ≥0 ↦ A p t ^ (4 : ℝ)) atTop (𝓝 (AInf t ^ (4 : ℝ))) :=
    (tendsto_eLpNorm_atTop (f := (Φ t : Space → ℂ)) (μ := ν)).ennrpow_const 4
  have hF := lintegral_liminf_le' (u := (atTop : Filter ℝ≥0)) (f := fun p t ↦ A p t ^ (4 : ℝ))
    (fun p ↦ (hMeas p).pow_const _)
  have hLeft : (∫⁻ t, liminf (fun p : ℝ≥0 ↦ A p t ^ (4 : ℝ)) atTop) =
      ∫⁻ t, AInf t ^ (4 : ℝ) :=
    lintegral_congr (fun t ↦ (hP t).liminf_eq)
  rw [hLeft, ← he ∞] at hF
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 4)).mp
  refine hF.trans ?_
  have hPow (p : ℝ≥0) (hp : 2 ≤ p) : (∫⁻ t, A p t ^ (4 : ℝ)) ≤
      (M * (vol s) ^ (1 / (p : ℝ))) ^ (4 : ℝ) := by
    rw [← he p]
    exact ENNReal.rpow_le_rpow (hBound p (by exact_mod_cast hp) ENNReal.coe_ne_top) (by norm_num)
  have hRight : Tendsto (fun p : ℝ≥0 ↦ (M * (vol s) ^ (1 / (p : ℝ))) ^ (4 : ℝ)) atTop (𝓝 (M ^ (4 : ℝ))) := by
    have h := (ENNReal.tendsto_rpow_one_div_atTop hV₀ hV₁).comp
      (NNReal.tendsto_coe_atTop.2 tendsto_id)
    have hm := ENNReal.Tendsto.const_mul h (.inl one_ne_zero) (a := M)
    simpa only [mul_one, Function.comp_apply, id_eq] using hm.ennrpow_const 4
  exact (liminf_le_liminf (eventually_atTop.mpr ⟨2, fun p hp ↦ hPow p hp⟩)).trans_eq hRight.liminf_eq

/-- Exhaustion by finite spatial balls recovers the global estimate in the supremum norm. -/
private lemma eLpNorm_eLpNorm_spatialTop_le
    {Φ : ℝ → LTwo} (hΦ : AEStronglyMeasurable Φ) {M : ℝ≥0∞}
    (hWeak : ∀ G : ℝ → LTwo, Integrable G →
      ‖∫ t, ⟪Φ t, G t⟫_ℂ‖ₑ ≤ M * eLpNorm (fun t ↦ eLpNorm (G t) 1 vol) ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume) :
    eLpNorm (fun t ↦ eLpNorm (Φ t) ∞ vol) 4 volume ≤ M := by
  let s (n : ℕ) := ball (0 : Space) (n + 1)
  have hS (n : ℕ) : MeasurableSet (s n) := measurableSet_ball
  have h₀ (n : ℕ) : vol (s n) ≠ 0 := (measure_ball_pos vol 0 (by positivity)).ne'
  have h₁ (n : ℕ) : vol (s n) ≠ ∞ := measure_ball_lt_top.ne
  let B (n : ℕ) (t : ℝ) := eLpNorm (Φ t) ∞ ((vol).restrict (s n))
  have hB (n : ℕ) : eLpNorm (B n) 4 volume ≤ M :=
    eLpNorm_eLpNorm_spatialTop_restrict_le hΦ (h₀ n) (h₁ n)
      (fun r hr₂ hr ↦ eLpNorm_eLpNorm_restrict_le_of_weakSpatialTop hΦ hWeak (hS n) (h₁ n) hr hr₂)
  have hMeas (n : ℕ) : AEMeasurable (B n) volume :=
    hΦ.aemeasurable_eLpNorm_Lp (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) ∞
  have hMono (t : ℝ) : Monotone (fun n ↦ B n t) := by
    intro n m h
    apply eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (ball_subset_ball ?_))
    exact_mod_cast Nat.succ_le_succ h
  have he (t : ℝ) : eLpNorm (Φ t) ∞ vol = ⨆ n, B n t := by
    refine le_antisymm ?_ (iSup_le fun n ↦ eLpNorm_mono_measure _ Measure.restrict_le_self)
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _), eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_le_of_ae_le _ ?_ (isCoboundedUnder_le_of_eventually_le _ (.of_forall fun _ ↦ bot_le))
    have hN (n : ℕ) : ∀ᵐ x ∂vol, x ∈ s n → ‖Φ t x‖ₑ ≤ B n t := by
      have ha := ENNReal.ae_le_essSup (μ := (vol).restrict (s n)) (fun x ↦ ‖Φ t x‖ₑ)
      rw [← eLpNormEssSup_eq_essSup_eNorm, ← eLpNorm_exponent_top (Lp.aestronglyMeasurable _).restrict] at ha
      exact (ae_restrict_iff' (hS n)).mp ha
    filter_upwards [ae_all_iff.mpr hN] with x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    have hxs : x ∈ s n := mem_ball_zero_iff.mpr (hn.trans (by linarith))
    exact (hx n hxs).trans (le_iSup (fun n ↦ B n t) n)
  simp_rw [he]
  rw [eLpNorm_iSup_eq_iSup_eLpNorm hMeas (.of_forall hMono)]
  exact iSup_le hB

/-- The homogeneous one-dimensional estimate at spatial exponent infinity. -/
private theorem homogeneous_strichartz_finrank_one_top
    (hd : d = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap Space ℂ,
      mixedLebesgueGauge 4 ∞ Set.univ (freeSchrodinger f) ≤ ENNReal.ofReal C * eLpNorm f 2 volume := by
  have hD : Module.finrank ℝ Space = 1 := finrank_euclideanSpace_fin.trans hd
  obtain ⟨C, hC⟩ := exists_enorm_integral_inner_schrodingerPropagator_le_of_finrank_eq_one
    (E := Space) (V := ℂ) hD
  refine ⟨(C : ℝ) + 1, by positivity, fun f ↦ ?_⟩
  let U : LTwo := f.toLp 2
  let Φ (t : ℝ) := schrodingerPropagator ℂ t U
  have hΦ : AEStronglyMeasurable Φ :=
    (continuous_phasePropagator_apply laplacianSymbol U).aestronglyMeasurable
  have hb : eLpNorm (fun t ↦ eLpNorm (Φ t) ∞ vol) 4 volume ≤ (C : ℝ≥0∞) * ‖U‖ₑ := by
    apply eLpNorm_eLpNorm_spatialTop_le hΦ
    intro G hG
    exact hC U G hG.aestronglyMeasurable
      (integrable_phasePropagator_apply laplacianSymbol continuous_neg.aestronglyMeasurable hG)
  have hU : (U : Space → ℂ) =ᵐ[vol] f := SchwartzMap.coeFn_toLp f 2
  have hs : ‖U‖ₑ = eLpNorm f 2 vol := (Lp.eNorm_def U).trans (eLpNorm_congr_ae (p := 2) hU)
  have hEq (t : ℝ) : eLpNorm (freeSchrodinger f t) ∞ vol = eLpNorm (Φ t) ∞ vol :=
    (eLpNorm_congr_ae (p := ∞) (ae_schrodingerPropagator_eq_freeSchrodinger f t)).symm
  have hEnd : (C : ℝ≥0∞) * ‖U‖ₑ ≤ ENNReal.ofReal ((C : ℝ) + 1) * eLpNorm f 2 volume := by
    rw [hs]
    exact mul_le_mul' (by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  exact (mixedLebesgueGauge_univ_le_eLpNorm (r := ∞) (by norm_num : (4 : ℝ≥0∞) ≠ 0) (freeSchrodinger f)).trans
    ((congrArg (fun Z : ℝ → ℝ≥0∞ ↦ eLpNorm Z 4 volume) (funext hEq)).trans_le (hb.trans hEnd))


/-- **34.24**, nonendpoint cases: all admissible pairs with time exponent different from two,
including the energy estimate and the one-dimensional spatial supremum norm. -/
theorem homogeneous_strichartz_of_ne_endpoint {q r : ℝ≥0∞}
    (hqr : IsSchrodingerAdmissible d q r) (hq₂ : q ≠ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap Space ℂ,
      mixedLebesgueGauge q r Set.univ (freeSchrodinger f) ≤
        ENNReal.ofReal C * eLpNorm f 2 volume := by
  rcases eq_or_ne q ∞ with rfl | hq
  · exact ⟨1, one_pos, fun f ↦ by simpa using mixedLebesgueGauge_top_freeSchrodinger_le hqr f⟩
  rcases eq_or_ne r ∞ with rfl | hr
  swap
  · exact homogeneous_strichartz_of_ne_endpoint_of_lt_top hqr hq₂ hr
  have hQ : 2 < q.toReal := by
    have hq' := (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hq).mpr
      (lt_of_le_of_ne hqr.1 (Ne.symm hq₂))
    simpa only [ENNReal.toReal_ofNat] using hq'
  have he := admissible_toReal_eq hqr
  simp only [finrank_euclideanSpace_fin, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, add_zero] at he
  have hqPos : 0 < q.toReal := zero_lt_two.trans hQ
  have hdPos : 0 < (d : ℝ) := by
    have h := div_pos two_pos hqPos
    linarith
  have hdLt : (d : ℝ) < 2 := by
    have h := (div_lt_one hqPos).mpr hQ
    linarith
  have hd : d = 1 := by
    have h₀ : 0 < d := by exact_mod_cast hdPos
    have h₁ : d < 2 := by exact_mod_cast hdLt
    omega
  have hq4 : q = 4 := by
    apply (ENNReal.toReal_eq_toReal_iff' hq ENNReal.ofNat_ne_top).mp
    rw [ENNReal.toReal_ofNat]
    rw [hd, Nat.cast_one, div_eq_iff hqPos.ne'] at he
    linarith
  rw [hq4]
  exact homogeneous_strichartz_finrank_one_top hd


end Strichartz

end CKMA
