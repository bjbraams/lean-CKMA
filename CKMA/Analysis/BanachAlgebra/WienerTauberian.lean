/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Geometry.Lie.Exponential.Units.Complex
import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
import TauCeti.MeasureTheory.Group.Convolution.Pointwise

/-!
# Wiener's Tauberian theorem on the real line

For `f ∈ L¹(ℝ)` the closed linear span of the translates of `f` is all of `L¹(ℝ)` if and only if
the Fourier transform of `f` vanishes nowhere. Translation acts on `L¹` equivalence classes
through Mathlib's measure-preserving composition map.

The closed span contains every convolution by `f`. If the span is proper, a function with a
compactly supported smooth Fourier transform lies outside it. A cutoff on that Fourier support
gives a convolution operator fixing the function, and a maximal ideal of the translation
bicommutant gives a character that kills convolution by `f` and takes the value one on this cutoff
operator. Continuity of translations after multiplying by the cutoff identifies the character
with Fourier evaluation, producing a zero of the transform of `f`.
Source: GAPS 20.41.

## Main definitions

* `CKMA.lpTranslate`: translation of an `L¹(ℝ)` equivalence class.

## Main results

* `CKMA.coeFn_lpTranslate`: `lpTranslate f t` is a.e. `x ↦ f (x + t)`.
* `CKMA.wiener_tauberian_real`: Wiener's Tauberian theorem on `L¹(ℝ)`.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory FourierTransform
open scoped FourierTransform

/-- Translation `x ↦ f (x + t)` of an `L¹` equivalence class on the real line, through the
measure-preserving composition map `Lp.compMeasurePreserving`. -/
@[expose]
def lpTranslate (f : Lp ℂ 1 (volume : Measure ℝ)) (t : ℝ) : Lp ℂ 1 (volume : Measure ℝ) :=
  Lp.compMeasurePreserving (E := ℂ) (p := 1) (fun x : ℝ ↦ x + t)
    (measurePreserving_add_right (volume : Measure ℝ) t) f

/-- `lpTranslate f t` is almost everywhere the function `x ↦ f (x + t)`. -/
theorem coeFn_lpTranslate (f : Lp ℂ 1 (volume : Measure ℝ)) (t : ℝ) :
    lpTranslate f t =ᵐ[volume] fun x ↦ f (x + t) :=
  Lp.coeFn_compMeasurePreserving _ _

open Filter Set
open scoped ENNReal SchwartzMap Topology

private abbrev L1Real := Lp ℂ 1 (volume : Measure ℝ)

private abbrev mulVolume : Measure (Multiplicative ℝ) := (volume : Measure ℝ)

private instance : mulVolume.IsMulLeftInvariant where
  map_mul_left_eq_self t := measurePreserving_add_left (volume : Measure ℝ) t.toAdd |>.map_eq

private instance : IsLocallyFiniteMeasure mulVolume :=
  inferInstanceAs (IsLocallyFiniteMeasure (volume : Measure ℝ))

private instance : mulVolume.InnerRegularCompactLTTop :=
  inferInstanceAs ((volume : Measure ℝ).InnerRegularCompactLTTop)

private instance : mulVolume.IsHaarMeasure where
  toIsMulLeftInvariant := inferInstance
  toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure ℝ))
  toIsOpenPosMeasure := inferInstanceAs ((volume : Measure ℝ).IsOpenPosMeasure)

/-- The translation operator with sign chosen so that convolution uses translations by `-t`. -/
private def translateOp (t : ℝ) : L1Real →L[ℂ] L1Real :=
  (Lp.leftTranslation mulVolume 1 ℂ (Multiplicative.ofAdd t)).toContinuousLinearEquiv.toContinuousLinearMap

private theorem translateOp_apply (t : ℝ) (f : L1Real) :
    translateOp t f = lpTranslate f (-t) := by
  apply Lp.ext
  have h := Lp.coeFn_leftTranslation (μ := mulVolume) (𝕜 := ℂ) (Multiplicative.ofAdd t) f
  filter_upwards [h, coeFn_lpTranslate f (-t)] with x hx hx'
  change _ = f (-t + x) at hx
  exact hx.trans (by simpa only [add_comm] using hx'.symm)

private theorem translateOp_zero : translateOp 0 = 1 := by
  ext f : 1
  change Lp.leftTranslation mulVolume 1 ℂ (1 : Multiplicative ℝ) f = f
  rw [map_one]
  rfl

private theorem translateOp_add (t u : ℝ) : translateOp (t + u) = translateOp t * translateOp u := by
  ext f : 1
  change Lp.leftTranslation mulVolume 1 ℂ (Multiplicative.ofAdd t * Multiplicative.ofAdd u) f =
    Lp.leftTranslation mulVolume 1 ℂ (Multiplicative.ofAdd t)
      (Lp.leftTranslation mulVolume 1 ℂ (Multiplicative.ofAdd u) f)
  rw [map_mul]
  rfl

private theorem norm_translateOp_apply (t : ℝ) (f : L1Real) : ‖translateOp t f‖ = ‖f‖ :=
  (Lp.leftTranslation mulVolume 1 ℂ (Multiplicative.ofAdd t)).norm_map f

private theorem continuous_translateOp_apply (f : L1Real) : Continuous (fun t : ℝ ↦ translateOp t f) :=
  Lp.continuous_leftTranslation_apply (μ := mulVolume) (𝕜 := ℂ) ENNReal.one_ne_top f

/-- Left convolution on `L¹(ℝ)`, as a bounded bilinear map. -/
private def convolveOp : L1Real →L[ℂ] L1Real →L[ℂ] L1Real :=
  Lp.convolutionL mulVolume 1 ENNReal.one_ne_top

private theorem convolveOp_apply (f g : L1Real) :
    convolveOp f g = ∫ t : ℝ, f t • translateOp t g :=
  Lp.convolutionL_apply (μ := mulVolume) (hp := ENNReal.one_ne_top) f g

private theorem integrable_smul_translateOp {f : ℝ → ℂ} (hf : Integrable f) (g : L1Real) :
    Integrable (fun t : ℝ ↦ f t • translateOp t g) :=
  Lp.integrable_smul_leftTranslation (μ := mulVolume) ENNReal.one_ne_top hf g

private theorem translateOp_convolveOp (t : ℝ) (f : L1Real) :
    translateOp t * convolveOp f = convolveOp (translateOp t f) := by
  ext g : 1
  exact Lp.leftTranslation_convolutionL (μ := mulVolume) (hp := ENNReal.one_ne_top)
    (Multiplicative.ofAdd t) f g

private theorem coeFn_convolveOp_of_ae_eq (f g : L1Real) {f₀ g₀ : ℝ → ℂ}
    (hf : f =ᵐ[volume] f₀) (hg : g =ᵐ[volume] g₀) :
    convolveOp f g =ᵐ[volume] convolution f₀ g₀ (ContinuousLinearMap.mul ℂ ℂ) := by
  have h := Lp.coeFn_convolutionL_of_ae_eq (μ := mulVolume) (hp := ENNReal.one_ne_top) f g hf hg
  filter_upwards [h] with x hx
  change (convolveOp f g : ℝ → ℂ) x = ∫ y : ℝ, f₀ y • g₀ (-y + x) at hx
  rw [hx, convolution_mul]
  congr 1
  funext y
  rw [sub_eq_add_neg, add_comm, smul_eq_mul]

private theorem convolveOp_comm (f g : L1Real) : convolveOp f g = convolveOp g f := by
  apply Lp.ext
  let m := ContinuousLinearMap.mul ℂ ℂ
  have h : convolution (⇑f) (⇑g) m volume = convolution (⇑g) (⇑f) m volume :=
    convolution_symm m (ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ mul_comm y x)
  exact (coeFn_convolveOp_of_ae_eq f g .rfl .rfl).trans
    ((Filter.EventuallyEq.of_eq h).trans (coeFn_convolveOp_of_ae_eq g f .rfl .rfl).symm)

private theorem convolveOp_schwartz (f g : 𝓢(ℝ, ℂ)) :
    convolveOp (f.toLp 1) (g.toLp 1) =
      (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g).toLp 1 := by
  apply Lp.ext
  refine (coeFn_convolveOp_of_ae_eq _ _ (f.coeFn_toLp 1) (g.coeFn_toLp 1)).trans ?_
  rw [← funext (SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) f g)]
  exact (SchwartzMap.coeFn_toLp (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g) 1).symm

/-- Fourier evaluation at a fixed frequency, on the space of integrable functions. -/
private def fourierEval (ξ : ℝ) : L1Real →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ ξ).comp (Real.Lp.fourierTransformCLM ℝ ℂ)

private theorem fourierEval_apply (ξ : ℝ) (f : L1Real) :
    fourierEval ξ f = 𝓕 (fun x : ℝ ↦ f x) ξ := rfl

private theorem fourierEval_translateOp (ξ t : ℝ) (f : L1Real) :
    fourierEval ξ (translateOp t f) = (𝐞 (-(t * ξ)) : ℂ) * fourierEval ξ f := by
  have h := Lp.coeFn_leftTranslation (μ := mulVolume) (𝕜 := ℂ) (Multiplicative.ofAdd t) f
  change (translateOp t f : ℝ → ℂ) =ᵐ[volume] (fun x : ℝ ↦ f (-t + x)) at h
  rw [fourierEval_apply, Real.fourier_congr_ae h, fourierEval_apply,
    Real.fourier_real_eq, Real.fourier_real_eq, ← integral_add_left_eq_self
      (fun x : ℝ ↦ 𝐞 (-(x * ξ)) • f (-t + x)) t, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [neg_add_cancel_left, add_mul, neg_add, AddChar.map_add_eq_mul, Circle.smul_def, Circle.coe_mul,
    Circle.smul_def]
  exact mul_assoc (↑(𝐞 (-(t * ξ))) : ℂ) (↑(𝐞 (-(x * ξ))) : ℂ) (f x)

/-- A smooth compactly supported frequency cutoff equal to one on a prescribed ball. -/
private theorem exists_schwartz_cutoff {R : ℝ} (hR : 0 < R) :
    ∃ χ : 𝓢(ℝ, ℂ), HasCompactSupport χ ∧ ∀ x ∈ Metric.closedBall (0 : ℝ) R, χ x = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, by linarith⟩
  have hb : HasCompactSupport (fun x : ℝ ↦ (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let χ := hb.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  exact ⟨χ, hb, fun x hx ↦ by change (b x : ℂ) = 1; rw [b.one_of_mem_closedBall hx, Complex.ofReal_one]⟩

private theorem fourierEval_schwartz (ξ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    fourierEval ξ (f.toLp 1) = (𝓕 f) ξ := by
  rw [fourierEval_apply, Real.fourier_congr_ae (f.coeFn_toLp 1), SchwartzMap.fourier_coe]

/-- An approximate identity obtained by dilating the inverse Fourier transform of a cutoff. -/
private theorem tendsto_convolveOp_schwartz_dilate
    (χ : 𝓢(ℝ, ℂ)) (hχ : χ 0 = 1) (g : L1Real)
    (k : ℕ → 𝓢(ℝ, ℂ))
    (hk : ∀ (n : ℕ) (x : ℝ), k n x = 𝓕⁻ (fun y : ℝ ↦ χ (((n : ℝ) + 1)⁻¹ • y)) x) :
    Tendsto (fun n ↦ convolveOp ((k n).toLp 1) g) atTop (𝓝 g) := by
  let q : 𝓢(ℝ, ℂ) := 𝓕⁻ χ
  have hq : ∫ x : ℝ, q x = 1 := by
    have h : (𝓕 q : 𝓢(ℝ, ℂ)) 0 = χ 0 :=
      congrArg (fun f : 𝓢(ℝ, ℂ) ↦ f 0)
        (fourier_fourierInv_eq (F := 𝓢(ℝ, ℂ)) χ)
    rw [hχ] at h
    simpa only [SchwartzMap.fourier_coe, Real.fourier_real_eq, mul_zero, neg_zero,
      AddChar.map_zero_eq_one, one_smul] using h
  let c (n : ℕ) : ℝ := (n : ℝ) + 1
  have hc (n : ℕ) : 0 < c n := by dsimp [c]; positivity
  have hka (n : ℕ) (x : ℝ) : k n x = c n • q (c n * x) := by
    rw [hk, TauCeti.fourierInv_comp_smul]
    change |((c n)⁻¹) ^ Module.finrank ℝ ℝ|⁻¹ • 𝓕⁻ (⇑χ) (((c n)⁻¹)⁻¹ • x) = _
    simp only [Module.finrank_self, pow_one, inv_inv, abs_of_pos (inv_pos.mpr (hc n)),
      smul_eq_mul, q, SchwartzMap.fourierInv_coe]
  have hrep (n : ℕ) : convolveOp ((k n).toLp 1) g =
      ∫ y : ℝ, q y • translateOp (y / c n) g := by
    rw [convolveOp_apply]
    have hchange := Measure.integral_comp_mul_left
      (fun y : ℝ ↦ q y • translateOp (y / c n) g) (c n)
    have hrepr : (fun x : ℝ ↦ k n x • translateOp x g) =
        fun x : ℝ ↦ c n • (q (c n * x) • translateOp (c n * x / c n) g) := by
      funext x
      rw [hka, mul_div_cancel_left₀ _ (hc n).ne', smul_assoc]
    calc
      _ = ∫ x : ℝ, k n x • translateOp x g :=
        integral_congr_ae (by
          filter_upwards [(k n).coeFn_toLp 1 (volume : Measure ℝ)] with x hx
          rw [hx])
      _ = _ := by
        rw [hrepr, integral_smul, hchange, abs_of_pos (inv_pos.mpr (hc n)), smul_smul,
          mul_inv_cancel₀ (hc n).ne', one_smul]
  simp_rw [hrep]
  have hlim : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by show (n : ℝ) ≤ (n : ℝ) + 1; linarith)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpoint (y : ℝ) : Tendsto (fun n ↦ q y • translateOp (y / c n) g) atTop
      (𝓝 (q y • g)) := by
    have hy := (tendsto_const_nhds (x := y)).mul (tendsto_inv_atTop_zero.comp hlim)
    simp only [mul_zero] at hy
    simpa only [translateOp_zero, one_apply_eq_self, Function.comp_def, div_eq_mul_inv] using
      ((continuous_translateOp_apply g).continuousAt.tendsto.comp hy).const_smul (q y)
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := fun (n : ℕ) (y : ℝ) ↦ q y • translateOp (y / c n) g)
    (f := fun y : ℝ ↦ q y • g) (fun y : ℝ ↦ ‖q y‖ * ‖g‖)
    (Eventually.of_forall fun n ↦
      (q.continuous.smul ((continuous_translateOp_apply g).comp
        (continuous_id.div_const _))).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun y ↦
      le_of_eq (by rw [norm_smul, norm_translateOp_apply]))
    (q.integrable.norm.mul_const _) (Eventually.of_forall hpoint)
  rwa [integral_smul_const, hq, one_smul] at hd

/-- Functions with a smooth compactly supported Fourier transform are dense in `L¹(ℝ)`. -/
private theorem exists_schwartz_fourier_hasCompactSupport_not_mem
    (P : Submodule ℂ L1Real) (hclosed : IsClosed (P : Set L1Real)) (hP : P ≠ ⊤) :
    ∃ g : 𝓢(ℝ, ℂ), HasCompactSupport (𝓕 g : 𝓢(ℝ, ℂ)) ∧ g.toLp 1 volume ∉ P := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 1 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.one_ne_top
  obtain ⟨g, hg⟩ : ∃ g : 𝓢(ℝ, ℂ), g.toLp 1 volume ∉ P := by
    by_contra! h
    exact hP (top_unique fun x _ ↦ closure_minimal
      (show range (SchwartzMap.toLpCLM ℝ ℂ 1 (volume : Measure ℝ)) ⊆ P from by
        rintro _ ⟨x, rfl⟩
        exact h x) hclosed (hdense x))
  obtain ⟨χ, hχ, hχ₁⟩ := exists_schwartz_cutoff (R := 1) zero_lt_one
  have hχ₀ : χ 0 = 1 := hχ₁ _ (Metric.mem_closedBall_self zero_le_one)
  let e (n : ℕ) : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfNeZero ℝ ℝ ((n : ℝ) + 1)⁻¹ (by positivity)).toContinuousLinearEquiv
  let k (n : ℕ) : 𝓢(ℝ, ℂ) := 𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (e n) χ)
  have hk (n : ℕ) (x : ℝ) : k n x = 𝓕⁻ (fun y : ℝ ↦ χ (((n : ℝ) + 1)⁻¹ • y)) x := by
    simp only [k, SchwartzMap.fourierInv_coe, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    rfl
  let w (n : ℕ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (k n) g
  have hw (n : ℕ) : HasCompactSupport (𝓕 (w n) : 𝓢(ℝ, ℂ)) := by
    rw [show (𝓕 (w n) : 𝓢(ℝ, ℂ)) = SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
        (𝓕 (k n)) (𝓕 g) from SchwartzMap.fourier_convolution _ _ _]
    have hc : HasCompactSupport (fun x : ℝ ↦ χ (e n x)) :=
      hχ.comp_homeomorph (e n).toHomeomorph
    have hs (x : ℝ) : (𝓕 (k n) : 𝓢(ℝ, ℂ)) x = χ (e n x) := by
      simp [k]
    apply hc.mono
    intro x hx
    change SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (𝓕 (k n)) (𝓕 g) x ≠ 0 at hx
    rw [SchwartzMap.pairing_apply_apply, hs] at hx
    intro h
    change χ (e n x) = 0 at h
    exact hx (by rw [h, map_zero, zero_apply])
  have ht := tendsto_convolveOp_schwartz_dilate χ hχ₀ (g.toLp 1) k hk
  simp only [convolveOp_schwartz] at ht
  change Tendsto (fun n ↦ (w n).toLp 1 volume) atTop (𝓝 (g.toLp 1 volume)) at ht
  by_contra! h
  exact hg (hclosed.mem_of_tendsto ht (Eventually.of_forall fun n ↦ h (w n) (hw n)))

/-- A function with smooth compactly supported Fourier transform has a convolution unit
whose Fourier transform is a compactly supported cutoff for that support. -/
private theorem exists_convolveOp_schwartz_eq_self
    (g : 𝓢(ℝ, ℂ)) (hg : HasCompactSupport (𝓕 g : 𝓢(ℝ, ℂ))) :
    ∃ q : L1Real, convolveOp q (g.toLp 1) = g.toLp 1 := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hg.isBounded
  let R := max r 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨χ, _, hχ⟩ := exists_schwartz_cutoff hR
  let q : 𝓢(ℝ, ℂ) := 𝓕⁻ χ
  refine ⟨q.toLp 1, (convolveOp_schwartz q g).trans ?_⟩
  apply congrArg (fun x : 𝓢(ℝ, ℂ) ↦ x.toLp 1 volume)
  apply (fourierEquiv ℂ 𝓢(ℝ, ℂ)).injective
  change (𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) q g) : 𝓢(ℝ, ℂ)) = 𝓕 g
  ext ξ
  rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
  have hq : (𝓕 q : 𝓢(ℝ, ℂ)) = χ := fourier_fourierInv_eq χ
  rw [hq]
  change χ ξ * (𝓕 g : 𝓢(ℝ, ℂ)) ξ = (𝓕 g : 𝓢(ℝ, ℂ)) ξ
  by_cases hz : (𝓕 g : 𝓢(ℝ, ℂ)) ξ = 0
  · rw [hz, mul_zero]
  · rw [hχ ξ (Metric.closedBall_subset_closedBall (le_max_left r 1)
      (hr (subset_closure hz))), one_mul]

/-- The commutative Banach algebra used to study characters of convolution and translation. -/
private def translationAlgebra : Subalgebra ℂ (L1Real →L[ℂ] L1Real) :=
  Subalgebra.centralizer ℂ (range translateOp).centralizer

private instance : NormedCommRing translationAlgebra where
  __ := (inferInstance : NormedRing translationAlgebra)
  mul_comm A B := by
    have h : range translateOp ⊆ (range translateOp).centralizer := by
      rintro _ ⟨t, rfl⟩
      rintro _ ⟨u, rfl⟩
      rw [← translateOp_add, ← translateOp_add, add_comm]
    exact Subtype.ext (B.2 A (Set.centralizer_subset h A.2))

private instance : CompleteSpace translationAlgebra :=
  (Set.isClosed_centralizer _).completeSpace_coe

private def algebraTranslate (t : ℝ) : translationAlgebra :=
  ⟨translateOp t, Set.subset_centralizer_centralizer ⟨t, rfl⟩⟩

private theorem algebraTranslate_zero : algebraTranslate 0 = 1 :=
  Subtype.ext translateOp_zero

private theorem algebraTranslate_add (s t : ℝ) :
    algebraTranslate (s + t) = algebraTranslate s * algebraTranslate t :=
  Subtype.ext (translateOp_add s t)

private theorem norm_algebraTranslate_le (t : ℝ) : ‖algebraTranslate t‖ ≤ 1 := by
  change ‖translateOp t‖ ≤ 1
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [norm_translateOp_apply, one_mul]

private def algebraConvolve (f : L1Real) : translationAlgebra := by
  refine ⟨convolveOp f, ?_⟩
  intro A hA
  ext g : 1
  change A (convolveOp f g) = convolveOp f (A g)
  rw [convolveOp_apply, convolveOp_apply, ← A.integral_comp_comm
    (integrable_smul_translateOp (L1.integrable_coeFn f) g)]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul]
  exact congrArg (f t • ·) (DFunLike.congr_fun (hA _ ⟨t, rfl⟩).symm g)

private theorem algebraTranslate_mul_algebraConvolve (t : ℝ) (q : L1Real) :
    algebraTranslate t * algebraConvolve q = algebraConvolve (translateOp t q) :=
  Subtype.ext (translateOp_convolveOp t q)

private theorem continuous_algebraTranslate_mul_algebraConvolve (q : L1Real) :
    Continuous fun t : ℝ ↦ algebraTranslate t * algebraConvolve q := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  simp_rw [Function.comp_def, algebraTranslate_mul_algebraConvolve]
  exact convolveOp.continuous.comp (continuous_translateOp_apply q)

private theorem integrable_smul_algebraTranslate_mul_algebraConvolve (f q : L1Real) :
    Integrable (fun t : ℝ ↦ f t • (algebraTranslate t * algebraConvolve q)) := by
  refine ((L1.integrable_coeFn f).norm.mul_const ‖algebraConvolve q‖).mono'
    ((L1.integrable_coeFn f).aestronglyMeasurable.smul
      (continuous_algebraTranslate_mul_algebraConvolve q).aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  change ‖f t • (translateOp t * convolveOp q)‖ ≤ ‖f t‖ * ‖algebraConvolve q‖
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    ‖translateOp t * convolveOp q‖ ≤ ‖algebraTranslate t‖ * ‖algebraConvolve q‖ :=
      norm_mul_le _ _
    _ ≤ 1 * ‖algebraConvolve q‖ :=
      mul_le_mul_of_nonneg_right (norm_algebraTranslate_le t) (norm_nonneg _)
    _ = ‖algebraConvolve q‖ := one_mul _

private theorem algebraConvolve_mul_eq_integral (f q : L1Real) :
    algebraConvolve f * algebraConvolve q =
      ∫ t : ℝ, f t • (algebraTranslate t * algebraConvolve q) := by
  have hi := integrable_smul_algebraTranslate_mul_algebraConvolve f q
  apply Subtype.ext
  ext g : 1
  let ev : translationAlgebra →L[ℂ] L1Real :=
    (ContinuousLinearMap.apply ℂ L1Real g).comp translationAlgebra.toSubmodule.subtypeL
  change convolveOp f (convolveOp q g) = ev (∫ t : ℝ, f t • (algebraTranslate t * algebraConvolve q))
  rw [← ev.integral_comp_comm hi, convolveOp_apply]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul]
  rfl

/-- On translation operators a character that sees a convolution is a Fourier character. -/
private theorem exists_fourierChar_eq_algebraTranslate
    (φ : WeakDual.characterSpace ℂ translationAlgebra) {q : L1Real} (hq : φ (algebraConvolve q) = 1) :
    ∃ ξ : ℝ, ∀ t : ℝ, φ (algebraTranslate t) = (𝐞 (-(t * ξ)) : ℂ) := by
  let h (t : ℝ) := φ (algebraTranslate t)
  have hzero : h 0 = 1 := by simp [h, algebraTranslate_zero]
  have hadd (t u : ℝ) : h (t + u) = h t * h u := by
    simp only [h, algebraTranslate_add, map_mul]
  have hn (t : ℝ) : h t ≠ 0 := by
    have ht := hadd t (-t)
    rw [add_neg_cancel, hzero] at ht
    intro hz
    rw [hz, zero_mul] at ht
    exact one_ne_zero ht
  have hc : Continuous h := by
    have hh := (map_continuous φ).comp (continuous_algebraTranslate_mul_algebraConvolve q)
    simpa only [Function.comp_def, map_mul, hq, mul_one, h] using hh
  let u : Multiplicative ℝ →* ℂˣ :=
    { toFun := fun t ↦ Units.mk0 (h t.toAdd) (hn t.toAdd)
      map_one' := Units.ext hzero
      map_mul' := fun t v ↦ Units.ext (hadd t.toAdd v.toAdd) }
  let U : ContinuousMonoidHom (Multiplicative ℝ) ℂˣ :=
    { toMonoidHom := u
      continuous_toFun := Continuous.of_coeHom_comp (f := u) hc }
  obtain ⟨z, hz, _⟩ := TauCeti.existsUnique_eq_expUnitHom_complex U
  have hExp (t : ℝ) : h t = Complex.exp ((t : ℂ) * z) := by
    rw [← TauCeti.coe_expUnitHom_complex, ← hz]
    rfl
  have hb (t : ℝ) : ‖h t‖ ≤ 1 := by
    calc
      ‖h t‖ ≤ ‖algebraTranslate t‖ * ‖(1 : translationAlgebra)‖ :=
        AlgHom.norm_apply_le_self_mul_norm_one φ _
      _ ≤ 1 * 1 := mul_le_mul (norm_algebraTranslate_le t)
        ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _
  have hzre : z.re = 0 := by
    have hp := hb 1
    have hm := hb (-1)
    rw [hExp, Complex.norm_exp, Real.exp_le_one_iff] at hp hm
    simp only [Complex.ofReal_one, one_mul] at hp
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, Complex.neg_re] at hm
    exact le_antisymm hp (neg_nonpos.mp hm)
  have hz' : z = (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hzre]
  refine ⟨-(z.im / (2 * Real.pi)), fun t ↦ ?_⟩
  change h t = _
  rw [hExp, Real.fourierChar_apply]
  nth_rewrite 1 [hz']
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

private theorem fourierEval_eq_character_algebraConvolve
    (φ : WeakDual.characterSpace ℂ translationAlgebra) {q : L1Real}
    (hq : φ (algebraConvolve q) = 1) :
    ∃ ξ : ℝ, ∀ f : L1Real, φ (algebraConvolve f) = fourierEval ξ f := by
  obtain ⟨ξ, hξ⟩ := exists_fourierChar_eq_algebraTranslate φ hq
  refine ⟨ξ, fun f ↦ ?_⟩
  have hi := integrable_smul_algebraTranslate_mul_algebraConvolve f q
  calc
    φ (algebraConvolve f) = φ (algebraConvolve f * algebraConvolve q) := by
      rw [map_mul, hq, mul_one]
    _ = ∫ t : ℝ, φ (f t • (algebraTranslate t * algebraConvolve q)) := by
      rw [algebraConvolve_mul_eq_integral]
      let e := WeakDual.CharacterSpace.toCLM φ
      change e (∫ t : ℝ, f t • (algebraTranslate t * algebraConvolve q)) =
        ∫ t : ℝ, e (f t • (algebraTranslate t * algebraConvolve q))
      exact (e.integral_comp_comm hi).symm
    _ = fourierEval ξ f := by
      rw [fourierEval_apply, Real.fourier_real_eq]
      apply integral_congr_ae
      filter_upwards with t
      rw [map_smul, map_mul, hq, mul_one, hξ, Circle.smul_def]
      exact mul_comm (f t) (↑(𝐞 (-(t * ξ))) : ℂ)

private theorem convolveOp_mem_translationSpan (f g : L1Real) :
    convolveOp f g ∈ (Submodule.span ℂ (range (lpTranslate f))).topologicalClosure := by
  let P := (Submodule.span ℂ (range (lpTranslate f))).topologicalClosure
  have hclosed : IsClosed (P : Set L1Real) := Submodule.isClosed_topologicalClosure _
  let _ : IsClosed (P : Set L1Real) := hclosed
  apply (Submodule.Quotient.mk_eq_zero P).mp
  change P.mkQL (convolveOp f g) = 0
  rw [convolveOp_comm, convolveOp_apply, ← P.mkQL.integral_comp_comm
    (integrable_smul_translateOp (L1.integrable_coeFn g) f)]
  have h (t : ℝ) : translateOp t f ∈ P := by
    rw [translateOp_apply]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨-t, rfl⟩)
  have hq (t : ℝ) : P.mkQL (translateOp t f) = 0 :=
    (Submodule.Quotient.mk_eq_zero P).mpr (h t)
  simp_rw [map_smul, hq, smul_zero]
  exact integral_zero _ _

set_option maxHeartbeats 400000 in
/-- A proper closed span of translates yields a character that kills convolution by `f`.
A convolution unit on a band-limited vector makes the character detect convolution. -/
private theorem exists_character_algebraConvolve_eq_zero_of_span_ne_top (f : L1Real)
    (hP : (Submodule.span ℂ (range (lpTranslate f))).topologicalClosure ≠ ⊤) :
    ∃ (φ : WeakDual.characterSpace ℂ translationAlgebra) (q : L1Real),
      φ (algebraConvolve q) = 1 ∧ φ (algebraConvolve f) = 0 := by
  let P := (Submodule.span ℂ (range (lpTranslate f))).topologicalClosure
  obtain ⟨g, hfg, hg⟩ := exists_schwartz_fourier_hasCompactSupport_not_mem P
    (Submodule.isClosed_topologicalClosure _) hP
  obtain ⟨q, hq⟩ := exists_convolveOp_schwartz_eq_self g hfg
  let v := g.toLp 1 volume
  let A := algebraConvolve f
  let B := 1 - algebraConvolve q
  let eval (D : translationAlgebra) : L1Real := (D : L1Real →L[ℂ] L1Real) v
  have hevalB : eval B = 0 := by
    change v - convolveOp q v = 0
    rw [hq, sub_self]
  let J : Ideal translationAlgebra :=
    { carrier := {D | ∀ T : translationAlgebra, eval (D * T) ∈ P}
      zero_mem' := fun T ↦ by
        rw [zero_mul]
        exact P.zero_mem
      add_mem' := fun {D E} hD hE T ↦ by
        rw [add_mul]
        exact P.add_mem (hD T) (hE T)
      smul_mem' := fun T D hD E ↦ by
        change eval ((T * D) * E) ∈ P
        rw [mul_comm T D, mul_assoc]
        exact hD (T * E) }
  have hJA : A ∈ J := fun T ↦ convolveOp_mem_translationSpan f ((T : L1Real →L[ℂ] L1Real) v)
  have hJB : B ∈ J := by
    intro T
    rw [mul_comm]
    change (T : L1Real →L[ℂ] L1Real) (eval B) ∈ P
    rw [hevalB, map_zero]
    exact P.zero_mem
  have hJ : J ≠ ⊤ := by
    intro htop
    have hOne := (Ideal.eq_top_iff_one J).mp htop
    have hEval : eval (1 * 1) ∈ P := hOne 1
    rw [mul_one] at hEval
    exact hg hEval
  obtain ⟨M, hM, hJM⟩ := J.exists_le_maximal hJ
  let _ : M.IsMaximal := hM
  let φ := M.toCharacterSpace
  have hφB : φ B = 0 := Ideal.toCharacterSpace_apply_eq_zero_of_mem M (hJM hJB)
  change φ (1 - algebraConvolve q) = 0 at hφB
  rw [map_sub, map_one, sub_eq_zero] at hφB
  exact ⟨φ, q, hφB.symm, Ideal.toCharacterSpace_apply_eq_zero_of_mem M (hJM hJA)⟩

/-- **20.41**, Wiener Tauberian density on the real line. The Fourier transform is the L¹
integral of an a.e. representative and the translation span is closed in L¹. -/
theorem wiener_tauberian_real (f : Lp ℂ 1 (volume : Measure ℝ)) :
    (∀ ξ : ℝ, 𝓕 (fun x : ℝ ↦ f x) ξ ≠ 0) ↔
      (Submodule.span ℂ (Set.range (lpTranslate f))).topologicalClosure = ⊤ := by
  constructor
  · intro hf
    by_contra hP
    obtain ⟨φ, q, hq, hφ⟩ := exists_character_algebraConvolve_eq_zero_of_span_ne_top f hP
    obtain ⟨ξ, hξ⟩ := fourierEval_eq_character_algebraConvolve φ hq
    exact hf ξ ((hξ f).symm.trans hφ)
  · intro hP ξ hξ
    let F := fourierEval ξ
    have hSpan : Submodule.span ℂ (range (lpTranslate f)) ≤ F.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩
      change fourierEval ξ (lpTranslate f t) = 0
      rw [← neg_neg t, ← translateOp_apply, fourierEval_translateOp]
      exact mul_eq_zero_of_right _ hξ
    have hClosedSpan := Submodule.topologicalClosure_minimal _ hSpan F.isClosed_ker
    rw [hP] at hClosedSpan
    obtain ⟨χ, _, hχ⟩ := exists_schwartz_cutoff (R := ‖ξ‖ + 1) (by positivity)
    let g : 𝓢(ℝ, ℂ) := 𝓕⁻ χ
    have hg : F (g.toLp 1) = 0 := hClosedSpan Submodule.mem_top
    have hξR : ξ ∈ Metric.closedBall (0 : ℝ) (‖ξ‖ + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    have hfg : (𝓕 g : 𝓢(ℝ, ℂ)) = χ := fourier_fourierInv_eq χ
    rw [show F = fourierEval ξ from rfl, fourierEval_schwartz, hfg, hχ ξ hξR] at hg
    exact one_ne_zero hg

end CKMA
