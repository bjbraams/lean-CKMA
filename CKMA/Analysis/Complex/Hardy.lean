/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Hardy.Basic
public import CKMA.Analysis.Complex.Hardy.BlaschkeBasic
public import Mathlib.Analysis.Complex.Poisson

import CKMA.Analysis.Complex.Hardy.AngularHerglotz
import CKMA.Analysis.Complex.Hardy.BlaschkeDivision
import CKMA.Analysis.Complex.Hardy.FiniteRadial
import CKMA.Analysis.Complex.Hardy.Majorant
import CKMA.Analysis.Complex.Hardy.Nontangential
import CKMA.Analysis.Complex.Hardy.Poisson
import CKMA.Analysis.Complex.Hardy.PoissonMeasure
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.RadialUniqueness
import TauCeti.Analysis.Contour.Primitive

/-!
# Analytic Hardy classes and canonical disk factors

Radial means over normalized angular measure define the finite-exponent Hardy gauge;
the bounded holomorphic class uses the disk supremum gauge. Boundary realization
includes nontangential limits, exact norm identities and finite-p radial convergence.
Blaschke products, singular inner factors and outer factors give canonical
factorization of nonzero Hardy functions. The infinity endpoint has no asserted
radial L∞ norm convergence.

Sources: GAPS 42.1 and 42.7.

## Main definitions

* `CKMA.unitCirclePoint`, `CKMA.normalizedAngularMeasure`: angular parametrization and normalized
  measure on the unit circle.
* `CKMA.hardyRadialMean`, `CKMA.hardyGauge`, `CKMA.MemHardyClass`: finite-exponent analytic Hardy
  gauge and membership predicate.
* `CKMA.diskSupGauge`, `CKMA.MemHardyInfinity`: disk supremum gauge and bounded holomorphic
  functions on the disk.
* `CKMA.HasNontangentialLimit`: nontangential boundary limit in every Stolz region.
* `CKMA.IsDiskInner`: inner functions on the disk.
* `CKMA.blaschkeFactor`, `CKMA.IsBlaschkeZeroList`, `CKMA.blaschkeProduct`: Blaschke factors,
  zero lists and products.
* `CKMA.singularInnerFactor`, `CKMA.outerFactor`: singular inner factor and outer factor, built
  from Mathlib's Herglotz–Riesz kernel `herglotzRieszKernel 0 z (unitCirclePoint t)`.

## Main results

* `CKMA.hardy_boundary_realization`, `CKMA.hardyInfinity_boundary_realization`: nontangential
  boundary values and norm identities, with radial `Lᵖ` convergence for finite `p` (**42.1**).
* `CKMA.exists_hardy_factorization`: canonical Blaschke–singular–outer factorization (**42.7**).
-/

public section

noncomputable section

namespace CKMA

open Filter Topology MeasureTheory
open scoped BigOperators ENNReal ComplexConjugate

section BoundaryInfinity

open Complex Metric Set

/-- The infinity endpoint has boundary values and the essential-supremum norm identity.
Radial convergence in `L∞` is deliberately not asserted. -/
theorem hardyInfinity_boundary_realization {f : ℂ → ℂ} (hf : MemHardyInfinity f) :
    ∃ g : ℝ → ℂ, Measurable g ∧ MemLp g ∞ normalizedAngularMeasure ∧
      (∀ᵐ t ∂normalizedAngularMeasure, HasNontangentialLimit f (unitCirclePoint t) (g t)) ∧
      diskSupGauge f = eLpNorm g ∞ normalizedAngularMeasure := by
  obtain ⟨g₀, hg₀, _, hb₀, hrep₀⟩ := exists_poissonIntegral_of_memHardyInfinity hf
  let M := (diskSupGauge f).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let g := fun t ↦ if ‖g₀ t‖ ≤ M then g₀ t else 0
  have hg : Measurable g := Measurable.ite
    (measurableSet_le hg₀.norm measurable_const) hg₀ measurable_const
  have hEq : g =ᵐ[normalizedAngularMeasure] g₀ := hb₀.mono fun t ht ↦ ite_eq_left ht
  have hb (t : ℝ) : ‖g t‖ ≤ M := by
    dsimp only [g]
    split_ifs with h
    · exact h
    · rwa [norm_zero]
  have hrep (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      f z = ∫ s, angularPoissonKernel z s • g s ∂normalizedAngularMeasure := by
    rw [hrep₀ z hz]
    exact integral_congr_ae (hEq.symm.mono fun s hs ↦ congrArg (angularPoissonKernel z s • ·) hs)
  have hlp : MemLp g ∞ normalizedAngularMeasure :=
    memLp_top_of_bound hg.aestronglyMeasurable M (.of_forall hb)
  refine ⟨g, hg, hlp, ?_, ?_⟩
  · have hloc := locallyIntegrable_of_measurable_norm_le hg hM hb
    filter_upwards [ae_mem_open_period_normalizedAngularMeasure,
      ae_tendsto_average_norm_sub_angle hloc] with t ht htave
    have hu := hasNontangentialLimit_poissonIntegral_at_lebesguePoint hg hM hb ht htave
    intro A hA
    refine (hu A hA).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hrep z hz.1).symm
  · refine (diskSupGauge_le_eLpNorm_of_poissonIntegral hg hrep).antisymm ?_
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable,
      ← ENNReal.ofReal_toReal hf.2]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun t ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hb t))

end BoundaryInfinity

section BoundaryFinite

open Complex Metric Set
open scoped Real

local notation "μ" => normalizedAngularMeasure

/-- A holomorphic disk function with a real pointwise norm bound lies in H∞. -/
private theorem memHardyInfinity_of_norm_bound {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f complexUnitDisk) {M : ℝ}
    (hM : ∀ z ∈ complexUnitDisk, ‖f z‖ ≤ M) :
    MemHardyInfinity f := by
  have h : diskSupGauge f ≤ ENNReal.ofReal M :=
    iSup_le fun z ↦ iSup_le fun hz ↦ ENNReal.ofReal_le_ofReal (hM z hz)
  exact ⟨hf, (h.trans_lt ENNReal.ofReal_lt_top).ne⟩

/-- A nonzero bounded holomorphic disk function has nonzero radial limits wherever the
limits exist, outside a set of angular measure zero. -/
private theorem ae_not_tendsto_radial_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f complexUnitDisk) {M : ℝ}
    (hM : ∀ z ∈ complexUnitDisk, ‖f z‖ ≤ M) {z : ℂ} (hz : z ∈ complexUnitDisk)
    (hne : f z ≠ 0) :
    ∀ᵐ t ∂μ, ¬ Tendsto (fun r : ℝ ↦ f ((r : ℂ) * unitCirclePoint t)) (𝓝[<] 1) (𝓝 0) := by
  apply normalizedAngularMeasure_absolutelyContinuous.ae_le
  change ∀ᵐ t ∂volume,
    ¬ Tendsto (fun r : ℝ ↦ f ((r : ℂ) * unitCirclePoint t)) (𝓝[<] 1) (𝓝 0)
  rw [ae_iff]
  push Not
  by_contra hE
  have hz0 := TauCeti.eqOn_const_ball_of_tendsto_circleMap (a := 0)
    hf hM hE (fun t ht ↦ by
      simpa only [mem_ofPred_eq, circleMap, zero_add, unitCirclePoint_def] using ht) hz
  exact hne hz0

/-- A positive-exponent holomorphic norm majorant yields a quotient of bounded disk functions
by multiplying by a negative power of one plus the majorant. -/
private theorem exists_bounded_multiplier_of_re_majorant {f H : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hH : DifferentiableOn ℂ H complexUnitDisk)
    (hmajor : ∀ z ∈ complexUnitDisk, ‖f z‖ ^ (p / 2) ≤ (H z).re) :
    ∃ J : ℂ → ℂ, DifferentiableOn ℂ J complexUnitDisk ∧
      (∀ z ∈ complexUnitDisk, J z ≠ 0) ∧
      (∀ z ∈ complexUnitDisk, ‖J z‖ ≤ 1) ∧
      (∀ z ∈ complexUnitDisk, ‖f z * J z‖ ≤ 1) := by
  let A (z : ℂ) := 1 + H z
  let J (z : ℂ) := A z ^ ((-(p / 2)⁻¹ : ℝ) : ℂ)
  have hA (z : ℂ) (hz : z ∈ complexUnitDisk) : 1 + ‖f z‖ ^ (p / 2) ≤ (A z).re := by
    simpa [A] using add_le_add_left (hmajor z hz) 1
  have hAre (z : ℂ) (hz : z ∈ complexUnitDisk) : 1 ≤ (A z).re :=
    (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)).trans (hA z hz)
  have hAn (z : ℂ) (hz : z ∈ complexUnitDisk) : 1 ≤ ‖A z‖ :=
    (hAre z hz).trans (re_le_norm _)
  have hdA : DifferentiableOn ℂ A complexUnitDisk := hH.const_add 1
  have hdJ : DifferentiableOn ℂ J complexUnitDisk :=
    hdA.cpow_const fun z hz ↦ Or.inl (zero_lt_one.trans_le (hAre z hz))
  have hJne (z : ℂ) (hz : z ∈ complexUnitDisk) : J z ≠ 0 :=
    cpow_ne_zero_iff.2 (Or.inl (norm_pos_iff.1 (zero_lt_one.trans_le (hAn z hz))))
  have hJnorm (z : ℂ) : ‖J z‖ = (‖A z‖ ^ (p / 2)⁻¹)⁻¹ := by
    dsimp [J]
    rw [Complex.norm_cpow_real, Real.rpow_neg (norm_nonneg _)]
  have hone (z : ℂ) (hz : z ∈ complexUnitDisk) : 1 ≤ ‖A z‖ ^ (p / 2)⁻¹ :=
    Real.one_le_rpow (hAn z hz) (by positivity)
  have hnorm (z : ℂ) (hz : z ∈ complexUnitDisk) : ‖J z‖ ≤ 1 := by
    rw [hJnorm]
    exact inv_le_one_of_one_le₀ (hone z hz)
  refine ⟨J, hdJ, hJne, hnorm, fun z hz ↦ ?_⟩
  have hbase := (le_add_of_nonneg_left (zero_le_one' ℝ)).trans ((hA z hz).trans (re_le_norm _))
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hbase
    (inv_nonneg.2 (half_pos hp).le)
  rw [Real.rpow_rpow_inv (norm_nonneg _) (half_pos hp).ne'] at hpow
  rw [norm_mul, hJnorm, ← div_eq_mul_inv]
  exact (div_le_one (zero_lt_one.trans_le (hone z hz))).2 hpow

/-- The nontangential limits of the bounded quotient data recover a boundary trace of the
original holomorphic function. -/
private theorem exists_measurable_nontangential_of_re_majorant {f H : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : DifferentiableOn ℂ f complexUnitDisk) (hH : DifferentiableOn ℂ H complexUnitDisk)
    (hmajor : ∀ z ∈ complexUnitDisk, ‖f z‖ ^ (p / 2) ≤ (H z).re) :
    ∃ g : ℝ → ℂ, Measurable g ∧
      ∀ᵐ t ∂μ, HasNontangentialLimit f (unitCirclePoint t) (g t) := by
  obtain ⟨J, hdJ, hJne, hbJ, hbF⟩ := exists_bounded_multiplier_of_re_majorant hp hH hmajor
  let F (z : ℂ) := f z * J z
  obtain ⟨j, hj, _, hjlim, _⟩ :=
    hardyInfinity_boundary_realization (memHardyInfinity_of_norm_bound hdJ hbJ)
  obtain ⟨b, hb, _, hblim, _⟩ :=
    hardyInfinity_boundary_realization (memHardyInfinity_of_norm_bound (hf.mul hdJ) hbF)
  have h0 : (0 : ℂ) ∈ complexUnitDisk := mem_ball_self one_pos
  refine ⟨fun t ↦ b t / j t, hb.div hj, ?_⟩
  filter_upwards [hjlim, hblim, ae_not_tendsto_radial_zero hdJ hbJ h0 (hJne 0 h0)]
    with t hjt hbt ht0
  have hjt0 : j t ≠ 0 := fun h ↦ ht0 (h ▸ hjt.radial)
  intro A hA
  refine ((hbt A hA).div (hjt A hA) hjt0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact mul_div_cancel_right₀ (f z) (hJne z hz.1)

/-- **42.1**, all finite positive exponents: boundary values, exact norm and radial `Lᵖ`
  convergence. -/
theorem hardy_boundary_realization {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf : MemHardyClass p f) :
    ∃ g : ℝ → ℂ, Measurable g ∧ MemLp g (ENNReal.ofReal p) normalizedAngularMeasure ∧
      (∀ᵐ t ∂normalizedAngularMeasure, HasNontangentialLimit f (unitCirclePoint t) (g t)) ∧
      hardyGauge p f = eLpNorm g (ENNReal.ofReal p) normalizedAngularMeasure ∧
      Tendsto (fun r : ℝ ↦ eLpNorm
        (fun t ↦ f ((r : ℂ) * unitCirclePoint t) - g t)
        (ENNReal.ofReal p) normalizedAngularMeasure) (𝓝[<] 1) (𝓝 0) := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  obtain ⟨h, _, hh, hmajor⟩ := exists_poisson_majorant_of_memHardyClass hp hf
  obtain ⟨H, hH, hRe⟩ := exists_differentiableOn_re_eq_angularPoissonIntegral
    (hh.integrable (by norm_num))
  obtain ⟨g, hg, hnt⟩ := exists_measurable_nontangential_of_re_majorant hp hf.1 hH
    (fun z hz ↦ (hRe z hz).symm ▸ hmajor z hz)
  obtain ⟨hLp, hmean, hconv⟩ :=
    tendsto_hardyRadialMean_and_eLpNorm_sub_of_radial_limit hp hf hh hmajor hg
      (hnt.mono fun _ ht ↦ ht.radial)
  exact ⟨g, hg, hLp, hnt, hardyGauge_eq_of_tendsto_hardyRadialMean hp hf hmean, hconv⟩

end BoundaryFinite

/-- Inner functions: bounded by one in the disk, with boundary modulus one almost everywhere. -/
@[expose]
def IsDiskInner (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f complexUnitDisk ∧ diskSupGauge f ≤ 1 ∧
    ∀ᵐ t ∂normalizedAngularMeasure,
      Tendsto (fun r : ℝ ↦ ‖f ((r : ℂ) * unitCirclePoint t)‖) (𝓝[<] 1) (𝓝 1)

/-- An inner function is holomorphic, bounded by one, with radial boundary modulus one a.e. -/
theorem isDiskInner_iff {f : ℂ → ℂ} : IsDiskInner f ↔
    DifferentiableOn ℂ f complexUnitDisk ∧ diskSupGauge f ≤ 1 ∧
      ∀ᵐ t ∂normalizedAngularMeasure,
        Tendsto (fun r : ℝ ↦ ‖f ((r : ℂ) * unitCirclePoint t)‖) (𝓝[<] 1) (𝓝 1) :=
  Iff.rfl

/-- Singular inner factor `exp (-∫ H(z, t) dμ(t))`, with the Herglotz–Riesz kernel
`H(z, t) = (e^{it} + z) / (e^{it} - z)`. No finiteness hypothesis is required. The Bochner integral
of a non-integrable integrand is `0`, so the value is `1` in that case. -/
@[expose]
def singularInnerFactor (μ : Measure ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) ∂μ)

/-- The singular inner factor is the exponential of minus the Herglotz integral of `μ`. -/
theorem singularInnerFactor_def (μ : Measure ℝ) (z : ℂ) : singularInnerFactor μ z =
    Complex.exp (-∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) ∂μ) :=
  rfl

/-- Outer factor `exp (∫ H(z, t) log h(t) dt / 2π)`, with the Herglotz–Riesz kernel
`H(z, t) = (e^{it} + z) / (e^{it} - z)`. Positivity and log-integrability of `h` are not required;
they belong to `exists_hardy_factorization`. `Real.log` of a nonpositive argument is `0`. A
non-integrable integrand integrates to `0`, and then the value is `1`. -/
@[expose]
def outerFactor (h : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp
    (∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) * Real.log (h t) ∂normalizedAngularMeasure)

/-- The outer factor is the exponential of the Herglotz integral of `log h`. -/
theorem outerFactor_def (h : ℝ → ℝ) (z : ℂ) : outerFactor h z = Complex.exp
    (∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) * Real.log (h t) ∂normalizedAngularMeasure) :=
  rfl

section ZeroFreeHardy

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Real

local notation "D" => complexUnitDisk
local notation "σ" => normalizedAngularMeasure
local notation "J" => Ioc (0 : ℝ) (2 * Real.pi)

/-- A zero-free holomorphic function on the disk admits a holomorphic logarithm. -/
theorem exists_differentiableOn_log_of_forall_ne_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f D) (hne : ∀ z ∈ D, f z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L D ∧ EqOn (Complex.exp ∘ L) f D := by
  have ha := hf.analyticOnNhd isOpen_ball
  have hLd : DifferentiableOn ℂ (logDeriv f) D := by
    exact fun z hz ↦
      (((ha z hz).deriv).div (ha z hz) (hne z hz)).differentiableAt.differentiableWithinAt
  exact TauCeti.Contour.exists_differentiableOn_eqOn_exp_comp_of_isExactOn isOpen_ball hf
    (by rintro ⟨z, hz, he⟩; exact hne z hz he) hLd.isExactOn_ball

/-- A positive power bounds the logarithm with a constant depending on its exponent. -/
private theorem log_le_inv_mul_rpow {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    Real.log x ≤ q⁻¹ * x ^ q := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx q)
  rw [Real.log_rpow hx] at h
  rw [← div_eq_inv_mul, le_div_iff₀ hq, mul_comm (Real.log x)]
  linarith

/-- The absolutely continuous part of a finite angular measure gives an integrable density,
and its singular part stays carried by the period. -/
private theorem integral_angularHerglotzKernel_decomposition {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hs : ν Jᶜ = 0) :
    ∃ (s : Measure ℝ) (g : ℝ → ℝ), IsFiniteMeasure s ∧ s Jᶜ = 0 ∧ s.MutuallySingular σ ∧
      Measurable g ∧ Integrable g σ ∧ ∀ z ∈ D,
        (∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) ∂ν) =
          (∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) * (g t : ℂ) ∂σ) +
            (∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) ∂s) := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  let s := ν.singularPart σ
  let f := ν.rnDeriv σ
  let g (t : ℝ) := (f t).toReal
  let νac := (σ).withDensity f
  have hA : νac + s = ν := ν.rnDeriv_add_singularPart σ
  have hν : νac ≤ ν := by rw [← hA]; exact Measure.le_add_right le_rfl
  let _ : IsFiniteMeasure νac := isFiniteMeasure_of_le ν hν
  let _ : IsFiniteMeasure s := isFiniteMeasure_of_le ν (ν.singularPart_le σ)
  have hg : Integrable g σ := by
    rw [← integrableOn_univ]
    exact Measure.integrableOn_toReal_rnDeriv (μ := ν) (ν := σ) (measure_ne_top ν univ)
  refine ⟨s, g, inferInstance, le_antisymm ((ν.singularPart_le σ Jᶜ).trans_eq hs) bot_le,
    Measure.mutuallySingular_singularPart ν σ, (Measure.measurable_rnDeriv ν σ).ennreal_toReal,
    hg, fun z hz ↦ ?_⟩
  let K (t : ℝ) := herglotzRieszKernel 0 z (unitCirclePoint t)
  change (∫ t, K t ∂ν) = (∫ t, K t * (g t : ℂ) ∂σ) + (∫ t, K t ∂s)
  rw [← hA, integral_add_measure (integrable_angularHerglotzKernel hz νac)
    (integrable_angularHerglotzKernel hz s)]
  congr 1
  rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ν σ)
    (Measure.rnDeriv_lt_top ν σ)]
  simp only [Complex.real_smul, mul_comm, g, f, K]

/-- Subtracting the Herglotz representation of the positive real difference between
a logarithm and its majorant leaves an integrable real angular density and a negative
singular measure. -/
private theorem exists_split_hardy_log_integral {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L D) {h : ℝ → ℝ} (hh : Integrable h σ)
    (hm : Measurable h)
    (hmajor : ∀ z ∈ D, (L z).re ≤ ∫ t, angularPoissonKernel z t * h t ∂σ) :
    ∃ (s : Measure ℝ) (ℓ : ℝ → ℝ) (b : ℝ),
      IsFiniteMeasure s ∧ s Jᶜ = 0 ∧ s.MutuallySingular σ ∧
      Measurable ℓ ∧ Integrable ℓ σ ∧ ∀ z ∈ D,
        L z = (∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) * (ℓ t : ℂ) ∂σ) -
          (∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) ∂s) - (b : ℂ) * I := by
  obtain ⟨H, hH, hre, hHrep⟩ := exists_differentiableOn_eq_angularHerglotzIntegral hh
  let V (z : ℂ) := H z - L z
  have hV : DifferentiableOn ℂ V D := hH.sub hL
  have hVre (z : ℂ) (hz : z ∈ D) : 0 ≤ (V z).re := by
    dsimp only [V, sub_re]
    rw [hre z hz]
    exact sub_nonneg.2 (hmajor z hz)
  obtain ⟨ν, hν, hνs, hrep⟩ := exists_isFiniteMeasure_eq_angularHerglotzIntegral_add hV hVre
  obtain ⟨s, g, hsf, hss, hsing, hgm, hg, hspl⟩ := integral_angularHerglotzKernel_decomposition hνs
  let ℓ (t : ℝ) := h t - g t
  refine ⟨s, ℓ, (V 0).im, hsf, hss, hsing, hm.sub hgm, hh.sub hg, fun z hz ↦ ?_⟩
  have hfields := hrep z hz
  rw [hspl z hz] at hfields
  have hsplit : (∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) * (ℓ t : ℂ) ∂σ) =
      (∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) * (h t : ℂ) ∂σ) -
        (∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) * (g t : ℂ) ∂σ) := by
    simp only [ℓ, ofReal_sub, mul_sub]
    exact integral_sub (integrable_angularHerglotzKernel_mul hh hz)
      (integrable_angularHerglotzKernel_mul hg hz)
  rw [hsplit, ← hHrep z hz]
  dsimp only [V] at hfields ⊢
  linear_combination -hfields

/-- The Hardy Poisson majorant supplies an integrable real boundary majorant for the real
part of a holomorphic logarithm. -/
private theorem exists_log_poisson_majorant {p : ℝ} (hp : 0 < p) {f L : ℂ → ℂ}
    (hf : MemHardyClass p f) (hLexp : EqOn (Complex.exp ∘ L) f D) :
    ∃ h : ℝ → ℝ, Measurable h ∧ Integrable h σ ∧
      ∀ z ∈ D, (L z).re ≤ ∫ t, angularPoissonKernel z t * h t ∂σ := by
  let _ := isProbabilityMeasure_normalizedAngularMeasure
  obtain ⟨h, hm, hLp, hmajor⟩ := exists_poisson_majorant_of_memHardyClass hp hf
  let a := (p / 2)⁻¹
  refine ⟨fun t ↦ a * h t, measurable_const.mul hm, (hLp.integrable (by norm_num)).const_mul a,
    fun z hz ↦ ?_⟩
  have he : Complex.exp (L z) = f z := hLexp hz
  have hn : 0 < ‖f z‖ := by rw [← he, Complex.norm_exp]; positivity
  have hRe : (L z).re = Real.log ‖f z‖ := by rw [← he, Complex.norm_exp, Real.log_exp]
  have hlog := log_le_inv_mul_rpow hn (half_pos hp)
  calc
    _ ≤ a * ‖f z‖ ^ (p / 2) := hRe ▸ hlog
    _ ≤ a * ∫ t, angularPoissonKernel z t * h t ∂σ :=
      mul_le_mul_of_nonneg_left (hmajor z hz) (inv_nonneg.2 (half_pos hp).le)
    _ = _ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by ring)

/-- Real parts of the two Herglotz integrals give the radial modulus limit outside an angular
null set. -/
private theorem ae_tendsto_norm_hardy_radial_of_log_data {f L : ℂ → ℂ}
    (he : EqOn (Complex.exp ∘ L) f D) {ℓ : ℝ → ℝ} (hm : Measurable ℓ) (hℓ : Integrable ℓ σ)
    {s : Measure ℝ} [IsFiniteMeasure s] (hss : s Jᶜ = 0) (hsing : s.MutuallySingular σ)
    {b : ℝ} (hL : ∀ z ∈ D,
      L z = (∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) * (ℓ t : ℂ) ∂σ) -
        (∫ t, herglotzRieszKernel 0 z (unitCirclePoint t) ∂s) - (b : ℂ) * I) :
    ∀ᵐ t ∂σ, Tendsto (fun r : ℝ ↦ ‖f ((r : ℂ) * unitCirclePoint t)‖) (𝓝[<] 1)
      (𝓝 (Real.exp (ℓ t))) := by
  filter_upwards [ae_tendsto_radial_angularPoissonIntegral_of_integrable hm hℓ,
    ae_tendsto_radial_angularPoissonIntegral_singular hss hsing] with t ha hs
  have hh := (Real.continuous_exp.tendsto (ℓ t - 0)).comp (ha.sub hs)
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  have hz : ((r : ℂ) * unitCirclePoint t) ∈ D := by
    rw [mem_ball_zero_iff, norm_mul, norm_unitCirclePoint, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le]
    exact hr.2
  rw [← show Complex.exp (L ((r : ℂ) * unitCirclePoint t)) = _ from he hz,
    Complex.norm_exp, hL _ hz]
  simp only [sub_re, re_integral_angularHerglotzKernel_mul hℓ hz,
    re_integral_angularHerglotzKernel hz s, mul_re, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, zero_mul, sub_zero, Function.comp_apply]

/-- A zero-free Hardy function has a singular inner factor and an outer factor with
integrable logarithm and Lᵖ modulus. -/
theorem exists_hardy_factorization_of_forall_ne_zero {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf : MemHardyClass p f) (hne : ∀ z ∈ D, f z ≠ 0) :
    ∃ (c : ℂ) (s : Measure ℝ) (h : ℝ → ℝ), ‖c‖ = 1 ∧ IsFiniteMeasure s ∧
      s Jᶜ = 0 ∧ s.MutuallySingular σ ∧ Measurable h ∧ (∀ᵐ t ∂σ, 0 < h t) ∧
      Integrable (fun t ↦ Real.log (h t)) σ ∧ MemLp h (ENNReal.ofReal p) σ ∧
      ∀ z ∈ D, f z = c * singularInnerFactor s z * outerFactor h z := by
  obtain ⟨L, hL, he⟩ := exists_differentiableOn_log_of_forall_ne_zero hf.1 hne
  obtain ⟨g, hgm, hg, hmajor⟩ := exists_log_poisson_majorant hp hf he
  obtain ⟨s, ℓ, b, hs, hss, hsing, hm, hℓ, hEq⟩ :=
    exists_split_hardy_log_integral hL hg hgm hmajor
  let c := Complex.exp (-(b : ℂ) * I)
  let h (t : ℝ) := Real.exp (ℓ t)
  have hh (t : ℝ) : Real.log (h t) = ℓ t := Real.log_exp _
  have hrad := ae_tendsto_norm_hardy_radial_of_log_data he hm hℓ hss hsing hEq
  obtain ⟨φ, _, hLp, hNT, _, _⟩ := hardy_boundary_realization hp hf
  have hnorm : (fun t ↦ ‖φ t‖) =ᵐ[σ] h := by
    filter_upwards [hrad, hNT] with t h₁ h₂
    exact tendsto_nhds_unique h₂.radial.norm h₁
  refine ⟨c, s, h, ?_, hs, hss, hsing, Real.measurable_exp.comp hm,
    ae_of_all _ fun t ↦ Real.exp_pos _, ?_, hLp.norm.ae_eq hnorm, fun z hz ↦ ?_⟩
  · simp [c, Complex.norm_exp, mul_re]
  · simpa only [hh] using hℓ
  rw [← show Complex.exp (L z) = f z from he hz, hEq z hz,
    singularInnerFactor_def, outerFactor_def]
  simp only [hh, c, sub_eq_add_neg, Complex.exp_add, neg_mul]
  ring

end ZeroFreeHardy

/-- **42.7**, existence of the canonical factorization; uniqueness up to a unimodular constant is
not stated. The singular measure is supported on one half-open angular period to avoid duplicate
endpoint data. -/
theorem exists_hardy_factorization {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf : MemHardyClass p f) (hne : ∃ z ∈ complexUnitDisk, f z ≠ 0) :
    ∃ (c : ℂ) (a : ℕ → Option ℂ) (μ : Measure ℝ) (h : ℝ → ℝ),
      ‖c‖ = 1 ∧ IsBlaschkeZeroList a ∧ IsFiniteMeasure μ ∧
      μ (Set.Ioc 0 (2 * Real.pi))ᶜ = 0 ∧ μ.MutuallySingular normalizedAngularMeasure ∧
      Measurable h ∧ (∀ᵐ t ∂normalizedAngularMeasure, 0 < h t) ∧
      Integrable (fun t ↦ Real.log (h t)) normalizedAngularMeasure ∧
      MemLp h (ENNReal.ofReal p) normalizedAngularMeasure ∧
      ∀ z ∈ complexUnitDisk,
        f z = c * blaschkeProduct a z * singularInnerFactor μ z * outerFactor h z := by
  obtain ⟨a, G, ha, haH, hane, hafac⟩ := exists_isBlaschkeZeroList_mul_memHardyClass hp hf hne
  obtain ⟨c, μ, h, hc, hμ, hμsupport, hμsing, hm, hpos, hi, hLp, hfac⟩ :=
    exists_hardy_factorization_of_forall_ne_zero (f := G) hp haH hane
  refine ⟨c, a, μ, h, hc, ha, hμ, hμsupport, hμsing, hm, hpos, hi, hLp, fun z hz ↦ ?_⟩
  rw [hafac z hz, hfac z hz]
  ring

end CKMA
