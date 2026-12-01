/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Operator.Basic
public import CKMA.Analysis.IntegralEquation.HilbertSchmidt

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.Dini
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Mercer expansions of continuous positive-semidefinite kernels

Let `D` be a compact Hausdorff space with a finite Borel measure `μ` of full support, and let
`k : D → D → ℂ` be continuous and positive semidefinite (every finite Gram matrix
`(k (x i) (x j))` is positive semidefinite). Mercer's theorem states that the integral operator
of `k` on `L²(μ)` is trace class, that its positive eigenvalues `a n` have continuous
orthonormal eigenfunctions `e n`, and that `k x y = ∑ a n * e n x * conj (e n y)` with uniformly
absolutely convergent tails, and `∑ a n = ∫ k x x ∂μ`. Finitely many or no positive eigenvalues
are allowed (`a n = 0` from some index on), which covers finite-rank and zero kernels.
Source: GAPS 25.8.

## Main definitions

* `CKMA.IsPositiveSemidefiniteKernel`: positive-semidefiniteness of a kernel via finite Gram
  matrices.
* `CKMA.mercerTerm`: the rank-one summand `a n * e n x * conj (e n y)` of Mercer's series.
* `CKMA.HasUniformAbsoluteMercerTails`: the absolute tail sums `∑ n ∈ s, ‖mercerTerm a e n p‖`
  over finite sets `s` of indices `≥ N` are uniformly small for large `N`.

## Main results

* `CKMA.mercer_expansion`: Mercer's spectral expansion and trace formula for continuous
  positive-semidefinite kernels (**25.8**).

## Implementation notes

`HasUniformAbsoluteMercerTails` is the uniform Cauchy condition for the absolute series
`∑ |a n| |e n x| |e n y|`; it is weaker than summability of the supremum norms of the summands,
which Mercer's theorem does not give.

The Kolmogorov feature space represents the kernel by inner products. Its covariance is a
compact positive operator, obtained by integrating the rank-one operators of the feature
vectors. A covariance eigenbasis gives Parseval expansions of the kernel and its diagonal.
Dini's theorem makes the diagonal convergence uniform, and Cauchy–Schwarz bounds the absolute
tails off the diagonal.

## References

* F. Riesz and B. Sz.-Nagy, *Functional Analysis*, Ungar, 1955.
* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Filter Topology Set InnerProductSpace ContinuousLinearMap
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace InnerProduct ENNReal

/-- A kernel `k` is positive semidefinite when every finite Gram matrix `(k (x i) (x j))` is
positive semidefinite. -/
@[expose]
def IsPositiveSemidefiniteKernel {D : Type*} (k : D → D → ℂ) : Prop :=
  ∀ n : ℕ, ∀ x : Fin n → D, Matrix.PosSemidef (fun i j : Fin n ↦ k (x i) (x j))

/-- Defining property of `IsPositiveSemidefiniteKernel`. -/
theorem isPositiveSemidefiniteKernel_iff {D : Type*} {k : D → D → ℂ} :
    IsPositiveSemidefiniteKernel k ↔
      ∀ n : ℕ, ∀ x : Fin n → D, Matrix.PosSemidef (fun i j : Fin n ↦ k (x i) (x j)) :=
  Iff.rfl

/-- The `n`-th summand `a n * e n x * conj (e n y)` of Mercer's series, at `p = (x, y)`. -/
@[expose]
def mercerTerm {D : Type*} [TopologicalSpace D] (a : ℕ → ℝ) (e : ℕ → C(D, ℂ))
    (n : ℕ) (p : D × D) : ℂ := (a n : ℂ) * e n p.1 * conj (e n p.2)

/-- Defining equation of `mercerTerm`. -/
theorem mercerTerm_def {D : Type*} [TopologicalSpace D] (a : ℕ → ℝ) (e : ℕ → C(D, ℂ))
    (n : ℕ) (p : D × D) : mercerTerm a e n p = (a n : ℂ) * e n p.1 * conj (e n p.2) :=
  rfl

/-- Uniform absolute convergence of Mercer's series: for every `ε > 0` there is `N` such that
every finite absolute tail sum over indices `≥ N` is below `ε`, uniformly in `p`. -/
@[expose]
def HasUniformAbsoluteMercerTails {D : Type*} [TopologicalSpace D]
    (a : ℕ → ℝ) (e : ℕ → C(D, ℂ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s : Finset ℕ, (∀ n ∈ s, N ≤ n) →
    ∀ p : D × D, (∑ n ∈ s, ‖mercerTerm a e n p‖) < ε

/-- Defining property of `HasUniformAbsoluteMercerTails`. -/
theorem hasUniformAbsoluteMercerTails_iff {D : Type*} [TopologicalSpace D]
    {a : ℕ → ℝ} {e : ℕ → C(D, ℂ)} :
    HasUniformAbsoluteMercerTails a e ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s : Finset ℕ,
      (∀ n ∈ s, N ≤ n) → ∀ p : D × D, (∑ n ∈ s, ‖mercerTerm a e n p‖) < ε :=
  Iff.rfl

private theorem IsPositiveSemidefiniteKernel.posSemidef {D : Type*} {k : D → D → ℂ}
    (hk : IsPositiveSemidefiniteKernel k) : Matrix.PosSemidef k := by
  classical
  apply Matrix.posSemidef_iff_submatrix_finset.mpr
  intro s
  let e := Fintype.equivFin s
  have h := (hk (Fintype.card s) fun i ↦ ((e.symm i : s) : D)).submatrix e
  convert h using 1
  ext i j
  change k i j = k ((e.symm (e i) : s) : D) ((e.symm (e j) : s) : D)
  rw [e.symm_apply_apply, e.symm_apply_apply]

section FeatureOperator

variable {D H : Type*} [TopologicalSpace D] [CompactSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Taking inner products with a continuous family of feature vectors is a bounded operator
into the continuous functions on the compact domain. -/
private def featureCLM (Φ : C(D, H)) : H →L[ℂ] C(D, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ⟨fun x ↦ ⟪Φ x, h⟫_ℂ, Φ.continuous.inner continuous_const⟩
      map_add' := fun h g ↦ ContinuousMap.ext fun x ↦ inner_add_right (Φ x) h g
      map_smul' := fun c h ↦ ContinuousMap.ext fun x ↦ inner_smul_right (Φ x) h c }
    ‖Φ‖ fun h ↦ (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      fun x ↦ (norm_inner_le_norm (Φ x) h).trans
        (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm Φ x) (norm_nonneg _))

omit [CompleteSpace H] in
private theorem featureCLM_apply (Φ : C(D, H)) (h : H) (x : D) :
    featureCLM Φ h x = ⟪Φ x, h⟫_ℂ := rfl

variable [MeasurableSpace D] [BorelSpace D] (μ : Measure D) [IsFiniteMeasure μ]

omit [CompleteSpace H] in
/-- The same feature operator followed by the inclusion of continuous functions in `L²`. -/
private abbrev featureToLp (Φ : C(D, H)) : H →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousMap.toLp 2 μ ℂ).comp (featureCLM Φ)

omit [CompleteSpace H] in
private theorem coeFn_featureToLp (Φ : C(D, H)) (h : H) :
    featureToLp μ Φ h =ᵐ[μ] fun x ↦ ⟪Φ x, h⟫_ℂ :=
  ContinuousMap.coeFn_toLp μ (featureCLM Φ h)

omit [CompleteSpace H] in
private theorem integrable_smul_feature (Φ : C(D, H)) (f : Lp ℂ 2 μ) :
    Integrable (fun x ↦ f x • Φ x) μ := by
  have hf : Integrable (fun x ↦ f x) μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent one_le_two)
  refine (hf.norm.mul_const ‖Φ‖).mono'
    (hf.aestronglyMeasurable.smul (Φ.integrable μ).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm Φ x) (norm_nonneg _)

/-- The adjoint integrates a function against the feature vectors. -/
private theorem adjoint_featureToLp_apply (Φ : C(D, H)) (f : Lp ℂ 2 μ) :
    (featureToLp μ Φ).adjoint f = ∫ x, f x • Φ x ∂μ := by
  apply ext_inner_left ℂ
  intro h
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  have hInt := (innerSL ℂ h).integral_comp_comm (integrable_smul_feature μ Φ f)
  change (∫ x, ⟪featureToLp μ Φ h x, f x⟫_ℂ ∂μ) =
    (innerSL ℂ h) (∫ x, f x • Φ x ∂μ)
  rw [← hInt]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_featureToLp μ Φ h] with x hx
  rw [hx, RCLike.inner_apply', innerSL_apply_apply, inner_smul_right, inner_conj_symm]
  exact mul_comm _ _

omit [CompactSpace D] [MeasurableSpace D] [BorelSpace D] [CompleteSpace H] in
private theorem continuous_rankOne_feature (Φ : C(D, H)) :
    Continuous (fun x ↦ rankOne ℂ (Φ x) (Φ x)) := by
  simp only [rankOne_def]
  exact ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp
    ((innerSL ℂ).continuous.comp Φ.continuous)).clm_apply Φ.continuous

/-- The covariance of the feature family is the integral of the rank-one positive operators
formed from its vectors. -/
private theorem adjoint_featureToLp_comp_featureToLp (Φ : C(D, H)) :
    (featureToLp μ Φ).adjoint.comp (featureToLp μ Φ) =
      ∫ x, rankOne ℂ (Φ x) (Φ x) ∂μ := by
  have hc := continuous_rankOne_feature Φ
  have hi : Integrable (fun x ↦ rankOne ℂ (Φ x) (Φ x)) μ :=
    ContinuousMap.integrable ⟨_, hc⟩ μ
  ext h : 1
  let ev := ContinuousLinearMap.apply ℂ H h
  change (featureToLp μ Φ).adjoint (featureToLp μ Φ h) =
    ev (∫ x, rankOne ℂ (Φ x) (Φ x) ∂μ)
  rw [adjoint_featureToLp_apply, ← ev.integral_comp_comm hi]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_featureToLp μ Φ h] with x hx
  rw [hx]
  rfl

private theorem isCompactOperator_adjoint_featureToLp_comp_featureToLp (Φ : C(D, H)) :
    IsCompactOperator ((featureToLp μ Φ).adjoint.comp (featureToLp μ Φ)) := by
  rw [adjoint_featureToLp_comp_featureToLp]
  let P := (compactOperator (RingHom.id ℂ) H H).restrictScalars ℝ
  have hclosed : IsClosed (P : Set (H →L[ℂ] H)) := isClosed_setOfPred_isCompactOperator
  let f (x : D) := rankOne ℂ (Φ x) (Φ x)
  have hq (x : D) : f x ∈ P := by
    change IsCompactOperator (rankOne ℂ (Φ x) (Φ x))
    rw [rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton ℂ (Φ x))).comp_clm (innerSL ℂ (Φ x))
  have hi : Integrable f μ :=
    ContinuousMap.integrable ⟨_, continuous_rankOne_feature Φ⟩ μ
  change (∫ x, f x ∂μ) ∈ P
  by_cases hμ : μ = 0
  · rw [hμ, integral_zero_measure]
    exact P.zero_mem
  · let _ : NeZero μ := ⟨hμ⟩
    rw [← measure_smul_average]
    exact P.smul_mem _ (P.convex.average_mem hclosed (.of_forall hq) hi)

omit [CompleteSpace H] in
/-- Full support and denseness of the feature vectors give injectivity of their `L²` operator. -/
private theorem injective_featureToLp [μ.IsOpenPosMeasure] (Φ : C(D, H))
    (hΦ : (Submodule.span ℂ (range Φ)).topologicalClosure = ⊤) :
    Function.Injective (featureToLp μ Φ) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro h hh
  have hz : featureToLp μ Φ h = 0 := hh
  have hzero : featureCLM Φ h = 0 :=
    (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ)
      (hz.trans ((ContinuousMap.toLp 2 μ ℂ).map_zero).symm)
  have hspan : Submodule.span ℂ (range Φ) ≤ (innerSL ℂ h).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    change ⟪h, Φ x⟫_ℂ = 0
    rw [← inner_conj_symm, ← featureCLM_apply, hzero, ContinuousMap.zero_apply, map_zero]
  have hclosure := (Submodule.span ℂ (range Φ)).topologicalClosure_minimal hspan
    (innerSL ℂ h).isClosed_ker
  rw [hΦ] at hclosure
  exact inner_self_eq_zero.mp (hclosure Submodule.mem_top)

/-- The covariance eigenvalue at a unit eigenvector is the squared `L²` norm of its
corresponding feature function. -/
private theorem covariance_eigenvalue_eq_norm_sq (Φ : C(D, H)) {v : H} (hv : ‖v‖ = 1)
    {z : ℂ} (hz : (featureToLp μ Φ).adjoint (featureToLp μ Φ v) = z • v) :
    z = (‖featureToLp μ Φ v‖ ^ 2 : ℝ) := by
  have h := congrArg (inner ℂ v) hz
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, inner_smul_right,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow (K := ℂ) ‖featureToLp μ Φ v‖ 2,
    ← RCLike.ofReal_pow (K := ℂ) ‖v‖ 2, hv, one_pow, RCLike.ofReal_one, mul_one] at h
  exact h.symm

omit [CompleteSpace H] in
private theorem norm_sq_featureToLp_eq_integral (Φ : C(D, H)) (h : H) :
    ‖featureToLp μ Φ h‖ ^ 2 = ∫ x, ‖⟪Φ x, h⟫_ℂ‖ ^ 2 ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_featureToLp μ Φ h] with x hx
  rw [hx]

omit [CompleteSpace H] in
/-- The squared feature coefficients evaluated on any Hilbert basis have a summable
sequence of `L²` norms, by integrating Bessel's inequality. -/
private theorem summable_norm_sq_featureToLp (Φ : C(D, H)) {ι : Type*}
    (b : HilbertBasis ι ℂ H) : Summable (fun i ↦ ‖featureToLp μ Φ (b i)‖ ^ 2) := by
  let q (i : ι) (x : D) := ‖⟪Φ x, b i⟫_ℂ‖ ^ 2
  have hq (i : ι) : Integrable (q i) μ :=
    ContinuousMap.integrable ⟨_, (Φ.continuous.inner continuous_const).norm.pow 2⟩ μ
  have hΦi : Integrable (fun x ↦ ‖Φ x‖ ^ 2) μ :=
    ContinuousMap.integrable ⟨_, Φ.continuous.norm.pow 2⟩ μ
  have he (i : ι) : ‖featureToLp μ Φ (b i)‖ ^ 2 = ∫ x, q i x ∂μ :=
    norm_sq_featureToLp_eq_integral μ Φ (b i)
  apply summable_of_sum_le (c := ∫ x, ‖Φ x‖ ^ 2 ∂μ) (fun _ ↦ sq_nonneg _)
  intro s
  simp_rw [he, ← integral_finsetSum s (fun i _ ↦ hq i)]
  apply integral_mono (integrable_finsetSum s fun i _ ↦ hq i) hΦi
  intro x
  change (∑ i ∈ s, ‖⟪Φ x, b i⟫_ℂ‖ ^ 2) ≤ ‖Φ x‖ ^ 2
  simp_rw [norm_inner_symm (𝕜 := ℂ) (Φ x)]
  exact b.orthonormal.sum_inner_products_le (Φ x)

/-- The product of the feature operator and its adjoint is trace class. Its rank-one
expansion has summable trace-class gauges in any Hilbert basis of the feature space. -/
private theorem isTraceClass_featureToLp_comp_adjoint (Φ : C(D, H)) {ι : Type*}
    (b : HilbertBasis ι ℂ H) :
    IsTraceClassOperator ((featureToLp μ Φ).comp (featureToLp μ Φ).adjoint) := by
  let J := featureToLp μ Φ
  let r (i : ι) := rankOne ℂ (J (b i)) (J (b i))
  have hn (i : ι) : ‖r i‖ = ‖J (b i)‖ ^ 2 := by
    dsimp only [r]
    rw [norm_rankOne, pow_two]
  have hs := summable_norm_sq_featureToLp μ Φ b
  have hr : Summable r := Summable.of_norm (hs.congr fun i ↦ (hn i).symm)
  have hre : (∑' i, r i) = J.comp J.adjoint := by
    ext f : 1
    have h₁ := (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) f).hasSum hr.hasSum
    have h₂ : HasSum (fun i ↦ r i f) ((J.comp J.adjoint) f) := by
      refine (J.hasSum (b.hasSum_repr (J.adjoint f))).congr_fun fun i ↦ ?_
      dsimp only [r]
      rw [rankOne_apply, map_smul, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    exact h₁.unique h₂
  have hg (i : ι) : (r i).nuclearENorm = (‖J (b i)‖₊ ^ 2 : ℝ≥0∞) := by
    dsimp only [r]
    rw [rankOne_def, nuclearENorm_smulRight]
    have hn' : ‖innerSL ℂ (J (b i))‖₊ = ‖J (b i)‖₊ :=
      NNReal.eq (innerSL_apply_norm ℂ _)
    simp only [eNorm_eq_nnNorm, hn', pow_two]
  have hfin : (∑' i, (‖J (b i)‖₊ ^ 2 : ℝ≥0∞)) ≠ ∞ := by
    refine ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr ?_
    simpa only [NNReal.coe_pow, coe_nnNorm] using hs
  have hSeries : HasSum r (J.comp J.adjoint) := hre ▸ hr.hasSum
  have hle := nuclearENorm_le_tsum_of_hasSum hSeries
  simp only [hg] at hle
  exact IsTraceClassOperator.of_nuclearENorm_ne_top (ne_top_of_le_ne_top hfin hle)

end FeatureOperator

/-- A positive summable family can be enumerated in decreasing order, padding with zeros
when its index type is finite. The padding is represented by the right summand. -/
private theorem exists_antitone_enumeration {ι : Type*} (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hs : Summable a) :
    ∃ c : ℕ ↪ ι ⊕ ℕ, (∀ i, Sum.inl i ∈ range c) ∧ Antitone (Sum.elim a (fun _ ↦ 0) ∘ c) := by
  classical
  let b : ι ⊕ ℕ → ℝ := Sum.elim a (fun _ ↦ 0)
  have hb (i : ι ⊕ ℕ) : 0 ≤ b i := by
    cases i with
    | inl i => exact (ha i).le
    | inr i => exact le_rfl
  have hsl : HasSum (b ∘ Sum.inl) (∑' i, a i) := hs.hasSum
  have hsr : HasSum (b ∘ Sum.inr) 0 := hasSum_zero
  have hs' : Summable b := (hsl.sum hsr).summable
  have hfinite {r : ℝ} (hr : 0 < r) : {i | r ≤ b i}.Finite := by
    have h := hs'.tendsto_cofinite_zero.eventually (gt_mem_nhds hr)
    simpa only [eventually_cofinite, not_lt] using h
  have hchoose (s : Finset (ι ⊕ ℕ)) :
      ∃ i, i ∉ s ∧ ∀ j, j ∉ s → b j ≤ b i := by
    by_cases h : ∃ i, i ∉ s ∧ 0 < b i
    · obtain ⟨i, hi, hip⟩ := h
      let t : Set (ι ⊕ ℕ) := {j | j ∉ s ∧ b i ≤ b j}
      have ht : t.Finite := (hfinite hip).subset (fun _ hj ↦ hj.2)
      have hiₜ : i ∈ t := ⟨hi, le_rfl⟩
      obtain ⟨m, hm, hmax⟩ := ht.toFinset.exists_max_image b
        ⟨i, ht.mem_toFinset.mpr hiₜ⟩
      refine ⟨m, (ht.mem_toFinset.mp hm).1, fun j hj ↦ ?_⟩
      by_cases hj' : b i ≤ b j
      · exact hmax j (ht.mem_toFinset.mpr ⟨hj, hj'⟩)
      · exact (le_of_not_ge hj').trans (hmax i (ht.mem_toFinset.mpr hiₜ))
    · push Not at h
      obtain ⟨i, _, hi⟩ := (infinite_range_of_injective
        (f := (Sum.inr : ℕ → ι ⊕ ℕ)) Sum.inr_injective).exists_notMem_finite s.finite_toSet
      exact ⟨i, hi, fun j hj ↦ (h j hj).trans (hb i)⟩
  choose f hf using hchoose
  let s : ℕ → Finset (ι ⊕ ℕ) := Nat.rec ∅ fun _ u ↦ insert (f u) u
  let g (n : ℕ) := f (s n)
  have hstep (n : ℕ) : s (n + 1) = insert (g n) (s n) := rfl
  have hsmono : Monotone s :=
    monotone_nat_of_le_succ fun n ↦ by rw [hstep]; exact Finset.subset_insert _ _
  have hless {m n : ℕ} (h : m < n) : g m ≠ g n := by
    have hm : g m ∈ s n := hsmono (Nat.succ_le_of_lt h) (by rw [hstep]; exact Finset.mem_insert_self _ _)
    intro hmn
    have hn : g n ∈ s n := hmn ▸ hm
    exact (hf (s n)).1 hn
  have hginj : Function.Injective g := fun m n h ↦
    le_antisymm (le_of_not_gt fun hn ↦ hless hn h.symm) (le_of_not_gt fun hm ↦ hless hm h)
  let c : ℕ ↪ ι ⊕ ℕ := ⟨g, hginj⟩
  refine ⟨c, ?_, fun m n h ↦ ?_⟩
  · intro i
    by_contra hi
    have hmem : ∀ n, Sum.inl i ∉ s n := by
      intro n
      induction n with
      | zero => exact Finset.notMem_empty _
      | succ n ih =>
        rw [hstep, Finset.mem_insert]
        exact fun h ↦ h.elim (fun he ↦ hi ⟨n, he.symm⟩) ih
    have hsub : range c ⊆ {i' | a i ≤ b i'} := by
      rintro _ ⟨n, rfl⟩
      exact (hf (s n)).2 (Sum.inl i) (hmem n)
    exact (infinite_range_of_injective hginj) ((hfinite (ha i)).subset hsub)
  · have hn : g n ∉ s m := fun hn ↦ (hf (s n)).1 (hsmono h hn)
    exact (hf (s m)).2 (g n) hn

private theorem hasSum_of_enumeration {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {c : ℕ ↪ ι ⊕ ℕ} (hc : ∀ i, Sum.inl i ∈ range c)
    {f : ι → E} {a : E} (hf : HasSum f a) :
    HasSum (Sum.elim f (fun _ ↦ 0) ∘ c) a := by
  let g : ι ⊕ ℕ → E := Sum.elim f (fun _ ↦ 0)
  have hfl : HasSum (g ∘ Sum.inl) a := hf
  have hfr : HasSum (g ∘ Sum.inr) 0 := hasSum_zero
  have hs : HasSum g a := by simpa only [add_zero] using hfl.sum hfr
  apply (c.injective.hasSum_iff ?_).2 hs
  rintro (i | n) h
  · exact (h (hc i)).elim
  · rfl

/-- Pointwise Parseval on a compact domain gives uniform bounds on the absolute
tails of the polarized coefficient series. -/
private theorem uniform_sum_norm_mul_conj_lt {D : Type*} [TopologicalSpace D] [CompactSpace D]
    (c : ℕ → D → ℂ) (hc : ∀ n, Continuous (c n)) (d : D → ℝ) (hd : Continuous d)
    (hDiag : ∀ x, HasSum (fun n ↦ ‖c n x‖ ^ 2) (d x)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s : Finset ℕ, (∀ n ∈ s, N ≤ n) →
      ∀ x y, (∑ n ∈ s, ‖c n x * conj (c n y)‖) < ε := by
  let p (n : ℕ) (x : D) := ∑ i ∈ Finset.range n, ‖c i x‖ ^ 2
  have hpc (n : ℕ) : Continuous (p n) := by
    unfold p
    fun_prop
  have hpm : Monotone p := fun n m hnm x ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) fun _ _ _ ↦ sq_nonneg _
  have ht := Monotone.tendstoUniformly_of_forall_tendsto hpc hpm hd
    (fun x ↦ (hDiag x).tendsto_sum_nat)
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp ht) ε hε)
  refine ⟨N, fun s hs x y ↦ ?_⟩
  have hdj : Disjoint s (Finset.range N) := Finset.disjoint_left.mpr fun i hi hi' ↦
    (not_lt_of_ge (hs i hi)) (Finset.mem_range.mp hi')
  have htail (z : D) : (∑ n ∈ s, ‖c n z‖ ^ 2) < ε := by
    have hb := (hDiag z).summable.sum_le_tsum (s ∪ Finset.range N) (fun _ _ ↦ sq_nonneg _)
    rw [(hDiag z).tsum_eq, Finset.sum_union hdj] at hb
    have hdiff : (∑ n ∈ s, ‖c n z‖ ^ 2) ≤ d z - p N z := le_sub_iff_add_le.mpr hb
    have hz := hN N le_rfl z
    rw [Real.dist_eq] at hz
    exact hdiff.trans_lt ((le_abs_self _).trans_lt hz)
  have hx := Real.sqrt_lt_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (htail x)
  have hy := Real.sqrt_lt_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (htail y)
  simp only [norm_mul, Complex.norm_conj]
  refine (Real.sum_mul_le_sqrt_mul_sqrt s (fun n ↦ ‖c n x‖) (fun n ↦ ‖c n y‖)).trans_lt ?_
  calc
    _ ≤ √(∑ n ∈ s, ‖c n x‖ ^ 2) * √ε := mul_le_mul_of_nonneg_left hy.le (Real.sqrt_nonneg _)
    _ < √ε * √ε := mul_lt_mul_of_pos_right hx (Real.sqrt_pos.2 hε)
    _ = ε := Real.mul_self_sqrt hε.le

/-- **25.8**, Mercer's theorem: for a continuous positive-semidefinite kernel `k` on a compact
Hausdorff space with a finite Borel measure of full support, the integral operator of `k` on
`L²(μ)` is trace class; there are eigenvalues `a n ≥ 0`, antitone and summable, and continuous
functions `e n`, orthonormal and eigenfunctions of the kernel at each positive `a n`, such that
`k x y = ∑ n, mercerTerm a e n (x, y)` with uniformly absolutely convergent tails and
`∑' n, a n = ∫ x, re (k x x) ∂μ`. -/
theorem mercer_expansion {D : Type*} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    [MeasurableSpace D] [BorelSpace D] (μ : Measure D) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (k : D → D → ℂ) (hc : Continuous (fun p : D × D ↦ k p.1 p.2))
    (hk : IsPositiveSemidefiniteKernel k) :
    ∃ a : ℕ → ℝ, ∃ e : ℕ → C(D, ℂ), ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      (∀ n, 0 ≤ a n) ∧ Antitone a ∧ Summable a ∧
      IsTraceClassOperator T ∧ HasIntegralKernel μ T (fun p ↦ k p.1 p.2) ∧
      (∀ n, 0 < a n → ∀ x, (∫ y, k x y * e n y ∂μ) = (a n : ℂ) * e n x) ∧
      (∀ n m, 0 < a n → 0 < a m →
        (∫ x, conj (e n x) * e m x ∂μ) = if n = m then 1 else 0) ∧
      (∀ p : D × D, HasSum (fun n ↦ mercerTerm a e n p) (k p.1 p.2)) ∧
      HasUniformAbsoluteMercerTails a e ∧
      (∑' n, a n) = ∫ x, (k x x).re ∂μ := by
  classical
  let hp := hk.posSemidef
  let H := hp.KolmogorovSpace
  let Φ : C(D, H) := ⟨hp.kolmogorovFeature, hp.continuous_kolmogorovFeature hc⟩
  have hkΦ (x y : D) : ⟪Φ x, Φ y⟫_ℂ = k x y := hp.inner_kolmogorovFeature x y
  let J := featureToLp μ Φ
  let T := J.comp J.adjoint
  let A := J.adjoint.comp J
  have hJ : Function.Injective J := injective_featureToLp μ Φ hp.kolmogorovFeature_dense
  have hAc : IsCompactOperator A := isCompactOperator_adjoint_featureToLp_comp_featureToLp μ Φ
  have hAs : A.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪J.adjoint (J x), y⟫_ℂ = ⟪x, J.adjoint (J y)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨ι, b, ν, hb, hν⟩ := A.exists_hilbertBasis_forall_hasEigenvector hAc hAs
  let a₀ (i : ι) := ‖J (b i)‖ ^ 2
  have hb₁ (i : ι) : ‖b i‖ = 1 := b.orthonormal.1 i
  have hpos (i : ι) : 0 < a₀ i := by
    have hne : J (b i) ≠ 0 := by
      intro hz
      have hbz : b i = 0 := hJ (hz.trans J.map_zero.symm)
      have hh := hb₁ i
      rw [hbz, norm_zero] at hh
      exact zero_ne_one hh
    exact pow_pos (norm_pos_iff.mpr hne) _
  have hbEig (i : ι) : J.adjoint (J (b i)) = (a₀ i : ℂ) • b i := by
    have hEig : J.adjoint (J (b i)) = ν i • b i := by
      change A.toLinearMap (b i) = _
      simpa only [hb] using (hν i).apply_eq_smul
    rw [← covariance_eigenvalue_eq_norm_sq μ Φ (hb₁ i) hEig]
    exact hEig
  obtain ⟨j, hj, ha⟩ := exists_antitone_enumeration a₀ hpos (summable_norm_sq_featureToLp μ Φ b)
  let a : ℕ → ℝ := Sum.elim a₀ (fun _ ↦ 0) ∘ j
  let u : ℕ → H := Sum.elim b (fun _ ↦ 0) ∘ j
  have hau (n : ℕ) : a n = ‖J (u n)‖ ^ 2 := by
    cases h : j n <;> simp [a, u, Function.comp_def, h, a₀]
  have ha₀ (n : ℕ) : 0 ≤ a n := (hau n).symm ▸ sq_nonneg _
  have hsum : Summable a :=
    (hasSum_of_enumeration hj (summable_norm_sq_featureToLp μ Φ b).hasSum).summable
  have huEig (n : ℕ) : J.adjoint (J (u n)) = (a n : ℂ) • u n := by
    cases h : j n with
    | inl i => simpa only [u, a, Function.comp_def, h, Sum.elim_inl] using hbEig i
    | inr i => simp [u, a, Function.comp_def, h]
  have hu₀ {n : ℕ} (hn : a n = 0) : u n = 0 := by
    apply hJ
    rw [map_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((hau n).symm.trans hn))
  have hleft {n : ℕ} (hn : 0 < a n) : ∃ i, j n = Sum.inl i := by
    cases h : j n with
    | inl i => exact ⟨i, rfl⟩
    | inr i => simp [a, Function.comp_def, h] at hn
  have huOrth {n m : ℕ} (hn : 0 < a n) (hm : 0 < a m) :
      ⟪u n, u m⟫_ℂ = if n = m then 1 else 0 := by
    obtain ⟨i, hi⟩ := hleft hn
    obtain ⟨k, hk⟩ := hleft hm
    have he : i = k ↔ n = m := by
      constructor
      · intro h
        apply j.injective
        rw [hi, hk, h]
      · intro h
        exact Sum.inl.inj (hi.symm.trans ((congrArg j h).trans hk))
    simp only [u, Function.comp_def, hi, hk, Sum.elim_inl, orthonormal_iff_ite.mp b.orthonormal, he]
  let s (n : ℕ) : ℂ := ((√(a n))⁻¹ : ℝ)
  let e (n : ℕ) := s n • featureCLM Φ (u n)
  let c (n : ℕ) (x : D) := ⟪Φ x, u n⟫_ℂ
  have hc' (n : ℕ) : Continuous (c n) := Φ.continuous.inner continuous_const
  have heval (n : ℕ) (x : D) : e n x = s n * c n x := rfl
  have hConj (n : ℕ) : conj (s n) = s n := Complex.conj_ofReal _
  have hsNorm {n : ℕ} (hn : 0 < a n) : (a n : ℂ) * s n * s n = 1 := by
    have h : a n * (√(a n))⁻¹ * (√(a n))⁻¹ = 1 := by
      field_simp [(Real.sqrt_pos.mpr hn).ne']
      nlinarith only [Real.sq_sqrt hn.le]
    change (↑(a n) : ℂ) * (↑((√(a n))⁻¹ : ℝ) : ℂ) * (↑((√(a n))⁻¹ : ℝ) : ℂ) = 1
    exact_mod_cast h
  have hToLpE (n : ℕ) : ContinuousMap.toLp 2 μ ℂ (e n) = s n • J (u n) := by
    exact (ContinuousMap.toLp 2 μ ℂ).map_smul _ _
  have hInt (f : Lp ℂ 2 μ) (x : D) :
      (∫ y, k x y * f y ∂μ) = ⟪Φ x, J.adjoint f⟫_ℂ := by
    change _ = (innerSL ℂ (Φ x)) ((featureToLp μ Φ).adjoint f)
    rw [adjoint_featureToLp_apply, ← (innerSL ℂ (Φ x)).integral_comp_comm
      (integrable_smul_feature μ Φ f)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    change k x y * f y = (innerSL ℂ (Φ x)) (f y • Φ y)
    rw [map_smul, innerSL_apply_apply, hkΦ, smul_eq_mul, mul_comm]
  have hT : HasIntegralKernel μ T (fun p ↦ k p.1 p.2) := by
    intro f
    exact (coeFn_featureToLp μ Φ (J.adjoint f)).trans
      (.of_forall fun x ↦ (hInt f x).symm)
  have hTerm (n : ℕ) (x y : D) : mercerTerm a e n (x, y) = c n x * conj (c n y) := by
    rw [mercerTerm_def, heval, heval, map_mul, hConj]
    by_cases hn : 0 < a n
    · calc
        _ = ((a n : ℂ) * s n * s n) * (c n x * conj (c n y)) := by ring
        _ = _ := by rw [hsNorm hn, one_mul]
    · have hn₀ : a n = 0 := le_antisymm (le_of_not_gt hn) (ha₀ n)
      simp [hn₀, c, hu₀ hn₀]
  have hDiag (x : D) : HasSum (fun n ↦ ‖c n x‖ ^ 2) (‖Φ x‖ ^ 2) := by
    refine (hasSum_of_enumeration hj (b.hasSum_norm_sq_inner (Φ x))).congr_fun fun n ↦ ?_
    cases h : j n <;> simp [c, u, Function.comp_def, h, norm_inner_symm (𝕜 := ℂ) (Φ x)]
  refine ⟨a, e, T, ha₀, ha, hsum, isTraceClass_featureToLp_comp_adjoint μ Φ b, hT,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn x
    let f := ContinuousMap.toLp 2 μ ℂ (e n)
    calc
      (∫ y, k x y * e n y ∂μ) = ∫ y, k x y * f y ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(e n).coeFn_toLp (p := 2) (𝕜 := ℂ) μ] with y hy
        rw [← hy]
      _ = ⟪Φ x, J.adjoint f⟫_ℂ := hInt f x
      _ = (a n : ℂ) * e n x := by
        rw [show f = s n • J (u n) from hToLpE n, map_smul, huEig, inner_smul_right,
          inner_smul_right, heval]
        exact (mul_left_comm _ _ _)
  · intro n m hn hm
    calc
      (∫ x, conj (e n x) * e m x ∂μ) =
          ⟪ContinuousMap.toLp 2 μ ℂ (e n), ContinuousMap.toLp 2 μ ℂ (e m)⟫_ℂ := by
        rw [ContinuousMap.inner_toLp]
        congr 1
        funext x
        exact mul_comm _ _
      _ = if n = m then 1 else 0 := by
        rw [hToLpE, hToLpE, inner_smul_left, inner_smul_right,
          ← ContinuousLinearMap.adjoint_inner_right, huEig, inner_smul_right, huOrth hn hm, hConj]
        split_ifs with he
        · subst m
          rw [mul_one]
          calc
            _ = (a n : ℂ) * s n * s n := by ac_rfl
            _ = 1 := hsNorm hn
        · rw [mul_zero, mul_zero, mul_zero]
  · intro p
    rw [← hkΦ]
    refine (hasSum_of_enumeration hj (b.hasSum_inner_mul_inner (Φ p.1) (Φ p.2))).congr_fun fun n ↦ ?_
    rw [hTerm]
    cases h : j n <;> simp [c, u, Function.comp_def, h, inner_conj_symm]
  · intro ε hε
    obtain ⟨N, hN⟩ := uniform_sum_norm_mul_conj_lt c hc' (fun x ↦ ‖Φ x‖ ^ 2)
      (Φ.continuous.norm.pow 2) hDiag ε hε
    exact ⟨N, fun S hS p ↦ by simpa only [hTerm] using hN S hS p.1 p.2⟩
  · have hA (n : ℕ) : a n = ∫ x, ‖c n x‖ ^ 2 ∂μ :=
      (hau n).trans (norm_sq_featureToLp_eq_integral μ Φ (u n))
    have hi (n : ℕ) : Integrable (fun x ↦ ‖c n x‖ ^ 2) μ :=
      ContinuousMap.integrable ⟨_, (hc' n).norm.pow 2⟩ μ
    have hs : Summable fun n ↦ ∫ x, ‖‖c n x‖ ^ 2‖ ∂μ := by
      simpa only [Real.norm_of_nonneg (sq_nonneg _), ← hA] using hsum
    calc
      (∑' n, a n) = ∫ x, (∑' n, ‖c n x‖ ^ 2) ∂μ := by
        simpa only [← hA] using integral_tsum_of_summable_integral_norm hi hs
      _ = _ := integral_congr_ae (.of_forall fun x ↦
        (hDiag x).tsum_eq.trans (hp.norm_kolmogorovFeature_sq x))

end CKMA
