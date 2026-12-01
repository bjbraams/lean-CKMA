/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import TauCeti.GroupTheory.Amenable.LocallyCompact

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.SigmaCompact

/-!
# Amenability of closed subgroups

For a closed subgroup `H` of a locally compact group `G`, integration along left
`H`-orbits defines a positive unital map from bounded continuous functions on `H`
to those on `G`. Compactly supported cutoffs are combined on the open double
cosets of a sigma-compact open subgroup. The resulting map intertwines left
translations by `H`. Composing with an invariant mean on Haar `L∞(G)` produces
an invariant mean on `H`.

## Main result

* `CKMA.amenable_of_isClosed` (**28.58**): closed subgroups inherit amenability.
-/

public section

noncomputable section

namespace CKMA

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal Pointwise BoundedContinuousFunction CompactlySupported

section Average

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsFiniteMeasureOnCompacts μ]

private def subgroupAverage (u : C_c(G, ℝ)) (f : H →ᵇ ℝ) (x : G) : ℝ :=
  ∫ h : H, u ((h : G)⁻¹ * x) * f h ∂μ

omit [IsTopologicalGroup G] [MeasurableSpace H] [BorelSpace H] in
private theorem mem_mul_inv_tsupport_of_ne_zero {u : C_c(G, ℝ)} {S : Set G} {x : G}
    (hx : x ∈ S) {h : H} (hu : u ((h : G)⁻¹ * x) ≠ 0) :
    (h : G) ∈ S * (tsupport u)⁻¹ := by
  refine Set.mem_mul.mpr ⟨x, hx, ((h : G)⁻¹ * x)⁻¹, ?_, ?_⟩
  · exact Set.mem_inv.mpr (by simpa only [inv_inv] using subset_tsupport (⇑u) hu)
  · simp [mul_inv_rev]

omit [MeasurableSpace H] [BorelSpace H] in
private theorem hasCompactSupport_subgroupAverage_integrand
    (hH : IsClosed (H : Set G)) (u : C_c(G, ℝ)) (f : H →ᵇ ℝ) (x : G) :
    HasCompactSupport (fun h : H ↦ u ((h : G)⁻¹ * x) * f h) := by
  have hK : IsCompact ((Subtype.val : H → G) ⁻¹' ({x} * (tsupport u)⁻¹)) :=
    hH.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_singleton.mul u.hasCompactSupport.inv)
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro h hh
  exact mem_mul_inv_tsupport_of_ne_zero (mem_singleton x)
    (left_ne_zero_of_mul (Function.mem_support.mp hh))

private theorem integrable_subgroupAverage_integrand
    (hH : IsClosed (H : Set G)) (u : C_c(G, ℝ)) (f : H →ᵇ ℝ) (x : G) :
    Integrable (fun h : H ↦ u ((h : G)⁻¹ * x) * f h) μ := by
  apply Continuous.integrable_of_hasCompactSupport
  · fun_prop
  · exact hasCompactSupport_subgroupAverage_integrand hH u f x

include μ in
private theorem continuous_subgroupAverage [LocallyCompactSpace G]
    (hH : IsClosed (H : Set G)) (u : C_c(G, ℝ)) (f : H →ᵇ ℝ) :
    Continuous (subgroupAverage μ u f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨S, hSc, hS⟩ := exists_compact_mem_nhds x
  have hK : IsCompact ((Subtype.val : H → G) ⁻¹' (S * (tsupport u)⁻¹)) :=
    hH.isClosedEmbedding_subtypeVal.isCompact_preimage (hSc.mul u.hasCompactSupport.inv)
  have hc : Continuous (Function.uncurry (fun (y : G) (h : H) ↦ u ((h : G)⁻¹ * y) * f h)) := by
    fun_prop
  refine (continuousOn_integral_of_compact_support (μ := μ) hK hc.continuousOn ?_).continuousAt hS
  intro y h hy hh
  exact mul_eq_zero_of_left (by
    by_contra hu
    exact hh (mem_mul_inv_tsupport_of_ne_zero hy hu)) _

omit [IsTopologicalGroup G] [BorelSpace H] [IsFiniteMeasureOnCompacts μ] in
private theorem subgroupAverage_nonneg (u : C_c(G, ℝ)) (hu : ∀ x, 0 ≤ u x) (f : H →ᵇ ℝ)
    (hf : ∀ h, 0 ≤ f h) (x : G) : 0 ≤ subgroupAverage μ u f x :=
  integral_nonneg fun h ↦ mul_nonneg (hu _) (hf h)

private theorem subgroupAverage_one_pos [μ.IsOpenPosMeasure]
    (hH : IsClosed (H : Set G)) (u : C_c(G, ℝ)) (hu : ∀ x, 0 ≤ u x) {x : G} (hx : 0 < u x) :
    0 < subgroupAverage μ u (1 : H →ᵇ ℝ) x := by
  unfold subgroupAverage
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := (1 : H))
  · fun_prop
  · exact hasCompactSupport_subgroupAverage_integrand hH u 1 x
  · intro h
    simpa using hu ((h : G)⁻¹ * x)
  · simpa using hx.ne'

private theorem norm_subgroupAverage_le (hH : IsClosed (H : Set G))
    (u : C_c(G, ℝ)) (hu : ∀ x, 0 ≤ u x) (f : H →ᵇ ℝ) (x : G) :
    ‖subgroupAverage μ u f x‖ ≤ ‖f‖ * subgroupAverage μ u 1 x := by
  unfold subgroupAverage
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [FunLike.coe_one, Pi.one_apply, mul_one, ← integral_const_mul]
  have hi := integrable_subgroupAverage_integrand μ hH u f x
  have hj := integrable_subgroupAverage_integrand μ hH u (1 : H →ᵇ ℝ) x
  have hj' : Integrable (fun h : H ↦ u ((h : G)⁻¹ * x)) μ := by simpa using hj
  apply integral_mono hi.norm (hj'.const_mul _)
  intro h
  change ‖u ((h : G)⁻¹ * x) * f h‖ ≤ ‖f‖ * u ((h : G)⁻¹ * x)
  rw [norm_mul, Real.norm_of_nonneg (hu _), mul_comm ‖f‖]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm h) (hu _)

private theorem subgroupAverage_add (hH : IsClosed (H : Set G))
    (u : C_c(G, ℝ)) (f g : H →ᵇ ℝ) (x : G) :
    subgroupAverage μ u (f + g) x = subgroupAverage μ u f x + subgroupAverage μ u g x := by
  unfold subgroupAverage
  simp only [add_apply, mul_add]
  exact integral_add (integrable_subgroupAverage_integrand μ hH u f x)
    (integrable_subgroupAverage_integrand μ hH u g x)

omit [IsTopologicalGroup G] [BorelSpace H] [IsFiniteMeasureOnCompacts μ] in
private theorem subgroupAverage_smul (u : C_c(G, ℝ)) (c : ℝ) (f : H →ᵇ ℝ) (x : G) :
    subgroupAverage μ u (c • f) x = c * subgroupAverage μ u f x := by
  simp only [subgroupAverage, smul_apply, smul_eq_mul, ← integral_const_mul]
  congr 1
  funext h
  ring

omit [IsFiniteMeasureOnCompacts μ] in
private theorem subgroupAverage_leftTranslation [μ.IsMulLeftInvariant] (u : C_c(G, ℝ))
    (f : H →ᵇ ℝ) (a : H) (x : G) :
    subgroupAverage μ u (f.compContinuous (ContinuousMap.mulLeft a⁻¹)) x =
      subgroupAverage μ u f ((a : G)⁻¹ * x) := by
  have h := (Homeomorph.mulLeft a).isClosedEmbedding.integral_map (μ := μ)
    (f := fun h : H ↦ u ((h : G)⁻¹ * x) * f (a⁻¹ * h))
  simp only [Homeomorph.coe_mulLeft, map_mul_left_eq_self, Subgroup.coe_mul, mul_inv_rev,
    mul_assoc, inv_mul_cancel_left] at h
  exact h

omit [IsFiniteMeasureOnCompacts μ] in
private theorem subgroupAverage_one_inv_mul [μ.IsMulLeftInvariant]
    (u : C_c(G, ℝ)) (a : H) (x : G) :
    subgroupAverage μ u 1 ((a : G)⁻¹ * x) = subgroupAverage μ u 1 x := by
  rw [← subgroupAverage_leftTranslation μ u (1 : H →ᵇ ℝ) a x]
  simp only [BoundedContinuousFunction.one_compContinuous]

end Average

section Series

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsFiniteMeasureOnCompacts μ]
    (u : ℕ → C_c(G, ℝ))

private def subgroupWeight (n : ℕ) (x : G) : ℝ :=
  (1 / 2 : ℝ) ^ n / (1 + subgroupAverage μ (u n) 1 x)

private def subgroupSeries (f : H →ᵇ ℝ) (x : G) : ℝ :=
  ∑' n : ℕ, subgroupWeight μ u n x * subgroupAverage μ (u n) f x

variable (hu : ∀ n x, 0 ≤ u n x)

include hu in
omit [IsTopologicalGroup G] [BorelSpace H] [IsFiniteMeasureOnCompacts μ] in
private theorem subgroupWeight_pos (n : ℕ) (x : G) : 0 < subgroupWeight μ u n x := by
  apply div_pos (by positivity)
  have h := subgroupAverage_nonneg μ (u n) (hu n) (1 : H →ᵇ ℝ) (by simp) x
  linarith

include hu in
private theorem norm_subgroupSeries_term_le (hH : IsClosed (H : Set G))
    (f : H →ᵇ ℝ) (n : ℕ) (x : G) :
    ‖subgroupWeight μ u n x * subgroupAverage μ (u n) f x‖ ≤ ‖f‖ * (1 / 2 : ℝ) ^ n := by
  have hw := (subgroupWeight_pos μ u hu n x).le
  have ha := subgroupAverage_nonneg μ (u n) (hu n) (1 : H →ᵇ ℝ) (by simp) x
  have hW : subgroupWeight μ u n x * subgroupAverage μ (u n) 1 x ≤ (1 / 2 : ℝ) ^ n := by
    unfold subgroupWeight
    rw [div_mul_eq_mul_div]
    refine (div_le_iff₀ (by linarith)).mpr ?_
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    gcongr
    linarith
  calc
    ‖subgroupWeight μ u n x * subgroupAverage μ (u n) f x‖ ≤
        subgroupWeight μ u n x * (‖f‖ * subgroupAverage μ (u n) 1 x) := by
      rw [norm_mul, Real.norm_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (norm_subgroupAverage_le μ hH (u n) (hu n) f x) hw
    _ = ‖f‖ * (subgroupWeight μ u n x * subgroupAverage μ (u n) 1 x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hW (norm_nonneg _)

include hu in
private theorem summable_norm_subgroupSeries_term (hH : IsClosed (H : Set G))
    (f : H →ᵇ ℝ) (x : G) :
    Summable (fun n : ℕ ↦ ‖subgroupWeight μ u n x * subgroupAverage μ (u n) f x‖) :=
  ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left
    ‖f‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
      norm_subgroupSeries_term_le μ u hu hH f n x

include hu in
private theorem summable_subgroupSeries_term (hH : IsClosed (H : Set G))
    (f : H →ᵇ ℝ) (x : G) :
    Summable (fun n : ℕ ↦ subgroupWeight μ u n x * subgroupAverage μ (u n) f x) :=
  summable_norm_iff.mp (summable_norm_subgroupSeries_term μ u hu hH f x)

include hu in
private theorem continuous_subgroupSeries [LocallyCompactSpace G] (hH : IsClosed (H : Set G))
    (f : H →ᵇ ℝ) : Continuous (subgroupSeries μ u f) := by
  refine continuous_tsum (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left ‖f‖)
    (norm_subgroupSeries_term_le μ u hu hH f)
  have hW : Continuous (subgroupWeight μ u n) :=
    continuous_const.div (continuous_const.add (continuous_subgroupAverage μ hH (u n) 1))
      fun x ↦ by
        have h := subgroupAverage_nonneg μ (u n) (hu n) (1 : H →ᵇ ℝ) (by simp) x
        exact (add_pos_of_pos_of_nonneg zero_lt_one h).ne'
  exact hW.mul (continuous_subgroupAverage μ hH (u n) f)

include hu in
private theorem subgroupSeries_add (hH : IsClosed (H : Set G)) (f g : H →ᵇ ℝ) (x : G) :
    subgroupSeries μ u (f + g) x = subgroupSeries μ u f x + subgroupSeries μ u g x := by
  simp only [subgroupSeries, subgroupAverage_add μ hH, mul_add]
  exact (summable_subgroupSeries_term μ u hu hH f x).tsum_add
    (summable_subgroupSeries_term μ u hu hH g x)

omit [IsTopologicalGroup G] [BorelSpace H] [IsFiniteMeasureOnCompacts μ] in
private theorem subgroupSeries_smul (c : ℝ) (f : H →ᵇ ℝ) (x : G) :
    subgroupSeries μ u (c • f) x = c * subgroupSeries μ u f x := by
  simp only [subgroupSeries, subgroupAverage_smul, ← tsum_mul_left]
  congr 1
  funext n
  ring

include hu in
omit [IsTopologicalGroup G] [BorelSpace H] [IsFiniteMeasureOnCompacts μ] in
private theorem subgroupSeries_nonneg (f : H →ᵇ ℝ) (hf : ∀ h, 0 ≤ f h) (x : G) :
    0 ≤ subgroupSeries μ u f x :=
  tsum_nonneg fun n ↦ mul_nonneg (subgroupWeight_pos μ u hu n x).le
    (subgroupAverage_nonneg μ (u n) (hu n) f hf x)

include hu in
private theorem norm_subgroupSeries_le (hH : IsClosed (H : Set G)) (f : H →ᵇ ℝ) (x : G) :
    ‖subgroupSeries μ u f x‖ ≤ ‖f‖ * subgroupSeries μ u 1 x := by
  unfold subgroupSeries
  rw [← tsum_mul_left]
  have hnorm := summable_norm_subgroupSeries_term μ u hu hH f x
  have hon := (summable_subgroupSeries_term μ u hu hH 1 x).mul_left ‖f‖
  refine (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (fun n ↦ ?_) hon)
  have hw := (subgroupWeight_pos μ u hu n x).le
  rw [norm_mul, Real.norm_of_nonneg hw, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (norm_subgroupAverage_le μ hH (u n) (hu n) f x) hw

include hu in
private theorem subgroupSeries_one_pos [μ.IsOpenPosMeasure] (hH : IsClosed (H : Set G))
    {x : G} (hx : ∃ n, 0 < subgroupAverage μ (u n) 1 x) : 0 < subgroupSeries μ u 1 x := by
  obtain ⟨n, hn⟩ := hx
  refine (summable_subgroupSeries_term μ u hu hH 1 x).tsum_pos (fun i ↦ ?_) n
    (mul_pos (subgroupWeight_pos μ u hu n x) hn)
  exact mul_nonneg (subgroupWeight_pos μ u hu i x).le
    (subgroupAverage_nonneg μ (u i) (hu i) (1 : H →ᵇ ℝ) (by simp) x)

omit [IsFiniteMeasureOnCompacts μ] in
private theorem subgroupSeries_leftTranslation [μ.IsMulLeftInvariant]
    (f : H →ᵇ ℝ) (a : H) (x : G) :
    subgroupSeries μ u (f.compContinuous (ContinuousMap.mulLeft a⁻¹)) x =
      subgroupSeries μ u f ((a : G)⁻¹ * x) := by
  simp only [subgroupSeries, subgroupWeight, subgroupAverage_one_inv_mul,
    subgroupAverage_leftTranslation]

omit [IsFiniteMeasureOnCompacts μ] in
private theorem subgroupSeries_one_inv_mul [μ.IsMulLeftInvariant]
    (a : H) (x : G) :
    subgroupSeries μ u 1 ((a : G)⁻¹ * x) = subgroupSeries μ u 1 x := by
  simp only [subgroupSeries, subgroupWeight, subgroupAverage_one_inv_mul]

end Series

section Extension

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (H : Subgroup G)

omit [LocallyCompactSpace G] in
private theorem isOpen_doubleCoset (O : OpenSubgroup G) (g : G) :
    IsOpen (DoubleCoset.doubleCoset g (H : Set G) (O : Set G)) := by
  have he : DoubleCoset.doubleCoset g (H : Set G) (O : Set G) =
      ⋃ a : H, (fun x : G ↦ (a : G) * g * x) '' (O : Set G) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
      exact mem_iUnion.mpr ⟨⟨a, ha⟩, b, hb, rfl⟩
    · rintro hx
      obtain ⟨a, b, hb, rfl⟩ := mem_iUnion.mp hx
      exact DoubleCoset.mem_doubleCoset.mpr ⟨a, a.2, b, hb, rfl⟩
  rw [he]
  exact isOpen_iUnion fun a ↦ (Homeomorph.mulLeft ((a : G) * g)).isOpenMap _ O.isOpen

/-- Normalized subgroup averaging sends bounded continuous functions on the
subgroup to bounded continuous functions on the ambient group. It is positive,
unital and commutes with the subgroup's left translations. -/
private theorem exists_subgroupExtension (hH : IsClosed (H : Set G))
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] :
    ∃ T : (H →ᵇ ℝ) →ₗ[ℝ] (G →ᵇ ℝ),
      (∀ f, 0 ≤ f → 0 ≤ T f) ∧ T 1 = 1 ∧
        ∀ (a : H) (f : H →ᵇ ℝ),
          T (f.compContinuous (ContinuousMap.mulLeft a⁻¹)) =
            (T f).compContinuous (ContinuousMap.mulLeft ((a : G)⁻¹)) := by
  classical
  obtain ⟨O, -, hO⟩ := (isSigmaCompact_empty : IsSigmaCompact (∅ : Set G)).exists_openSubgroup
  let : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp hO
  let K (g : G) (n : ℕ) := (fun k : O ↦ g * (k : G)) '' compactCovering O n
  have hK (g : G) (n : ℕ) : IsCompact (K g n) :=
    (isCompact_compactCovering O n).image (by fun_prop)
  have hKo (g : G) (o : O) : ∃ n : ℕ, g * (o : G) ∈ K g n := by
    have ho : o ∈ ⋃ n, compactCovering O n := by rw [iUnion_compactCovering]; trivial
    obtain ⟨n, hn⟩ := mem_iUnion.mp ho
    exact ⟨n, ⟨o, hn, rfl⟩⟩
  have hBump (g : G) (n : ℕ) :
      ∃ u : C_c(G, ℝ), (∀ x, 0 ≤ u x) ∧ (∀ x ∈ K g n, u x = 1) := by
    obtain ⟨v, h1, hcompact, -, hv⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen (hK g n) isOpen_univ (subset_univ _)
    exact ⟨⟨v, hcompact⟩, fun x ↦ (hv x).1, fun _ hx ↦ h1 hx⟩
  choose u hu hu1 using hBump
  -- A double coset is open, so its chosen representative is locally constant.
  let Q := DoubleCoset.Quotient (H : Set G) (O : Set G)
  let q (x : G) : Q := DoubleCoset.mk H O.toSubgroup x
  let rep (x : G) := (q x).out
  have hQ (x : G) :
      x ∈ DoubleCoset.doubleCoset (rep x) (H : Set G) (O : Set G) :=
    (DoubleCoset.mem_quotToDoubleCoset_iff (H := H) (K := O.toSubgroup) (q x) x).mpr rfl
  have hRep (x : G) : ∀ᶠ y in 𝓝 x, rep y = rep x := by
    filter_upwards [(isOpen_doubleCoset H O (rep x)).eventually_mem (hQ x)] with y hy
    exact congrArg (fun d : Q ↦ d.out)
      ((DoubleCoset.mem_quotToDoubleCoset_iff (H := H) (K := O.toSubgroup) (q x) y).mp hy)
  have hRep_mul (a : H) (x : G) : rep ((a : G) * x) = rep x := by
    exact congrArg (fun d : Q ↦ d.out) (DoubleCoset.mk_mem_mul (K := O.toSubgroup) a x)
  have hD (x : G) : 0 < subgroupSeries μ (u (rep x)) 1 x := by
    apply subgroupSeries_one_pos μ _ (hu _) hH
    obtain ⟨a, ha, o, ho, he⟩ := DoubleCoset.mem_doubleCoset.mp (hQ x)
    obtain ⟨n, hn⟩ := hKo (rep x) ⟨o, ho⟩
    refine ⟨n, ?_⟩
    have hp : 0 < u (rep x) n (rep x * o) := by rw [hu1 _ _ _ hn]; norm_num
    have hpos := subgroupAverage_one_pos μ hH (u (rep x) n) (hu (rep x) n) hp
    have hInv := subgroupAverage_one_inv_mul μ (u (rep x) n) (⟨a, ha⟩ : H) x
    have hx : a⁻¹ * x = rep x * o := by
      conv_lhs => rw [he, mul_assoc, inv_mul_cancel_left]
    change subgroupAverage μ (u (rep x) n) 1 (a⁻¹ * x) =
      subgroupAverage μ (u (rep x) n) 1 x at hInv
    rw [hx] at hInv
    exact hInv ▸ hpos
  let S (f : H →ᵇ ℝ) (x : G) := subgroupSeries μ (u (rep x)) f x
  have hS (f : H →ᵇ ℝ) : Continuous (S f) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hc := (continuous_subgroupSeries μ (u (rep x)) (hu _) hH f).continuousAt (x := x)
    apply hc.congr
    filter_upwards [hRep x] with y hy
    simp only [S, hy]
  let A (f : H →ᵇ ℝ) (x : G) := S f x / S 1 x
  have hA (f : H →ᵇ ℝ) : Continuous (A f) := (hS f).div (hS 1) fun x ↦ (hD x).ne'
  have hnorm (f : H →ᵇ ℝ) (x : G) : ‖A f x‖ ≤ ‖f‖ := by
    change ‖S f x / S 1 x‖ ≤ ‖f‖
    rw [norm_div, Real.norm_of_nonneg (hD x).le]
    exact (div_le_iff₀ (hD x)).mpr (norm_subgroupSeries_le μ _ (hu _) hH f x)
  let T : (H →ᵇ ℝ) →ₗ[ℝ] (G →ᵇ ℝ) :=
    { toFun f := BoundedContinuousFunction.ofNormedAddCommGroup (A f) (hA f) ‖f‖ (hnorm f)
      map_add' f g := by
        ext x
        change S (f + g) x / S 1 x = S f x / S 1 x + S g x / S 1 x
        dsimp only [S]
        rw [subgroupSeries_add μ _ (hu _) hH, add_div]
      map_smul' c f := by
        ext x
        change S (c • f) x / S 1 x = c * (S f x / S 1 x)
        dsimp only [S]
        rw [subgroupSeries_smul, mul_div_assoc] }
  refine ⟨T, ?_, ?_, ?_⟩
  · intro f hf x
    change 0 ≤ S f x / S 1 x
    exact div_nonneg (subgroupSeries_nonneg μ _ (hu _) f (fun h ↦ hf h) x) (hD x).le
  · ext x
    change S 1 x / S 1 x = 1
    exact div_self (hD x).ne'
  · intro a f
    ext x
    change S (f.compContinuous (ContinuousMap.mulLeft a⁻¹)) x / S 1 x =
      S f ((a : G)⁻¹ * x) / S 1 ((a : G)⁻¹ * x)
    dsimp only [S]
    rw [show rep ((a : G)⁻¹ * x) = rep x from hRep_mul a⁻¹ x,
      subgroupSeries_one_inv_mul μ _ a x, subgroupSeries_leftTranslation μ _ f a x]

/-- **28.58**: a closed subgroup of an amenable locally compact group is amenable. -/
theorem amenable_of_isClosed [TauCeti.Amenable G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) : TauCeti.Amenable H := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  obtain ⟨T, hTpos, hT1, hTinv⟩ := exists_subgroupExtension H hH (Measure.haar : Measure H)
  let μ : Measure G := Measure.haar
  obtain ⟨M, hM1, hMinv⟩ := Amenable.exists_lpTop_invariant μ
  let A : (G →ᵇ ℝ) →L[ℝ] Lp ℝ ∞ μ := BoundedContinuousFunction.toLpTop μ ℝ
  let m0 : UCB H →ₗ[ℝ] ℝ :=
    M.toLinearMap.comp (A.toLinearMap.comp (T.comp (ucb H).val.toLinearMap))
  have hmPos (f : UCB H) (hf : 0 ≤ f) : 0 ≤ m0 f := by
    change 0 ≤ M (A (T (f : H →ᵇ ℝ)))
    apply map_nonneg M
    have h := BoundedContinuousFunction.toLpTop_mono μ (hTpos (f : H →ᵇ ℝ) hf)
    rwa [map_zero] at h
  have hmOne : m0 1 = 1 := by
    change M (A (T 1)) = 1
    rw [hT1, BoundedContinuousFunction.toLpTop_one, hM1]
  refine ⟨⟨Mean.mk₀ m0 hmPos hmOne, ?_⟩⟩
  rw [Mean.isLeftInvariant_iff]
  intro a f
  simp only [Mean.mk₀_apply]
  change M (A (T (((UCB.leftTranslation a) f : UCB H) : H →ᵇ ℝ))) =
    M (A (T (f : H →ᵇ ℝ)))
  rw [UCB.coe_leftTranslation, hTinv, ← Lp.leftTranslation_toLpTop, hMinv]

end Extension

end CKMA
