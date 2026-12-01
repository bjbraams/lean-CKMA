/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Distributions.Gaussian.Norm
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz

/-!
# Dvoretzky's theorem

John's ellipsoid decomposition gives Euclidean contractions with a large Gaussian mean norm.
The standard Gaussian Poincaré inequality controls the variance of each such norm. A sample
from a product of standard Gaussians yields simultaneous norm estimates on a finite net, and
homogeneity and the operator norm bound extend them to all vectors.

The main result is `CKMA.exists_euclideanSpace_embedding_of_not_finiteDimensional` (**17.39**).
The proof uses TauCeti's John ellipsoid, Gaussian mean lower bound, Gaussian Poincaré inequality
for Lipschitz tests, and finite covering theorem for the sphere.
-/

noncomputable section

namespace CKMA

open Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Set TauCeti
open scoped BigOperators Cardinal InnerProductSpace NNReal

section ContactVectors

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [FiniteDimensional ℝ H] in
/-- The John decomposition gives the same weighted second moment in every unit direction. -/
private theorem sum_sq_inner_of_john_decomposition {k : ℕ} {u : Fin k → H} {c : Fin k → ℝ}
    (hdec : ∑ i, c i • rankOne ℝ (u i) (u i) = ContinuousLinearMap.id ℝ H)
    (x : H) :
    ∑ i, c i * ⟪u i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  have he : ∑ i, (c i * ⟪u i, x⟫_ℝ) • u i = x := by
    simpa only [_root_.sum_apply, _root_.smul_apply, rankOne_apply, smul_smul,
      ContinuousLinearMap.id_apply] using DFunLike.congr_fun hdec x
  have he' := congrArg (fun y ↦ ⟪y, x⟫_ℝ) he
  simp only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq] at he'
  convert he' using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [FiniteDimensional ℝ H] in
/-- If fewer than half the dimension of orthonormal directions have been chosen, some
John contact vector has squared projection at most one half onto their span. -/
private theorem exists_contact_small_projection {k m : ℕ} {u : Fin k → H} {c : Fin k → ℝ}
    (hdec : ∑ i, c i • rankOne ℝ (u i) (u i) = ContinuousLinearMap.id ℝ H)
    (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = Module.finrank ℝ H)
    {b : Fin m → H} (hb : Orthonormal ℝ b) (hm : 2 * m < Module.finrank ℝ H) :
    ∃ i : Fin k, ∑ j : Fin m, ⟪b j, u i⟫_ℝ ^ 2 ≤ 1 / 2 := by
  have he :
      ∑ i : Fin k, c i * (∑ j : Fin m, ⟪b j, u i⟫_ℝ ^ 2) = m := by
    calc
      _ = ∑ j : Fin m, ∑ i : Fin k, c i * ⟪u i, b j⟫_ℝ ^ 2 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_comm (b j) (u i)]
      _ = m := by
        simp_rw [sum_sq_inner_of_john_decomposition hdec, hb.norm_eq_one, one_pow]
        simp
  by_contra! h
  have hle : (∑ i : Fin k, c i * (1 / 2)) ≤
      ∑ i : Fin k, c i * (∑ j : Fin m, ⟪b j, u i⟫_ℝ ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i).le (hc i)
  rw [← Finset.sum_mul, hsum, he] at hle
  have hlt : (2 : ℝ) * m < Module.finrank ℝ H := by exact_mod_cast hm
  linarith

/-- The orthogonal remainder after subtracting the finite expansion from a contact vector
can be normalized to a new unit vector whose image under the ellipsoid map has large norm. -/
private theorem exists_norm_eq_one_inner_eq_zero_of_contact {T : H ≃L[ℝ] E}
    (hT : T.IsMaxVolumeEllipsoid) {u : H} (hu : ‖u‖ = 1) (hTu : ‖T u‖ = 1)
    {m : ℕ} {b : Fin m → H} (hb : Orthonormal ℝ b)
    (hp : ∑ j, ⟪b j, u⟫_ℝ ^ 2 ≤ 1 / 2) :
    ∃ v : H, ‖v‖ = 1 ∧ (∀ j, ⟪b j, v⟫_ℝ = 0) ∧ (1 / 2 : ℝ) ≤ ‖T v‖ := by
  let p := ∑ j : Fin m, ⟪b j, u⟫_ℝ • b j
  let r := u - p
  have hr (j : Fin m) : ⟪b j, r⟫_ℝ = 0 := by
    dsimp only [r]
    rw [inner_sub_right, hb.inner_right_fintype, sub_self]
  have hpr : ⟪p, r⟫_ℝ = 0 := by
    simp [p, sum_inner, real_inner_smul_left, hr]
  have hup : ⟪u, p⟫_ℝ = ∑ j, ⟪b j, u⟫_ℝ ^ 2 := by
    conv_lhs => dsimp only [p]; rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_right, real_inner_comm u (b j), pow_two]
  have hur : ⟪u, r⟫_ℝ = 1 - ∑ j, ⟪b j, u⟫_ℝ ^ 2 := by
    dsimp only [r]
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hu, one_pow, hup]
  have hrr : ‖r‖ ^ 2 = ⟪u, r⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, show ⟪r, r⟫_ℝ = ⟪u - p, r⟫_ℝ from rfl, inner_sub_left,
      hpr, sub_zero]
  have hnorm : (1 / 2 : ℝ) ≤ ‖r‖ := by
    have hh : (1 / 2 : ℝ) ≤ ‖r‖ ^ 2 := by rw [hrr, hur]; linarith
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by nlinarith)
  have hpos : 0 < ‖r‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hnorm
  let v := ‖r‖⁻¹ • r
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have huv : ⟪u, v⟫_ℝ = ‖r‖ := by
    dsimp only [v]
    rw [real_inner_smul_right, ← hrr, pow_two, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  let L : E →L[ℝ] ℝ := (innerSL ℝ u).comp (T.symm : E →L[ℝ] H)
  have hL : ‖L‖ ≤ 1 := hT.norm_innerSL_comp_symm_le_one hu hTu
  have hbound : ‖r‖ ≤ ‖T v‖ := by
    have he : L (T v) = ‖r‖ := by simpa [L] using huv
    have h := L.le_of_opNorm_le hL (T v)
    rwa [one_mul, he, Real.norm_of_nonneg hpos.le] at h
  refine ⟨v, hv, ?_, hnorm.trans hbound⟩
  intro j
  dsimp only [v]
  rw [real_inner_smul_right, hr, mul_zero]

omit [FiniteDimensional ℝ H] in
/-- Prepending a unit vector orthogonal to an orthonormal family extends the family. -/
private theorem orthonormal_fin_cons {m : ℕ} {b : Fin m → H} {x : H}
    (hb : Orthonormal ℝ b) (hx : ‖x‖ = 1) (h : ∀ j, ⟪b j, x⟫_ℝ = 0) :
    Orthonormal ℝ (Fin.cons x b) := by
  rw [orthonormal_iff_ite]
  intro i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [hx]
    | succ j =>
      simp only [Fin.cons_zero, Fin.cons_succ, ite_eq_right (Ne.symm (Fin.succ_ne_zero j))]
      rw [real_inner_comm]
      exact h j
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [h]
    | succ j => simpa using (orthonormal_iff_ite.mp hb i j)

/-- A John ellipsoid has arbitrarily many orthonormal directions with norm at least one half
in its target, up to half of the source dimension. -/
private theorem exists_orthonormal_one_half_le_norm {T : H ≃L[ℝ] E}
    (hT : T.IsMaxVolumeEllipsoid) (m : ℕ) (hm : 2 * m ≤ Module.finrank ℝ H) :
    ∃ b : Fin m → H, Orthonormal ℝ b ∧ ∀ j, (1 / 2 : ℝ) ≤ ‖T (b j)‖ := by
  obtain ⟨k, u, c, hu, hc, hsum, hdec⟩ := hT.exists_sum_rankOne_eq_id
  induction m with
  | zero =>
    refine ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨b, hb, hTb⟩ := ih (by omega)
    obtain ⟨i, hi⟩ := exists_contact_small_projection hdec (fun i ↦ (hc i).le) hsum hb (by omega)
    obtain ⟨v, hv, hvb, hTv⟩ := exists_norm_eq_one_inner_eq_zero_of_contact hT
      (hu i).1 (hu i).2 hb hi
    refine ⟨Fin.cons v b, orthonormal_fin_cons hb hv hvb, fun j ↦ ?_⟩
    induction j using Fin.cases with
    | zero => simpa using hTv
    | succ j => simpa using hTb j

end ContactVectors

section LargeMean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every infinite-dimensional real normed space contains a finite-dimensional subspace
of each prescribed dimension. -/
private theorem exists_finrank_submodule_of_not_finiteDimensional
    (hE : ¬ FiniteDimensional ℝ E) (d : ℕ) :
    ∃ V : Submodule ℝ E, FiniteDimensional ℝ V ∧ Module.finrank ℝ V = d := by
  have hInf : ℵ₀ ≤ Module.rank ℝ E := not_lt.mp fun h ↦ hE (Module.rank_lt_aleph0_iff.mp h)
  have hle : (d : Cardinal) ≤ Module.rank ℝ E := (Cardinal.natCast_lt_aleph0 (n := d)).le.trans hInf
  obtain ⟨s, hs, hi⟩ := le_rank_iff_exists_linearIndependent_finset.mp hle
  let V := Submodule.span ℝ (range (Subtype.val : ↥(s : Set E) → E))
  let b : Module.Basis ↥(s : Set E) ℝ V := Module.Basis.span hi
  refine ⟨V, Module.Finite.of_basis b, ?_⟩
  exact (Module.finrank_eq_card_basis b).trans ((Fintype.card_coe s).trans hs)

/-- An infinite-dimensional normed space has contractions from Euclidean spaces of
any dimension whose values on the standard basis have norm at least one half. -/
private theorem exists_euclidean_contraction_basis_norm_ge
    (hE : ¬ FiniteDimensional ℝ E) (m : ℕ) :
    ∃ T : EuclideanSpace ℝ (Fin m) →L[ℝ] E, ‖T‖ ≤ 1 ∧
      ∀ i, (1 / 2 : ℝ) ≤ ‖T (EuclideanSpace.basisFun (Fin m) ℝ i)‖ := by
  obtain ⟨V, hV, hV'⟩ := exists_finrank_submodule_of_not_finiteDimensional hE (2 * m)
  let _ : FiniteDimensional ℝ V := hV
  let H := EuclideanSpace ℝ (Fin (2 * m))
  have hdim : Module.finrank ℝ H = 2 * m := by simp [H]
  obtain ⟨U, hU⟩ := exists_isMaxVolumeEllipsoid (𝕜 := ℝ) (E := H) (F := V) (hdim.trans hV'.symm)
  obtain ⟨b, hb, h⟩ := exists_orthonormal_one_half_le_norm hU m hdim.ge
  let a := EuclideanSpace.basisFun (Fin m) ℝ
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] H := a.toBasis.constr ℝ b
  have hL (i : Fin m) : L (a i) = b i := a.toBasis.constr_basis ℝ b i
  have hLb : L ∘ a.toBasis = b := funext hL
  let J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] H :=
    L.isometryOfOrthonormal (v := a.toBasis) a.orthonormal (hLb.symm ▸ hb)
  let T : EuclideanSpace ℝ (Fin m) →L[ℝ] E :=
    V.subtypeL.comp ((U : H →L[ℝ] V).comp J.toContinuousLinearMap)
  refine ⟨T, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_, fun i ↦ ?_⟩
  · have hx := (U : H →L[ℝ] V).le_of_opNorm_le hU.norm_le_one (J x)
    exact hx.trans_eq (congrArg (fun r : ℝ ↦ 1 * r) (J.norm_map x))
  · have hJ : J (a i) = b i := hL i
    change (1 / 2 : ℝ) ≤ ‖((U (J (a i)) : V) : E)‖
    rw [hJ]
    exact h i

end LargeMean

section GaussianEmbedding

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For unit Euclidean coefficients, the linear combination of independent standard Gaussian
vectors is again standard Gaussian. -/
private theorem hasLaw_gaussianCombination {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    HasLaw (fun ω : Fin n → H ↦ ∑ i, x i • ω i) (stdGaussian H)
      (Measure.pi (fun _ : Fin n ↦ stdGaussian H)) := by
  let μ : Measure (Fin n → H) := Measure.pi (fun _ : Fin n ↦ stdGaussian H)
  let Y (i : Fin n) (ω : Fin n → H) : H := x i • ω i
  have hY (i : Fin n) : Measurable (Y i) := by unfold Y; fun_prop
  refine ⟨Measurable.aemeasurable (by fun_prop), ?_⟩
  have hIndep : iIndepFun Y μ :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ stdGaussian H) (X := fun i y ↦ x i • y)
      (fun i ↦ (continuous_const.smul continuous_id).aemeasurable)
  apply Measure.ext_of_charFun
  ext t
  change charFun (μ.map (fun ω ↦ ∑ i, Y i ω)) t = charFun (stdGaussian H) t
  rw [hIndep.charFun_map_fun_sum_eq_prod (fun i ↦ (hY i).aemeasurable)]
  simp only [Finset.prod_apply]
  have hLaw (i : Fin n) :
      μ.map (Y i) = (stdGaussian H).map (fun y : H ↦ x i • y) := by
    have hcomp : Y i = (fun y : H ↦ x i • y) ∘ fun ω : Fin n → H ↦ ω i := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
    rw [(measurePreserving_eval (fun _ : Fin n ↦ stdGaussian H) i).map_eq]
  simp_rw [hLaw, charFun_map_smul, charFun_stdGaussian, ← Complex.exp_sum]
  congr 1
  have hsum : ∑ i, x i ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
  simp only [norm_smul, Real.norm_eq_abs]
  push_cast
  norm_cast
  rw [← Finset.sum_div]
  simp only [mul_pow, sq_abs, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum, one_mul]

/-- The norm of a Gaussian vector sent through a contraction has variance at most one. -/
private theorem variance_norm_comp_stdGaussian_le_one (T : H →L[ℝ] E) (hT : ‖T‖ ≤ 1) :
    MemLp (fun y ↦ ‖T y‖) 2 (stdGaussian H) ∧
      variance (fun y ↦ ‖T y‖) (stdGaussian H) ≤ 1 := by
  have hnorm (y : H) : ‖T y‖ ≤ ‖y‖ := by
    simpa only [one_mul] using T.le_of_opNorm_le hT y
  have hlip : LipschitzWith 1 (fun y : H ↦ ‖T y‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact (abs_norm_sub_norm_le _ _).trans (by rw [← map_sub]; exact hnorm _)
  have hi : MemLp (fun y ↦ ‖T y‖) 2 (stdGaussian H) := by
    apply (IsGaussian.memLp_two_id (μ := stdGaussian H)).norm.mono'
      (by fun_prop)
    exact .of_forall fun y ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hnorm y
  refine ⟨hi, ?_⟩
  simpa only [NNReal.coe_one, one_pow, one_mul] using
    (TauCeti.Probability.poincareInequality_stdGaussian H).variance_le_of_lipschitzWith
      zero_le_one hlip hi

/-- Some Gaussian sample satisfies the requested norm estimate on an entire finite family
of unit vectors, provided the tolerance squared exceeds the family cardinality. -/
private theorem exists_gaussianSample_norm_sub_le {n : ℕ}
    (T : H →L[ℝ] E) (hT : ‖T‖ ≤ 1) (N : Finset (EuclideanSpace ℝ (Fin n)))
    (hN : ∀ x ∈ N, ‖x‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hcard : (N.card : ℝ) < r ^ 2) :
    ∃ ω : Fin n → H, ∀ x ∈ N,
      |‖T (∑ i, x i • ω i)‖ - ∫ y, ‖T y‖ ∂stdGaussian H| ≤ r := by
  let g (y : H) := ‖T y‖
  let a := ∫ y, g y ∂stdGaussian H
  let μ : Measure (Fin n → H) := Measure.pi (fun _ : Fin n ↦ stdGaussian H)
  let d (x : EuclideanSpace ℝ (Fin n)) (ω : Fin n → H) := (g (∑ i, x i • ω i) - a) ^ 2
  obtain ⟨hLp, hv⟩ := variance_norm_comp_stdGaussian_le_one T hT
  have hg : Continuous g := T.continuous.norm
  have hS : MemLp (fun y ↦ g y - a) 2 (stdGaussian H) := hLp.sub (memLp_const a)
  have hInt (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ N) : Integrable (d x) μ := by
    have hl := hasLaw_gaussianCombination (H := H) x (hN x hx)
    exact (hl.memLp_comp hS).integrable_sq
  have hM (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ N) : (∫ ω, d x ω ∂μ) ≤ 1 := by
    have hl := hasLaw_gaussianCombination (H := H) x (hN x hx)
    have hD : AEStronglyMeasurable (fun y ↦ (g y - a) ^ 2) (stdGaussian H) := by fun_prop
    have he := hl.integral_comp hD
    rw [variance_eq_integral hg.aemeasurable] at hv
    exact he.trans_le hv
  by_contra! h
  have hbad (ω : Fin n → H) : r ^ 2 ≤ ∑ x ∈ N, d x ω := by
    obtain ⟨x, hx, hw⟩ := h ω
    have he : r ^ 2 ≤ d x ω := by
      simpa only [sq_abs] using pow_le_pow_left₀ hr hw.le 2
    exact he.trans (Finset.single_le_sum (f := fun y ↦ d y ω) (fun y _ ↦ sq_nonneg _) hx)
  have hbound : r ^ 2 ≤ (N.card : ℝ) := calc
    _ = ∫ (_ω : Fin n → H), r ^ 2 ∂μ := by simp
    _ ≤ ∫ ω, ∑ x ∈ N, d x ω ∂μ :=
      integral_mono (integrable_const _) (integrable_finsetSum _ hInt) hbad
    _ = ∑ x ∈ N, ∫ ω, d x ω ∂μ := integral_finsetSum _ hInt
    _ ≤ _ := by simpa using Finset.sum_le_sum hM
  exact hcard.not_ge hbound

end GaussianEmbedding

section FiniteNet

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Homogeneity extends lower and upper norm estimates from the unit sphere. -/
private theorem norm_le_and_le_norm_of_sphere (S : F →L[ℝ] E) {a b : ℝ}
    (h : ∀ x, ‖x‖ = 1 → a ≤ ‖S x‖ ∧ ‖S x‖ ≤ b) (x : F) :
    a * ‖x‖ ≤ ‖S x‖ ∧ ‖S x‖ ≤ b * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have he : ‖S x‖ = ‖x‖ * ‖S u‖ := by
    dsimp only [u]
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← mul_assoc,
      mul_inv_cancel₀ hpos.ne', one_mul]
  obtain ⟨hlo, hhi⟩ := h u hu
  rw [he, mul_comm a, mul_comm b]
  exact ⟨mul_le_mul_of_nonneg_left hlo hpos.le, mul_le_mul_of_nonneg_left hhi hpos.le⟩

/-- Estimates with relative error at most δ on a δ-net of the unit sphere extend
to the whole sphere with relative error at most 4δ. -/
private theorem norm_bounds_of_isCover_sphere (S : F →L[ℝ] E) {a : ℝ} (ha : 0 < a)
    {δ : ℝ≥0} (hδ : (δ : ℝ) ≤ 1 / 8) {N : Set F}
    (hN : IsCover δ (sphere (0 : F) 1) N)
    (hS : ∀ x ∈ N, |‖S x‖ - a| ≤ (δ : ℝ) * a) :
    ∀ x, (1 - 4 * (δ : ℝ)) * a * ‖x‖ ≤ ‖S x‖ ∧
      ‖S x‖ ≤ (1 + 4 * (δ : ℝ)) * a * ‖x‖ := by
  have hNear (x : F) (hx : ‖x‖ = 1) :
      ∃ y ∈ N, ‖S x - S y‖ ≤ ‖S‖ * (δ : ℝ) := by
    obtain ⟨y, hy, hb⟩ : ∃ y ∈ N, x ∈ closedBall y δ := by
      simpa only [Set.mem_iUnion, exists_prop] using
        hN.subset_iUnion_closedBall (mem_sphere_zero_iff_norm.mpr hx)
    have hxy : ‖x - y‖ ≤ (δ : ℝ) := by simpa only [mem_closedBall, dist_eq_norm] using hb
    refine ⟨y, hy, ?_⟩
    rw [← map_sub]
    exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg _))
  have hNupper (y : F) (hy : y ∈ N) : ‖S y‖ ≤ (1 + (δ : ℝ)) * a := by
    linarith [(abs_le.mp (hS y hy)).2]
  have hNlower (y : F) (hy : y ∈ N) : (1 - (δ : ℝ)) * a ≤ ‖S y‖ := by
    linarith [(abs_le.mp (hS y hy)).1]
  have hUpper (x : F) (hx : ‖x‖ = 1) : ‖S x‖ ≤ (1 + (δ : ℝ)) * a + ‖S‖ * δ := by
    obtain ⟨y, hy, hxy⟩ := hNear x hx
    calc
      _ ≤ ‖S x - S y‖ + ‖S y‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by linarith [hNupper y hy]
  have hOp₀ : ‖S‖ ≤ (1 + (δ : ℝ)) * a + ‖S‖ * δ := by
    have hC : 0 ≤ (1 + (δ : ℝ)) * a + ‖S‖ * δ := by positivity
    apply S.opNorm_le_bound hC
    intro x
    exact (norm_le_and_le_norm_of_sphere S (a := 0)
      (fun x hx ↦ ⟨norm_nonneg _, hUpper x hx⟩) x).2
  have hStep : (1 + (δ : ℝ)) ≤ (1 + 4 * (δ : ℝ)) * (1 - (δ : ℝ)) := by
    calc
      _ ≤ 1 + (δ : ℝ) + 2 * ((δ : ℝ) * (1 - 2 * (δ : ℝ))) :=
        le_add_of_nonneg_right (mul_nonneg (by norm_num)
          (mul_nonneg δ.2 (by linarith)))
      _ = _ := by ring
  have hOp : ‖S‖ ≤ (1 + 4 * (δ : ℝ)) * a := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 - (δ : ℝ) by linarith)
    calc
      _ ≤ (1 + (δ : ℝ)) * a := by linarith
      _ ≤ ((1 + 4 * (δ : ℝ)) * (1 - (δ : ℝ))) * a := mul_le_mul_of_nonneg_right hStep ha.le
      _ = _ := by ring
  apply norm_le_and_le_norm_of_sphere S
  intro x hx
  refine ⟨?_, by simpa only [hx, mul_one] using S.le_of_opNorm_le hOp x⟩
  obtain ⟨y, hy, hxy⟩ := hNear x hx
  have hlo : (1 - (δ : ℝ)) * a ≤ ‖S‖ * (δ : ℝ) + ‖S x‖ := calc
    _ ≤ ‖S y‖ := hNlower y hy
    _ ≤ ‖S y - S x‖ + ‖S x‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by rw [norm_sub_rev]; exact add_le_add_left hxy _
  have hOp' : ‖S‖ ≤ 3 * a := hOp.trans (mul_le_mul_of_nonneg_right (by linarith) ha.le)
  calc
    _ = (1 - (δ : ℝ)) * a - 3 * a * (δ : ℝ) := by ring
    _ ≤ (1 - (δ : ℝ)) * a - ‖S‖ * (δ : ℝ) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right hOp' δ.2) _
    _ ≤ ‖S x‖ := by linarith only [hlo]

end FiniteNet

section Dvoretzky

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gaussian averages of Euclidean contractions into an infinite-dimensional normed space
can be arbitrarily large. -/
private theorem exists_integral_norm_comp_stdGaussian_gt
    (hE : ¬ FiniteDimensional ℝ E) (a : ℝ) :
    ∃ (m : ℕ) (T : EuclideanSpace ℝ (Fin m) →L[ℝ] E), ‖T‖ ≤ 1 ∧
      a < ∫ x, ‖T x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  have ht : Tendsto (fun m : ℕ ↦ Real.sqrt (Real.log (m : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨m, hm, hm'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually (eventually_gt_atTop (64 * a)))).exists
  obtain ⟨T, hT, hb⟩ := exists_euclidean_contraction_basis_norm_ge hE m
  let _ : NeZero m := ⟨(show 0 < m from hm).ne'⟩
  let H := EuclideanSpace ℝ (Fin m)
  have he := T.toLinearMap.mul_sqrt_log_finrank_div_le_integral_norm_comp_stdGaussian
    (EuclideanSpace.basisFun (Fin m) ℝ) (by norm_num : (0 : ℝ) ≤ 1 / 2) hb
  have hdim : Module.finrank ℝ H = m := by simp [H]
  rw [hdim] at he
  refine ⟨m, T, hT, ?_⟩
  exact (show a < (1 / 2 : ℝ) * Real.sqrt (Real.log (m : ℝ)) / 32 by
    change 64 * a < Real.sqrt (Real.log (m : ℝ)) at hm'
    linarith only [hm']).trans_le he

/-- Scaling the lower sphere bound to one turns the two-sided relative error
into distortion at most `1 + ε`. -/
private theorem exists_scaled_embedding_of_norm_bounds
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : F →L[ℝ] E)
    {a ε : ℝ} (ha : 0 < a) {δ : ℝ≥0} (hδ' : (δ : ℝ) ≤ 1 / 8)
    (hδε : 16 * (δ : ℝ) ≤ ε)
    (hBounds : ∀ x, (1 - 4 * (δ : ℝ)) * a * ‖x‖ ≤ ‖S x‖ ∧
      ‖S x‖ ≤ (1 + 4 * (δ : ℝ)) * a * ‖x‖) :
    ∃ T : F →L[ℝ] E, ∀ x, ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε) * ‖x‖ := by
  let c := (1 - 4 * (δ : ℝ)) * a
  have hc : 0 < c := mul_pos (by linarith) ha
  have hd : (1 + 4 * (δ : ℝ)) * a ≤ (1 + ε) * c := by
    have h₁ : (1 + 4 * (δ : ℝ)) ≤ (1 + 16 * (δ : ℝ)) * (1 - 4 * (δ : ℝ)) := by
      calc
        _ ≤ 1 + 4 * (δ : ℝ) + (8 * (δ : ℝ)) * (1 - 8 * (δ : ℝ)) :=
          le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith))
        _ = _ := by ring
    have h₂ : (1 + 16 * (δ : ℝ)) * (1 - 4 * (δ : ℝ)) ≤ (1 + ε) * (1 - 4 * (δ : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_right (h₁.trans h₂) ha.le).trans_eq (by dsimp only [c]; ring)
  refine ⟨c⁻¹ • S, fun x ↦ ?_⟩
  rw [smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  obtain ⟨hl, hu⟩ := hBounds x
  refine ⟨?_, ?_⟩
  · rw [← le_div_iff₀' hc, div_eq_inv_mul] at hl
    exact hl
  · calc
      _ ≤ c⁻¹ * (((1 + ε) * c) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
          (inv_nonneg.mpr hc.le)
      _ = _ := by field_simp

public section

/-- **17.39**, Dvoretzky in a scaled embedding form equivalent to Banach–Mazur distortion
at most `1+ε`. The lower bound `‖x‖ ≤ ‖T x‖` makes `T` injective. This also makes the
dimension-zero case unambiguous. -/
theorem exists_euclideanSpace_embedding_of_not_finiteDimensional (hE : ¬ FiniteDimensional ℝ E)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : EuclideanSpace ℝ (Fin n) →L[ℝ] E,
      ∀ x, ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε) * ‖x‖ := by
  let δ : ℝ≥0 := ⟨min (ε / 16) (1 / 8),
    le_min (div_nonneg hε.le (by norm_num)) (by norm_num)⟩
  have hδ : 0 < (δ : ℝ) := lt_min (div_pos hε (by norm_num)) (by norm_num)
  have hδ' : (δ : ℝ) ≤ 1 / 8 := min_le_right _ _
  have hδε : 16 * (δ : ℝ) ≤ ε := by
    have h : (δ : ℝ) ≤ ε / 16 := min_le_left _ _
    linarith
  let F := EuclideanSpace ℝ (Fin n)
  obtain ⟨N, hN, hCover, _⟩ := TauCeti.exists_finset_isCover_sphere (E := F)
    (show δ ≠ 0 from NNReal.coe_ne_zero.mp hδ.ne')
  obtain ⟨m, U, hU, hMean⟩ :=
    exists_integral_norm_comp_stdGaussian_gt hE ((N.card + 1 : ℝ) / δ)
  let H := EuclideanSpace ℝ (Fin m)
  let a := ∫ y, ‖U y‖ ∂stdGaussian H
  have hlarge : (N.card : ℝ) + 1 < (δ : ℝ) * a := by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp hMean
  have ha : 0 < a := by
    apply pos_of_mul_pos_right _ δ.2
    exact (show 0 < (N.card : ℝ) + 1 by positivity).trans hlarge
  have hcard : (N.card : ℝ) < ((δ : ℝ) * a) ^ 2 := by
    nlinarith [sq_nonneg ((δ : ℝ) * a - 1)]
  obtain ⟨ω, hω⟩ := exists_gaussianSample_norm_sub_le U hU N
    (fun x hx ↦ mem_sphere_zero_iff_norm.mp (hN hx)) (mul_nonneg δ.2 ha.le) hcard
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  let S : F →L[ℝ] E := (B.toBasis.constr ℝ (fun i ↦ U (ω i))).toContinuousLinearMap
  have hS (x : F) : S x = U (∑ i, x i • ω i) := by
    change (B.toBasis.constr ℝ (fun i ↦ U (ω i))) x = _
    rw [Module.Basis.constr_apply_fintype]
    simp only [Module.Basis.equivFun_apply, B.coe_toBasis_repr_apply, B,
      EuclideanSpace.basisFun_repr, map_sum, map_smul]
  have hBounds := norm_bounds_of_isCover_sphere S ha hδ' hCover
    (fun x hx ↦ by rw [hS]; exact hω x hx)
  exact exists_scaled_embedding_of_norm_bounds S ha hδ' hδε hBounds

end

end Dvoretzky

end CKMA
