/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Completion
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Inverse

/-!
# Closed semibounded forms and self-adjoint realizations

Sesquilinear forms are conjugate-linear in the first slot on an explicit submodule domain.
A lower bound is written `q[x] ≥ -c‖x‖²` with an arbitrary real `c`, so a positive lower bound
`q[x] ≥ m‖x‖²` is the case `c = -m`. Closedness is completeness in the shifted form norm
`(re q[x] + (c + 1)‖x‖²)^{1/2}`, which dominates the Hilbert norm under the lower bound.
The associated-operator identity records the inclusion of the operator domain in the form domain.

The representation theorem preserves the lower bound and gives uniqueness. The Friedrichs
extension is stated through existence and preservation of the lower bound; KLMN controls
symmetric perturbations with relative form bound below one on the same domain.
Sources: GAPS 22.19, 22.21, and 22.22.

The first representation theorem and Friedrichs extension use the adjoint of the inclusion
of the form Hilbert space. They use TauCeti's
`ContinuousLinearMap.isSelfAdjoint_inverse_toPMap_top` and
`LinearPMap.isSelfAdjoint_perturb_bounded` for the inverse of the solution operator and
its scalar shift.

## Main definitions

* `CKMA.DomainSesquilinearForm`: sesquilinear form on a submodule domain.
* `CKMA.formGraphNorm`: shifted graph norm of a semibounded sesquilinear form.
* `CKMA.IsCompleteFormDomain`: completeness of the form domain in `formGraphNorm`.
* `CKMA.IsClosedSemiboundedForm`: closed symmetric lower-semibounded sesquilinear form.
* `CKMA.IsAssociatedFormOperator`: operator associated with a sesquilinear form.

## Main results

* `CKMA.existsUnique_isSelfAdjoint_isAssociatedFormOperator`: first representation theorem for
  closed semibounded forms.
* `CKMA.exists_semibounded_selfAdjoint_extension`: Friedrichs extension of a semibounded operator.
* `CKMA.IsClosedSemiboundedForm.add`: the KLMN theorem for symmetric relative-form
  perturbations.
-/

public section

noncomputable section

namespace CKMA

open Filter Topology UniformSpace
open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A sesquilinear form on a specified submodule domain, conjugate-linear in the first slot. -/
abbrev DomainSesquilinearForm (D : Submodule 𝕜 H) := D →ₗ⋆[𝕜] D →ₗ[𝕜] 𝕜

/-- The graph/form norm for the lower bound `q[x] ≥ -c‖x‖²`. -/
@[expose]
def formGraphNorm {D : Submodule 𝕜 H} (q : DomainSesquilinearForm D) (c : ℝ) (x : D) : ℝ :=
  Real.sqrt (RCLike.re (q x x) + (c + 1) * ‖(x : H)‖ ^ 2)

omit [CompleteSpace H] in
/-- The defining formula of `formGraphNorm`. -/
theorem formGraphNorm_def {D : Submodule 𝕜 H} (q : DomainSesquilinearForm D) (c : ℝ) (x : D) :
    formGraphNorm q c x = Real.sqrt (RCLike.re (q x x) + (c + 1) * ‖(x : H)‖ ^ 2) :=
  rfl

omit [CompleteSpace H] in
/-- The form norm is nonnegative. -/
theorem formGraphNorm_nonneg {D : Submodule 𝕜 H} (q : DomainSesquilinearForm D) (c : ℝ)
    (x : D) : 0 ≤ formGraphNorm q c x :=
  Real.sqrt_nonneg _

/-- Completeness in the form norm, expressed by its Cauchy and convergence criteria. -/
@[expose]
def IsCompleteFormDomain {D : Submodule 𝕜 H} (q : DomainSesquilinearForm D) (c : ℝ) : Prop :=
  ∀ u : ℕ → D,
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → formGraphNorm q c (u m - u n) < ε) →
    ∃ x : D, Tendsto (fun n ↦ formGraphNorm q c (u n - x)) atTop (𝓝 0)

omit [CompleteSpace H] in
/-- The defining property of `IsCompleteFormDomain`. -/
theorem isCompleteFormDomain_iff {D : Submodule 𝕜 H} (q : DomainSesquilinearForm D) (c : ℝ) :
    IsCompleteFormDomain q c ↔ ∀ u : ℕ → D,
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
        formGraphNorm q c (u m - u n) < ε) →
      ∃ x : D, Tendsto (fun n ↦ formGraphNorm q c (u n - x)) atTop (𝓝 0) :=
  Iff.rfl

/-- A closed symmetric form with the lower bound `q[x] ≥ -c‖x‖²`, for an arbitrary real `c`. -/
@[expose]
def IsClosedSemiboundedForm {D : Submodule 𝕜 H} (q : DomainSesquilinearForm D) (c : ℝ) : Prop :=
  (∀ x y : D, q x y = star (q y x)) ∧
    (∀ x : D, -c * ‖(x : H)‖ ^ 2 ≤ RCLike.re (q x x)) ∧ IsCompleteFormDomain q c

omit [CompleteSpace H] in
/-- The defining property of `IsClosedSemiboundedForm`. -/
theorem isClosedSemiboundedForm_iff {D : Submodule 𝕜 H} (q : DomainSesquilinearForm D)
    (c : ℝ) : IsClosedSemiboundedForm q c ↔ (∀ x y : D, q x y = star (q y x)) ∧
      (∀ x : D, -c * ‖(x : H)‖ ^ 2 ≤ RCLike.re (q x x)) ∧ IsCompleteFormDomain q c :=
  Iff.rfl

omit [CompleteSpace H] in
/-- A closed semibounded form is Hermitian. -/
theorem IsClosedSemiboundedForm.symm {D : Submodule 𝕜 H} {q : DomainSesquilinearForm D}
    {c : ℝ} (hq : IsClosedSemiboundedForm q c) (x y : D) : q x y = star (q y x) :=
  hq.1 x y

omit [CompleteSpace H] in
/-- The lower bound of a closed semibounded form. -/
theorem IsClosedSemiboundedForm.lower_bound {D : Submodule 𝕜 H} {q : DomainSesquilinearForm D}
    {c : ℝ} (hq : IsClosedSemiboundedForm q c) (x : D) :
    -c * ‖(x : H)‖ ^ 2 ≤ RCLike.re (q x x) :=
  hq.2.1 x

omit [CompleteSpace H] in
/-- A closed semibounded form has a complete form domain. -/
theorem IsClosedSemiboundedForm.isCompleteFormDomain {D : Submodule 𝕜 H}
    {q : DomainSesquilinearForm D} {c : ℝ} (hq : IsClosedSemiboundedForm q c) :
    IsCompleteFormDomain q c :=
  hq.2.2

/-- The representation identity with all domain inclusions explicit. -/
@[expose]
def IsAssociatedFormOperator {D : Submodule 𝕜 H} (q : DomainSesquilinearForm D)
    (A : H →ₗ.[𝕜] H) : Prop :=
  ∃ h : A.domain ≤ D, ∀ x : A.domain, ∀ y : D,
    q y ⟨(x : H), h x.property⟩ = ⟪(y : H), A x⟫_𝕜

omit [CompleteSpace H] in
/-- The defining property of `IsAssociatedFormOperator`. -/
theorem isAssociatedFormOperator_iff {D : Submodule 𝕜 H} (q : DomainSesquilinearForm D)
    (A : H →ₗ.[𝕜] H) : IsAssociatedFormOperator q A ↔ ∃ h : A.domain ≤ D,
      ∀ x : A.domain, ∀ y : D, q y ⟨(x : H), h x.property⟩ = ⟪(y : H), A x⟫_𝕜 :=
  Iff.rfl

omit [CompleteSpace H] in
/-- Shift the form by `c + 1` times the ambient inner product. -/
private def shiftedFormInner {D : Submodule 𝕜 H} (q : DomainSesquilinearForm D) (c : ℝ)
    (x y : D) : 𝕜 :=
  q x y + ((c + 1 : ℝ) : 𝕜) * ⟪(x : H), (y : H)⟫_𝕜

omit [CompleteSpace H] in
/-- The diagonal of the shifted form has real part equal to the form norm squared's radicand. -/
private theorem re_shiftedFormInner_self {D : Submodule 𝕜 H}
    (q : DomainSesquilinearForm D) (c : ℝ) (x : D) :
    RCLike.re (shiftedFormInner q c x x) = RCLike.re (q x x) + (c + 1) * ‖(x : H)‖ ^ 2 := by
  rw [shiftedFormInner, map_add, RCLike.re_ofReal_mul, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

omit [CompleteSpace H] in
/-- The shifted form bounds the square of the ambient norm from below. -/
private theorem norm_sq_le_re_shiftedFormInner {D : Submodule 𝕜 H}
    {q : DomainSesquilinearForm D} {c : ℝ} {x : D}
    (h : -c * ‖(x : H)‖ ^ 2 ≤ RCLike.re (q x x)) :
    ‖(x : H)‖ ^ 2 ≤ RCLike.re (shiftedFormInner q c x x) := by
  rw [re_shiftedFormInner_self]
  nlinarith only [h]

omit [CompleteSpace H] in
/-- A form domain equipped with its own norm in place of the norm induced from the ambient space. -/
private def FormDomain (D : Submodule 𝕜 H) : Type _ := D

omit [CompleteSpace H] in
private instance {D : Submodule 𝕜 H} : AddCommGroup (FormDomain D) :=
  inferInstanceAs (AddCommGroup D)

omit [CompleteSpace H] in
private instance {D : Submodule 𝕜 H} : Module 𝕜 (FormDomain D) :=
  inferInstanceAs (Module 𝕜 D)

omit [CompleteSpace H] in
/-- The identity of the underlying linear spaces, forgetting the form norm. -/
private def FormDomain.toSubmodule (D : Submodule 𝕜 H) : FormDomain D ≃ₗ[𝕜] D :=
  LinearEquiv.refl 𝕜 D

omit [CompleteSpace H] in
/-- The shifted form is a positive definite inner product on the form domain. -/
@[instance_reducible]
private def shiftedFormCore {D : Submodule 𝕜 H} (q : DomainSesquilinearForm D) (c : ℝ)
    (hsym : ∀ x y : D, q x y = star (q y x))
    (hbound : ∀ x : D, -c * ‖(x : H)‖ ^ 2 ≤ RCLike.re (q x x)) :
    InnerProductSpace.Core 𝕜 (FormDomain D) where
  inner x y := shiftedFormInner q c (FormDomain.toSubmodule D x) (FormDomain.toSubmodule D y)
  conj_inner_symm x y := by
    simp only [shiftedFormInner, map_add, map_mul, RCLike.conj_ofReal, inner_conj_symm]
    exact congrArg (· + _) (hsym _ _).symm
  re_inner_nonneg x := le_trans (sq_nonneg _) (norm_sq_le_re_shiftedFormInner (hbound _))
  add_left x y z := by
    simp only [shiftedFormInner, map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_left,
      mul_add]
    abel
  smul_left x y k := by
    simp only [shiftedFormInner, map_smul, map_smulₛₗ, LinearMap.smul_apply, Submodule.coe_smul,
      inner_smul_left, smul_eq_mul]
    ring
  definite x hx := by
    apply (FormDomain.toSubmodule D).injective
    rw [map_zero]
    refine Subtype.ext (norm_eq_zero.mp ?_)
    have h := norm_sq_le_re_shiftedFormInner (hbound (FormDomain.toSubmodule D x))
    rw [hx, map_zero] at h
    nlinarith only [h, sq_nonneg ‖(FormDomain.toSubmodule D x : H)‖]

omit [CompleteSpace H] in
/-- The shifted form norm dominates the ambient norm. -/
private theorem norm_le_formGraphNorm {D : Submodule 𝕜 H} {q : DomainSesquilinearForm D}
    {c : ℝ} {x : D} (h : -c * ‖(x : H)‖ ^ 2 ≤ RCLike.re (q x x)) :
    ‖(x : H)‖ ≤ formGraphNorm q c x := by
  have h₁ := norm_sq_le_re_shiftedFormInner h
  rw [re_shiftedFormInner_self] at h₁
  exact (Real.sqrt_sq (norm_nonneg (x : H))).symm.le.trans (Real.sqrt_le_sqrt h₁)

omit [CompleteSpace H] in
/-- The norm of the shifted form Hilbert space agrees with the form graph norm. -/
private theorem norm_shiftedFormCore {D : Submodule 𝕜 H} (q : DomainSesquilinearForm D) {c : ℝ}
    (hsym : ∀ x y : D, q x y = star (q y x))
    (hbound : ∀ x : D, -c * ‖(x : H)‖ ^ 2 ≤ RCLike.re (q x x)) (x : FormDomain D) :
    let : NormedAddCommGroup (FormDomain D) :=
      (shiftedFormCore q c hsym hbound).toNormedAddCommGroup
    ‖x‖ = formGraphNorm q c (FormDomain.toSubmodule D x) := by
  let : NormedAddCommGroup (FormDomain D) := (shiftedFormCore q c hsym hbound).toNormedAddCommGroup
  let e := FormDomain.toSubmodule D
  calc
    ‖x‖ = Real.sqrt (RCLike.re (shiftedFormInner q c (e x) (e x))) := rfl
    _ = formGraphNorm q c (e x) := by rw [re_shiftedFormInner_self, formGraphNorm_def]

omit [CompleteSpace H] in
/-- Closedness makes the form domain with its shifted norm a complete space. -/
private theorem completeSpace_shiftedFormCore {D : Submodule 𝕜 H} {q : DomainSesquilinearForm D}
    {c : ℝ} (hq : IsClosedSemiboundedForm q c) :
    let : NormedAddCommGroup (FormDomain D) :=
      (shiftedFormCore q c hq.symm hq.lower_bound).toNormedAddCommGroup
    CompleteSpace (FormDomain D) := by
  let : NormedAddCommGroup (FormDomain D) :=
    (shiftedFormCore q c hq.symm hq.lower_bound).toNormedAddCommGroup
  let e := FormDomain.toSubmodule D
  have hnorm (x : FormDomain D) : ‖x‖ = formGraphNorm q c (e x) :=
    norm_shiftedFormCore q hq.symm hq.lower_bound x
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hcauchy := Metric.cauchySeq_iff.mp hu
  obtain ⟨x, hx⟩ := hq.isCompleteFormDomain (e ∘ u) fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m n hm hn ↦ ?_⟩
    rw [Function.comp_apply, Function.comp_apply, ← map_sub, ← hnorm]
    have hdist : dist (u m) (u n) = ‖u m - u n‖ := dist_eq_norm _ _
    exact hdist ▸ hN m hm n hn
  refine ⟨e.symm x, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  convert hx using 1
  funext n
  rw [Function.comp_apply, hnorm, map_sub, e.apply_symm_apply]

/-- The inverse of `J ∘ J†`, shifted by the real scalar `b`, represents the inner product on
the space continuously and densely embedded by the injective map `J`. -/
private theorem exists_isSelfAdjoint_mem_graph_iff_shifted_inner {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (J : V →L[𝕜] H) (hJ : DenseRange J) (hJi : Function.Injective J) (b : ℝ) :
    ∃ A : H →ₗ.[𝕜] H, IsSelfAdjoint A ∧ ∀ x f : H, (x, f) ∈ A.graph ↔
      ∃ u : V, J u = x ∧ ∀ v : V, ⟪v, u⟫_𝕜 = ⟪J v, f + (b : 𝕜) • x⟫_𝕜 := by
  let R := J.comp J.adjoint
  have hR : IsSelfAdjoint R := by
    simp only [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, R,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hJadj : Function.Injective J.adjoint := by
    have hd : Dense (J.range : Set H) := hJ
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot, ← J.orthogonal_range]
    exact Submodule.topologicalClosure_eq_top_iff.mp
      (Submodule.dense_iff_topologicalClosure_eq_top.mp hd)
  have hRi : Function.Injective R := hJi.comp hJadj
  let B := ((R : H →ₗ[𝕜] H).toPMap ⊤).inverse
  let S : H →L[𝕜] H := (-(b : 𝕜)) • (1 : H →L[𝕜] H)
  have hS : IsSelfAdjoint S := by
    refine IsSelfAdjoint.smul (x := (1 : H →L[𝕜] H)) ?_ (IsSelfAdjoint.one _)
    simp only [isSelfAdjoint_iff, star_neg, RCLike.star_def, RCLike.conj_ofReal]
  -- TauCeti's inverse and bounded perturbation theorems give self-adjointness.
  let A := S.toLinearMap +ᵥ B
  refine ⟨A, LinearPMap.isSelfAdjoint_perturb_bounded
    (R.isSelfAdjoint_inverse_toPMap_top hR hRi) hS, fun x f ↦ ?_⟩
  have hgraph : (x, f) ∈ A.graph ↔ (x, f + (b : 𝕜) • x) ∈ B.graph := by
    simp only [A, LinearPMap.mem_graph_iff, LinearPMap.vadd_apply, LinearPMap.vadd_domain,
      ContinuousLinearMap.coe_coe, S, smul_apply, one_apply_eq_self]
    refine exists_congr fun y ↦ and_congr_right fun hy ↦ ?_
    rw [hy, neg_smul, neg_add_eq_iff_eq_add, add_comm]
  rw [hgraph, R.mem_graph_inverse_toPMap_top_iff hRi]
  refine ⟨fun h ↦ ⟨J.adjoint _, h, fun v ↦ J.adjoint_inner_right v _⟩, ?_⟩
  rintro ⟨u, hu, hinner⟩
  have hsol : J.adjoint (f + (b : 𝕜) • x) = u := ext_inner_left 𝕜 fun v ↦
    (J.adjoint_inner_right v _).trans (hinner v).symm
  exact (congrArg J hsol).trans hu

/-- Inclusion of two self-adjoint operators already implies equality, since taking adjoints
reverses the inclusion. -/
private theorem eq_of_le_of_selfAdjoint {A B : H →ₗ.[𝕜] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hAB : A ≤ B) : A = B := by
  refine le_antisymm hAB ?_
  have hformal : A.IsFormalAdjoint B := by
    intro x y
    obtain ⟨z, hz, heq⟩ := LinearPMap.exists_of_le hAB x
    simpa only [← hz, ← heq] using hB.isFormalAdjoint z y
  simpa only [LinearPMap.isSelfAdjoint_def.mp hA] using hformal.le_adjoint hA.dense_domain

omit [CompleteSpace H] in
/-- The inclusion of the form domain with the shifted inner product into the ambient space. -/
private def shiftedFormInclusion {D : Submodule 𝕜 H} (q : DomainSesquilinearForm D) (c : ℝ)
    (hsym : ∀ x y : D, q x y = star (q y x))
    (hbound : ∀ x : D, -c * ‖(x : H)‖ ^ 2 ≤ RCLike.re (q x x)) :
    let : NormedAddCommGroup (FormDomain D) :=
      (shiftedFormCore q c hsym hbound).toNormedAddCommGroup
    FormDomain D →L[𝕜] H := by
  let core := shiftedFormCore q c hsym hbound
  letI : NormedAddCommGroup (FormDomain D) := core.toNormedAddCommGroup
  letI : InnerProductSpace 𝕜 (FormDomain D) := InnerProductSpace.ofCore core.toCore
  let e := FormDomain.toSubmodule D
  refine (D.subtype.comp e.toLinearMap).mkContinuous 1 fun x ↦ ?_
  rw [one_mul, LinearMap.comp_apply, norm_shiftedFormCore q hsym hbound x]
  exact norm_le_formGraphNorm (hbound (e x))

/-- The operator with graph consisting of all representatives of the form is uniquely
associated to the form among self-adjoint operators. -/
private theorem existsUnique_isAssociatedFormOperator_of_graph
    {D : Submodule 𝕜 H} {q : DomainSesquilinearForm D} {c : ℝ} {A : H →ₗ.[𝕜] H}
    (hA : IsSelfAdjoint A)
    (hbound : ∀ x : D, -c * ‖(x : H)‖ ^ 2 ≤ RCLike.re (q x x))
    (hgraph : ∀ x f : H, (x, f) ∈ A.graph ↔
      ∃ u : D, (u : H) = x ∧ ∀ v : D, q v u = ⟪(v : H), f⟫_𝕜) :
    ∃! A : H →ₗ.[𝕜] H, IsSelfAdjoint A ∧ IsAssociatedFormOperator q A ∧
      ∀ x : A.domain, -c * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪(x : H), A x⟫_𝕜 := by
  have hsub : A.domain ≤ D := by
    intro x hx
    obtain ⟨u, hu, _⟩ := (hgraph _ _).mp (A.mem_graph ⟨x, hx⟩)
    have hu' : (u : H) = x := hu
    exact hu' ▸ u.2
  have hform (x : A.domain) (y : D) :
      q y ⟨(x : H), hsub x.2⟩ = ⟪(y : H), A x⟫_𝕜 := by
    obtain ⟨u, hu, hf⟩ := (hgraph _ _).mp (A.mem_graph x)
    rw [(Subtype.ext hu : u = ⟨(x : H), hsub x.2⟩)] at hf
    exact hf y
  refine ⟨A, ⟨hA, ⟨hsub, hform⟩, fun x ↦ ?_⟩, ?_⟩
  · rw [← hform x ⟨(x : H), hsub x.2⟩]
    exact hbound ⟨(x : H), hsub x.2⟩
  · rintro B ⟨hB, ⟨hBsub, hBform⟩, _⟩
    apply eq_of_le_of_selfAdjoint hB hA
    apply LinearPMap.le_of_le_graph
    intro p hp
    obtain ⟨x, rfl⟩ := (LinearPMap.mem_graph_iff' B).mp hp
    exact (hgraph _ _).mpr ⟨⟨x, hBsub x.2⟩, rfl, hBform x⟩

/-- **22.19**, the first representation theorem, including uniqueness and the same lower bound. -/
theorem existsUnique_isSelfAdjoint_isAssociatedFormOperator {D : Submodule 𝕜 H}
    (hD : Dense (D : Set H)) (q : DomainSesquilinearForm D) {c : ℝ}
    (hq : IsClosedSemiboundedForm q c) :
    ∃! A : H →ₗ.[𝕜] H, IsSelfAdjoint A ∧ IsAssociatedFormOperator q A ∧
      ∀ x : A.domain, -c * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪(x : H), A x⟫_𝕜 := by
  let core := shiftedFormCore q c hq.symm hq.lower_bound
  let : NormedAddCommGroup (FormDomain D) := core.toNormedAddCommGroup
  let : InnerProductSpace 𝕜 (FormDomain D) := InnerProductSpace.ofCore core.toCore
  let : CompleteSpace (FormDomain D) := completeSpace_shiftedFormCore hq
  let e := FormDomain.toSubmodule D
  let J := shiftedFormInclusion q c hq.symm hq.lower_bound
  have hJ (x : FormDomain D) : J x = (e x : H) := rfl
  have hJi : Function.Injective J := Subtype.val_injective.comp e.injective
  have hJdense : DenseRange J := hD.mono fun x hx ↦ ⟨e.symm ⟨x, hx⟩, by rw [hJ, e.apply_symm_apply]⟩
  obtain ⟨A, hA, hgraph⟩ := exists_isSelfAdjoint_mem_graph_iff_shifted_inner J hJdense hJi (c + 1)
  refine existsUnique_isAssociatedFormOperator_of_graph hA hq.lower_bound
    fun x f ↦ ?_
  have hinner (v u : FormDomain D) :
      ⟪v, u⟫_𝕜 = q (e v) (e u) + ((c + 1 : ℝ) : 𝕜) * ⟪J v, J u⟫_𝕜 := rfl
  have hform (u v : FormDomain D) (hu : J u = x) :
      (⟪v, u⟫_𝕜 = ⟪J v, f + ((c + 1 : ℝ) : 𝕜) • x⟫_𝕜) ↔
        q (e v) (e u) = ⟪J v, f⟫_𝕜 := by
    rw [hinner, hu, inner_add_right, inner_smul_right, add_left_inj]
  rw [hgraph]
  constructor
  · rintro ⟨u, hu, hf⟩
    refine ⟨e u, hu, fun v ↦ ?_⟩
    have hv := (hform u (e.symm v) hu).mp (hf (e.symm v))
    simpa only [hJ, e.apply_symm_apply] using hv
  · rintro ⟨u, hu, hf⟩
    have hu' : J (e.symm u) = x := by rw [hJ, e.apply_symm_apply, hu]
    refine ⟨e.symm u, hu', fun v ↦ (hform _ _ hu').mpr ?_⟩
    simpa only [hJ, e.apply_symm_apply] using hf (e v)

omit [CompleteSpace H] in
/-- The quadratic form of a partial operator, on the operator's domain. -/
private def operatorSesquilinearForm (A : H →ₗ.[𝕜] H) : DomainSesquilinearForm A.domain where
  toFun x := (innerₛₗ 𝕜 (x : H)).comp A.toFun
  map_add' x y := by
    ext z
    simp only [LinearMap.comp_apply, innerₛₗ_apply_apply, Submodule.coe_add, inner_add_left,
      LinearMap.add_apply]
  map_smul' k x := by
    ext z
    simp only [LinearMap.comp_apply, innerₛₗ_apply_apply, Submodule.coe_smul, inner_smul_left,
      LinearMap.smul_apply, smul_eq_mul]

omit [CompleteSpace H] in
/-- The ambient inclusion remains injective upon completion if the inner product with every
vector of the dense uncompleted domain factors through the inclusion. -/
private theorem injective_of_forall_inner_coe_eq {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (J : Completion V →L[𝕜] H) (B : V → H)
    (h : ∀ u : V, ∀ v : Completion V, ⟪v, (u : Completion V)⟫_𝕜 = ⟪J v, B u⟫_𝕜) :
    Function.Injective J := by
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hv' : J v = 0 := hv
  apply ext_inner_right 𝕜
  intro u
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u => rw [h, hv', inner_zero_left, inner_zero_left]

omit [CompleteSpace H] in
/-- For a norm-decreasing inclusion, the graph identity yields the original lower bound. -/
private theorem lower_bound_of_shifted_inner {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (J : V →L[𝕜] H)
    (hJ : ∀ u : V, ‖J u‖ ≤ ‖u‖) {c : ℝ} {x f : H} {u : V} (hu : J u = x)
    (h : ⟪u, u⟫_𝕜 = ⟪J u, f + ((c + 1 : ℝ) : 𝕜) • x⟫_𝕜) :
    -c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, f⟫_𝕜 := by
  have hdiag := congrArg RCLike.re h
  rw [hu, inner_add_right, inner_smul_right, inner_self_eq_norm_sq, map_add, RCLike.re_ofReal_mul,
    inner_self_eq_norm_sq] at hdiag
  have hnorm : ‖x‖ ≤ ‖u‖ := hu ▸ hJ u
  nlinarith only [hdiag, pow_le_pow_left₀ (norm_nonneg _) hnorm 2]

/-- **22.21**, the existence and lower-bound clause of the Friedrichs extension: a densely
defined symmetric operator with `⟪x, A x⟫ ≥ -c‖x‖²` has a self-adjoint extension with the same
lower bound, for every real `c`. -/
theorem exists_semibounded_selfAdjoint_extension (A : H →ₗ.[𝕜] H)
    (hA : A.IsFormalAdjoint A) (hd : Dense (A.domain : Set H)) {c : ℝ}
    (hb : ∀ x : A.domain, -c * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪(x : H), A x⟫_𝕜) :
    ∃ F : H →ₗ.[𝕜] H, IsSelfAdjoint F ∧ A ≤ F ∧
      ∀ x : F.domain, -c * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪(x : H), F x⟫_𝕜 := by
  let D := A.domain
  let q := operatorSesquilinearForm A
  have hsym (x y : D) : q x y = star (q y x) := by
    have h : ⟪(x : H), A y⟫_𝕜 = star ⟪(y : H), A x⟫_𝕜 := by
      rw [RCLike.star_def, inner_conj_symm, hA x y]
    exact h
  let core := shiftedFormCore q c hsym hb
  let : NormedAddCommGroup (FormDomain D) := core.toNormedAddCommGroup
  let : InnerProductSpace 𝕜 (FormDomain D) := InnerProductSpace.ofCore core.toCore
  let e := FormDomain.toSubmodule D
  let j := shiftedFormInclusion q c hsym hb
  let J := j.fromCompletion
  have hJ (u : FormDomain D) : J (u : Completion (FormDomain D)) = (e u : H) :=
    j.fromCompletion_apply_coe u
  have hJdense : DenseRange J := hd.mono fun x hx ↦
    ⟨(e.symm ⟨x, hx⟩ : FormDomain D), by rw [hJ, e.apply_symm_apply]⟩
  have hpair (u : FormDomain D) (v : Completion (FormDomain D)) :
      ⟪v, (u : Completion (FormDomain D))⟫_𝕜 =
        ⟪J v, A (e u) + ((c + 1 : ℝ) : 𝕜) • (e u : H)⟫_𝕜 := by
    induction v using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih v =>
      rw [Completion.inner_coe, hJ, inner_add_right, inner_smul_right]
      rfl
  have hJi := injective_of_forall_inner_coe_eq J _ hpair
  have hJbound (u : Completion (FormDomain D)) : ‖J u‖ ≤ ‖u‖ := by
    induction u using Completion.induction_on with
    | hp => exact isClosed_le J.continuous.norm continuous_norm
    | ih u =>
      rw [hJ, Completion.norm_coe, norm_shiftedFormCore q hsym hb u]
      exact norm_le_formGraphNorm (hb (e u))
  obtain ⟨F, hF, hgraph⟩ := exists_isSelfAdjoint_mem_graph_iff_shifted_inner J hJdense hJi (c + 1)
  refine ⟨F, hF, LinearPMap.le_of_le_graph ?_, fun x ↦ ?_⟩
  · intro p hp
    obtain ⟨x, rfl⟩ := (LinearPMap.mem_graph_iff' A).mp hp
    refine (hgraph _ _).mpr ⟨(e.symm x : FormDomain D), by rw [hJ, e.apply_symm_apply], fun v ↦ ?_⟩
    simpa only [e.apply_symm_apply] using hpair (e.symm x) v
  · obtain ⟨u, hu, h⟩ := (hgraph _ _).mp (F.mem_graph x)
    exact lower_bound_of_shifted_inner J hJbound hu (h u)

omit [CompleteSpace H] in
/-- Under the lower bound `q[x] ≥ -c‖x‖²`, the square of the form norm is the shifted quadratic
value. -/
theorem formGraphNorm_sq {D : Submodule 𝕜 H} {q : DomainSesquilinearForm D} {c : ℝ}
    {x : D} (h : -c * ‖(x : H)‖ ^ 2 ≤ RCLike.re (q x x)) :
    formGraphNorm q c x ^ 2 = RCLike.re (q x x) + (c + 1) * ‖(x : H)‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [sq_nonneg ‖(x : H)‖])

omit [CompleteSpace H] in
/-- From `α a² ≤ b²` with `a, b ≥ 0` and `0 ≤ α` follows `√α a ≤ b`. -/
private lemma sqrt_mul_le_of_mul_sq_le {α a b : ℝ} (hα : 0 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : α * a ^ 2 ≤ b ^ 2) : Real.sqrt α * a ≤ b := by
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_mul hα, Real.sqrt_sq ha, Real.sqrt_sq hb] at this

omit [CompleteSpace H] in
/-- Completeness transfers between two form norms that are equivalent up to constants. -/
theorem IsCompleteFormDomain.of_sq_le {D : Submodule 𝕜 H} {q q' : DomainSesquilinearForm D}
    {c c' α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hlow : ∀ x : D, α * formGraphNorm q c x ^ 2 ≤ formGraphNorm q' c' x ^ 2)
    (hup : ∀ x : D, formGraphNorm q' c' x ^ 2 ≤ β * formGraphNorm q c x ^ 2)
    (hq : IsCompleteFormDomain q c) : IsCompleteFormDomain q' c' := by
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hle (x : D) : Real.sqrt α * formGraphNorm q c x ≤ formGraphNorm q' c' x :=
    sqrt_mul_le_of_mul_sq_le hα.le (formGraphNorm_nonneg _ _ _) (formGraphNorm_nonneg _ _ _)
      (hlow x)
  have hge (x : D) : formGraphNorm q' c' x ≤ Real.sqrt β * formGraphNorm q c x := by
    have h := Real.sqrt_le_sqrt (hup x)
    rwa [Real.sqrt_mul hβ, Real.sqrt_sq (formGraphNorm_nonneg _ _ _),
      Real.sqrt_sq (formGraphNorm_nonneg _ _ _)] at h
  intro u hu
  obtain ⟨x, hx⟩ := hq u fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hu (Real.sqrt α * ε) (mul_pos hsα hε)
    exact ⟨N, fun m n hm hn ↦ lt_of_mul_lt_mul_left ((hle _).trans_lt (hN m n hm hn)) hsα.le⟩
  refine ⟨x, squeeze_zero (fun _ ↦ formGraphNorm_nonneg _ _ _) (fun n ↦ hge (u n - x)) ?_⟩
  simpa using hx.const_mul (Real.sqrt β)

omit [CompleteSpace H] in
/-- **22.22**, KLMN: a symmetric perturbation `b` with relative form bound
`|b[x]| ≤ a q[x] + c‖x‖²`, `0 ≤ a < 1`, of a closed form `q ≥ -c₀‖x‖²` is closed on the same
domain, with lower bound `q + b ≥ -((1 - a) c₀ + c)‖x‖²`. -/
theorem IsClosedSemiboundedForm.add {D : Submodule 𝕜 H} {q : DomainSesquilinearForm D} {c₀ : ℝ}
    (hq : IsClosedSemiboundedForm q c₀) (b : DomainSesquilinearForm D)
    (hb : ∀ x y : D, b x y = star (b y x)) {a c : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hbound : ∀ x : D, ‖b x x‖ ≤ a * RCLike.re (q x x) + c * ‖(x : H)‖ ^ 2) :
    IsClosedSemiboundedForm (q + b) ((1 - a) * c₀ + c) := by
  have hadd (x y : D) : (q + b) x y = q x y + b x y := by
    rw [LinearMap.add_apply, LinearMap.add_apply]
  have hre (x : D) : RCLike.re ((q + b) x x) = RCLike.re (q x x) + RCLike.re (b x x) := by
    rw [hadd x x, map_add]
  have hbre (x : D) := abs_le.mp ((RCLike.abs_re_le_norm (b x x)).trans (hbound x))
  have hsemi (x : D) :
      -((1 - a) * c₀ + c) * ‖(x : H)‖ ^ 2 ≤ RCLike.re ((q + b) x x) := by
    nlinarith [hre x, hbre x, hq.lower_bound x, mul_nonneg (sub_pos.mpr ha1).le
      (show 0 ≤ RCLike.re (q x x) + c₀ * ‖(x : H)‖ ^ 2 by linarith [hq.lower_bound x])]
  refine ⟨fun x y ↦ by rw [hadd x y, hadd y x, star_add, ← hq.symm x y, ← hb x y], hsemi, ?_⟩
  set β := 2 * c - 2 * a * c₀ + 1
  refine hq.isCompleteFormDomain.of_sq_le (α := min (1 - a) 1) (β := (1 + a) + |β|)
    (lt_min (sub_pos.mpr ha1) one_pos) (by positivity) (fun x ↦ ?_) (fun x ↦ ?_)
  all_goals
    have hX : 0 ≤ RCLike.re (q x x) + c₀ * ‖(x : H)‖ ^ 2 := by linarith [hq.lower_bound x]
    rw [formGraphNorm_sq (hq.lower_bound x), formGraphNorm_sq (hsemi x)]
  · nlinarith [hre x, hbre x, min_le_left (1 - a) 1, min_le_right (1 - a) 1,
      mul_le_mul_of_nonneg_right (min_le_left (1 - a) 1) hX,
      mul_le_mul_of_nonneg_right (min_le_right (1 - a) 1) (sq_nonneg ‖(x : H)‖)]
  · nlinarith [hre x, hbre x, mul_nonneg (abs_nonneg β) hX, mul_nonneg ha hX,
      mul_le_mul_of_nonneg_right (le_abs_self β) (sq_nonneg ‖(x : H)‖),
      mul_nonneg (abs_nonneg β) (sq_nonneg ‖(x : H)‖), mul_nonneg ha (sq_nonneg ‖(x : H)‖)]

end CKMA
