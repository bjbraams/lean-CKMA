/-
Copyright (c) 2026 Bastiaan J Braams and CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, CKMA contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Complex.Pompeiu.Parameter
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Hartogs extension across compact holes

Ehrenpreis's proof cuts off the given holomorphic function near the hole and subtracts a
Cauchy transform of its compactly supported antiholomorphic derivative in one coordinate.
Symmetry of the mixed antiholomorphic derivatives gives holomorphy in the other coordinates.
The identity theorem gives agreement on the connected complement of the hole, starting
outside the projection of the cutoff support.

The cutoff construction and the extension argument are adapted from
`SeveralComplexVariables.CompactHole` in lean-SCV (Bastiaan J. Braams). The Cauchy transform,
its smooth dependence on parameters, and its right- and left-inverse properties are from
TauCeti's Cauchy–Pompeiu theory.

## Main result

* `CKMA.exists_analyticOnNhd_eqOn_sdiff_of_isCompact_prod`: Hartogs extension in product
  coordinates for holomorphic maps into a complex Banach space.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Topology

namespace CKMA

section Product

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The mixed antiholomorphic derivatives of a twice differentiable function commute. -/
theorem conjWirtingerDeriv_apply_comm {u : G → F} {x : G} (hu : ContDiffAt ℝ 2 u x)
    (v w : G) :
    conjWirtingerDeriv (fun y ↦ conjWirtingerDeriv u y v) x w =
      conjWirtingerDeriv (fun y ↦ conjWirtingerDeriv u y w) x v := by
  have hsymm := hu.isSymmSndFDerivAt (by norm_num : (minSmoothness ℝ 2) ≤ 2)
  have hd := ((hu.fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).hasFDerivAt
  let D := fderiv ℝ (fderiv ℝ u) x
  have h (s : G) : HasFDerivAt (fun y ↦ conjWirtingerDeriv u y s)
      ((2 : ℂ)⁻¹ • (D.flip s + I • D.flip (I • s))) x := by
    simp only [conjWirtingerDeriv_apply]
    have h1 : HasFDerivAt (fun y ↦ fderiv ℝ u y s) (D.flip s) x := by
      simpa only [D, ContinuousLinearMap.comp_zero, zero_add] using
        hd.clm_apply (hasFDerivAt_const s x)
    have h2 : HasFDerivAt (fun y ↦ fderiv ℝ u y (I • s)) (D.flip (I • s)) x := by
      simpa only [D, ContinuousLinearMap.comp_zero, zero_add] using
        hd.clm_apply (hasFDerivAt_const (I • s) x)
    exact (h1.fun_add (h2.const_smul I)).const_smul (2 : ℂ)⁻¹
  rw [conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, (h v).fderiv, (h w).fderiv]
  simp only [D, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    ContinuousLinearMap.flip_apply]
  rw [hsymm w v, hsymm w (I • v), hsymm (I • w) v, hsymm (I • w) (I • v)]
  module

/-- Restricting the conjugate Wirtinger derivative to the left factor gives the derivative
of the corresponding slice. -/
private theorem conjWirtingerDeriv_slice_left {u : G × ℂ → F} {x : G} {z : ℂ}
    (hu : DifferentiableAt ℝ u (x, z)) (v : G) :
    conjWirtingerDeriv (fun y ↦ u (y, z)) x v = conjWirtingerDeriv u (x, z) (v, 0) := by
  simp only [conjWirtingerDeriv_apply, fderiv_slice_left hu, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, Prod.smul_mk, smul_zero]

/-- Restricting the conjugate Wirtinger derivative to the right factor gives the derivative
of the corresponding slice. -/
private theorem conjWirtingerDeriv_slice_right {u : G × ℂ → F} {x : G} {z : ℂ}
    (hu : DifferentiableAt ℝ u (x, z)) (v : ℂ) :
    conjWirtingerDeriv (fun w ↦ u (x, w)) z v = conjWirtingerDeriv u (x, z) (0, v) := by
  simp only [conjWirtingerDeriv_apply, fderiv_slice_right hu, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, Prod.smul_mk, smul_zero]

/-- A conjugate Wirtinger derivative in a fixed direction is continuously differentiable
when the original function is twice continuously differentiable. -/
private theorem contDiffAt_conjWirtingerDeriv_apply {u : G × ℂ → F} {x : G × ℂ}
    (hu : ContDiffAt ℝ 2 u x) (v : G × ℂ) :
    ContDiffAt ℝ 1 (fun y ↦ conjWirtingerDeriv u y v) x := by
  simp only [conjWirtingerDeriv_apply]
  have hfd := hu.fderiv_right (m := 1) le_rfl
  exact contDiffAt_const.smul ((hfd.clm_apply contDiffAt_const).add
      (contDiffAt_const.smul (hfd.clm_apply contDiffAt_const)))

/-- A smooth cutoff supported compactly in the domain and equal to one near the hole. -/
private structure HoleCutoff (D K : Set (G × ℂ)) where
  /-- The cutoff function. -/
  φ : G × ℂ → ℝ
  /-- An open neighborhood of the hole where the cutoff is one. -/
  near : Set (G × ℂ)
  /-- A compact subset of the domain containing the support of the cutoff. -/
  supportBound : Set (G × ℂ)
  /-- The cutoff is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- The neighborhood is open. -/
  isOpen_near : IsOpen near
  /-- The neighborhood contains the hole. -/
  subset_near : K ⊆ near
  /-- The cutoff equals one on the neighborhood. -/
  eq_one : ∀ x ∈ near, φ x = 1
  /-- The support bound is compact. -/
  isCompact_supportBound : IsCompact supportBound
  /-- The support bound lies in the domain. -/
  supportBound_subset : supportBound ⊆ D
  /-- The cutoff vanishes outside its support bound. -/
  eq_zero : ∀ x ∉ supportBound, φ x = 0

variable {D K : Set (G × ℂ)} {f : G × ℂ → F} [CompleteSpace F]

/-- A smooth Urysohn function on two thickenings of the hole yields a cutoff. -/
private theorem nonempty_holeCutoff [FiniteDimensional ℂ G]
    (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D) : Nonempty (HoleCutoff D K) := by
  obtain ⟨δ, hδ, hδD⟩ := hK.exists_cthickening_subset_open hD hKD
  obtain ⟨φ, hφ, -, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (E := G × ℂ) (isOpen_thickening (δ := δ / 2) (E := K))
    (isClosed_cthickening (δ := δ / 4) (E := K))
    (cthickening_subset_thickening' (by positivity) (by linarith) K)
  refine ⟨⟨φ, thickening (δ / 4) K, cthickening δ K, hφ, isOpen_thickening,
    self_subset_thickening (by positivity) K,
    fun x hx ↦ (hone x).mp (thickening_subset_cthickening _ _ hx),
    hK.cthickening, hδD, ?_⟩⟩
  intro x hx
  apply notMem_support.mp
  rw [hsupp]
  exact fun h ↦ hx ((cthickening_mono (by linarith) K)
    (thickening_subset_cthickening _ _ h))

/-- The modified function `(1 - φ) • f` extended by zero inside the hole. -/
private def holeModification (h : HoleCutoff D K) (f : G × ℂ → F) (x : G × ℂ) : F :=
  (Kᶜ).indicator (fun y ↦ (1 - h.φ y) • f y) x

/-- The modified function is twice continuously differentiable on the whole domain. -/
private theorem contDiffAt_holeModification (h : HoleCutoff D K) (hD : IsOpen D)
    (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f (D \ K)) {x : G × ℂ} (hx : x ∈ D) :
    ContDiffAt ℝ 2 (holeModification h f) x := by
  classical
  by_cases hnear : x ∈ h.near
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [h.isOpen_near.mem_nhds hnear] with y hy
    simp [holeModification, h.eq_one y hy]
  · have hx' : x ∈ D \ K := ⟨hx, fun hKx ↦ hnear (h.subset_near hKx)⟩
    have hφ : ContDiffAt ℝ 2 h.φ x := h.contDiff.contDiffAt.of_le (by simp)
    have hfc : ContDiffAt ℝ 2 f x := (hf x hx').contDiffAt.restrict_scalars ℝ
    refine (((contDiffAt_const (c := (1 : ℝ))).sub hφ).smul hfc).congr_of_eventuallyEq ?_
    filter_upwards [(hD.sdiff hK.isClosed).mem_nhds hx'] with y hy
    simp [holeModification, hy.2]

omit [CompleteSpace F] in
/-- Outside the support bound, the original and modified functions agree locally. -/
private theorem holeModification_eventuallyEq (h : HoleCutoff D K) {x : G × ℂ}
    (hx : x ∉ h.supportBound) : holeModification h f =ᶠ[𝓝 x] f := by
  classical
  filter_upwards [h.isCompact_supportBound.isClosed.isOpen_compl.mem_nhds hx] with y hy
  have hyK : y ∉ K := fun hyK ↦ one_ne_zero ((h.eq_one y (h.subset_near hyK)).symm.trans
    (h.eq_zero y hy))
  simp [holeModification, hyK, h.eq_zero y hy]

/-- The antiholomorphic derivative of the modified function in a fixed direction, extended
by zero outside the domain. -/
private def holeDerivative (h : HoleCutoff D K) (f : G × ℂ → F) (v : G × ℂ) : G × ℂ → F :=
  D.indicator (fun x ↦ conjWirtingerDeriv (holeModification h f) x v)

omit [CompleteSpace F] in
/-- Inside the domain the extended derivative agrees locally with the true derivative. -/
private theorem holeDerivative_eventuallyEq (h : HoleCutoff D K) (hD : IsOpen D)
    (v : G × ℂ) {x : G × ℂ} (hx : x ∈ D) :
    holeDerivative h f v =ᶠ[𝓝 x] fun y ↦ conjWirtingerDeriv (holeModification h f) y v := by
  filter_upwards [hD.mem_nhds hx] with y hy
  exact indicator_of_mem hy _

omit [CompleteSpace F] in
/-- Outside the cutoff support, the extended derivatives vanish. -/
private theorem holeDerivative_eq_zero (h : HoleCutoff D K) (hf : AnalyticOnNhd ℂ f (D \ K))
    (v : G × ℂ) {x : G × ℂ} (hx : x ∉ h.supportBound) : holeDerivative h f v x = 0 := by
  classical
  by_cases hxD : x ∈ D
  · have hxK : x ∉ K := fun hxK ↦ one_ne_zero
      ((h.eq_one x (h.subset_near hxK)).symm.trans (h.eq_zero x hx))
    rw [holeDerivative, indicator_of_mem hxD, conjWirtingerDeriv_apply,
      (holeModification_eventuallyEq (f := f) h hx).fderiv_eq, ← conjWirtingerDeriv_apply,
      (hf x ⟨hxD, hxK⟩).differentiableAt.conjWirtingerDeriv_eq_zero, zero_apply]
  · exact indicator_of_notMem hxD _

omit [CompleteSpace F] in
/-- The extended derivatives vanish locally outside the cutoff support. -/
private theorem holeDerivative_eventuallyEq_zero (h : HoleCutoff D K)
    (hf : AnalyticOnNhd ℂ f (D \ K)) (v : G × ℂ) {x : G × ℂ}
    (hx : x ∉ h.supportBound) : holeDerivative h f v =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [h.isCompact_supportBound.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact holeDerivative_eq_zero h hf v hy

/-- Each extended derivative is continuously differentiable on the ambient space. -/
private theorem contDiff_holeDerivative (h : HoleCutoff D K) (hD : IsOpen D)
    (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f (D \ K)) (v : G × ℂ) :
    ContDiff ℝ 1 (holeDerivative h f v) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ D
  · exact (contDiffAt_conjWirtingerDeriv_apply
      (contDiffAt_holeModification h hD hK hf hx) v).congr_of_eventuallyEq
      (holeDerivative_eventuallyEq h hD v hx)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (holeDerivative_eventuallyEq_zero h hf v (fun hs ↦ hx (h.supportBound_subset hs)))

/-- The extended derivatives retain symmetry. -/
private theorem conjWirtingerDeriv_holeDerivative_comm (h : HoleCutoff D K) (hD : IsOpen D)
    (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f (D \ K)) (x v w : G × ℂ) :
    conjWirtingerDeriv (holeDerivative h f v) x w =
      conjWirtingerDeriv (holeDerivative h f w) x v := by
  by_cases hx : x ∈ D
  · simp only [conjWirtingerDeriv_apply (g := holeDerivative _ _ _),
      (holeDerivative_eventuallyEq h hD v hx).fderiv_eq,
      (holeDerivative_eventuallyEq h hD w hx).fderiv_eq, ← conjWirtingerDeriv_apply]
    exact conjWirtingerDeriv_apply_comm (contDiffAt_holeModification h hD hK hf hx) v w
  · have hs : x ∉ h.supportBound := fun hs ↦ hx (h.supportBound_subset hs)
    simp only [conjWirtingerDeriv_apply,
      (holeDerivative_eventuallyEq_zero h hf v hs).fderiv_eq,
      (holeDerivative_eventuallyEq_zero h hf w hs).fderiv_eq,
      fderiv_const_apply, zero_apply, smul_zero, add_zero]

/-- For each fixed base point the extended derivative is continuously differentiable and
supported in the projection of the cutoff support. -/
private theorem holeDerivative_slice (h : HoleCutoff D K) (hD : IsOpen D)
    (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f (D \ K)) (v : G × ℂ) (x : G) :
    ContDiff ℝ 1 (fun z ↦ holeDerivative h f v (x, z)) ∧
      HasCompactSupport (fun z ↦ holeDerivative h f v (x, z)) := by
  refine ⟨(contDiff_holeDerivative h hD hK hf v).comp (contDiff_const.prodMk contDiff_id),
    HasCompactSupport.intro (h.isCompact_supportBound.image continuous_snd) fun z hz ↦ ?_⟩
  exact holeDerivative_eq_zero h hf v fun hmem ↦ hz (mem_image_of_mem _ hmem)

/-- The fiberwise Cauchy transform of the extended derivative in the complex coordinate. -/
private def holePotential (h : HoleCutoff D K) (f : G × ℂ → F) (p : G × ℂ) : F :=
  cauchyTransform (fun w ↦ holeDerivative h f (0, 1) (p.1, w)) p.2

/-- The fiberwise Cauchy transform is jointly continuously differentiable in both coordinates. -/
private theorem contDiff_holePotential (h : HoleCutoff D K) (hD : IsOpen D)
    (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f (D \ K)) :
    ContDiff ℝ 1 (holePotential h f) := by
  have hg : ContDiffOn ℝ 1 (uncurry fun (x : G) (z : ℂ) ↦ holeDerivative h f (0, 1) (x, z))
      ((univ : Set G) ×ˢ (univ : Set ℂ)) :=
    (contDiff_holeDerivative h hD hK hf (0, 1)).contDiffOn
  have hgs (p : G) (z : ℂ) (_ : p ∈ univ) (hz : z ∉ Prod.snd '' h.supportBound) :
      holeDerivative h f (0, 1) (p, z) = 0 :=
    holeDerivative_eq_zero h hf (0, 1) fun hpz ↦ hz (mem_image_of_mem _ hpz)
  have ht := contDiffOn_integral_sub_inv_smul_with_param isOpen_univ
    (h.isCompact_supportBound.image continuous_snd) hgs hg
  rw [univ_prod_univ] at ht
  have heq : holePotential h f = fun p : G × ℂ ↦
      (Real.pi : ℂ)⁻¹ • ∫ z, (p.2 - z)⁻¹ • holeDerivative h f (0, 1) (p.1, z) :=
    funext fun p ↦ cauchyTransform_apply _ p.2
  rw [heq]
  exact (contDiffOn_univ.mp ht).const_smul (Real.pi : ℂ)⁻¹

/-- In the complex coordinate, the Cauchy transform is a right inverse of the conjugate
Wirtinger derivative. -/
private theorem conjWirtingerDeriv_holePotential_right (h : HoleCutoff D K) (hD : IsOpen D)
    (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f (D \ K)) (p : G × ℂ) :
    conjWirtingerDeriv (holePotential h f) p (0, 1) = holeDerivative h f (0, 1) p := by
  have hd := contDiff_holePotential h hD hK hf |>.differentiable one_ne_zero p
  rw [← conjWirtingerDeriv_slice_right hd]
  obtain ⟨hC, hs⟩ := holeDerivative_slice h hD hK hf (0, 1) p.1
  exact hs.conjWirtingerDeriv_cauchyTransform hC p.2

/-- In the base directions, commutation with the fiberwise Cauchy transform and the symmetry
of mixed derivatives reduce the identity to the Cauchy transform's left-inverse property. -/
private theorem conjWirtingerDeriv_holePotential_left (h : HoleCutoff D K) (hD : IsOpen D)
    (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f (D \ K)) (p : G × ℂ) (v : G) :
    conjWirtingerDeriv (holePotential h f) p (v, 0) = holeDerivative h f (v, 0) p := by
  have hd := contDiff_holePotential h hD hK hf |>.differentiable one_ne_zero p
  rw [← conjWirtingerDeriv_slice_left hd]
  have hcongr : (fun q : G ↦ holePotential h f (q, p.2)) =
      (Real.pi : ℂ)⁻¹ • (fun q : G ↦ ∫ z, (p.2 - z)⁻¹ • holeDerivative h f (0, 1) (q, z)) :=
    funext fun _ ↦ cauchyTransform_apply _ _
  rw [hcongr, conjWirtingerDeriv_const_smul, smul_apply]
  have hg : ContDiffOn ℝ 1 (uncurry fun (x : G) (z : ℂ) ↦ holeDerivative h f (0, 1) (x, z))
      ((univ : Set G) ×ˢ (univ : Set ℂ)) :=
    (contDiff_holeDerivative h hD hK hf (0, 1)).contDiffOn
  have hgs (q : G) (z : ℂ) (_ : q ∈ univ) (hz : z ∉ Prod.snd '' h.supportBound) :
      holeDerivative h f (0, 1) (q, z) = 0 :=
    holeDerivative_eq_zero h hf (0, 1) fun hqz ↦ hz (mem_image_of_mem _ hqz)
  rw [conjWirtingerDeriv_integral_sub_inv_smul_with_param isOpen_univ
    (h.isCompact_supportBound.image continuous_snd) hgs hg (mem_univ p.1) p.2 v]
  have hsym (z : ℂ) :
      conjWirtingerDeriv (fun q ↦ holeDerivative h f (0, 1) (q, z)) p.1 v =
        conjWirtingerDeriv (fun w ↦ holeDerivative h f (v, 0) (p.1, w)) z 1 := by
    have hd1 := (contDiff_holeDerivative h hD hK hf (0, 1)).differentiable one_ne_zero (p.1, z)
    have hd2 := (contDiff_holeDerivative h hD hK hf (v, 0)).differentiable one_ne_zero (p.1, z)
    rw [conjWirtingerDeriv_slice_left hd1, conjWirtingerDeriv_slice_right hd2]
    exact conjWirtingerDeriv_holeDerivative_comm h hD hK hf (p.1, z) (0, 1) (v, 0)
  simp_rw [hsym]
  obtain ⟨hC, hs⟩ := holeDerivative_slice h hD hK hf (v, 0) p.1
  rw [← cauchyTransform_apply]
  exact hs.cauchyTransform_conjWirtingerDeriv hC p.2

/-- The difference of the modified function and the potential is holomorphic on the entire
domain because their conjugate Wirtinger derivatives agree. -/
private theorem differentiableOn_holeModification_sub_holePotential
    (h : HoleCutoff D K) (hD : IsOpen D) (hK : IsCompact K)
    (hf : AnalyticOnNhd ℂ f (D \ K)) :
    DifferentiableOn ℂ (fun x ↦ holeModification h f x - holePotential h f x) D := by
  intro p hp
  have hm := (contDiffAt_holeModification h hD hK hf hp).differentiableAt (by norm_num)
  have hu := (contDiff_holePotential h hD hK hf).differentiable one_ne_zero p
  apply DifferentiableAt.differentiableWithinAt
  refine (differentiableAt_iff_conjWirtingerDeriv_eq_zero (hm.fun_sub hu)).2 ?_
  rw [conjWirtingerDeriv_fun_sub hm hu, sub_eq_zero]
  have h₁ : ∀ v : G, conjWirtingerDeriv (holePotential h f) p (v, 0) =
      conjWirtingerDeriv (holeModification h f) p (v, 0) := fun v ↦
    (conjWirtingerDeriv_holePotential_left h hD hK hf p v).trans
      ((holeDerivative_eventuallyEq h hD (v, 0) hp).eq_of_nhds)
  have h₂ : conjWirtingerDeriv (holePotential h f) p (0, 1) =
      conjWirtingerDeriv (holeModification h f) p (0, 1) :=
    (conjWirtingerDeriv_holePotential_right h hD hK hf p).trans
      ((holeDerivative_eventuallyEq h hD (0, 1) hp).eq_of_nhds)
  ext v
  obtain ⟨w, z⟩ := v
  have heq : (w, z) = (w, (0 : ℂ)) + z • ((0 : G), (1 : ℂ)) := by simp
  rw [heq, map_add, map_add, map_smulₛₗ, map_smulₛₗ, h₁ w, h₂]

/-- Some point of the domain projects outside the compact support of the cutoff. -/
private theorem nonempty_outside_holeProjection [Nontrivial G] (h : HoleCutoff D K)
    (hD : IsOpen D) (hKD : K ⊆ D) (hKne : K.Nonempty) :
    (D ∩ Prod.fst ⁻¹' (Prod.fst '' h.supportBound)ᶜ).Nonempty := by
  by_contra hempty
  have hsub : Prod.fst '' D ⊆ Prod.fst '' h.supportBound := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hh
    have hex : (D ∩ Prod.fst ⁻¹' (Prod.fst '' h.supportBound)ᶜ).Nonempty :=
      ⟨x, hx, hh⟩
    exact hempty hex
  have heq : Prod.fst '' D = Prod.fst '' h.supportBound :=
    Subset.antisymm hsub (image_mono h.supportBound_subset)
  have hcpt : IsCompact (Prod.fst '' D) := heq ▸ h.isCompact_supportBound.image continuous_fst
  have hclopen : IsClopen (Prod.fst '' D) := ⟨hcpt.isClosed, isOpenMap_fst D hD⟩
  rw [hclopen.eq_univ ((hKne.mono hKD).image _)] at hcpt
  exact NoncompactSpace.noncompact_univ hcpt

/-- **Hartogs's extension theorem in product coordinates.** On an open subset of `G × ℂ`,
a holomorphic map into a complex Banach space extends across a compact hole with preconnected
complement in the domain, provided `G` is nontrivial and finite dimensional. -/
theorem exists_analyticOnNhd_eqOn_sdiff_of_isCompact_prod [FiniteDimensional ℂ G] [Nontrivial G]
    (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D) (hconn : IsPreconnected (D \ K))
    (hf : AnalyticOnNhd ℂ f (D \ K)) :
    ∃ g : G × ℂ → F, AnalyticOnNhd ℂ g D ∧ EqOn g f (D \ K) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨f, by simpa using hf, eqOn_refl _ _⟩
  obtain ⟨h⟩ := nonempty_holeCutoff hD hK hKD
  let g := fun x ↦ holeModification h f x - holePotential h f x
  have hdiff := differentiableOn_holeModification_sub_holePotential h hD hK hf
  have hg : AnalyticOnNhd ℂ g D := hdiff.analyticOnNhd_of_finiteDimensional hD
  let V := D ∩ Prod.fst ⁻¹' (Prod.fst '' h.supportBound)ᶜ
  have hclosed := (h.isCompact_supportBound.image continuous_fst).isClosed
  have hVo : IsOpen V := hD.inter (hclosed.isOpen_compl.preimage continuous_fst)
  have hVsub : V ⊆ D \ K := by
    intro x hx
    refine ⟨hx.1, fun hxK ↦ ?_⟩
    have hxs : x ∉ h.supportBound := fun hs ↦ hx.2 (mem_image_of_mem _ hs)
    exact one_ne_zero ((h.eq_one x (h.subset_near hxK)).symm.trans (h.eq_zero x hxs))
  have hgf : EqOn g f V := by
    intro p hp
    have hpS : p ∉ h.supportBound := fun hs ↦ hp.2 (mem_image_of_mem _ hs)
    have hz (z : ℂ) : holeDerivative h f (0, 1) (p.1, z) = 0 :=
      holeDerivative_eq_zero h hf (0, 1) fun hs ↦ hp.2 ⟨(p.1, z), hs, rfl⟩
    simp only [g, (holeModification_eventuallyEq h hpS).eq_of_nhds, holePotential,
      cauchyTransform_apply, hz, smul_zero, integral_zero, sub_zero]
  obtain ⟨x, hx⟩ := nonempty_outside_holeProjection h hD hKD hKne
  exact ⟨g, hg, (hg.mono sdiff_subset).eqOn_of_preconnected_of_eventuallyEq hf hconn
    (hVsub hx) (eventuallyEq_of_mem (hVo.mem_nhds hx) hgf)⟩

end Product

end CKMA
