/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.Euclidean
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.Module

/-!
# Hard-sphere collisions and entropy dissipation

Three-dimensional elastic collision velocities and the hard-sphere collision operator
with a probability-normalized angular measure. Entropy production has factor `1/4`;
the H identity uses positive densities and explicit integrability of all four logarithmic
collision tests. The proof uses Mathlib's Haar polar decomposition
`MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd` and the
product-measure and Bochner integration APIs.
Source: GAPS 34.70.

## Main definitions

* `CKMA.hardSphereAngularMeasure`: uniform angular probability measure on the unit sphere in `ℝ³`.
* `CKMA.postCollisionVelocity`: post-collision velocities for elastic hard-sphere collisions.
* `CKMA.hardSphereCollisionOperator`: the hard-sphere Boltzmann collision operator.
* `CKMA.hardSphereEntropyProduction`: the collision entropy production functional with factor
  `1/4`.
* `CKMA.HasIntegrableCollisionEntropy`: integrability of the four logarithmic collision tests.

## Main results

* `CKMA.hardSphereEntropyProduction_nonneg`: nonnegativity for strictly positive densities.
* `CKMA.hardSphere_hTheorem` (**34.70**): Boltzmann's H identity relating the logarithmic
  collision test to entropy production, together with nonnegativity of the entropy production.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory
open scoped ENNReal

/-- Uniform angular probability obtained by radial projection of normalized unit-ball volume.
The pole is a null set; assigning it direction zero does not change the angular measure. -/
@[expose]
def hardSphereAngularMeasure : Measure (EuclideanSpace ℝ (Fin 3)) :=
  ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹ : ℝ≥0∞) •
    (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).map (fun x ↦ ‖x‖⁻¹ • x)

/-- Unfolding the angular measure. -/
theorem hardSphereAngularMeasure_def :
    hardSphereAngularMeasure =
      ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹ : ℝ≥0∞) •
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).map
          (fun x ↦ ‖x‖⁻¹ • x) := rfl

/-- Post-collision velocity, with the scattering direction in the first or second output. -/
@[expose]
def postCollisionVelocity (v w σ : EuclideanSpace ℝ (Fin 3)) (first : Bool) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • (v + w) + (if first then ‖v - w‖ / 2 else -(‖v - w‖ / 2)) • σ

/-- The first post-collision velocity `(v + w) / 2 + |v - w| σ / 2`. -/
theorem postCollisionVelocity_true (v w σ : EuclideanSpace ℝ (Fin 3)) :
    postCollisionVelocity v w σ true = (1 / 2 : ℝ) • (v + w) + (‖v - w‖ / 2) • σ := by
  simp [postCollisionVelocity]

/-- The second post-collision velocity `(v + w) / 2 - |v - w| σ / 2`. -/
theorem postCollisionVelocity_false (v w σ : EuclideanSpace ℝ (Fin 3)) :
    postCollisionVelocity v w σ false = (1 / 2 : ℝ) • (v + w) - (‖v - w‖ / 2) • σ := by
  simp [postCollisionVelocity, neg_smul, sub_eq_add_neg]

/-- Elastic collisions conserve momentum. -/
theorem postCollisionVelocity_add (v w σ : EuclideanSpace ℝ (Fin 3)) :
    postCollisionVelocity v w σ true + postCollisionVelocity v w σ false = v + w := by
  rw [postCollisionVelocity_true, postCollisionVelocity_false, add_add_sub_cancel, ← add_smul]
  norm_num

/-- Pre-collision product of a one-particle density. -/
@[expose]
def collisionPreProduct (f : EuclideanSpace ℝ (Fin 3) → ℝ) (v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  f v * f w

/-- Unfolding the pre-collision product. -/
theorem collisionPreProduct_def (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v w : EuclideanSpace ℝ (Fin 3)) : collisionPreProduct f v w = f v * f w := rfl

/-- Post-collision product of the same density. -/
@[expose]
def collisionPostProduct (f : EuclideanSpace ℝ (Fin 3) → ℝ) (v w σ : EuclideanSpace ℝ (Fin 3)) :
    ℝ :=
  f (postCollisionVelocity v w σ true) * f (postCollisionVelocity v w σ false)

/-- Unfolding the post-collision product. -/
theorem collisionPostProduct_def (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v w σ : EuclideanSpace ℝ (Fin 3)) :
    collisionPostProduct f v w σ =
      f (postCollisionVelocity v w σ true) * f (postCollisionVelocity v w σ false) := rfl

/-- The hard-sphere collision operator with probability-normalized angular measure. -/
@[expose]
def hardSphereCollisionOperator (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ w, ∫ σ, ‖v - w‖ * (collisionPostProduct f v w σ - collisionPreProduct f v w)
    ∂hardSphereAngularMeasure

/-- Unfolding the collision operator. -/
theorem hardSphereCollisionOperator_def (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    hardSphereCollisionOperator f v =
      ∫ w, ∫ σ, ‖v - w‖ * (collisionPostProduct f v w σ - collisionPreProduct f v w)
        ∂hardSphereAngularMeasure := rfl

/-- Nonnegative collision entropy production, with the conventional factor `1/4`. -/
@[expose]
def hardSphereEntropyProduction (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ v, ∫ w, ∫ σ,
    ‖v - w‖ * (collisionPreProduct f v w - collisionPostProduct f v w σ) *
      (Real.log (collisionPreProduct f v w) - Real.log (collisionPostProduct f v w σ))
    ∂hardSphereAngularMeasure

/-- Unfolding the entropy production. -/
theorem hardSphereEntropyProduction_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    hardSphereEntropyProduction f = (1 / 4 : ℝ) * ∫ v, ∫ w, ∫ σ,
      ‖v - w‖ * (collisionPreProduct f v w - collisionPostProduct f v w σ) *
        (Real.log (collisionPreProduct f v w) - Real.log (collisionPostProduct f v w σ))
      ∂hardSphereAngularMeasure := rfl

/-- The hard-sphere entropy production is nonnegative for strictly positive densities. -/
theorem hardSphereEntropyProduction_nonneg (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hpos : ∀ v, 0 < f v) : 0 ≤ hardSphereEntropyProduction f := by
  rw [hardSphereEntropyProduction]
  refine mul_nonneg (by positivity)
    (integral_nonneg fun v ↦ integral_nonneg fun w ↦ integral_nonneg fun σ ↦ ?_)
  let p := collisionPreProduct f v w
  let q := collisionPostProduct f v w σ
  have hp : 0 < p := mul_pos (hpos v) (hpos w)
  have hq : 0 < q := mul_pos (hpos _) (hpos _)
  rw [mul_assoc]
  refine mul_nonneg (norm_nonneg _) ?_
  by_cases hpq : p ≤ q
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hpq)
      (sub_nonpos.mpr (Real.log_le_log hp hpq))
  · exact mul_nonneg (sub_nonneg.mpr (le_of_not_ge hpq))
      (sub_nonneg.mpr (Real.log_le_log hq (le_of_not_ge hpq)))

/-- All four velocity evaluations appearing in the collision entropy symmetrization. -/
@[expose]
def collisionEvaluation (i : Fin 4)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  if i.val = 0 then z.1 else if i.val = 1 then z.2.1 else
    postCollisionVelocity z.1 z.2.1 z.2.2 (i.val = 2)

/-- Unfolding the four collision evaluations. -/
theorem collisionEvaluation_def (i : Fin 4)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    collisionEvaluation i z = if i.val = 0 then z.1 else if i.val = 1 then z.2.1 else
      postCollisionVelocity z.1 z.2.1 z.2.2 (i.val = 2) := rfl

/-- Explicit absolute-integrability conditions justifying Fubini and the four logarithmic tests. -/
@[expose]
def HasIntegrableCollisionEntropy (f : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ i : Fin 4, Integrable
    (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
    ‖z.1 - z.2.1‖ * (collisionPostProduct f z.1 z.2.1 z.2.2 - collisionPreProduct f z.1 z.2.1) *
      Real.log (f (collisionEvaluation i z)))
    ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod (volume.prod hardSphereAngularMeasure))

/-- Unfolding the integrability hypothesis of the H identity. -/
theorem hasIntegrableCollisionEntropy_iff {f : EuclideanSpace ℝ (Fin 3) → ℝ} :
    HasIntegrableCollisionEntropy f ↔ ∀ i : Fin 4, Integrable
      (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        ‖z.1 - z.2.1‖ *
          (collisionPostProduct f z.1 z.2.1 z.2.2 - collisionPreProduct f z.1 z.2.1) *
          Real.log (f (collisionEvaluation i z)))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod
        (volume.prod hardSphereAngularMeasure)) :=
  Iff.rfl

open Set Metric
open scoped Pointwise

local notation "Vel" => EuclideanSpace ℝ (Fin 3)
local notation "Dir" => Metric.sphere (0 : Vel) 1
local notation "Rad" => Set.Ioi (0 : ℝ)
local notation "μ" => (volume : Measure Vel)
local notation "σ₀" => Measure.toSphere (volume : Measure Vel)
local notation "cσ" => (Measure.toSphere (volume : Measure Vel) Set.univ)⁻¹
local notation "ρ" => Measure.volumeIoiPow (Module.finrank ℝ Vel - 1)

/-- The angular probability is the pushforward of normalized surface measure. -/
private theorem hardSphereAngularMeasure_eq_map :
    hardSphereAngularMeasure = (cσ • σ₀).map Subtype.val := by
  have hdim : (Module.finrank ℝ Vel : ℝ≥0∞) ≠ 0 := by simp
  rw [hardSphereAngularMeasure_def, Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    (μ).toSphere_apply_univ]
  ext s hs
  rw [smul_apply, smul_apply, Measure.map_apply (by fun_prop) hs,
    Measure.map_apply measurable_subtype_coe hs,
    Measure.toSphere_apply' _ (measurable_subtype_coe hs),
    Measure.restrict_apply (hs.preimage (by fun_prop))]
  have hset : ((fun x : Vel ↦ ‖x‖⁻¹ • x) ⁻¹' s ∩ ball (0 : Vel) 1) \ {0} =
      Ioo (0 : ℝ) 1 • (((↑) : Dir → Vel) '' (((↑) : Dir → Vel) ⁻¹' s)) := by
    ext x
    constructor
    · rintro ⟨⟨hxs, hxb⟩, hx⟩
      have hx₀ : x ≠ 0 := hx
      have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx₀
      have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
      refine Set.mem_smul.mpr ⟨‖x‖, ⟨hn, mem_ball_zero_iff.mp hxb⟩, ‖x‖⁻¹ • x, ?_, ?_⟩
      · exact ⟨⟨_, mem_sphere_zero_iff_norm.mpr hunit⟩, hxs, rfl⟩
      · rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    · intro hx
      obtain ⟨r, hr, _, ⟨u, hus, rfl⟩, hxu⟩ := Set.mem_smul.mp hx
      rw [← hxu]
      have hu : ‖(u : Vel)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hnorm : ‖r • (u : Vel)‖ = r := by
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr.1.le]
      refine ⟨⟨?_, mem_ball_zero_iff.mpr (hnorm.symm ▸ hr.2)⟩, ?_⟩
      · simpa only [mem_preimage, hnorm, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul] using hus
      · intro hzero
        exact hr.1.ne' (by simpa only [mem_singleton_iff.mp hzero, norm_zero] using hnorm.symm)
  rw [← hset, measure_sdiff_null (measure_singleton _), smul_eq_mul, smul_eq_mul,
    ENNReal.mul_inv (Or.inl hdim) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm (Module.finrank ℝ Vel : ℝ≥0∞)⁻¹, mul_assoc, ← mul_assoc
      (Module.finrank ℝ Vel : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hdim (ENNReal.natCast_ne_top _),
    one_mul]

/-- The inverse surface mass normalizes the unit-sphere measure. -/
private instance instIsProbabilityMeasureNormalizedSphere : IsProbabilityMeasure (cσ • σ₀) := by
  let : NeZero (σ₀ : Measure Dir) := ⟨(μ).toSphere_ne_zero⟩
  infer_instance

/-- The hard-sphere angular measure has total mass one. -/
instance instIsProbabilityMeasureHardSphereAngularMeasure :
    IsProbabilityMeasure hardSphereAngularMeasure := by
  rw [hardSphereAngularMeasure_eq_map]
  infer_instance

/-- Reassembling a direction and radius pushes surface times radial measure to volume. -/
private theorem measurePreserving_collisionRadius :
    MeasurePreserving (fun p : Dir × Rad ↦ (p.2 : ℝ) • (p.1 : Vel)) ((σ₀).prod ρ) μ := by
  let h := homeomorphUnitSphereProd Vel
  have h₀ : MeasurableSet (({0} : Set Vel)ᶜ) := (measurableSet_singleton _).compl
  have hcoe : MeasurePreserving (Subtype.val : ↑(({0} : Set Vel)ᶜ) → Vel)
      ((μ).comap Subtype.val) μ :=
    ⟨measurable_subtype_coe, by
      rw [map_comap_subtype_coe h₀, Measure.restrict_eq_self_of_ae_mem]
      exact ae_iff.mpr (by
        simpa only [mem_compl_iff, not_not, ofPred_mem_eq] using measure_singleton (0 : Vel))⟩
  have hpolar := ((μ).measurePreserving_homeomorphUnitSphereProd).symm h.toMeasurableEquiv
  refine (hcoe.comp hpolar).congr (by fun_prop) (ae_of_all _ fun p ↦ ?_)
  exact homeomorphUnitSphereProd_symm_apply_coe Vel p

/-- Returning from the center and relative velocity to the two particle velocities. -/
private def collisionPair : Vel × Vel ≃ᵐ Vel × Vel where
  toEquiv :=
    { toFun := fun p ↦ (p.1 + (1 / 2 : ℝ) • p.2, p.1 - (1 / 2 : ℝ) • p.2)
      invFun := fun p ↦ ((1 / 2 : ℝ) • (p.1 + p.2), p.1 - p.2)
      left_inv := fun p ↦ Prod.ext (by dsimp only; module) (by dsimp only; module)
      right_inv := fun p ↦ Prod.ext (by dsimp only; module) (by dsimp only; module) }
  measurable_toFun := by simp only [Equiv.coe_fn_mk]; fun_prop
  measurable_invFun := by simp only [Equiv.coe_fn_symm_mk]; fun_prop

/-- The center and relative velocity coordinates have unit Jacobian. -/
private theorem measurePreserving_collisionPair :
    MeasurePreserving collisionPair ((μ).prod μ) ((μ).prod μ) := by
  have hshift : MeasurePreserving
      (fun p : Vel × Vel ↦ (p.1, p.2 - (1 / 2 : ℝ) • p.1)) ((μ).prod μ) ((μ).prod μ) :=
    (MeasurePreserving.id μ).skew_product (g := fun g c ↦ c - (1 / 2 : ℝ) • g)
      (by fun_prop) (ae_of_all _ fun g ↦ by
        simpa only [sub_eq_add_neg] using
          (measurePreserving_add_right μ (-((1 / 2 : ℝ) • g))).map_eq)
  let hswap : MeasurePreserving Prod.swap ((μ).prod μ) ((μ).prod μ) :=
    Measure.measurePreserving_swap
  have h := hswap.comp ((measurePreserving_prod_add_swap_right μ μ).comp (hshift.comp hswap))
  refine h.congr collisionPair.measurable (ae_of_all _ fun p ↦ ?_)
  dsimp [collisionPair]
  congr 1
  module

/-- Incoming velocities and the outgoing direction expressed in polar collision variables. -/
private def collisionCoordinates (z : Vel × Rad × Dir × Dir) : Vel × Vel × Vel :=
  let p := collisionPair (z.1, (z.2.1 : ℝ) • (z.2.2.1 : Vel))
  (p.1, p.2, (z.2.2.2 : Vel))

/-- Polar collision variables carry the original collision measure. -/
private theorem measurePreserving_collisionCoordinates :
    MeasurePreserving collisionCoordinates
      ((μ).prod ((ρ).prod ((σ₀).prod (cσ • σ₀))))
      ((μ).prod ((μ).prod hardSphereAngularMeasure)) := by
  have hangle : MeasurePreserving (Subtype.val : Dir → Vel) (cσ • σ₀)
      hardSphereAngularMeasure :=
    ⟨measurable_subtype_coe, hardSphereAngularMeasure_eq_map.symm⟩
  have hrad := measurePreserving_collisionRadius.comp
    (Measure.measurePreserving_swap : MeasurePreserving Prod.swap ((ρ).prod σ₀) ((σ₀).prod ρ))
  have hassoc := (measurePreserving_prodAssoc ρ σ₀ (cσ • σ₀)).symm
    (MeasurableEquiv.prodAssoc : (Rad × Dir) × Dir ≃ᵐ Rad × Dir × Dir)
  have hinner := (hrad.prod hangle).comp hassoc
  have hpair := (measurePreserving_prodAssoc μ μ hardSphereAngularMeasure).symm
    (MeasurableEquiv.prodAssoc : (Vel × Vel) × Vel ≃ᵐ Vel × Vel × Vel)
  exact (measurePreserving_prodAssoc μ μ hardSphereAngularMeasure).comp
    ((measurePreserving_collisionPair.prod (MeasurePreserving.id hardSphereAngularMeasure)).comp
      (hpair.comp ((MeasurePreserving.id μ).prod hinner)))

/-- The speed and velocity pairs used to evaluate a collision observable. -/
private def collisionArguments (z : Vel × Vel × Vel) :
    ℝ × (Vel × Vel) × (Vel × Vel) :=
  (‖z.1 - z.2.1‖, (z.1, z.2.1),
    (postCollisionVelocity z.1 z.2.1 z.2.2 true, postCollisionVelocity z.1 z.2.1 z.2.2 false))

/-- The collision observable uses the same center and speed before and after the collision. -/
private theorem collisionArguments_collisionCoordinates (p : Vel × Rad × Dir × Dir) :
    collisionArguments (collisionCoordinates p) =
      ((p.2.1 : ℝ), collisionPair (p.1, (p.2.1 : ℝ) • (p.2.2.1 : Vel)),
        collisionPair (p.1, (p.2.1 : ℝ) • (p.2.2.2 : Vel))) := by
  let r : ℝ := p.2.1
  let u : Vel := p.2.2.1
  let t : Vel := p.2.2.2
  let v := collisionPair (p.1, r • u)
  have hcenter : (1 / 2 : ℝ) • (v.1 + v.2) = p.1 :=
    congrArg Prod.fst (collisionPair.symm_apply_apply (p.1, r • u))
  have hrel : v.1 - v.2 = r • u :=
    congrArg Prod.snd (collisionPair.symm_apply_apply (p.1, r • u))
  have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.2.1.2
  have hnorm : ‖v.1 - v.2‖ = r := by
    rw [hrel, norm_smul, hu, mul_one, Real.norm_of_nonneg p.2.1.2.le]
  have h₁ : postCollisionVelocity v.1 v.2 t true = (collisionPair (p.1, r • t)).1 := by
    rw [postCollisionVelocity_true, hcenter, hnorm]
    dsimp [collisionPair]
    rw [smul_smul, div_eq_inv_mul, one_div]
  have h₂ : postCollisionVelocity v.1 v.2 t false = (collisionPair (p.1, r • t)).2 := by
    rw [postCollisionVelocity_false, hcenter, hnorm]
    dsimp [collisionPair]
    rw [smul_smul, div_eq_inv_mul, one_div]
  exact congrArg₂ Prod.mk hnorm (congrArg₂ Prod.mk rfl (Prod.ext h₁ h₂))

/-- Switching incoming and outgoing directions keeps the polar collision measure invariant. -/
private theorem integral_collisionExchange (F : ℝ × (Vel × Vel) × (Vel × Vel) → ℝ)
    (hF : Measurable F) :
    (∫ z, F (collisionArguments z) ∂((μ).prod ((μ).prod hardSphereAngularMeasure))) =
      ∫ z, F ((collisionArguments z).1, (collisionArguments z).2.2, (collisionArguments z).2.1)
        ∂((μ).prod ((μ).prod hardSphereAngularMeasure)) := by
  let ν := (μ).prod ((ρ).prod ((σ₀).prod (cσ • σ₀)))
  let e : Vel × Rad × Dir × Dir ≃ᵐ Vel × Rad × Dir × Dir :=
    (MeasurableEquiv.refl _).prodCongr ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)
  have hσ : MeasurePreserving Prod.swap ((σ₀).prod (cσ • σ₀)) ((σ₀).prod (cσ • σ₀)) := by
    rw [Measure.prod_smul_right]
    have hswap : MeasurePreserving Prod.swap ((σ₀).prod σ₀) ((σ₀).prod σ₀) :=
      Measure.measurePreserving_swap
    exact hswap.smul_measure cσ
  have he : MeasurePreserving e ν ν :=
    (MeasurePreserving.id μ).prod ((MeasurePreserving.id ρ).prod hσ)
  have harg : Measurable collisionArguments := by
    unfold collisionArguments postCollisionVelocity
    fun_prop
  have hchart (G : Vel × Vel × Vel → ℝ) (hG : Measurable G) :
      (∫ z, G z ∂((μ).prod ((μ).prod hardSphereAngularMeasure))) =
        ∫ p, G (collisionCoordinates p) ∂ν := by
    rw [← measurePreserving_collisionCoordinates.map_eq]
    exact integral_map measurePreserving_collisionCoordinates.measurable.aemeasurable
      hG.aestronglyMeasurable
  have hswap : Measurable (fun z ↦
      F ((collisionArguments z).1, (collisionArguments z).2.2, (collisionArguments z).2.1)) :=
    hF.comp (harg.fst.prodMk (harg.snd.snd.prodMk harg.snd.fst))
  rw [hchart (fun z ↦ F (collisionArguments z)) (hF.comp harg), hchart _ hswap,
    ← he.integral_comp' (fun p ↦ F (collisionArguments (collisionCoordinates p)))]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  beta_reduce
  rw [collisionArguments_collisionCoordinates, collisionArguments_collisionCoordinates]
  rfl

local notation "μc" => Measure.prod (volume : Measure Vel) (volume.prod hardSphereAngularMeasure)

/-- Fubini's formula for the three variables of a hard-sphere collision. -/
private theorem integral_collisionProd (G : Vel × Vel × Vel → ℝ) (hG : Integrable G μc) :
    (∫ z, G z ∂μc) = ∫ v, ∫ w, ∫ t, G (v, w, t) ∂hardSphereAngularMeasure := by
  rw [integral_prod _ hG]
  refine integral_congr_ae (hG.prod_right_ae.mono fun v hv ↦ ?_)
  exact integral_prod _ hv

/-- Keeping the outgoing direction fixed, exchanging the incoming particles preserves measure. -/
private theorem integral_collisionSwap (G : Vel × Vel × Vel → ℝ) :
    (∫ z, G (z.2.1, z.1, z.2.2) ∂μc) = ∫ z, G z ∂μc := by
  let e : (Vel × Vel) × Vel ≃ᵐ Vel × Vel × Vel := MeasurableEquiv.prodAssoc
  let π : (Vel × Vel) × Vel ≃ᵐ (Vel × Vel) × Vel :=
    MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)
  have he := measurePreserving_prodAssoc μ μ hardSphereAngularMeasure
  have hswap : MeasurePreserving Prod.swap ((μ).prod μ) ((μ).prod μ) :=
    Measure.measurePreserving_swap
  have hπ : MeasurePreserving π (((μ).prod μ).prod hardSphereAngularMeasure)
      (((μ).prod μ).prod hardSphereAngularMeasure) :=
    hswap.prod (MeasurePreserving.id hardSphereAngularMeasure)
  exact (he.comp (hπ.comp (he.symm e))).integral_comp' (f := e.symm.trans (π.trans e)) G

/-- The speed times the increment of the two-particle density in a collision. -/
private def collisionWeight (f : Vel → ℝ) (a : ℝ × (Vel × Vel) × (Vel × Vel)) : ℝ :=
  a.1 * (f a.2.2.1 * f a.2.2.2 - f a.2.1.1 * f a.2.1.2)

/-- The weighted logarithmic test at one of the four velocities. -/
private def collisionEntropyTest (f : Vel → ℝ) (i : Fin 4) (z : Vel × Vel × Vel) : ℝ :=
  collisionWeight f (collisionArguments z) * Real.log (f (collisionEvaluation i z))

/-- The two incoming logarithmic tests have equal integrals. -/
private theorem integral_collisionEntropyTest_incoming (f : Vel → ℝ) :
    (∫ z, collisionEntropyTest f 0 z ∂μc) = ∫ z, collisionEntropyTest f 1 z ∂μc := by
  rw [← integral_collisionSwap (collisionEntropyTest f 1)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have hpost (b : Bool) : postCollisionVelocity z.1 z.2.1 z.2.2 b =
      postCollisionVelocity z.2.1 z.1 z.2.2 b := by
    simp only [postCollisionVelocity, add_comm z.1 z.2.1, norm_sub_rev z.1 z.2.1]
  dsimp [collisionEntropyTest, collisionWeight, collisionArguments, collisionEvaluation]
  rw [hpost, hpost, norm_sub_rev z.1 z.2.1, mul_comm (f z.1) (f z.2.1)]

/-- Each outgoing logarithmic test has the negative of the corresponding incoming integral. -/
private theorem integral_collisionEntropyTest_outgoing (f : Vel → ℝ) (hf : Measurable f) :
    ((∫ z, collisionEntropyTest f 0 z ∂μc) = -(∫ z, collisionEntropyTest f 2 z ∂μc)) ∧
    ((∫ z, collisionEntropyTest f 1 z ∂μc) = -(∫ z, collisionEntropyTest f 3 z ∂μc)) := by
  have hw : Measurable (collisionWeight f) := by
    unfold collisionWeight
    fun_prop
  have hlog : Measurable (fun x ↦ Real.log (f x)) := Real.measurable_log.comp hf
  have h₁ := integral_collisionExchange
    (fun a ↦ collisionWeight f a * Real.log (f a.2.1.1))
    (hw.mul (hlog.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))))
  have h₂ := integral_collisionExchange
    (fun a ↦ collisionWeight f a * Real.log (f a.2.1.2))
    (hw.mul (hlog.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))))
  constructor
  · refine h₁.trans ?_
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp [collisionEntropyTest, collisionWeight, collisionArguments, collisionEvaluation]
    simp only [decide_true]
    ring
  · refine h₂.trans ?_
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp [collisionEntropyTest, collisionWeight, collisionArguments, collisionEvaluation]
    simp only [Nat.reduceEqDiff, decide_false]
    ring

/-- Fubini identifies the collision-operator pairing with the first incoming logarithmic test. -/
private theorem integral_hardSphereCollisionOperator_mul_log (f : Vel → ℝ)
    (h : Integrable (collisionEntropyTest f 0) μc) :
    (∫ v, hardSphereCollisionOperator f v * Real.log (f v)) =
      ∫ z, collisionEntropyTest f 0 z ∂μc := by
  rw [integral_collisionProd _ h]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  beta_reduce
  rw [hardSphereCollisionOperator_def]
  dsimp [collisionEntropyTest, collisionWeight, collisionArguments, collisionEvaluation]
  simp only [collisionPostProduct_def, collisionPreProduct_def, integral_mul_const]

/-- Entropy production is one quarter of the outgoing minus the incoming sum of the tests. -/
private theorem hardSphereEntropyProduction_eq_tests (f : Vel → ℝ) (hpos : ∀ v, 0 < f v)
    (h : ∀ i : Fin 4, Integrable (collisionEntropyTest f i) μc) :
    hardSphereEntropyProduction f = (1 / 4 : ℝ) *
      ((∫ z, collisionEntropyTest f 2 z ∂μc) + (∫ z, collisionEntropyTest f 3 z ∂μc) -
        ((∫ z, collisionEntropyTest f 0 z ∂μc) + (∫ z, collisionEntropyTest f 1 z ∂μc))) := by
  let G := fun z ↦ collisionEntropyTest f 2 z + collisionEntropyTest f 3 z -
    (collisionEntropyTest f 0 z + collisionEntropyTest f 1 z)
  have hG : Integrable G μc := ((h 2).add (h 3)).sub ((h 0).add (h 1))
  have hsub := integral_sub ((h 2).add (h 3)) ((h 0).add (h 1))
  simp only [Pi.add_apply] at hsub
  rw [hardSphereEntropyProduction_def, ← integral_add (h 2) (h 3), ← integral_add (h 0) (h 1),
    ← hsub, integral_collisionProd G hG]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun v ↦ integral_congr_ae
    (ae_of_all _ fun w ↦ integral_congr_ae (ae_of_all _ fun t ↦ ?_)))
  dsimp [G, collisionEntropyTest, collisionWeight, collisionArguments, collisionEvaluation]
  rw [collisionPreProduct_def, collisionPostProduct_def,
    Real.log_mul (hpos v).ne' (hpos w).ne', Real.log_mul (hpos _).ne' (hpos _).ne']
  simp only [decide_true, Nat.reduceEqDiff, decide_false]
  ring

/-- **34.70**, the collisional H identity and entropy dissipation for the spatially homogeneous
hard-sphere operator: `∫ Q(f, f) log f = -D(f)` and `D(f) ≥ 0`, for a measurable strictly
positive density whose four logarithmic collision tests are integrable. Strict positivity
avoids the convention `0 log 0`. -/
theorem hardSphere_hTheorem (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : Measurable f)
    (hpos : ∀ v, 0 < f v) (hint : HasIntegrableCollisionEntropy f) :
    (∫ v, hardSphereCollisionOperator f v * Real.log (f v)) = -hardSphereEntropyProduction f ∧
      0 ≤ hardSphereEntropyProduction f := by
  refine ⟨?_, hardSphereEntropyProduction_nonneg f hpos⟩
  have h (i : Fin 4) : Integrable (collisionEntropyTest f i) μc := hint i
  rw [integral_hardSphereCollisionOperator_mul_log f (h 0), hardSphereEntropyProduction_eq_tests
    f hpos h, ← neg_eq_iff_eq_neg.mpr (integral_collisionEntropyTest_outgoing f hf).1,
    ← neg_eq_iff_eq_neg.mpr (integral_collisionEntropyTest_outgoing f hf).2,
    ← integral_collisionEntropyTest_incoming]
  ring

end CKMA
