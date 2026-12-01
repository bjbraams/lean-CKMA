/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Potential.Cutoff
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.PDE.Perron.Basic

import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Constructions.Polish.Capacitability
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral

/-!
# Newtonian capacity, equilibrium and boundary regularity

Variational Newtonian capacity, its inner and outer extensions, singular potentials
and equilibrium charges in dimension at least three. The statements include continuity
of capacity, capacitability, the Wiener boundary criterion, Perron resolutivity and
harmonic measure. Zero capacity and infinite potential energies are retained explicitly.
The fundamental solution and Perron envelope reuse TauCeti's Euclidean PDE modules.
Analytic-set capacitability uses TauCeti's Choquet capacitability theorem on the capacities
obtained by intersecting with compact sets.
Harmonic measure is obtained from the positive Perron functional as in Armitage–Gardiner,
*Classical Potential Theory*, Theorem 6.4.1 (p. 172).
Sources: GAPS 38.17, 38.20, 38.28 and 38.30.

## Main definitions

* `CKMA.dirichletEnergy`: squared Dirichlet energy of a scalar function on `ℝ^d`.
* `CKMA.compactNewtonianCapacity`, `CKMA.openNewtonianCapacity`, `CKMA.newtonianCapacity`:
  variational, inner, and outer Newtonian capacities.
* `CKMA.newtonianKernelENNReal`, `CKMA.newtonianPotential`, `CKMA.newtonianMeasureEnergy`: the
  extended Newtonian kernel, potential, and energy of a measure.
* `CKMA.IsNewtonianEquilibriumCharge`: the equilibrium-charge conditions on a compact set.
* `CKMA.IsNewtonianRegularBoundaryPoint`, `CKMA.wienerAnnularPiece`: Perron boundary regularity
  and the dyadic annular pieces of the complement in Wiener's series.
* `CKMA.upperPerronSolution`, `CKMA.RepresentsHarmonicMeasure`: the upper Perron envelope and
  representation of the Perron solution by a harmonic measure.

## Main results

* `CKMA.existsUnique_newtonianEquilibriumCharge` (**38.17**): existence and uniqueness of the
  equilibrium charge of a compact set.
* `CKMA.newtonianCapacity_eq_compact`: the outer and variational capacities agree on compact
  sets.
* `CKMA.newtonianCapacity_union_add_inter_le`: strong subadditivity for arbitrary sets.
* `CKMA.newtonianCapacity_iUnion` (**38.20**), `CKMA.newtonianCapacity_iInter_compact`,
  `CKMA.newtonianCapacity_iUnion_le`, `CKMA.newtonianCapacity_eq_iSup_compact`: continuity from
  below and from above on compact sets, countable subadditivity, and capacitability of Borel sets.
* `CKMA.newtonianCapacity_eq_iSup_compact_of_analyticSet`: capacitability of analytic sets.
* `CKMA.perron_resolutive` (**38.28**): continuous boundary data are resolutive on bounded open
  sets.
* `CKMA.existsUnique_harmonicMeasure`: existence and uniqueness of the harmonic probability
  measure at each point of a bounded open set.
* `CKMA.isNewtonianRegularBoundaryPoint_iff_wiener` (**38.30**): Wiener's criterion for boundary
  regularity.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Filter Set Topology
open scoped ENNReal BigOperators CompactlySupported

/-- Squared Dirichlet energy. For real scalar functions on Euclidean space the operator
norm of the derivative is the Euclidean norm of the gradient. -/
@[expose]
def dirichletEnergy {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ φ x‖ ^ 2)

/-- Unfolding lemma for `dirichletEnergy`. -/
theorem dirichletEnergy_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    dirichletEnergy φ = ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ φ x‖ ^ 2) :=
  rfl

/-- The variational capacity of a compact set, before its outer extension. -/
@[expose]
def compactNewtonianCapacity {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨅ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (_h : IsCapacityAdmissible K φ), dirichletEnergy φ

/-- Unfolding lemma for `compactNewtonianCapacity`. -/
theorem compactNewtonianCapacity_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    compactNewtonianCapacity K =
      ⨅ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (_h : IsCapacityAdmissible K φ), dirichletEnergy φ :=
  rfl

/-- The variational capacity is at most the energy of every admissible function. -/
theorem compactNewtonianCapacity_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsCapacityAdmissible K φ) :
    compactNewtonianCapacity K ≤ dirichletEnergy φ :=
  iInf_le_of_le φ (iInf_le _ hφ)

/-- Inner capacity of an open set, defined by compact exhaustion. -/
@[expose]
def openNewtonianCapacity {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨆ (K : Set (EuclideanSpace ℝ (Fin d))) (_hK : IsCompact K) (_hsub : K ⊆ U),
    compactNewtonianCapacity K

/-- Unfolding lemma for `openNewtonianCapacity`. -/
theorem openNewtonianCapacity_def {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) :
    openNewtonianCapacity U = ⨆ (K : Set (EuclideanSpace ℝ (Fin d))) (_hK : IsCompact K)
      (_hsub : K ⊆ U), compactNewtonianCapacity K :=
  rfl

/-- Outer Newtonian capacity of an arbitrary set. -/
@[expose]
def newtonianCapacity {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨅ (U : Set (EuclideanSpace ℝ (Fin d))) (_hU : IsOpen U) (_hsub : A ⊆ U),
    openNewtonianCapacity U

/-- Unfolding lemma for `newtonianCapacity`. -/
theorem newtonianCapacity_def {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    newtonianCapacity A = ⨅ (U : Set (EuclideanSpace ℝ (Fin d))) (_hU : IsOpen U)
      (_hsub : A ⊆ U), openNewtonianCapacity U :=
  rfl

/-- The outer capacity is at most the inner capacity of every open superset. -/
theorem newtonianCapacity_le_openNewtonianCapacity {d : ℕ} {A U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hAU : A ⊆ U) : newtonianCapacity A ≤ openNewtonianCapacity U :=
  iInf_le_of_le U (iInf_le_of_le hU (iInf_le _ hAU))

/-- Variational capacity is monotone before taking the outer extension. -/
theorem compactNewtonianCapacity_mono {d : ℕ} {K L : Set (EuclideanSpace ℝ (Fin d))}
    (hKL : K ⊆ L) : compactNewtonianCapacity K ≤ compactNewtonianCapacity L := by
  apply le_iInf
  intro φ
  apply le_iInf
  intro hφ
  exact iInf_le_of_le φ (iInf_le _ (hφ.mono hKL))

/-- Outer capacity is monotone by its definition through open supersets. -/
theorem newtonianCapacity_mono {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hAB : A ⊆ B) : newtonianCapacity A ≤ newtonianCapacity B := by
  apply le_iInf
  intro U
  apply le_iInf
  intro hU
  apply le_iInf
  intro hB
  exact iInf_le_of_le U (iInf_le_of_le hU (iInf_le _ (hAB.trans hB)))

/-- The nonnegative Newtonian kernel in dimensions at least three, with value `∞` at its pole.
Away from zero it reuses TauCeti's normalized fundamental solution for `-Δ`.
In lower dimensions this is only the positive-part adapter of the corresponding real kernel. -/
@[expose]
def newtonianKernelENNReal (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  if x = 0 then ∞ else ENNReal.ofReal (TauCeti.newtonianKernel d x)

/-- The extended Newtonian kernel is `∞` at its pole. -/
@[simp]
theorem newtonianKernelENNReal_zero (d : ℕ) : newtonianKernelENNReal d 0 = ∞ := by
  simp [newtonianKernelENNReal]

/-- Away from its pole the extended Newtonian kernel is the positive part of TauCeti's
fundamental solution. -/
theorem newtonianKernelENNReal_of_ne_zero {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    newtonianKernelENNReal d x = ENNReal.ofReal (TauCeti.newtonianKernel d x) := by
  simp [newtonianKernelENNReal, hx]

/-- Newtonian potential of a positive measure. Infinite values are retained. -/
@[expose]
def newtonianPotential {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ y, newtonianKernelENNReal d (x - y) ∂μ

/-- Unfolding lemma for `newtonianPotential`. -/
theorem newtonianPotential_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    newtonianPotential μ x = ∫⁻ y, newtonianKernelENNReal d (x - y) ∂μ :=
  rfl

/-- Newtonian energy, with the singular diagonal retained rather than discarded. -/
@[expose]
def newtonianMeasureEnergy {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ∫⁻ x, newtonianPotential μ x ∂μ

/-- Unfolding lemma for `newtonianMeasureEnergy`. -/
theorem newtonianMeasureEnergy_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    newtonianMeasureEnergy μ = ∫⁻ x, newtonianPotential μ x ∂μ :=
  rfl

/-- The equilibrium-charge conditions, including support, mass, energy, global upper bound,
and the capacity-zero exceptional set on which the potential need not equal one. -/
@[expose]
def IsNewtonianEquilibriumCharge {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ μ K = newtonianCapacity K ∧
    newtonianMeasureEnergy μ = newtonianCapacity K ∧
    (∀ x, newtonianPotential μ x ≤ 1) ∧
    newtonianCapacity {x ∈ K | newtonianPotential μ x ≠ 1} = 0

/-- Characterization of `IsNewtonianEquilibriumCharge` by its six conditions. -/
theorem isNewtonianEquilibriumCharge_iff {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsNewtonianEquilibriumCharge K μ ↔
      IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ μ K = newtonianCapacity K ∧
        newtonianMeasureEnergy μ = newtonianCapacity K ∧
        (∀ x, newtonianPotential μ x ≤ 1) ∧
        newtonianCapacity {x ∈ K | newtonianPotential μ x ≠ 1} = 0 :=
  Iff.rfl

/-- At capacity zero the unique Newtonian equilibrium charge is the zero measure. -/
theorem existsUnique_newtonianEquilibriumCharge_of_capacity_zero {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hcap : newtonianCapacity K = 0) : ∃! μ, IsNewtonianEquilibriumCharge K μ := by
  refine ⟨0, ?_, ?_⟩
  · change IsNewtonianEquilibriumCharge K 0
    rw [isNewtonianEquilibriumCharge_iff, hcap]
    have hP (x : EuclideanSpace ℝ (Fin d)) : newtonianPotential 0 x = 0 := by
      simp [newtonianPotential_def]
    simp [newtonianMeasureEnergy_def, hP, hcap]
    infer_instance
  · intro μ hμ
    rcases isNewtonianEquilibriumCharge_iff.mp hμ with ⟨_, hcompl, hmass, _⟩
    have hu : μ univ = 0 := by
      rw [← union_compl_self K, measure_union disjoint_compl_right hK.measurableSet.compl,
        hcompl, hmass, hcap, add_zero]
    exact Measure.measure_univ_eq_zero.mp hu

/-- **38.17**: every compact set has a unique equilibrium charge; in capacity zero its
mass and hence the measure itself are zero. No positive-capacity division is needed. -/
theorem existsUnique_newtonianEquilibriumCharge {d : ℕ} (hd : 3 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
    ∃! μ, IsNewtonianEquilibriumCharge K μ := by
  by_cases hcap : newtonianCapacity K = 0
  · exact existsUnique_newtonianEquilibriumCharge_of_capacity_zero hK hcap
  · sorry

/-- The compact test-function definition and the outer capacity agree on compact sets, in every
dimension. -/
theorem newtonianCapacity_eq_compact {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    newtonianCapacity K = compactNewtonianCapacity K := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun φ ↦ le_iInf fun hφ ↦ ?_
    obtain ⟨hφsmooth, hφsupport, U, hU, hKU, hφU⟩ := hφ
    calc
      newtonianCapacity K ≤ openNewtonianCapacity U :=
        iInf_le_of_le U (iInf_le_of_le hU (iInf_le _ hKU))
      _ ≤ dirichletEnergy φ := by
        refine iSup_le fun L ↦ iSup_le fun _ ↦ iSup_le fun hLU ↦ ?_
        exact iInf_le_of_le φ
          (iInf_le _ ⟨hφsmooth, hφsupport, U, hU, hLU, hφU⟩)
  · refine le_iInf fun U ↦ le_iInf fun _ ↦ le_iInf fun hKU ↦ ?_
    exact le_iSup_of_le K
      (le_iSup_of_le hK (le_iSup (fun _ : K ⊆ U ↦ compactNewtonianCapacity K) hKU))

variable {E : Type*}

/-- Smooth approximations of the pointwise maximum and minimum, for signs one and minus one. -/
private noncomputable def capacitySmoothChoice (s ε : ℝ) (f g : E → ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * (f x + g x + s * (Real.sqrt ((f x - g x) ^ 2 + ε ^ 2) - ε))

section Differentiability

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of the smooth selection is a weighted sum of the two derivatives. -/
private theorem fderiv_capacitySmoothChoice (s ε : ℝ) (hε : 0 < ε)
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    let a := (f x - g x) / Real.sqrt ((f x - g x) ^ 2 + ε ^ 2)
    fderiv ℝ (capacitySmoothChoice s ε f g) x =
      ((1 + s * a) / 2) • fderiv ℝ f x + ((1 - s * a) / 2) • fderiv ℝ g x := by
  let r := Real.sqrt ((f x - g x) ^ 2 + ε ^ 2)
  have hpositive : 0 < (f x - g x) ^ 2 + ε ^ 2 := by positivity
  have hr : 0 < r := Real.sqrt_pos.2 hpositive
  let a := (f x - g x) / r
  let A := fderiv ℝ f x
  let B := fderiv ℝ g x
  have hsub : HasFDerivAt (fun y ↦ f y - g y) (A - B) x := hf.hasFDerivAt.sub hg.hasFDerivAt
  have hsqrt :
      HasFDerivAt (fun y ↦ Real.sqrt ((f y - g y) ^ 2 + ε ^ 2))
        (a • (A - B)) x := by
    have h := ((hsub.pow 2).add_const (ε ^ 2)).sqrt hpositive.ne'
    simp only [Nat.reduceSubDiff, pow_one, smul_smul, two_nsmul, ← two_mul] at h
    have heq : 1 / (2 * r) * (2 * (f x - g x)) = a := by
      dsimp only [a]
      field_simp
    rw [← heq]
    exact h
  have h : HasFDerivAt (capacitySmoothChoice s ε f g)
      ((1 / 2 : ℝ) • (A + B + s • (a • (A - B)))) x :=
    ((hf.hasFDerivAt.add hg.hasFDerivAt).add ((hsqrt.sub_const ε).const_mul s)).const_mul (1 / 2)
  rw [h.fderiv]
  dsimp only
  module

/-- The sum of the squared derivative norms does not increase under the two smooth selections. -/
private theorem capacitySmoothChoice_deriv_sq (ε : ℝ) (hε : 0 < ε)
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (capacitySmoothChoice 1 ε f g) x‖ ^ 2 +
      ‖fderiv ℝ (capacitySmoothChoice (-1) ε f g) x‖ ^ 2 ≤
        ‖fderiv ℝ f x‖ ^ 2 + ‖fderiv ℝ g x‖ ^ 2 := by
  have norm_add_smul_sq_le {A B : E →L[ℝ] ℝ} {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
      ‖w • A + (1 - w) • B‖ ^ 2 ≤ w * ‖A‖ ^ 2 + (1 - w) * ‖B‖ ^ 2 := by
    have hnorm : ‖w • A + (1 - w) • B‖ ≤ w * ‖A‖ + (1 - w) * ‖B‖ := by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw,
        abs_of_nonneg (sub_nonneg.mpr hw')] using norm_add_le (w • A) ((1 - w) • B)
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
    nlinarith [mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hw')) (sq_nonneg (‖A‖ - ‖B‖))]
  rw [fderiv_capacitySmoothChoice 1 ε hε hf hg, fderiv_capacitySmoothChoice (-1) ε hε hf hg]
  simp only [one_mul, neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg]
  set a := (f x - g x) / Real.sqrt ((f x - g x) ^ 2 + ε ^ 2)
  have ha : |a| ≤ 1 := by
    have hr : 0 < Real.sqrt ((f x - g x) ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
    dsimp only [a]
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact Real.abs_le_sqrt (by linarith [sq_nonneg ε])
  let w := (1 + a) / 2
  have hw : 0 ≤ w := by
    dsimp only [w]
    linarith [(abs_le.mp ha).1]
  have hw' : w ≤ 1 := by
    dsimp only [w]
    linarith [(abs_le.mp ha).2]
  have hweight : (1 - a) / 2 = 1 - w := by
    dsimp only [w]
    ring
  rw [hweight, add_comm ((1 - w) • fderiv ℝ f x)]
  exact (add_le_add (norm_add_smul_sq_le hw hw') (norm_add_smul_sq_le hw hw')).trans_eq (by ring)

/-- A positive smoothing parameter makes both selections smooth. -/
private theorem contDiff_capacitySmoothChoice {n : WithTop ℕ∞} (s ε : ℝ) (hε : 0 < ε)
    {f g : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (capacitySmoothChoice s ε f g) := by
  have h : ContDiff ℝ n (fun x ↦ Real.sqrt ((f x - g x) ^ 2 + ε ^ 2)) :=
    (((hf.sub hg).pow 2).add contDiff_const).sqrt fun _ ↦ by positivity
  exact contDiff_const.mul ((hf.add hg).add (contDiff_const.mul (h.sub contDiff_const)))

end Differentiability

/-- Both selections vanish outside the union of the two supports. -/
private theorem hasCompactSupport_capacitySmoothChoice [TopologicalSpace E] [R1Space E]
    (s ε : ℝ) (hε : 0 ≤ ε) {f g : E → ℝ} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (capacitySmoothChoice s ε f g) := by
  apply HasCompactSupport.of_support_subset_isCompact (hf.union hg)
  intro x hx
  by_contra h
  have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport fun hx ↦ h (Or.inl hx)
  have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun hx ↦ h (Or.inr hx)
  exact hx (by simp [capacitySmoothChoice, hfx, hgx, Real.sqrt_sq hε])

/-- The smooth maximum loses at most half the smoothing parameter, and the smooth minimum
dominates the actual minimum. -/
private theorem le_capacitySmoothChoice (ε : ℝ) (hε : 0 ≤ ε)
    (f g : E → ℝ) (x : E) :
    max (f x) (g x) - ε / 2 ≤ capacitySmoothChoice 1 ε f g x ∧
      min (f x) (g x) ≤ capacitySmoothChoice (-1) ε f g x := by
  have hlower : |f x - g x| ≤ Real.sqrt ((f x - g x) ^ 2 + ε ^ 2) :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hupper : Real.sqrt ((f x - g x) ^ 2 + ε ^ 2) ≤ |f x - g x| + ε := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_abs (f x - g x), mul_nonneg (abs_nonneg (f x - g x)) hε]
  dsimp only [capacitySmoothChoice]
  rcases le_total (f x) (g x) with h | h
  · rw [max_eq_right h, min_eq_left h]
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at hlower hupper
    exact ⟨by linarith, by linarith⟩
  · rw [max_eq_left h, min_eq_right h]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hlower hupper
    exact ⟨by linarith, by linarith⟩

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "∞ₛ" => (↑(⊤ : ℕ∞) : WithTop ℕ∞)

/-- The two smooth selections have at most the total Dirichlet energy of the inputs. -/
private theorem dirichletEnergy_capacitySmoothChoice (ε : ℝ) (hε : 0 < ε) {f g : V → ℝ}
    (hf : ContDiff ℝ ∞ₛ f) (hg : ContDiff ℝ ∞ₛ g) :
    dirichletEnergy (capacitySmoothChoice 1 ε f g) +
      dirichletEnergy (capacitySmoothChoice (-1) ε f g) ≤
        dirichletEnergy f + dirichletEnergy g := by
  have hsmooth {u : V → ℝ} (hu : ContDiff ℝ ∞ₛ u) :
      Measurable (fun x ↦ ENNReal.ofReal (‖fderiv ℝ u x‖ ^ 2)) :=
    (ENNReal.continuous_ofReal.comp ((hu.continuous_fderiv (by simp)).norm.pow 2)).measurable
  simp only [dirichletEnergy_def, ← lintegral_add_left
    (hsmooth (contDiff_capacitySmoothChoice 1 ε hε hf hg)), ← lintegral_add_left (hsmooth hf)]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (capacitySmoothChoice_deriv_sq ε hε (hf.differentiable (by simp) x)
      (hg.differentiable (by simp) x))

/-- Multiplication by a real constant scales Dirichlet energy by the square of that constant. -/
theorem dirichletEnergy_const_mul {f : V → ℝ} (hf : Differentiable ℝ f) (c : ℝ) :
    dirichletEnergy (fun x ↦ c * f x) = ENNReal.ofReal (c ^ 2) * dirichletEnergy f := by
  rw [dirichletEnergy_def, dirichletEnergy_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [((hf x).hasFDerivAt.const_mul c).fderiv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ENNReal.ofReal_mul (sq_nonneg _)]

/-- Strong subadditivity of the variational capacity, by smoothing the maximum and minimum
of admissible test functions. -/
theorem compactNewtonianCapacity_union_add_inter_le {K L : Set V} :
    compactNewtonianCapacity (K ∪ L) + compactNewtonianCapacity (K ∩ L) ≤
      compactNewtonianCapacity K + compactNewtonianCapacity L := by
  simp only [compactNewtonianCapacity_def K, compactNewtonianCapacity_def L,
    ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun g ↦ le_iInf fun hg ↦ le_iInf fun f ↦ le_iInf fun hf ↦ ?_
  have hlimit : Tendsto (fun t : ℝ ↦ ENNReal.ofReal ((1 + t) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun t : ℝ ↦ (1 + t) ^ 2) := by fun_prop
    simpa only [add_zero, one_pow, ENNReal.ofReal_one] using
      ENNReal.tendsto_ofReal
        (hcont.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi (0 : ℝ)))
  refine ge_of_tendsto
    (by simpa only [one_mul] using (ENNReal.Tendsto.mul_const
      (b := dirichletEnergy f + dirichletEnergy g) hlimit (Or.inl one_ne_zero))) ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with t ht
  have ht' : 0 < t := ht
  let F := fun x ↦ (1 + t) * f x
  let G := fun x ↦ (1 + t) * g x
  have hF : ContDiff ℝ ∞ₛ F := contDiff_const.mul hf.1
  have hG : ContDiff ℝ ∞ₛ G := contDiff_const.mul hg.1
  have hFs : HasCompactSupport F := hf.2.1.comp_left (g := fun u ↦ (1 + t) * u) (mul_zero _)
  have hGs : HasCompactSupport G := hg.2.1.comp_left (g := fun u ↦ (1 + t) * u) (mul_zero _)
  obtain ⟨U, hU, hKU, hfU⟩ := hf.2.2
  obtain ⟨W, hW, hLW, hgW⟩ := hg.2.2
  have hmax : IsCapacityAdmissible (K ∪ L) (capacitySmoothChoice 1 t F G) := by
    refine ⟨contDiff_capacitySmoothChoice 1 t ht' hF hG,
      hasCompactSupport_capacitySmoothChoice 1 t ht'.le hFs hGs,
      U ∪ W, hU.union hW, Set.union_subset_union hKU hLW, ?_⟩
    intro x hx
    have hmax : 1 + t ≤ max (F x) (G x) := by
      rcases hx with hx | hx
      · exact (le_mul_of_one_le_right (by positivity) (hfU x hx)).trans (le_max_left _ _)
      · exact (le_mul_of_one_le_right (by positivity) (hgW x hx)).trans (le_max_right _ _)
    linarith [(le_capacitySmoothChoice t ht'.le F G x).1]
  have hmin : IsCapacityAdmissible (K ∩ L) (capacitySmoothChoice (-1) t F G) := by
    refine ⟨contDiff_capacitySmoothChoice (-1) t ht' hF hG,
      hasCompactSupport_capacitySmoothChoice (-1) t ht'.le hFs hGs,
      U ∩ W, hU.inter hW, Set.inter_subset_inter hKU hLW, ?_⟩
    intro x hx
    have hmin : 1 + t ≤ min (F x) (G x) :=
      le_min (le_mul_of_one_le_right (by positivity) (hfU x hx.1))
        (le_mul_of_one_le_right (by positivity) (hgW x hx.2))
    linarith [(le_capacitySmoothChoice t ht'.le F G x).2]
  calc
    _ ≤ dirichletEnergy F + dirichletEnergy G :=
      (add_le_add (compactNewtonianCapacity_le hmax) (compactNewtonianCapacity_le hmin)).trans
        (dirichletEnergy_capacitySmoothChoice t ht' hF hG)
    _ = _ := by
      dsimp only [F, G]
      rw [dirichletEnergy_const_mul (hf.1.differentiable (by simp)),
        dirichletEnergy_const_mul (hg.1.differentiable (by simp)), mul_add]

/-- The inner capacity is a supremum over compact subsets bundled with their proofs. -/
private theorem openNewtonianCapacity_eq_iSup {U : Set V} :
    openNewtonianCapacity U =
      ⨆ K : {K : Set V // IsCompact K ∧ K ⊆ U}, compactNewtonianCapacity (K : Set V) := by
  rw [openNewtonianCapacity_def]
  simp_rw [iSup_and']
  exact iSup_subtype'

/-- The inner capacity bounds the variational capacity of each compact subset. -/
theorem openNewtonianCapacity_le_of_isCompact {U K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) :
    compactNewtonianCapacity K ≤ openNewtonianCapacity U :=
  le_iSup_of_le K (le_iSup_of_le hK (le_iSup_of_le hKU le_rfl))

/-- Strong subadditivity of the inner capacity on open sets, by shrinking a compact cover. -/
private theorem openNewtonianCapacity_union_add_inter_le {U W : Set V}
    (hU : IsOpen U) (hW : IsOpen W) :
    openNewtonianCapacity (U ∪ W) + openNewtonianCapacity (U ∩ W) ≤
      openNewtonianCapacity U + openNewtonianCapacity W := by
  rw [openNewtonianCapacity_eq_iSup, openNewtonianCapacity_eq_iSup (U := U ∩ W)]
  let : Nonempty {K : Set V // IsCompact K ∧ K ⊆ U ∪ W} :=
    ⟨⟨∅, isCompact_empty, Set.empty_subset _⟩⟩
  let : Nonempty {K : Set V // IsCompact K ∧ K ⊆ U ∩ W} :=
    ⟨⟨∅, isCompact_empty, Set.empty_subset _⟩⟩
  refine ENNReal.iSup_add_iSup_le fun ⟨K, hK, hKsub⟩ ⟨L, hL, hLsub⟩ ↦ ?_
  obtain ⟨K₁, K₂, hK₁, hK₂, hK₁U, hK₂W, rfl⟩ := hK.binary_compact_cover hU hW hKsub
  have h₁ : K₁ ∪ L ⊆ U := Set.union_subset hK₁U (hLsub.trans Set.inter_subset_left)
  have h₂ : K₂ ∪ L ⊆ W := Set.union_subset hK₂W (hLsub.trans Set.inter_subset_right)
  calc
    _ ≤ compactNewtonianCapacity ((K₁ ∪ L) ∪ (K₂ ∪ L)) +
        compactNewtonianCapacity ((K₁ ∪ L) ∩ (K₂ ∪ L)) :=
      add_le_add (compactNewtonianCapacity_mono
        (Set.union_subset_union (Set.subset_union_left) (Set.subset_union_left)))
        (compactNewtonianCapacity_mono (Set.subset_inter Set.subset_union_right
          Set.subset_union_right))
    _ ≤ compactNewtonianCapacity (K₁ ∪ L) + compactNewtonianCapacity (K₂ ∪ L) :=
      compactNewtonianCapacity_union_add_inter_le
    _ ≤ openNewtonianCapacity U + openNewtonianCapacity W :=
      add_le_add (openNewtonianCapacity_le_of_isCompact (hK₁.union hL) h₁)
        (openNewtonianCapacity_le_of_isCompact (hK₂.union hL) h₂)

/-- The inner and outer capacities agree on open sets. -/
theorem newtonianCapacity_eq_open {U : Set V} (hU : IsOpen U) :
    newtonianCapacity U = openNewtonianCapacity U := by
  refine le_antisymm (newtonianCapacity_le_openNewtonianCapacity hU Set.Subset.rfl) ?_
  rw [newtonianCapacity_def]
  refine le_iInf fun W ↦ le_iInf fun _ ↦ le_iInf fun hUW ↦ ?_
  rw [openNewtonianCapacity_def]
  exact iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun hKU ↦
    openNewtonianCapacity_le_of_isCompact hK (hKU.trans hUW)

/-- Strong subadditivity of outer Newtonian capacity for arbitrary sets. -/
theorem newtonianCapacity_union_add_inter_le (A B : Set V) :
    newtonianCapacity (A ∪ B) + newtonianCapacity (A ∩ B) ≤
      newtonianCapacity A + newtonianCapacity B := by
  simp only [newtonianCapacity_def A, newtonianCapacity_def B, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun W ↦ le_iInf fun hW ↦ le_iInf fun hBW ↦
    le_iInf fun U ↦ le_iInf fun hU ↦ le_iInf fun hAU ↦ ?_
  exact (add_le_add (newtonianCapacity_le_openNewtonianCapacity (hU.union hW)
    (Set.union_subset_union hAU hBW)) (newtonianCapacity_le_openNewtonianCapacity
      (hU.inter hW) (Set.inter_subset_inter hAU hBW))).trans
    (openNewtonianCapacity_union_add_inter_le hU hW)

/-- A compact subset of an increasing union of open sets lies in one of them, giving
continuity of capacity along this union. -/
private theorem newtonianCapacity_iUnion_of_isOpen (U : ℕ → Set V) (hU : Monotone U)
    (ho : ∀ n, IsOpen (U n)) :
    newtonianCapacity (⋃ n, U n) = ⨆ n, newtonianCapacity (U n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ newtonianCapacity_mono (Set.subset_iUnion U n))
  rw [newtonianCapacity_eq_open (isOpen_iUnion ho), openNewtonianCapacity_def]
  refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun hsub ↦ ?_
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U ho hsub
  have hK' : K ⊆ U (s.sup id) := fun x hx ↦ by
    obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact hU (Finset.le_sup (f := id) hn) hxn
  exact (openNewtonianCapacity_le_of_isCompact hK hK').trans
    ((newtonianCapacity_eq_open (ho _)).ge.trans (le_iSup (fun n ↦ newtonianCapacity (U n)) _))


/-- Every strict upper bound on outer capacity is achieved as a strict bound on some open superset. -/
theorem exists_isOpen_superset_newtonianCapacity_lt {A : Set V} {c : ℝ≥0∞}
    (hc : newtonianCapacity A < c) :
    ∃ U, IsOpen U ∧ A ⊆ U ∧ newtonianCapacity U < c := by
  rw [newtonianCapacity_def] at hc
  simp only [iInf_lt_iff] at hc
  obtain ⟨U, hU, hAU, hUc⟩ := hc
  exact ⟨U, hU, hAU, (newtonianCapacity_eq_open hU).trans_lt hUc⟩

set_option linter.unusedVariables false in
/-- **38.20**, continuity from below for arbitrary increasing sequences.
The dimension hypothesis records the Newtonian scope of **38.20**. -/
theorem newtonianCapacity_iUnion {d : ℕ} (hd : 3 ≤ d)
    (A : ℕ → Set (EuclideanSpace ℝ (Fin d))) (hA : Monotone A) :
    newtonianCapacity (⋃ n, A n) = ⨆ n, newtonianCapacity (A n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ newtonianCapacity_mono (Set.subset_iUnion A n))
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfinite ↦ ?_
  let r : ℕ → ℝ≥0∞ := fun n ↦ (ε : ℝ≥0∞) * 2 ^ (-1 - n : ℤ)
  have hr' : ∑' n, r n = ε := by
    simp only [r, ENNReal.tsum_mul_left, ENNReal.tsum_two_zpow_neg_add_one, mul_one]
  have hfin n : newtonianCapacity (A n) < ∞ :=
    (le_iSup (fun n ↦ newtonianCapacity (A n)) n).trans_lt hfinite
  have happrox n : newtonianCapacity (A n) < newtonianCapacity (A n) + r n :=
    ENNReal.lt_add_right (hfin n).ne (mul_ne_zero (ENNReal.coe_ne_zero.mpr hε.ne')
      (ENNReal.zpow_pos (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) _).ne')
  choose U hUo hAU hUcap using fun n ↦ exists_isOpen_superset_newtonianCapacity_lt (happrox n)
  have hWo (n : ℕ) : IsOpen (Set.accumulate U n) :=
    isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hUo k
  -- Successive open supersets can be united with only the sum of the prescribed errors.
  have hbound n : newtonianCapacity (Set.accumulate U n) ≤
      newtonianCapacity (A n) + ∑ i ∈ Finset.range (n + 1), r i := by
    induction n with
    | zero =>
      simpa only [Set.accumulate_zero_nat, Nat.zero_add, Finset.sum_range_one] using (hUcap 0).le
    | succ n ih =>
      have hsub : A n ⊆ Set.accumulate U n ∩ U (n + 1) :=
        Set.subset_inter ((hAU n).trans Set.subset_accumulate)
          ((hA (Nat.le_succ n)).trans (hAU (n + 1)))
      apply ENNReal.le_of_add_le_add_right (hfin n).ne
      rw [Set.accumulate_succ, Finset.sum_range_succ]
      calc
        _ ≤ newtonianCapacity (Set.accumulate U n) + newtonianCapacity (U (n + 1)) :=
          (add_le_add le_rfl (newtonianCapacity_mono hsub)).trans
            (newtonianCapacity_union_add_inter_le (Set.accumulate U n) (U (n + 1)))
        _ ≤ (newtonianCapacity (A n) + ∑ i ∈ Finset.range (n + 1), r i) +
            (newtonianCapacity (A (n + 1)) + r (n + 1)) :=
          add_le_add ih (hUcap (n + 1)).le
        _ = _ := by ac_rfl
  calc
    newtonianCapacity (⋃ n, A n) ≤ newtonianCapacity (⋃ n, Set.accumulate U n) :=
      newtonianCapacity_mono (Set.iUnion_mono fun n ↦ (hAU n).trans Set.subset_accumulate)
    _ = ⨆ n, newtonianCapacity (Set.accumulate U n) :=
      newtonianCapacity_iUnion_of_isOpen _ Set.monotone_accumulate hWo
    _ ≤ _ := by
      refine iSup_le fun n ↦ (hbound n).trans
        (add_le_add (le_iSup (fun n ↦ newtonianCapacity (A n)) n) ?_)
      rw [← hr']
      exact sum_le_tsum _

/-- Continuity from above on decreasing compact sets, in every dimension. -/
theorem newtonianCapacity_iInter_compact {d : ℕ}
    (K : ℕ → Set (EuclideanSpace ℝ (Fin d))) (hK : ∀ n, IsCompact (K n))
    (hmono : Antitone K) :
    newtonianCapacity (⋂ n, K n) = ⨅ n, newtonianCapacity (K n) := by
  refine le_antisymm
    (le_iInf fun n ↦ newtonianCapacity_mono (Set.iInter_subset K n)) ?_
  refine le_iInf fun U ↦ le_iInf fun hU ↦ le_iInf fun hKU ↦ ?_
  -- Some member of the decreasing sequence lies in each open neighbourhood.
  have hdisjoint : Disjoint (K 0 ∩ Uᶜ) (⋂ n, K n) :=
    Set.disjoint_left.mpr fun _ hx hxK ↦ hx.2 (hKU hxK)
  obtain ⟨n, hn⟩ := ((hK 0).inter_right hU.isClosed_compl).elim_directed_family_closed
    K (fun m ↦ (hK m).isClosed) hdisjoint hmono.directed_ge
  have hnU : K n ⊆ U := fun x hx ↦ by
    by_contra h
    exact Set.disjoint_left.mp hn ⟨hmono (Nat.zero_le n) hx, h⟩ hx
  exact (iInf_le (fun m ↦ newtonianCapacity (K m)) n).trans
    (iInf_le_of_le U (iInf_le_of_le hU (iInf_le _ hnU)))

/-- Countable subadditivity of outer Newtonian capacity. -/
theorem newtonianCapacity_iUnion_le {d : ℕ} (hd : 3 ≤ d)
    (A : ℕ → Set (EuclideanSpace ℝ (Fin d))) :
    newtonianCapacity (⋃ n, A n) ≤ ∑' n, newtonianCapacity (A n) := by
  rw [← Set.iUnion_accumulate (s := A), newtonianCapacity_iUnion hd _ Set.monotone_accumulate]
  have hbound n : newtonianCapacity (Set.accumulate A n) ≤
      ∑ i ∈ Finset.range (n + 1), newtonianCapacity (A i) := by
    induction n with
    | zero => simp only [Set.accumulate_zero_nat, Nat.zero_add, Finset.sum_range_one, le_refl]
    | succ n ih =>
      rw [Set.accumulate_succ, Finset.sum_range_succ]
      exact (le_self_add.trans (newtonianCapacity_union_add_inter_le (Set.accumulate A n)
        (A (n + 1)))).trans (add_le_add ih le_rfl)
  exact iSup_le fun n ↦ (hbound n).trans (sum_le_tsum _)

/-- Intersecting with a compact set supplies the downward continuity on closed sets
required by TauCeti's Choquet capacity interface. -/
private theorem isChoquetCapacity_newtonianCapacity_inter (hd : 3 ≤ d)
    {K : Set V} (hK : IsCompact K) :
    TauCeti.IsChoquetCapacity (fun A ↦ newtonianCapacity (K ∩ A)) := by
  refine ⟨fun _ _ h ↦ newtonianCapacity_mono (Set.inter_subset_inter_right K h), ?_, ?_⟩
  · intro A hA
    rw [Set.inter_iUnion]
    exact newtonianCapacity_iUnion hd _ (fun _ _ h ↦ Set.inter_subset_inter_right K (hA h))
  · intro F hF hmono
    rw [Set.inter_iInter]
    exact newtonianCapacity_iInter_compact _ (fun n ↦ hK.inter_right (hF n))
      (fun _ _ h ↦ Set.inter_subset_inter_right K (hmono h))

/-- The outer capacity of an analytic set is the supremum of the capacities of its compact
subsets. -/
theorem newtonianCapacity_eq_iSup_compact_of_analyticSet {d : ℕ} (hd : 3 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : AnalyticSet A) :
    newtonianCapacity A = ⨆ (K : Set (EuclideanSpace ℝ (Fin d)))
      (_hK : IsCompact K) (_hsub : K ⊆ A), newtonianCapacity K := by
  refine le_antisymm ?_ (iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun hKA ↦
    newtonianCapacity_mono hKA)
  let K : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ Metric.closedBall 0 n
  have hK n : IsCompact (K n) := isCompact_closedBall _ _
  have hcover : (⋃ n, K n ∩ A) = A := by
    rw [← Set.iUnion_inter, Metric.iUnion_closedBall_nat (0 : EuclideanSpace ℝ (Fin d)),
      Set.univ_inter]
  calc
    _ = newtonianCapacity (⋃ n, K n ∩ A) := congrArg newtonianCapacity hcover.symm
    _ = ⨆ n, newtonianCapacity (K n ∩ A) :=
      newtonianCapacity_iUnion hd _ (fun _ _ h ↦
        Set.inter_subset_inter_left _ (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)))
    _ ≤ _ := by
      refine iSup_le fun n ↦ ?_
      have h := TauCeti.IsChoquetCapacity.analyticSet_eq_biSup_isCompact
        (isChoquetCapacity_newtonianCapacity_inter hd (hK n)) hA
      rw [h]
      exact iSup_le fun L ↦ iSup_le fun hL ↦ iSup_le fun hLA ↦
        le_iSup_of_le (K n ∩ L) (le_iSup_of_le ((hK n).inter_right hL.isClosed)
          (le_iSup_of_le (Set.inter_subset_right.trans hLA) le_rfl))

/-- The outer capacity of a Borel set is the supremum of the capacities of its compact
subsets. -/
theorem newtonianCapacity_eq_iSup_compact {d : ℕ} (hd : 3 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    newtonianCapacity A = ⨆ (K : Set (EuclideanSpace ℝ (Fin d)))
      (_hK : IsCompact K) (_hsub : K ⊆ A), newtonianCapacity K :=
  newtonianCapacity_eq_iSup_compact_of_analyticSet hd hA.analyticSet

/-- Boundary regularity by attainment of all continuous boundary data by TauCeti's lower
Perron solution. The boundary domain hypotheses are supplied by the criterion theorem. -/
@[expose]
def IsNewtonianRegularBoundaryPoint {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn g (frontier Ω) →
    Tendsto (TauCeti.perronSolution Ω g) (𝓝[Ω] x₀) (𝓝 (g x₀))

/-- Characterization of `IsNewtonianRegularBoundaryPoint`: the Perron solution of every
continuous boundary datum attains it at `x₀`. -/
theorem isNewtonianRegularBoundaryPoint_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} :
    IsNewtonianRegularBoundaryPoint Ω x₀ ↔
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn g (frontier Ω) →
        Tendsto (TauCeti.perronSolution Ω g) (𝓝[Ω] x₀) (𝓝 (g x₀)) :=
  Iff.rfl

/-- Dyadic annular pieces of the complement at a boundary point. The index starts at zero;
removing its first finite-capacity term does not affect divergence in Wiener's criterion. -/
@[expose]
def wienerAnnularPiece {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Ωᶜ ∩ {x | (2 : ℝ) ^ (-(k : ℤ) - 1) ≤ dist x x₀ ∧ dist x x₀ ≤ (2 : ℝ) ^ (-(k : ℤ))}

/-- Membership in the `k`-th Wiener annular piece. -/
theorem mem_wienerAnnularPiece_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x₀ x : EuclideanSpace ℝ (Fin d)} {k : ℕ} :
    x ∈ wienerAnnularPiece Ω x₀ k ↔
      x ∉ Ω ∧ (2 : ℝ) ^ (-(k : ℤ) - 1) ≤ dist x x₀ ∧ dist x x₀ ≤ (2 : ℝ) ^ (-(k : ℤ)) :=
  Iff.rfl

/-- **38.30**: the classical Wiener series criterion on bounded open Euclidean sets. -/
theorem isNewtonianRegularBoundaryPoint_iff_wiener {d : ℕ} (hd : 3 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ frontier Ω) :
    IsNewtonianRegularBoundaryPoint Ω x₀ ↔
      (∑' k : ℕ, (2 : ℝ≥0∞) ^ (k * (d - 2)) *
        newtonianCapacity (wienerAnnularPiece Ω x₀ k)) = ∞ := by
  sorry

/-- The upper envelope obtained by negating the lower Perron solution of negated data. -/
@[expose]
def upperPerronSolution {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -TauCeti.perronSolution Ω (fun y ↦ -g y) x

/-- Unfolding lemma for `upperPerronSolution`. -/
theorem upperPerronSolution_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    upperPerronSolution Ω g x = -TauCeti.perronSolution Ω (fun y ↦ -g y) x :=
  rfl

open InnerProductSpace in
private theorem harmonicOnNhd_perronSolution_of_continuousOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (frontier Ω)) :
    HarmonicOnNhd (TauCeti.perronSolution Ω g) Ω := by
  have hc : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hbg := (hc.image_of_continuousOn hg).isBounded
  exact TauCeti.harmonicOnNhd_perronSolution hΩ hb hbg.bddAbove
    (TauCeti.perronFamily_nonempty hbg.bddBelow)

open InnerProductSpace in
/-- The lower and upper Perron solutions agree when every boundary point is regular. -/
theorem perron_resolutive_of_regular {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hr : ∀ y ∈ frontier Ω, IsNewtonianRegularBoundaryPoint Ω y)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (frontier Ω))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    TauCeti.perronSolution Ω g x = upperPerronSolution Ω g x := by
  have hd0 : NeZero d := ⟨by omega⟩
  have hh := harmonicOnNhd_perronSolution_of_continuousOn hΩ hb hg.neg
  have hlim (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ frontier Ω) :
      Tendsto (upperPerronSolution Ω g) (𝓝[Ω] y) (𝓝 (g y)) := by
    have h := (isNewtonianRegularBoundaryPoint_iff.mp (hr y hy)) (fun w ↦ -g w) hg.neg
    change Tendsto (fun z ↦ -TauCeti.perronSolution Ω (fun w ↦ -g w) z) (𝓝[Ω] y) _
    simpa only [neg_neg] using h.neg
  exact (TauCeti.eqOn_perronSolution_of_tendsto hΩ hb hh.neg hlim hx).symm

/-- **38.28**: continuous boundary data are resolutive even on bounded open sets with irregular
boundary points. This equality does not assert boundary attainment at those points. -/
theorem perron_resolutive {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn g (frontier Ω)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    TauCeti.perronSolution Ω g x = upperPerronSolution Ω g x := by
  classical
  by_cases hr : ∀ y ∈ frontier Ω, IsNewtonianRegularBoundaryPoint Ω y
  · exact perron_resolutive_of_regular hd hΩ hb hr hg hx
  · sorry

section PerronLinearity

open InnerProductSpace Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Poisson comparison gives the sphere mean inequality for continuous subharmonic data. -/
private theorem subharmonic_mul_le_integral_toSphere {u : E → ℝ} {x : E} {r : ℝ}
    (hr : 0 < r) (hu : TauCeti.SubharmonicOn u (ball x r))
    (hc : ContinuousOn u (closedBall x r)) :
    (volume : Measure E).toSphere.real univ * u x ≤
      ∫ θ : sphere (0 : E) 1, u (r • (θ : E) + x) ∂(volume : Measure E).toSphere := by
  obtain ⟨v, hv, hvc, he⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (hc.mono sphere_subset_closedBall)
  let vTranslated : E → ℝ := fun y ↦ v (y + x)
  have hVc : ContinuousOn vTranslated (closedBall 0 r) :=
    hvc.comp (continuous_id.add continuous_const).continuousOn fun y hy ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      exact mem_closedBall_zero_iff.mp hy
  have hmean : EqOn (fun s : ℝ ↦ ∫ θ : sphere (0 : E) 1, vTranslated (s • (θ : E))
      ∂(volume : Measure E).toSphere)
      (fun _ ↦ (volume : Measure E).toSphere.real univ * v x) (Ioo 0 r) := by
    intro s hs
    have hsub : closedBall x s ⊆ ball x r :=
      fun z hz ↦ (mem_closedBall.mp hz).trans_lt hs.2
    simpa only [vTranslated, add_comm, smul_eq_mul] using
      (hv.mono hsub).integral_toSphere_eq (μ := volume) hs.1.le
  have hlim := hmean.of_subset_closure hVc.integral_toSphere_smul continuousOn_const
    Ioo_subset_Icc_self (by rw [closure_Ioo hr.ne])
  calc
    _ ≤ (volume : Measure E).toSphere.real univ * v x := mul_le_mul_of_nonneg_left
      (hu.le_of_le_sphere hc hv hvc (fun y hy ↦ (he hy).ge) x (mem_closedBall_self hr.le))
      measureReal_nonneg
    _ = ∫ θ : sphere (0 : E) 1, v (r • (θ : E) + x) ∂(volume : Measure E).toSphere :=
      (hlim (right_mem_Icc.mpr hr.le)).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun θ ↦ he (by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_right, norm_smul, norm_eq_of_mem_sphere θ,
        Real.norm_of_nonneg hr.le, mul_one]))

/-- Integrating the sphere inequality gives the sub-mean inequality on every interior ball. -/
private theorem subharmonic_le_setAverage {u : E → ℝ} {Ω : Set E} {x : E} {r : ℝ}
    (hu : TauCeti.SubharmonicOn u Ω) (hr : 0 < r) (hsub : closedBall x r ⊆ Ω) :
    u x ≤ ⨍ y in ball x r, u y := by
  let U : E → ℝ := fun y ↦ u (y + x)
  have hUc : ContinuousOn U (closedBall 0 r) :=
    hu.continuousOn.comp (continuous_id.add continuous_const).continuousOn fun y hy ↦
      hsub (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
        exact mem_closedBall_zero_iff.mp hy)
  have hI : IntegrableOn U (ball 0 r) :=
    (hUc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (Module.finrank ℝ E - 1) *
      ∫ θ : sphere (0 : E) 1, U (s • (θ : E)) ∂(volume : Measure E).toSphere) (Icc 0 r) :=
    (continuousOn_pow _).mul hUc.integral_toSphere_smul
  have hpow : IntegrableOn (fun s : ℝ ↦ s ^ (Module.finrank ℝ E - 1)) (Ioo 0 r) :=
    (continuous_pow _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hvol : 0 < (volume : Measure E).real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hvol,
    Measure.addHaar_real_ball_center, TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add,
    TauCeti.setIntegral_ball_zero_eq_integral_Ioo hI,
    ← TauCeti.integral_Ioo_pow_mul_toSphere_real_univ, mul_assoc, ← integral_mul_const]
  refine setIntegral_mono_on (hpow.mul_const _)
    ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
    measurableSet_Ioo fun s hs ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs.1.le _)
  have hsr := (closedBall_subset_closedBall (x := x) hs.2.le).trans hsub
  exact subharmonic_mul_le_integral_toSphere hs.1
    (hu.mono (ball_subset_closedBall.trans hsr)) (hu.continuousOn.mono hsr)

/-- The sum of continuous subharmonic functions on an open set is subharmonic. -/
private theorem subharmonic_add {u v : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hu : TauCeti.SubharmonicOn u Ω) (hv : TauCeti.SubharmonicOn v Ω) :
    TauCeti.SubharmonicOn (u + v) Ω := by
  refine ⟨hu.continuousOn.add hv.continuousOn, fun x hx ↦ ?_⟩
  obtain ⟨ε, hε, hεΩ⟩ := nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
  exact (Filter.Eventually.mono (Ioo_mem_nhdsGT hε) fun r hr ↦ by
    have hrΩ := (closedBall_subset_closedBall (x := x) hr.2.le).trans hεΩ
    have hint {f : E → ℝ} (hf : ContinuousOn f Ω) : IntegrableOn f (ball x r) :=
      ((hf.mono hrΩ).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall
    rw [setAverage_add (hint hu.continuousOn) (hint hv.continuousOn), Pi.add_apply]
    exact add_le_add (subharmonic_le_setAverage hu hr.1 hrΩ)
      (subharmonic_le_setAverage hv hr.1 hrΩ)).frequently

/-- The lower envelope is superadditive on continuous boundary data. -/
private theorem perronSolution_add_le {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {f g : E → ℝ} (hf : ContinuousOn f (frontier Ω)) (hg : ContinuousOn g (frontier Ω))
    {x : E} (hx : x ∈ closure Ω) :
    TauCeti.perronSolution Ω f x + TauCeti.perronSolution Ω g x ≤
      TauCeti.perronSolution Ω (f + g) x := by
  have hc := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfne := TauCeti.perronFamily_nonempty (hc.image_of_continuousOn hf).isBounded.bddBelow
  have hgne := TauCeti.perronFamily_nonempty (hc.image_of_continuousOn hg).isBounded.bddBelow
  have hfg := (hc.image_of_continuousOn (hf.add hg)).isBounded.bddAbove
  rw [← le_sub_iff_add_le]
  refine TauCeti.perronSolution_le_of_forall_le hfne fun u hu ↦ ?_
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  refine TauCeti.perronSolution_le_of_forall_le hgne fun v hv ↦ ?_
  rw [le_sub_iff_add_le, add_comm]
  obtain ⟨hu₁, hu₂, hu₃⟩ := TauCeti.mem_perronFamily.mp hu
  obtain ⟨hv₁, hv₂, hv₃⟩ := TauCeti.mem_perronFamily.mp hv
  have huv : u + v ∈ TauCeti.perronFamily Ω (f + g) :=
    TauCeti.mem_perronFamily.mpr
      ⟨subharmonic_add hΩ hu₁ hv₁, hu₂.add hv₂, fun y hy ↦ add_le_add (hu₃ y hy) (hv₃ y hy)⟩
  exact TauCeti.le_perronSolution hΩ hb hfg huv hx

/-- The lower envelope respects nonnegative scaling. -/
private theorem perronSolution_nonneg_smul {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {f : E → ℝ} (hf : ContinuousOn f (frontier Ω))
    {c : ℝ} (hc : 0 ≤ c) {x : E} (hx : x ∈ closure Ω) :
    TauCeti.perronSolution Ω (c • f) x = c * TauCeti.perronSolution Ω f x := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_smul, zero_mul]
    exact (TauCeti.eqOn_closure_perronSolution_of_continuousOn hΩ hb
      (harmonicOnNhd_const (0 : ℝ)) continuousOn_const (fun _ _ ↦ rfl) hx).symm
  have hK := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hF := (hK.image_of_continuousOn hf).isBounded
  have hCF := (hK.image_of_continuousOn (hf.const_smul c)).isBounded
  have hsmul {a : ℝ} (ha : 0 ≤ a) {v g : E → ℝ} (hv : v ∈ TauCeti.perronFamily Ω g) :
      a • v ∈ TauCeti.perronFamily Ω (a • g) := by
    obtain ⟨hv₁, hv₂, hv₃⟩ := TauCeti.mem_perronFamily.mp hv
    exact TauCeti.mem_perronFamily.mpr
      ⟨hv₁.const_smul ha, hv₂.const_smul a, fun y hy ↦ mul_le_mul_of_nonneg_left (hv₃ y hy) ha⟩
  apply le_antisymm
  · refine TauCeti.perronSolution_le_of_forall_le
      (TauCeti.perronFamily_nonempty hCF.bddBelow) fun v hv ↦ ?_
    have h := hsmul (inv_nonneg.mpr hc.le) hv
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
    exact (div_le_iff₀' hc).mp (by
      simpa only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using
        TauCeti.le_perronSolution hΩ hb hF.bddAbove h hx)
  · rw [← le_div_iff₀' hc]
    refine TauCeti.perronSolution_le_of_forall_le
      (TauCeti.perronFamily_nonempty hF.bddBelow) fun v hv ↦ (le_div_iff₀' hc).mpr ?_
    exact TauCeti.le_perronSolution hΩ hb hCF.bddAbove (hsmul hc.le hv) hx

end PerronLinearity

/-- Harmonic measure represents the Perron solution by continuous boundary tests. -/
@[expose]
def RepresentsHarmonicMeasure {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (μ : Measure (frontier Ω)) : Prop :=
  ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn g (frontier Ω) →
    (∫ y : frontier Ω, g y.1 ∂μ) = TauCeti.perronSolution Ω g x

/-- Characterization of `RepresentsHarmonicMeasure`. -/
theorem representsHarmonicMeasure_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {μ : Measure (frontier Ω)} :
    RepresentsHarmonicMeasure Ω x μ ↔
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn g (frontier Ω) →
        (∫ y : frontier Ω, g y.1 ∂μ) = TauCeti.perronSolution Ω g x :=
  Iff.rfl

/-- The lower envelope only uses the values of the data on the boundary. -/
private theorem perronSolution_congr_boundary {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (he : EqOn f g (frontier Ω)) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.perronSolution Ω f x = TauCeti.perronSolution Ω g x := by
  have h : TauCeti.perronFamily Ω f = TauCeti.perronFamily Ω g := by
    ext v
    rw [TauCeti.mem_perronFamily, TauCeti.mem_perronFamily]
    exact and_congr_right (fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun y hy ↦ by
      rw [he hy])
  simp only [TauCeti.perronSolution_def, h]

/-- At a resolutive point the lower envelope is a positive linear functional on boundary data. -/
private def perronBoundaryFunctional {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    (hres : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn g (frontier Ω) →
      TauCeti.perronSolution Ω g x = upperPerronSolution Ω g x)
    (extend : C_c(frontier Ω, ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hE : ∀ (f : C_c(frontier Ω, ℝ)) (y : frontier Ω), extend f y = f y) :
    C_c(frontier Ω, ℝ) →ₚ[ℝ] ℝ := by
  have hd0 : NeZero d := ⟨by omega⟩
  have hc := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hCont (f : C_c(frontier Ω, ℝ)) : ContinuousOn (extend f) (frontier Ω) :=
    continuousOn_iff_continuous_domRestrict.mpr (f.continuous.congr fun y ↦ (hE f y).symm)
  let P (g : EuclideanSpace ℝ (Fin d) → ℝ) := TauCeti.perronSolution Ω g x
  have hneg {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (frontier Ω)) :
      P (-f) = -P f := by
    have h : P f = -P (-f) := hres f hf
    rw [h, neg_neg]
  have hadd {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (frontier Ω))
      (hg : ContinuousOn g (frontier Ω)) : P (f + g) = P f + P g := by
    have h := perronSolution_add_le hΩ hb hf.neg hg.neg (subset_closure hx)
    change P (-f) + P (-g) ≤ P (-f + -g) at h
    rw [← neg_add, hneg (hf.add hg), hneg hf, hneg hg] at h
    exact le_antisymm (by linarith) (perronSolution_add_le hΩ hb hf hg (subset_closure hx))
  have hsmul {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (frontier Ω))
      (c : ℝ) : P (c • f) = c * P f := by
    rcases le_or_gt 0 c with hc | hc
    · exact perronSolution_nonneg_smul hΩ hb hf hc (subset_closure hx)
    · have h : P (-c • f) = -c * P f :=
        perronSolution_nonneg_smul hΩ hb hf (neg_nonneg.mpr hc.le) (subset_closure hx)
      calc
        P (c • f) = P (-((-c) • f)) := by rw [← neg_smul, neg_neg]
        _ = -P ((-c) • f) := hneg (hf.const_smul (-c))
        _ = c * P f := by rw [h, neg_mul, neg_neg]
  let L : C_c(frontier Ω, ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f ↦ P (extend f)
    map_add' := fun f g ↦ by
      refine (perronSolution_congr_boundary (g := extend f + extend g) (fun y hy ↦ ?_) x).trans
        (hadd (hCont f) (hCont g))
      rw [Pi.add_apply, hE (f + g) ⟨y, hy⟩, hE f ⟨y, hy⟩, hE g ⟨y, hy⟩,
        CompactlySupportedContinuousMap.add_apply]
    map_smul' := fun c f ↦ by
      refine (perronSolution_congr_boundary (g := c • extend f) (fun y hy ↦ ?_) x).trans
        (hsmul (hCont f) c)
      rw [Pi.smul_apply, hE (c • f) ⟨y, hy⟩, hE f ⟨y, hy⟩,
        CompactlySupportedContinuousMap.smul_apply] }
  exact PositiveLinearMap.mk₀ L fun f hf ↦ by
    have hfc : ∀ y ∈ frontier Ω, (0 : ℝ) ≤ extend f y := fun y hy ↦ by
      simpa only [hE f ⟨y, hy⟩] using (show 0 ≤ f ⟨y, hy⟩ from hf ⟨y, hy⟩)
    have hmem : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) ∈
        TauCeti.perronFamily Ω (extend f) :=
      TauCeti.mem_perronFamily.mpr
        ⟨(InnerProductSpace.harmonicOnNhd_const 0).subharmonicOn, continuousOn_const, hfc⟩
    change 0 ≤ P (extend f)
    exact TauCeti.le_perronSolution hΩ hb
      (hc.image_of_continuousOn (hCont f)).isBounded.bddAbove hmem (subset_closure hx)

/-- A resolutive Perron functional is represented by a unique boundary probability measure. -/
private theorem existsUnique_harmonicMeasure_of_resolutive {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    (hres : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn g (frontier Ω) →
      TauCeti.perronSolution Ω g x = upperPerronSolution Ω g x) :
    ∃! μ : Measure (frontier Ω), IsProbabilityMeasure μ ∧ RepresentsHarmonicMeasure Ω x μ := by
  classical
  have hd0 : NeZero d := ⟨by omega⟩
  have hc : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp hc
  let extend (f : C_c(frontier Ω, ℝ)) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
    if h : y ∈ frontier Ω then f ⟨y, h⟩ else 0
  have hE (f : C_c(frontier Ω, ℝ)) (y : frontier Ω) : extend f y = f y := by
    simp [extend, y.property]
  have hCont (f : C_c(frontier Ω, ℝ)) : ContinuousOn (extend f) (frontier Ω) :=
    continuousOn_iff_continuous_domRestrict.mpr (f.continuous.congr fun y ↦ (hE f y).symm)
  let P (g : EuclideanSpace ℝ (Fin d) → ℝ) := TauCeti.perronSolution Ω g x
  let Λ := perronBoundaryFunctional hd hΩ hb hx hres extend hE
  let μ := RealRMK.rieszMeasure Λ
  have hμ (f : C_c(frontier Ω, ℝ)) : (∫ y, f y ∂μ) = P (extend f) :=
    RealRMK.integral_rieszMeasure (Λ := Λ) f
  let one : C_c(frontier Ω, ℝ) :=
    ⟨ContinuousMap.const (frontier Ω) 1, HasCompactSupport.of_compactSpace _⟩
  have hpone : P (extend one) = 1 := by
    symm
    exact TauCeti.eqOn_closure_perronSolution_of_continuousOn hΩ hb
      (InnerProductSpace.harmonicOnNhd_const 1) continuousOn_const
      (fun y hy ↦ (hE one ⟨y, hy⟩).symm) (subset_closure hx)
  have hmass : μ univ = 1 := by
    have h := (hμ one).trans hpone
    change (∫ y : frontier Ω, (1 : ℝ) ∂μ) = 1 at h
    rw [integral_const, Measure.real, smul_eq_mul, mul_one] at h
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ), h, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure μ := ⟨hmass⟩
  have hRep : RepresentsHarmonicMeasure Ω x μ := by
    apply representsHarmonicMeasure_iff.mpr
    intro g hg
    let f : C_c(frontier Ω, ℝ) :=
      ⟨⟨fun y ↦ g y, continuousOn_iff_continuous_domRestrict.mp hg⟩,
        HasCompactSupport.of_compactSpace _⟩
    exact (hμ f).trans (perronSolution_congr_boundary (fun y hy ↦ hE f ⟨y, hy⟩) x)
  refine ⟨μ, ⟨hprob, hRep⟩, ?_⟩
  intro ν hν
  have := hν.1
  have := hprob
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have h := representsHarmonicMeasure_iff.mp hν.2 (extend f) (hCont f)
  simpa only [hE] using h.trans (hμ f).symm

/-- The Perron solution on a bounded regular domain is represented by a unique boundary
probability measure at each interior point. -/
theorem existsUnique_harmonicMeasure_of_regular {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hr : ∀ y ∈ frontier Ω, IsNewtonianRegularBoundaryPoint Ω y)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ∃! μ : Measure (frontier Ω), IsProbabilityMeasure μ ∧ RepresentsHarmonicMeasure Ω x μ :=
  existsUnique_harmonicMeasure_of_resolutive hd hΩ hb hx fun _ hg ↦
    perron_resolutive_of_regular hd hΩ hb hr hg hx

/-- The harmonic-measure consequence of resolutivity, with a normalized probability measure. -/
theorem existsUnique_harmonicMeasure {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ∃! μ : Measure (frontier Ω), IsProbabilityMeasure μ ∧ RepresentsHarmonicMeasure Ω x μ :=
  existsUnique_harmonicMeasure_of_resolutive hd hΩ hb hx fun _ hg ↦
    perron_resolutive hd hΩ hb hg hx

end CKMA
