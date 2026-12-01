/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Complex.Carleson.Basic
public import CKMA.Analysis.Complex.Carleson.Sequence
public import CKMA.Analysis.Complex.Hardy

public import Mathlib.LinearAlgebra.Matrix.PosDef

import CKMA.Analysis.Complex.Carleson.KernelBounds
import CKMA.Analysis.Complex.Carleson.Necessity
import CKMA.Analysis.Complex.Carleson.Sufficiency
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.Normed.Group.LocallyBounded

/-!
# Carleson measures and bounded disk interpolation

Carleson box bounds characterize embeddings of analytic Hardy classes into disk
measures. Finite separation products formulate uniform pseudohyperbolic separation.
The interpolation interfaces include Carleson's sequence criterion, positivity of
finite Nevanlinna–Pick matrices, and the finite corona theorem with uniform bounds.
Carleson interpolation follows by the Schur algorithm, the upper and lower bounds on the
Hardy kernel Gram matrices, and TauCeti's Montel selection theorem.

Sources: GAPS 42.20, 42.24, 42.26 and 42.27.

## Main definitions

* `CKMA.carlesonBox`: Carleson box on the unit disk.
* `CKMA.IsDiskCarlesonMeasure`: Carleson measure on the open unit disk.
* `CKMA.pseudohyperbolicDistance`, `CKMA.diskSeparationProduct`: pseudohyperbolic metric and
  Blaschke separation product.
* `CKMA.IsHardyInterpolatingSequence`: `H^∞` interpolating sequence in the unit disk.
* `CKMA.pickMatrix`: Nevanlinna–Pick interpolation matrix.

## Main results

* `CKMA.carleson_embedding_iff`: Carleson's theorem on `Hᵖ` embedding into `Lᵖ(μ)`.
* `CKMA.carleson_interpolation_iff`: Carleson's uniform separation criterion for `H^∞`
  interpolation.
* `CKMA.nevanlinna_pick`: Nevanlinna–Pick interpolation theorem.
* `CKMA.disk_corona`: Carleson's corona theorem on the unit disk.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory
open scoped BigOperators ENNReal ComplexConjugate ComplexOrder

/-- **42.20**: the Hardy embedding criterion for every finite positive exponent. -/
theorem carleson_embedding_iff (μ : Measure ℂ) {p : ℝ} (hp : 0 < p) :
    IsDiskCarlesonMeasure μ ↔ ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ, MemHardyClass p f →
      (∫⁻ z, (ENNReal.ofReal ‖f z‖) ^ p ∂μ) ≤ ENNReal.ofReal C * (hardyGauge p f) ^ p :=
  ⟨hardy_embedding_of_isDiskCarlesonMeasure hp, isDiskCarlesonMeasure_of_hardy_embedding hp⟩

/-- The finite Nevanlinna–Pick matrix. -/
@[expose]
def pickMatrix {n : ℕ} (z w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ (1 - w i * conj (w j)) / (1 - z i * conj (z j))

/-- The Pick matrix entries are `(1 - wᵢ w̄ⱼ) / (1 - zᵢ z̄ⱼ)`. -/
@[simp]
theorem pickMatrix_apply {n : ℕ} (z w : Fin n → ℂ) (i j : Fin n) :
    pickMatrix z w i j = (1 - w i * conj (w j)) / (1 - z i * conj (z j)) :=
  rfl

section Pick

open Complex Matrix Metric Set Function

/-- Scalar form of the disk automorphism with center a. -/
private def pickMobius (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

/-- The conjugate products in a Pick matrix denominator are strictly smaller than one. -/
private theorem pickDenominator_ne_zero {z w : ℂ} (hz : z ∈ complexUnitDisk)
    (hw : w ∈ complexUnitDisk) : 1 - z * conj w ≠ 0 := by
  rw [mul_comm]
  exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_ball_zero_iff.1 hz).le (mem_ball_zero_iff.1 hw)

/-- Möbius transformations change the two-variable defect by an explicit pair of factors. -/
private theorem one_sub_pickMobius_mul_conj {a x y : ℂ}
    (hx : 1 - conj a * x ≠ 0) (hy : 1 - conj a * y ≠ 0) :
    1 - pickMobius a x * conj (pickMobius a y) =
      (1 - a * conj a) * (1 - x * conj y) / ((1 - conj a * x) * conj (1 - conj a * y)) := by
  have hx' : 1 - x * conj a ≠ 0 := by simpa only [mul_comm x] using hx
  have hy' : 1 - a * conj y ≠ 0 := by
    simpa only [map_sub, map_one, map_mul, conj_conj] using (map_ne_zero conj).mpr hy
  simp only [pickMobius, map_div₀, map_sub, map_mul, map_one, conj_conj]
  field_simp [hx, hx', hy']
  ring

/-- A diagonal congruence preserves positive semidefiniteness. -/
private theorem posSemidef_pick_scale {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosSemidef) (d : Fin n → ℂ) :
    (of (fun i j ↦ d i * P i j * conj (d j))).PosSemidef := by
  have h := hP.mul_mul_conjTranspose_same (diagonal d)
  convert h using 1
  ext i j
  simp only [of_apply, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply]
  rfl

/-- An invertible diagonal congruence reflects positive semidefiniteness too. -/
private theorem posSemidef_pick_scale_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    {d : Fin n → ℂ} (hd : ∀ i, d i ≠ 0) :
    (of (fun i j ↦ d i * P i j * conj (d j))).PosSemidef ↔ P.PosSemidef := by
  refine ⟨fun h ↦ ?_, fun h ↦ posSemidef_pick_scale h d⟩
  convert posSemidef_pick_scale h (fun i ↦ (d i)⁻¹) using 1
  ext i j
  simp only [of_apply, map_inv₀]
  calc
    _ = ((d i)⁻¹ * d i) * P i j * (conj (d j) * (conj (d j))⁻¹) := by
      rw [inv_mul_cancel₀ (hd i), mul_inv_cancel₀ ((map_ne_zero conj).mpr (hd j)),
        one_mul, mul_one]
    _ = _ := by ring

/-- On the unit disk, the diagonal of the Pick matrix detects the norm bound on every value. -/
private theorem norm_le_one_of_pickMatrix_posSemidef {n : ℕ} {z w : Fin n → ℂ}
    (hz : ∀ i, z i ∈ complexUnitDisk) (hP : (pickMatrix z w).PosSemidef) (i : Fin n) :
    ‖w i‖ ≤ 1 := by
  have hp := Complex.nonneg_iff.1 (hP.diag_nonneg (i := i))
  have hre : (pickMatrix z w i i).re = (1 - ‖w i‖ ^ 2) / (1 - ‖z i‖ ^ 2) := by
    rw [pickMatrix_apply, Complex.mul_conj, Complex.mul_conj, normSq_eq_norm_sq,
      normSq_eq_norm_sq, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ← Complex.ofReal_div, Complex.ofReal_re]
  have hden : 0 < 1 - ‖z i‖ ^ 2 := by
    have hi := mem_ball_zero_iff.1 (hz i)
    nlinarith [norm_nonneg (z i)]
  have hn : 0 ≤ 1 - ‖w i‖ ^ 2 := by
    apply (div_le_div_iff_of_pos_right hden).1
    rw [zero_div, ← hre]
    exact hp.1
  nlinarith [norm_nonneg (w i)]

/-- A zero diagonal entry of a positive semidefinite matrix forces its column to vanish. -/
private theorem pick_col_eq_zero_of_diag_eq_zero {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosSemidef) {i : Fin n} (hi : P i i = 0) (j : Fin n) : P j i = 0 := by
  have hx : star (Pi.single i (1 : ℂ)) ⬝ᵥ P *ᵥ Pi.single i 1 = 0 := by
    rw [mulVec_single_one, Pi.star_single, star_one, single_dotProduct, one_mul, col_apply, hi]
  have hzero := hP.dotProduct_mulVec_zero_iff.1 hx
  simpa only [mulVec_single_one, col_apply, Pi.zero_apply] using congr_fun hzero j

/-- A boundary target of a positive Pick matrix forces every target to have the same value. -/
private theorem eq_of_pickMatrix_posSemidef_of_norm_eq_one {n : ℕ} {z w : Fin n → ℂ}
    (hP : (pickMatrix z w).PosSemidef) (hz : ∀ i, z i ∈ complexUnitDisk) {i : Fin n}
    (hi : ‖w i‖ = 1) (j : Fin n) : w j = w i := by
  have hw : w i * conj (w i) = 1 := by rw [mul_conj, normSq_eq_norm_sq, hi, one_pow, ofReal_one]
  have hii : pickMatrix z w i i = 0 := by simp only [pickMatrix_apply, hw, sub_self, zero_div]
  have hji := pick_col_eq_zero_of_diag_eq_zero hP hii j
  rw [pickMatrix_apply] at hji
  have hs : 1 - w j * conj (w i) = 0 :=
    (div_eq_zero_iff.1 hji).resolve_right (pickDenominator_ne_zero (hz j) (hz i))
  have hwi : w i ≠ 0 := by
    intro he
    simp [he] at hi
  exact mul_right_cancel₀ ((map_ne_zero conj).mpr hwi) ((sub_eq_zero.1 hs).symm.trans hw.symm)

/-- Constant values of norm one give the zero Pick matrix. -/
private theorem pickMatrix_eq_zero_of_constant_norm_one {n : ℕ} (z w : Fin n → ℂ) {c : ℂ}
    (hc : ‖c‖ = 1) (hw : ∀ i, w i = c) : pickMatrix z w = 0 := by
  ext i j
  rw [pickMatrix_apply, hw i, hw j, mul_conj, normSq_eq_norm_sq, hc, one_pow, ofReal_one]
  simp

/-- Normalize all nodes and targets by disk automorphisms without changing positivity. -/
private theorem pickMatrix_posSemidef_iff_pickMobius {n : ℕ} (z w : Fin n → ℂ)
    (hz : ∀ i, z i ∈ complexUnitDisk) (hw : ∀ i, w i ∈ complexUnitDisk)
    {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    (pickMatrix (pickMobius a ∘ z) (pickMobius b ∘ w)).PosSemidef ↔
      (pickMatrix z w).PosSemidef := by
  let c : ℝ := (1 - ‖b‖ ^ 2) / (1 - ‖a‖ ^ 2)
  have hc : 0 < c := div_pos (by nlinarith [norm_nonneg b]) (by nlinarith [norm_nonneg a])
  let d (i : Fin n) : ℂ := (√c : ℝ) * (1 - conj a * z i) / (1 - conj b * w i)
  have hZa (i : Fin n) : 1 - conj a * z i ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.1 (hz i)).le ha
  have hWb (i : Fin n) : 1 - conj b * w i ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.1 (hw i)).le hb
  have hd (i : Fin n) : d i ≠ 0 := div_ne_zero (mul_ne_zero
    (ofReal_ne_zero.2 (Real.sqrt_pos.2 hc).ne') (hZa i)) (hWb i)
  suffices heq : pickMatrix (pickMobius a ∘ z) (pickMobius b ∘ w) =
      of (fun i j ↦ d i * pickMatrix z w i j * conj (d j)) by
    rw [heq]
    exact posSemidef_pick_scale_iff hd
  ext i j
  simp only [pickMatrix_apply, Function.comp_apply, of_apply, d]
  rw [one_sub_pickMobius_mul_conj (hWb i) (hWb j), one_sub_pickMobius_mul_conj (hZa i) (hZa j)]
  simp only [map_div₀, map_mul, conj_ofReal]
  have ha' : 1 - a * conj a ≠ 0 := by
    rw [mul_comm a]
    exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le ha
  have hc' : (↑(√c) : ℂ) * ↑(√c) = (1 - b * conj b) / (1 - a * conj a) := by
    rw [← ofReal_mul, ← pow_two, Real.sq_sqrt hc.le, mul_conj, mul_conj,
      normSq_eq_norm_sq, normSq_eq_norm_sq]
    push_cast [c]
    rfl
  calc
    _ = ((1 - b * conj b) / (1 - a * conj a)) *
        (((1 - conj a * z i) / (1 - conj b * w i)) *
          ((1 - w i * conj (w j)) / (1 - z i * conj (z j))) *
        (conj (1 - conj a * z j) / conj (1 - conj b * w j))) := by
      field_simp [ha', hZa i, hWb i, (map_ne_zero conj).mpr (hZa j), (map_ne_zero conj).mpr (hWb j),
        pickDenominator_ne_zero (hz i) (hz j)]
    _ = _ := by
      rw [← hc']
      ring


/-- At a zero node with zero target, the last Schur complement has entries given by a
diagonally rescaled Pick matrix. -/
private theorem pickMatrix_posSemidef_iff_of_zero_last {n : ℕ} (z w : Fin (n + 1) → ℂ)
    (hz : ∀ i, z i ∈ complexUnitDisk)
    (hz0 : z (Fin.last n) = 0) (hw0 : w (Fin.last n) = 0)
    (hne : ∀ i : Fin n, z i.castSucc ≠ 0) :
    (pickMatrix z w).PosSemidef ↔
      (pickMatrix (fun i : Fin n ↦ z i.castSucc)
        (fun i : Fin n ↦ w i.castSucc / z i.castSucc)).PosSemidef := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let A := pickMatrix (fun i : Fin n ↦ z i.castSucc) (fun i : Fin n ↦ w i.castSucc)
  let B : Matrix (Fin n) (Fin 1) ℂ := of (fun _ _ ↦ 1)
  let Q := pickMatrix (fun i : Fin n ↦ z i.castSucc)
    (fun i : Fin n ↦ w i.castSucc / z i.castSucc)
  have he₁ (i : Fin n) : e (Sum.inl i) = i.castSucc := rfl
  have he₂ (i : Fin 1) : e (Sum.inr i) = Fin.last n := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  have heq : (pickMatrix z w).submatrix e e = fromBlocks A B Bᴴ 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [submatrix_apply, he₁, fromBlocks_apply₁₁, A, pickMatrix_apply]
    · simp only [submatrix_apply, he₁, he₂, fromBlocks_apply₁₂, B, of_apply, pickMatrix_apply,
        hz0, hw0, map_zero, mul_zero, sub_zero, div_one]
    · simp only [submatrix_apply, he₁, he₂, fromBlocks_apply₂₁, B, conjTranspose_apply,
        of_apply, star_one, pickMatrix_apply, hz0, hw0, zero_mul, sub_zero, div_one]
    · obtain rfl : j = i := Subsingleton.elim _ _
      simp [submatrix_apply, he₂, pickMatrix_apply, hz0, hw0]
  have hBD : B * (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ * Bᴴ =
      of (fun _ _ : Fin n ↦ (1 : ℂ)) := by
    rw [inv_one, Matrix.mul_one]
    ext i j
    simp only [B, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_one, star_one, mul_one]
  let _ : Invertible (1 : Matrix (Fin 1) (Fin 1) ℂ) := invertibleOne
  rw [← posSemidef_submatrix_equiv e, heq,
    PosDef.fromBlocks₂₂ A B (PosDef.one : PosDef (1 : Matrix (Fin 1) (Fin 1) ℂ)), hBD]
  have hQ : A - of (fun _ _ : Fin n ↦ (1 : ℂ)) =
      of (fun i j ↦ z i.castSucc * Q i j * conj (z j.castSucc)) := by
    ext i j
    simp only [Matrix.sub_apply, of_apply, A, Q, pickMatrix_apply, map_div₀]
    field_simp [pickDenominator_ne_zero (hz i.castSucc) (hz j.castSucc),
      hne i, (map_ne_zero conj).mpr (hne j)]
    ring
  rw [hQ]
  exact posSemidef_pick_scale_iff hne


/-- Finite data extend to a holomorphic function bounded by one on the disk. -/
private def BoundedDiskInterpolates {n : ℕ} (z w : Fin n → ℂ) : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f complexUnitDisk ∧
    (∀ ζ ∈ complexUnitDisk, ‖f ζ‖ ≤ 1) ∧ ∀ i, f (z i) = w i

/-- The pointwise unit bound is equivalent to the unit bound on the disk gauge. -/
private theorem diskSupGauge_le_one_iff_norm_le {f : ℂ → ℂ} :
    diskSupGauge f ≤ 1 ↔ ∀ z ∈ complexUnitDisk, ‖f z‖ ≤ 1 := by
  constructor
  · intro h z hz
    have hle : ENNReal.ofReal ‖f z‖ ≤ diskSupGauge f :=
      le_iSup_of_le z (le_iSup_of_le hz le_rfl)
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1
      (by simpa only [ENNReal.ofReal_one] using hle.trans h)
  · intro h
    exact iSup_le fun z ↦ iSup_le fun hz ↦
      (ENNReal.ofReal_le_ofReal (h z hz)).trans_eq ENNReal.ofReal_one

/-- A nonzero maximal boundary value among the interpolated data forces a constant interpolant. -/
private theorem eq_of_boundedDiskInterpolates_of_norm_eq_one {n : ℕ} {z w : Fin n → ℂ}
    (h : BoundedDiskInterpolates z w) (hz : ∀ i, z i ∈ complexUnitDisk) {i : Fin n}
    (hi : ‖w i‖ = 1) (j : Fin n) : w j = w i := by
  obtain ⟨f, hf, hb, hv⟩ := h
  have hm : IsMaxOn (‖f ·‖) complexUnitDisk (z i) := by
    intro x hx
    dsimp only
    rw [hv i, hi]
    exact hb x hx
  have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hf (hz i) hm (hz j)
  exact (hv j).symm.trans (heq.trans (hv i))

/-- The scalar disk automorphism maps the closed disk into the closed disk and is holomorphic
at every point of the closed disk. -/
private theorem pickMobius_differentiableAt_and_norm_le {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ (pickMobius a) z ∧ ‖pickMobius a z‖ ≤ 1 := by
  have hd := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz ha
  have hl := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z a
  have hZ : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hA : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hle := (sq_le_sq₀ (norm_nonneg (z - a)) (norm_nonneg (1 - conj a * z))).1
    (by linarith [mul_nonneg hZ hA] :
      ‖z - a‖ ^ 2 ≤ ‖1 - conj a * z‖ ^ 2)
  unfold pickMobius
  refine ⟨?_, ?_⟩
  · exact (differentiableAt_id.sub_const a).div
      ((differentiableAt_const (c := (1 : ℂ))).sub (differentiableAt_id.const_mul (conj a))) hd
  rw [norm_div]
  exact (div_le_one (norm_pos_iff.2 hd)).2 hle

/-- The holomorphic disk factors preserve the open disk. -/
private theorem pickMobius_mapsTo {a : ℂ} (ha : ‖a‖ < 1) :
    MapsTo (pickMobius a) complexUnitDisk complexUnitDisk :=
  TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha

/-- Disk automorphisms centered at opposite points are inverse to each other on the disk. -/
private theorem pickMobius_leftInv {a : ℂ} (ha : ‖a‖ < 1) :
    LeftInvOn (pickMobius (-a)) (pickMobius a) complexUnitDisk :=
  TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha

/-- Composition with the automorphisms on the source and target transports bounded
interpolation data. -/
private theorem BoundedDiskInterpolates.mobius {n : ℕ} {z w : Fin n → ℂ}
    (h : BoundedDiskInterpolates z w) (hz : ∀ i, z i ∈ complexUnitDisk)
    {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    BoundedDiskInterpolates (pickMobius a ∘ z) (pickMobius b ∘ w) := by
  obtain ⟨f, hd, hF, hval⟩ := h
  have hneg : ‖-a‖ < 1 := by simpa only [norm_neg] using ha
  let F := f ∘ pickMobius (-a)
  have hFd : DifferentiableOn ℂ F complexUnitDisk :=
    hd.comp (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg)
      (pickMobius_mapsTo hneg)
  have hFc (ζ : ℂ) (hζ : ζ ∈ complexUnitDisk) : ‖F ζ‖ ≤ 1 :=
    hF _ (pickMobius_mapsTo hneg hζ)
  refine ⟨pickMobius b ∘ F, fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_, fun i ↦ ?_⟩
  · have hb' := (pickMobius_differentiableAt_and_norm_le hb (hFc ζ hζ)).1
    exact hb'.comp_differentiableWithinAt ζ (hFd ζ hζ)
  · exact (pickMobius_differentiableAt_and_norm_le hb (hFc ζ hζ)).2
  simp only [Function.comp_apply, F, pickMobius_leftInv ha (hz i), hval i]

/-- Disk automorphisms preserve solvability of the bounded interpolation problem. -/
private theorem boundedDiskInterpolates_iff_pickMobius {n : ℕ} (z w : Fin n → ℂ)
    (hz : ∀ i, z i ∈ complexUnitDisk) (hw : ∀ i, w i ∈ complexUnitDisk)
    {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    BoundedDiskInterpolates (pickMobius a ∘ z) (pickMobius b ∘ w) ↔
      BoundedDiskInterpolates z w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mobius hz ha hb⟩
  have h' := h.mobius (fun i ↦ pickMobius_mapsTo ha (hz i))
    (by simpa only [norm_neg] using ha : ‖-a‖ < 1)
    (by simpa only [norm_neg] using hb : ‖-b‖ < 1)
  have hZ : pickMobius (-a) ∘ pickMobius a ∘ z = z :=
    funext fun i ↦ pickMobius_leftInv ha (hz i)
  have hW : pickMobius (-b) ∘ pickMobius b ∘ w = w :=
    funext fun i ↦ pickMobius_leftInv hb (hw i)
  simpa only [hZ, hW] using h'

/-- Division by the coordinate maps a contractive holomorphic disk function vanishing at
zero to another contractive holomorphic disk function. -/
private theorem dslope_zero_differentiableOn_and_norm_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f complexUnitDisk)
    (hb : ∀ z ∈ complexUnitDisk, ‖f z‖ ≤ 1) (h0 : f 0 = 0) :
    DifferentiableOn ℂ (dslope f 0) complexUnitDisk ∧
      ∀ z ∈ complexUnitDisk, ‖dslope f 0 z‖ ≤ 1 := by
  refine ⟨((hf.analyticOnNhd isOpen_ball).dslope 0).differentiableOn, fun z hz ↦ ?_⟩
  have hb' : MapsTo f (ball (0 : ℂ) 1) (closedBall 0 1) := fun w hw ↦
    mem_closedBall_zero_iff.mpr (hb w hw)
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [dslope_same]
    exact norm_deriv_le_one_of_mapsTo_ball hf (by rwa [h0]) one_pos
  rw [dslope_of_ne _ hz0, slope_def_field, h0, sub_zero, sub_zero, norm_div]
  exact (div_le_one (norm_pos_iff.2 hz0)).2
    (norm_le_norm_of_mapsTo_ball hf hb' h0 (mem_ball_zero_iff.1 hz))

/-- When the last node and target are zero, bounded interpolation reduces to dividing the
remaining targets by their nonzero nodes. -/
private theorem boundedDiskInterpolates_iff_of_zero_last {n : ℕ} (z w : Fin (n + 1) → ℂ)
    (hz0 : z (Fin.last n) = 0) (hw0 : w (Fin.last n) = 0)
    (hne : ∀ i : Fin n, z i.castSucc ≠ 0) :
    BoundedDiskInterpolates z w ↔
      BoundedDiskInterpolates (fun i : Fin n ↦ z i.castSucc)
        (fun i : Fin n ↦ w i.castSucc / z i.castSucc) := by
  constructor
  · rintro ⟨f, hf, hb, hval⟩
    have h0 : f 0 = 0 := (congrArg f hz0.symm).trans ((hval _).trans hw0)
    obtain ⟨hg, hgb⟩ := dslope_zero_differentiableOn_and_norm_le hf hb h0
    refine ⟨dslope f 0, hg, hgb, fun i ↦ ?_⟩
    rw [dslope_of_ne _ (hne i), slope_def_field, hval, h0, sub_zero, sub_zero]
  · rintro ⟨g, hg, hgb, hval⟩
    refine ⟨fun ζ ↦ ζ * g ζ, differentiableOn_id.mul hg, ?_, ?_⟩
    · intro ζ hζ
      simp only [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hgb ζ hζ)).trans
        (mem_ball_zero_iff.1 hζ).le
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [hz0, hw0]
    dsimp only at hval ⊢
    rw [hval j, mul_comm, div_mul_cancel₀ _ (hne j)]


/-- Normalizing the last node and target and then deleting them reduces interpolation to the
Schur complement at that node. -/
private theorem boundedDiskInterpolates_schur_step {n : ℕ} (z w : Fin (n + 1) → ℂ)
    (hz : ∀ i, z i ∈ complexUnitDisk) (hzinj : Injective z)
    (hw : ∀ i, w i ∈ complexUnitDisk)
    (ih : ∀ (x y : Fin n → ℂ), (∀ i, x i ∈ complexUnitDisk) → Injective x →
      (BoundedDiskInterpolates x y ↔ (pickMatrix x y).PosSemidef)) :
    BoundedDiskInterpolates z w ↔ (pickMatrix z w).PosSemidef := by
  let a := z (Fin.last n)
  let b := w (Fin.last n)
  let x := pickMobius a ∘ z
  let y := pickMobius b ∘ w
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.1 (hz _)
  have hb : ‖b‖ < 1 := mem_ball_zero_iff.1 (hw _)
  have hx (i : Fin (n + 1)) : x i ∈ complexUnitDisk := pickMobius_mapsTo ha (hz i)
  have hxinj : Injective x :=
    fun i j h ↦ hzinj ((pickMobius_leftInv ha).injOn (hz i) (hz j) h)
  have hx0 : x (Fin.last n) = 0 := by simp [x, a, pickMobius]
  have hy0 : y (Fin.last n) = 0 := by simp [y, b, pickMobius]
  have hxne (i : Fin n) : x i.castSucc ≠ 0 :=
    fun h ↦ Fin.castSucc_ne_last i (hxinj (h.trans hx0.symm))
  exact (boundedDiskInterpolates_iff_pickMobius z w hz hw ha hb).symm.trans
    ((boundedDiskInterpolates_iff_of_zero_last x y hx0 hy0 hxne).trans
      ((ih _ _ (fun i ↦ hx i.castSucc) (hxinj.comp (Fin.castSucc_injective n))).trans
        ((pickMatrix_posSemidef_iff_of_zero_last x y hx hx0 hy0 hxne).symm.trans
          (pickMatrix_posSemidef_iff_pickMobius z w hz hw ha hb))))

/-- Finite contractive interpolation on the disk is characterized by Pick positivity. -/
private theorem boundedDiskInterpolates_iff_pickMatrix_posSemidef {n : ℕ} (z w : Fin n → ℂ)
    (hz : ∀ i, z i ∈ complexUnitDisk) (hinj : Injective z) :
    BoundedDiskInterpolates z w ↔ (pickMatrix z w).PosSemidef := by
  induction n with
  | zero =>
    have hzero : pickMatrix z w = 0 := by
      ext i
      exact Fin.elim0 i
    exact ⟨fun _ ↦ hzero ▸ Matrix.PosSemidef.zero, fun _ ↦
      ⟨fun _ ↦ 0, differentiableOn_const 0, fun _ _ ↦ by simp, fun i ↦ Fin.elim0 i⟩⟩
  | succ n ih =>
    by_cases hw : ∀ i, ‖w i‖ < 1
    · exact boundedDiskInterpolates_schur_step z w hz hinj
        (fun i ↦ mem_ball_zero_iff.2 (hw i)) ih
    push Not at hw
    obtain ⟨i, hi⟩ := hw
    constructor
    · intro h
      have h' := h
      obtain ⟨f, _, hf, hval⟩ := h'
      have hn : ‖w i‖ = 1 := le_antisymm (hval i ▸ hf (z i) (hz i)) hi
      have heq := eq_of_boundedDiskInterpolates_of_norm_eq_one h hz hn
      rw [pickMatrix_eq_zero_of_constant_norm_one z w hn heq]
      exact Matrix.PosSemidef.zero
    intro hP
    have hn : ‖w i‖ = 1 := le_antisymm (norm_le_one_of_pickMatrix_posSemidef hz hP i) hi
    refine ⟨fun _ ↦ w i, differentiableOn_const (w i), fun _ _ ↦ hn.le, fun j ↦ ?_⟩
    exact (eq_of_pickMatrix_posSemidef_of_norm_eq_one hP hz hn j).symm

/-- **42.26**: Pick positivity characterizes contractive finite interpolation, including empty data.
  -/
theorem nevanlinna_pick {n : ℕ} (z w : Fin n → ℂ)
    (hz : ∀ i, z i ∈ complexUnitDisk) (hinj : Function.Injective z) :
    (∃ f : ℂ → ℂ, DifferentiableOn ℂ f complexUnitDisk ∧ diskSupGauge f ≤ 1 ∧
      ∀ i, f (z i) = w i) ↔ (pickMatrix z w).PosSemidef := by
  simpa only [BoundedDiskInterpolates, diskSupGauge_le_one_iff_norm_le] using
    boundedDiskInterpolates_iff_pickMatrix_posSemidef z w hz hinj

end Pick

section SequenceNecessity

open Complex Filter Function Metric Set

/-- A zero of a bounded disk function can be divided out by its disk automorphism factor
without increasing the bound. -/
private theorem exists_bounded_div_pickMobius_of_eq_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f complexUnitDisk) {C : ℝ} (hC : 0 < C)
    (hfb : ∀ z ∈ complexUnitDisk, ‖f z‖ ≤ C) {a : ℂ} (ha : a ∈ complexUnitDisk)
    (hzero : f a = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g complexUnitDisk ∧
      (∀ z ∈ complexUnitDisk, ‖g z‖ ≤ C) ∧
      ∀ z ∈ complexUnitDisk, f z = pickMobius a z * g z := by
  have ha' := mem_ball_zero_iff.1 ha
  have hn : ‖-a‖ < 1 := by simpa only [norm_neg] using ha'
  let F (z : ℂ) := (C : ℂ)⁻¹ * f (pickMobius (-a) z)
  have hFd : DifferentiableOn ℂ F complexUnitDisk :=
    (differentiableOn_const _).mul (hf.comp
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hn) (pickMobius_mapsTo hn))
  have hFb (z : ℂ) (hz : z ∈ complexUnitDisk) : ‖F z‖ ≤ 1 := by
    dsimp only [F]
    rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hC]
    exact (mul_le_mul_of_nonneg_left (hfb _ (pickMobius_mapsTo hn hz))
      (inv_nonneg.2 hC.le)).trans_eq (inv_mul_cancel₀ hC.ne')
  have hF0 : F 0 = 0 := by simp [F, pickMobius, hzero]
  obtain ⟨hd, hb⟩ := dslope_zero_differentiableOn_and_norm_le hFd hFb hF0
  let g (z : ℂ) := (C : ℂ) * dslope F 0 (pickMobius a z)
  have hgd : DifferentiableOn ℂ g complexUnitDisk :=
    (differentiableOn_const _).mul (hd.comp
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha') (pickMobius_mapsTo ha'))
  refine ⟨g, hgd, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only [g]
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hC]
    exact mul_le_of_le_one_right hC.le (hb _ (pickMobius_mapsTo ha' hz))
  have hFmul (w : ℂ) : F w = w * dslope F 0 w := by
    rcases eq_or_ne w 0 with rfl | hw
    · simp [hF0]
    rw [dslope_of_ne _ hw, slope_def_field, sub_zero, hF0, sub_zero, mul_comm,
      div_mul_cancel₀ _ hw]
  have hFval : F (pickMobius a z) = (C : ℂ)⁻¹ * f z := by
    dsimp only [F]
    rw [pickMobius_leftInv ha' hz]
  calc
    _ = (C : ℂ) * F (pickMobius a z) := by
      rw [hFval, ← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.2 hC.ne'), one_mul]
    _ = _ := by rw [hFmul]; dsimp only [g]; ring

/-- Dividing out a finite set of zeros bounds the value at a different node by the product
of their pseudohyperbolic factors. -/
private theorem norm_le_mul_prod_pseudohyperbolicDistance_of_eq_zero_on
    {a : ℕ → ℂ} (ha : ∀ j, a j ∈ complexUnitDisk) (hai : Injective a)
    {C : ℝ} (hC : 0 < C) (S : Finset ℕ) {j : ℕ} (hj : j ∉ S)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f complexUnitDisk)
    (hfb : ∀ z ∈ complexUnitDisk, ‖f z‖ ≤ C) (hzeros : ∀ i ∈ S, f (a i) = 0) :
    ‖f (a j)‖ ≤ C * ∏ i ∈ S, pseudohyperbolicDistance (a j) (a i) := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simpa only [Finset.prod_empty, mul_one] using hfb _ (ha j)
  | insert i S hi ih =>
    obtain ⟨g, hg, hgb, hfg⟩ := exists_bounded_div_pickMobius_of_eq_zero hf hC hfb
      (ha i) (hzeros i (Finset.mem_insert_self _ _))
    have hgzero (k : ℕ) (hk : k ∈ S) : g (a k) = 0 := by
      have h := (hfg (a k) (ha k)).symm.trans (hzeros k (Finset.mem_insert_of_mem hk))
      refine (mul_eq_zero.1 h).resolve_left ?_
      dsimp only [pickMobius]
      exact div_ne_zero (sub_ne_zero.2 fun he ↦ hi ((hai he) ▸ hk))
        (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.1 (ha k)).le (mem_ball_zero_iff.1 (ha i)))
    have hhj : j ∉ S := fun h ↦ hj (Finset.mem_insert_of_mem h)
    have hG := ih hhj hg hgb hgzero
    rw [hfg _ (ha j), norm_mul, Finset.prod_insert hi]
    have hn : ‖pickMobius (a i) (a j)‖ = pseudohyperbolicDistance (a j) (a i) := by
      rw [pseudohyperbolicDistance_def, pickMobius]
    rw [← hn]
    exact (mul_le_mul_of_nonneg_left hG (norm_nonneg _)).trans_eq (by ring)

/-- Uniformly bounded interpolation implies the uniform separation product bound. -/
theorem exists_uniform_separation_of_isHardyInterpolatingSequence {a : ℕ → ℂ}
    (h : IsHardyInterpolatingSequence a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, δ ≤ diskSeparationProduct a j := by
  classical
  obtain ⟨ha, hai, C, hC, hI⟩ := isHardyInterpolatingSequence_iff.1 h
  refine ⟨1 / C, one_div_pos.2 hC, fun j ↦ ?_⟩
  let b (i : ℕ) : ℂ := if i = j then 1 else 0
  have hb (i : ℕ) : ‖b i‖ ≤ 1 := by dsimp only [b]; split_ifs <;> simp
  obtain ⟨f, hf, hfb, hval⟩ := hI b hb
  have hB (z : ℂ) (hz : z ∈ complexUnitDisk) : ‖f z‖ ≤ C := by
    have hh : ENNReal.ofReal ‖f z‖ ≤ diskSupGauge f :=
      le_iSup_of_le z (le_iSup_of_le hz le_rfl)
    exact (ENNReal.ofReal_le_ofReal_iff hC.le).1 (hh.trans hfb)
  rw [diskSeparationProduct_def]
  apply le_ciInf
  intro F
  have hbound := norm_le_mul_prod_pseudohyperbolicDistance_of_eq_zero_on ha hai hC
    (F.erase j) (by simp : j ∉ F.erase j) hf hB
    (fun i hi ↦ by rw [hval]; simp [b, (Finset.mem_erase.1 hi).1])
  have hj : f (a j) = 1 := by rw [hval]; simp [b]
  rw [hj, norm_one, mul_comm] at hbound
  exact (div_le_iff₀ hC).2 hbound

end SequenceNecessity

section

open Complex Matrix
open scoped InnerProductSpace

section Gram

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Hermitian matrix of inner products has its quadratic form given by the squared
norm of the corresponding vector combination. -/
private theorem ofReal_norm_sum_smul_sq_eq_sum_inner (v : ι → H) (x : ι → ℂ) :
    (↑(‖∑ i, x i • v i‖ ^ 2) : ℂ) =
      ∑ i, ∑ j, conj (x i) * ⟪v i, v j⟫_ℂ * x j := by
  let y : H := ∑ i, x i • v i
  have hY : (↑(‖y‖ ^ 2) : ℂ) = ⟪y, y⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, ofReal_pow]
    rfl
  change (↑(‖y‖ ^ 2) : ℂ) = _
  rw [hY]
  dsimp only [y]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The normalized Pick difference for a family of vectors is positive when the size of
the interpolation values respects its upper and lower bounds. -/
theorem posSemidef_pickOfInner {A B : ℝ} (v : ι → H)
    (hupper : ∀ x : ι → ℂ, ‖∑ i, x i • v i‖ ^ 2 ≤ A * ∑ i, ‖x i‖ ^ 2)
    (hlower : ∀ x : ι → ℂ, B * ∑ i, ‖x i‖ ^ 2 ≤ ‖∑ i, x i • v i‖ ^ 2)
    (b : ι → ℂ) (hb : ∀ i, A * ‖b i‖ ^ 2 ≤ B) :
    (Matrix.of (fun i j ↦ (1 - b i * conj (b j)) * ⟪v i, v j⟫_ℂ)).PosSemidef := by
  let P := Matrix.of (fun i j ↦ (1 - b i * conj (b j)) * ⟪v i, v j⟫_ℂ)
  have hH : P.IsHermitian := by
    ext i j
    simp only [P, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      map_mul, map_sub, map_one, conj_conj, inner_conj_symm]
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  let y (i : ι) := conj (b i) * x i
  have hY : ‖∑ i, y i • v i‖ ^ 2 ≤ ‖∑ i, x i • v i‖ ^ 2 := by
    refine (hupper y).trans ((?_ : A * ∑ i, ‖y i‖ ^ 2 ≤ B * ∑ i, ‖x i‖ ^ 2).trans (hlower x))
    simp only [y, norm_mul, norm_conj, mul_pow, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)
  have hQ : star x ⬝ᵥ P *ᵥ x =
      (↑(‖∑ i, x i • v i‖ ^ 2) : ℂ) - (↑(‖∑ i, y i • v i‖ ^ 2) : ℂ) := by
    rw [ofReal_norm_sum_smul_sq_eq_sum_inner, ofReal_norm_sum_smul_sq_eq_sum_inner,
      ← Finset.sum_sub_distrib]
    simp only [dotProduct, Matrix.mulVec, P, Matrix.of_apply, Pi.star_apply,
      Finset.mul_sum, ← Finset.sum_sub_distrib, y, map_mul, conj_conj, Complex.star_def]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hQ, ← ofReal_sub]
  exact_mod_cast sub_nonneg.2 hY

end Gram

end

section SequenceInterpolation

open Complex Matrix Metric Set Function Filter MeasureTheory Topology
open scoped InnerProductSpace ComplexConjugate ComplexOrder ENNReal BigOperators

local notation "D" => complexUnitDisk

/-- Uniform sequence separation gives the same upper kernel bound for every initial segment. -/
private theorem exists_uniform_prefix_kernel_bound {a : ℕ → ℂ}
    (ha : ∀ i, a i ∈ D) (hai : Injective a) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ j, δ ≤ diskSeparationProduct a j) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (c : Fin n → ℂ),
      ‖∑ i, c i • angularTraceL2 (hardyKernel (a i))
        (differentiableOn_hardyKernel (ha i)).continuousOn‖ ^ 2 ≤ A * ∑ i, ‖c i‖ ^ 2 := by
  let C := 81 * (1 - 2 * Real.log δ) * (Real.pi + 1)
  have hδ₁ : δ ≤ 1 := by
    have H := (hsep 0).trans (diskSeparationProduct_le_prod a 0 ∅)
    simpa using H
  have hL : 0 ≤ 1 - 2 * Real.log δ := by linarith [Real.log_nonpos hδ.le hδ₁]
  obtain ⟨A, hA, hEmb⟩ := exists_hardy_embedding_constant_of_box_bound
    (by dsimp only [C]; positivity : 0 ≤ C)
  refine ⟨A, hA, fun n c ↦ ?_⟩
  let z (i : Fin n) := a i
  have hz (i : Fin n) : z i ∈ D := ha i
  exact norm_sum_smul_angularTraceL2_hardyKernel_sq_le z hz hA.le
    (fun _ hf ↦ hEmb (hardyKernelMeasure_compl_unitDisk hz)
      (hardyKernelMeasure_prefix_carlesonBox_le ha hai hδ hsep n) (by norm_num) hf) c

/-- The diagonal of positive kernel weights identifies the weighted Pick matrix with the
Pick difference of the Hardy kernel Gram matrix. -/
private theorem pickMatrix_posSemidef_of_kernel_bounds {n : ℕ} {a b : Fin n → ℂ}
    (ha : ∀ i, a i ∈ D) {A B : ℝ}
    (hupper : ∀ c : Fin n → ℂ, ‖∑ i, c i • angularTraceL2 (hardyKernel (a i))
      (differentiableOn_hardyKernel (ha i)).continuousOn‖ ^ 2 ≤ A * ∑ i, ‖c i‖ ^ 2)
    (hlower : ∀ c : Fin n → ℂ, B * ∑ i, ‖c i‖ ^ 2 ≤
      ‖∑ i, c i • angularTraceL2 (hardyKernel (a i))
        (differentiableOn_hardyKernel (ha i)).continuousOn‖ ^ 2)
    (hb : ∀ i, A * ‖b i‖ ^ 2 ≤ B) : (pickMatrix a b).PosSemidef := by
  let d (i : Fin n) : ℂ := ↑(√(hardyKernelWeight (a i)))
  have hd (i : Fin n) : d i ≠ 0 := ofReal_ne_zero.2
    (Real.sqrt_pos.2 (hardyKernelWeight_pos (ha i))).ne'
  apply (posSemidef_pick_scale_iff hd).1
  let v (i : Fin n) := angularTraceL2 (hardyKernel (a i))
    (differentiableOn_hardyKernel (ha i)).continuousOn
  convert posSemidef_pickOfInner v hupper hlower b hb using 1
  ext i j
  simp only [Matrix.of_apply, pickMatrix_apply, v, inner_angularTraceL2_hardyKernel (ha i)
    (differentiableOn_hardyKernel (ha j)), hardyKernel_def, d, conj_ofReal, div_eq_mul_inv]
  ring

/-- Initial segments of a uniformly separated sequence interpolate all data bounded by one,
with one function bound independent of the segment length. -/
private theorem exists_uniform_finite_interpolant {a : ℕ → ℂ}
    (ha : ∀ i, a i ∈ D) (hai : Injective a) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ j, δ ≤ diskSeparationProduct a j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (b : ℕ → ℂ), (∀ j, ‖b j‖ ≤ 1) →
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f D ∧ (∀ z ∈ D, ‖f z‖ ≤ C) ∧
        ∀ j < n, f (a j) = b j := by
  obtain ⟨A, hA, hU⟩ := exists_uniform_prefix_kernel_bound ha hai hδ hsep
  let C := A / δ
  have hC : 0 < C := div_pos hA hδ
  refine ⟨C, hC, fun n b hb ↦ ?_⟩
  let z (i : Fin n) := a i
  let w (i : Fin n) := b i / (C : ℂ)
  have hz (i : Fin n) : z i ∈ D := ha i
  have hW (i : Fin n) : A * ‖w i‖ ^ 2 ≤ δ ^ 2 / A := by
    have h : ‖w i‖ ≤ 1 / C := by
      dsimp only [w]
      rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hC]
      exact div_le_div_of_nonneg_right (hb i) hC.le
    calc
      _ ≤ A * (1 / C) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hA.le
      _ = _ := by dsimp only [C]; field_simp [hA.ne', hδ.ne']
  have hP := pickMatrix_posSemidef_of_kernel_bounds hz (hU n)
    (norm_sum_smul_angularTraceL2_hardyKernel_sq_ge hz hδ hA
      (le_finitePrefix_separationProduct hsep) (hU n)) hW
  obtain ⟨f, hf, hfb, hval⟩ := (nevanlinna_pick z w hz (hai.comp Fin.val_injective)).2 hP
  refine ⟨fun ζ ↦ (C : ℂ) * f ζ, (differentiableOn_const _).mul hf, fun ζ hζ ↦ ?_, ?_⟩
  · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hC]
    exact mul_le_of_le_one_right hC.le (diskSupGauge_le_one_iff_norm_le.1 hfb ζ hζ)
  intro j hj
  change (C : ℂ) * f (z ⟨j, hj⟩) = b j
  rw [hval]
  dsimp only [w, Fin.val_mk]
  exact mul_div_cancel₀ _ (ofReal_ne_zero.2 hC.ne')

/-- Montel compactness upgrades uniformly bounded finite interpolation to sequence
interpolation with the same bound. -/
private theorem isHardyInterpolatingSequence_of_uniform_finite_interpolation {a : ℕ → ℂ}
    (ha : ∀ i, a i ∈ D) (hai : Injective a) {C : ℝ} (hC : 0 < C)
    (hinterp : ∀ (n : ℕ) (b : ℕ → ℂ), (∀ j, ‖b j‖ ≤ 1) →
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f D ∧ (∀ z ∈ D, ‖f z‖ ≤ C) ∧
        ∀ j < n, f (a j) = b j) :
    IsHardyInterpolatingSequence a := by
  rw [isHardyInterpolatingSequence_iff]
  refine ⟨ha, hai, C, hC, fun b hb ↦ ?_⟩
  choose f hf hbound hval using fun n ↦ hinterp n b hb
  have hloc : TauCeti.IsLocallyBoundedOn f D :=
    TauCeti.isLocallyBoundedOn_def.2 fun K hK _ ↦ ⟨C, fun n z hz ↦ hbound n z (hK hz)⟩
  obtain ⟨φ, g, hφ, hg, ht⟩ := TauCeti.montel isOpen_ball hf hloc
  refine ⟨g, hg, ?_, ?_⟩
  · rw [diskSupGauge_def]
    refine iSup_le fun z ↦ iSup_le fun hz ↦ ENNReal.ofReal_le_ofReal ?_
    exact le_of_tendsto ((ht.tendsto_at hz).norm)
      (Eventually.of_forall fun n ↦ hbound (φ n) z hz)
  intro j
  have he : (fun n ↦ f (φ n) (a j)) =ᶠ[atTop] fun _ ↦ b j := by
    filter_upwards [eventually_gt_atTop j] with n hn
    exact hval (φ n) j (hn.trans_le (hφ.id_le n))
  exact tendsto_nhds_unique ((ht.tendsto_at (ha j)).congr' he) tendsto_const_nhds

/-- Uniform pseudohyperbolic separation implies bounded analytic interpolation. -/
theorem isHardyInterpolatingSequence_of_uniform_separation {a : ℕ → ℂ}
    (ha : ∀ i, a i ∈ D) (hai : Injective a) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ j, δ ≤ diskSeparationProduct a j) :
    IsHardyInterpolatingSequence a := by
  obtain ⟨C, hC, hI⟩ := exists_uniform_finite_interpolant ha hai hδ hsep
  exact isHardyInterpolatingSequence_of_uniform_finite_interpolation ha hai hC hI

end SequenceInterpolation

/-- **42.24**: Carleson's uniform separation criterion. -/
theorem carleson_interpolation_iff (a : ℕ → ℂ) (ha : ∀ n, a n ∈ complexUnitDisk)
    (hinj : Function.Injective a) :
    IsHardyInterpolatingSequence a ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ j, δ ≤ diskSeparationProduct a j :=
  ⟨exists_uniform_separation_of_isHardyInterpolatingSequence,
    fun ⟨_, hδ, hsep⟩ ↦ isHardyInterpolatingSequence_of_uniform_separation ha hinj hδ hsep⟩

/-- **42.27**: the finite corona theorem, with a bound depending only on `n`, `δ` and `M`. For
`M ≤ 0` the hypotheses force every `f j` to vanish on the disk, so they are inconsistent. -/
theorem disk_corona (n : ℕ) {δ : ℝ} (M : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Fin n → ℂ → ℂ,
      (∀ j, DifferentiableOn ℂ (f j) complexUnitDisk) →
      (∀ j, diskSupGauge (f j) ≤ ENNReal.ofReal M) →
      (∀ z ∈ complexUnitDisk, δ ≤ ∑ j, ‖f j z‖) →
      ∃ g : Fin n → ℂ → ℂ,
        (∀ j, DifferentiableOn ℂ (g j) complexUnitDisk) ∧
        (∀ j, diskSupGauge (g j) ≤ ENNReal.ofReal C) ∧
        ∀ z ∈ complexUnitDisk, (∑ j, f j z * g j z) = 1 := by
  sorry

end CKMA
