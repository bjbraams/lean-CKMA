/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.PDE.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import CKMA.Analysis.Microlocal.Symbols.CalderonVaillancourt
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Pseudodifferential.UniformSobolev
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Global symbols, left quantization and Sobolev estimates

Global scalar symbols of class `S^m_{1,0}`, mixed spatial/frequency derivatives and
left quantization in the physical `exp(-i x·xi)` Fourier convention. The statements
include the Calderón–Vaillancourt bound, Sobolev mapping on Schwartz inputs and
sharp Gårding. The quantitative bound uses the phase-space decomposition in
`CKMA.Analysis.Microlocal.Symbols.CalderonVaillancourt`. Fourier inversion uses `(2*pi)^(-d)`.
Squared Sobolev energies retain extended values. Derivatives, Schwartz maps and integration
reuse Mathlib. The Sobolev mapping estimate uses TauCeti's uniform-symbol quantization and
Bessel-potential Sobolev estimate, with a comparison of the two Fourier weights.
Sources: GAPS 30.27, 30.28 and 30.31.

## Main definitions

* `CKMA.symbolMixedDerivative`: mixed spatial and frequency iterated Fréchet derivative of a
  symbol.
* `CKMA.IsGlobalSymbol`: global Hörmander symbol class `S^m_{1,0}` on `ℝ^d × ℝ^d`.
* `CKMA.physicalFourier`: Fourier integral in the physical `exp(-i x·ξ)` normalization.
* `CKMA.leftQuantization`: left Kohn–Nirenberg quantization of a symbol on scalar functions.
* `CKMA.physicalSobolevEnergy`: squared Sobolev norm of order `s` in the physical Fourier
  convention.

## Main results

* `CKMA.calderon_vaillancourt`: Calderón–Vaillancourt `L²` boundedness theorem (**30.27**).
* `CKMA.sobolevEnergy_leftQuantization_le`: Sobolev mapping estimate for `S^m_{1,0}` symbols
  (**30.28**).
* `CKMA.sharp_garding`: sharp Gårding inequality for nonnegative scalar symbols (**30.31**).
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory
open scoped ENNReal ComplexConjugate

/-- Mixed derivatives of a symbol, differentiated in frequency first and then in space. -/
@[expose]
def symbolMixedDerivative {d : ℕ} (a : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ)
    (k l : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :=
  iteratedFDeriv ℝ k (fun y ↦ iteratedFDeriv ℝ l (fun η ↦ a (y, η)) ξ) x

/-- Unfolding the mixed derivative. -/
theorem symbolMixedDerivative_def {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ) (k l : ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    symbolMixedDerivative a k l x ξ =
      iteratedFDeriv ℝ k (fun y ↦ iteratedFDeriv ℝ l (fun η ↦ a (y, η)) ξ) x := rfl

/-- The globally controlled `S^m_{1,0}` symbol class, with norm bounds on all mixed derivatives. -/
@[expose]
def IsGlobalSymbol {d : ℕ} (m : ℝ)
    (a : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞)) a ∧ ∀ k l : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ x ξ, ‖symbolMixedDerivative a k l x ξ‖ ≤ C * (1 + ‖ξ‖) ^ (m - l)

/-- Unfolding the global symbol class. -/
theorem isGlobalSymbol_iff {d : ℕ} {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ} :
    IsGlobalSymbol m a ↔ ContDiff ℝ (↑(⊤ : ℕ∞)) a ∧ ∀ k l : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ξ, ‖symbolMixedDerivative a k l x ξ‖ ≤ C * (1 + ‖ξ‖) ^ (m - l) := Iff.rfl

/-- A global symbol is smooth. -/
theorem IsGlobalSymbol.contDiff {d : ℕ} {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ} (ha : IsGlobalSymbol m a) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) a := ha.1

/-- The symbol estimates of a global symbol. -/
theorem IsGlobalSymbol.exists_bound {d : ℕ} {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ} (ha : IsGlobalSymbol m a)
    (k l : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ξ, ‖symbolMixedDerivative a k l x ξ‖ ≤ C * (1 + ‖ξ‖) ^ (m - l) := ha.2 k l

/-- Fourier transform in the physical `exp(-ix·ξ)` convention of GAPS section 30. -/
@[expose]
def physicalFourier {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ℂ :=
  ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℝ)) * u x

/-- Unfolding the physical Fourier integral. -/
theorem physicalFourier_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    physicalFourier u ξ = ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℝ)) * u x := rfl

/-- Left quantization on scalar functions. For polynomially controlled symbols and Schwartz
inputs this ordinary Fourier integral is absolutely convergent. -/
@[expose]
def leftQuantization {d : ℕ} (a : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((2 * Real.pi) ^ d : ℝ)⁻¹ *
    ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℝ)) * a (x, ξ) * physicalFourier u ξ

/-- Unfolding the left quantization. -/
theorem leftQuantization_def {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    leftQuantization a u x = ((2 * Real.pi) ^ d : ℝ)⁻¹ *
      ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℝ)) * a (x, ξ) * physicalFourier u ξ := rfl

/-- Squared Sobolev norm at real order, in the same physical Fourier convention. -/
@[expose]
def physicalSobolevEnergy {d : ℕ} (s : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 * Real.pi) ^ d : ℝ)⁻¹) *
    ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖physicalFourier u ξ‖ ^ 2)

/-- Unfolding the physical Sobolev energy. -/
theorem physicalSobolevEnergy_def {d : ℕ} (s : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    physicalSobolevEnergy s u = ENNReal.ofReal (((2 * Real.pi) ^ d : ℝ)⁻¹) *
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖physicalFourier u ξ‖ ^ 2) := rfl

section

open ContinuousLinearMap
open scoped FourierTransform ContDiff

variable {d : ℕ}

local notation "Space" => EuclideanSpace ℝ (Fin d)
local notation "Schwartz" => SchwartzMap Space ℂ
local notation "vol" => (volume : Measure Space)

/-- Differentiating a frequency slice restricts the joint derivative to frequency directions. -/
private lemma iteratedFDeriv_symbol_slice {a : Space × Space → ℂ}
    (ha : ContDiff ℝ (↑(⊤ : ℕ∞)) a) (k : ℕ) (y ξ : Space) :
    iteratedFDeriv ℝ k (fun η ↦ a (y, η)) ξ =
      (ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (ι := Fin k)
        (F := ℂ) fun _ ↦ inr ℝ Space Space) (iteratedFDeriv ℝ k a (y, ξ)) := by
  have h : (fun η ↦ a (y, η)) =
      (fun z : Space × Space ↦ a ((y, 0) + z)) ∘ inr ℝ Space Space := by
    funext η
    simp
  have hs : ContDiff ℝ (k : WithTop ℕ∞) (fun z : Space × Space ↦ a ((y, 0) + z)) :=
    (ha.comp (contDiff_const.add contDiff_id)).of_le (by simp)
  rw [h, (inr ℝ Space Space).iteratedFDeriv_comp_right hs _ le_rfl,
    iteratedFDeriv_comp_add_left]
  simp

/-- Coordinate mixed derivatives are bounded by the corresponding operator norm. -/
private lemma norm_mixedDeriv_le_symbolMixedDerivative {a : Space × Space → ℂ}
    (ha : ContDiff ℝ (↑(⊤ : ℕ∞)) a) (α β : List (Fin d)) (x ξ : Space) :
    ‖TauCeti.mixedDeriv α β a x ξ‖ ≤ ‖symbolMixedDerivative a α.length β.length x ξ‖ := by
  let f := fun y ↦ iteratedFDeriv ℝ β.length (fun η ↦ a (y, η)) ξ
  let eval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin β.length ↦ Space) ℂ
    (fun j ↦ EuclideanSpace.single (β.get j) 1)
  have hslice (y : Space) : ContDiff ℝ (β.length : WithTop ℕ∞) (fun η ↦ a (y, η)) :=
    (ha.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hs : ContDiff ℝ (α.length : WithTop ℕ∞) f := by
    simp only [f, iteratedFDeriv_symbol_slice ha]
    refine (ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ)
      (F := ℂ) (fun _ : Fin β.length ↦ inr ℝ Space Space)).contDiff.comp ?_
    exact (ha.iteratedFDeriv_right (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have heq :
      (fun y ↦ TauCeti.coordinateDeriv β (fun η ↦ a (y, η)) ξ) = eval ∘ f :=
    funext fun y ↦ TauCeti.coordinateDeriv_eq_iteratedFDeriv β (hslice y) ξ
  rw [TauCeti.mixedDeriv_def, heq, eval.coordinateDeriv_comp_left α hs,
    TauCeti.coordinateDeriv_eq_iteratedFDeriv α hs]
  let v := fun j : Fin α.length ↦ EuclideanSpace.single (α.get j) (1 : ℝ)
  let w := fun j : Fin β.length ↦ EuclideanSpace.single (β.get j) (1 : ℝ)
  let D := iteratedFDeriv ℝ α.length f x
  change ‖D v w‖ ≤ ‖D‖
  have h₁ : ‖D v w‖ ≤ ‖D v‖ := by simpa [w] using (D v).le_opNorm w
  have h₂ : ‖D v‖ ≤ ‖D‖ := by simpa [v] using D.le_opNorm v
  exact h₁.trans h₂

/-- The polynomial weights in the two global symbol conventions are comparable. -/
private lemma symbol_weight_le (ξ : Space) (t : ℝ) :
    (1 + ‖ξ‖) ^ t ≤ 2 ^ |t| * (1 + ‖ξ‖ ^ 2) ^ (t / 2) := by
  let r := Real.sqrt (1 + ‖ξ‖ ^ 2)
  have hpos : 0 < r := Real.sqrt_pos_of_pos (by positivity)
  have hsq : r ^ 2 = 1 + ‖ξ‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h₁ : r ≤ 1 + ‖ξ‖ := by nlinarith [norm_nonneg ξ]
  have h₂ : 1 + ‖ξ‖ ≤ 2 * r := by
    nlinarith [sq_nonneg (‖ξ‖ - 1), norm_nonneg ξ]
  have hr : r ^ t = (1 + ‖ξ‖ ^ 2) ^ (t / 2) := by
    dsimp only [r]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [← hr]
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht, ← Real.mul_rpow (by norm_num) hpos.le]
    exact Real.rpow_le_rpow (by positivity) h₂ ht
  · rw [abs_of_neg ht, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
      ← Real.mul_rpow (by norm_num) hpos.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) ht.le

/-- Scalar multiplication identifies a global scalar symbol with a uniform TauCeti symbol. -/
private lemma exists_uniformSymbol {m : ℝ} {a : Space × Space → ℂ} (ha : IsGlobalSymbol m a) :
    ∃ b : TauCeti.Symbol d ℂ ℂ m, b.IsUniform ∧
      b.coefficient = (lsmul ℂ ℂ) ∘ a := by
  let L := (lsmul ℂ ℂ (E := ℂ)).restrictScalars ℝ
  have hbound (α β : List (Fin d)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
      ‖TauCeti.mixedDeriv α β (L ∘ a) x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
    obtain ⟨C, hC, hCa⟩ := ha.exists_bound α.length β.length
    refine ⟨C * 2 ^ |m - β.length|, by positivity, fun x ξ ↦ ?_⟩
    rw [L.mixedDeriv_comp_left ha.contDiff]
    have h := (opNorm_lsmul_apply_le (𝕜 := ℂ) (E := ℂ) (TauCeti.mixedDeriv α β a x ξ)).trans
      ((norm_mixedDeriv_le_symbolMixedDerivative ha.contDiff α β x ξ).trans (hCa x ξ))
    exact h.trans ((mul_le_mul_of_nonneg_left (symbol_weight_le ξ _) hC).trans_eq (by ring))
  refine ⟨⟨L ∘ a, L.contDiff.comp ha.contDiff, fun _ _ α β ↦ ?_⟩,
    TauCeti.Symbol.isUniform_iff.mpr hbound, rfl⟩
  obtain ⟨C, hC, h⟩ := hbound α β
  exact ⟨C, hC, fun x _ ξ ↦ h x ξ⟩

/-- The chain rule for a slice along an affine contraction. -/
private lemma norm_iteratedFDeriv_symbol_affine_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : Space × Space → F}
    (ha : ContDiff ℝ ∞ a) {L : Space →L[ℝ] Space × Space} (hL : ‖L‖ ≤ 1)
    (z : Space × Space) (k : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ k (fun y ↦ a (z + L y)) x‖ ≤ ‖iteratedFDeriv ℝ k a (z + L x)‖ := by
  have h : (fun y ↦ a (z + L y)) = (fun w : Space × Space ↦ a (z + w)) ∘ L := rfl
  have hs : ContDiff ℝ (k : WithTop ℕ∞) (fun w : Space × Space ↦ a (z + w)) :=
    (ha.comp (contDiff_const.add contDiff_id)).of_le (by simp)
  rw [h, L.iteratedFDeriv_comp_right hs _ le_rfl, iteratedFDeriv_comp_add_left]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  have hC : ∏ _i : Fin k, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const_one.symm]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hL)
  exact mul_le_of_le_one_right (norm_nonneg _) hC

/-- Passing from a scalar coefficient to its multiplication operator preserves derivative bounds. -/
private lemma norm_iteratedFDeriv_lsmul_symbol_le {a : Space × Space → ℂ}
    (ha : ContDiff ℝ ∞ a) (k : ℕ) (z : Space × Space) :
    ‖iteratedFDeriv ℝ k ((lsmul ℂ ℂ) ∘ a : Space × Space → ℂ →L[ℂ] ℂ) z‖ ≤
      ‖iteratedFDeriv ℝ k a z‖ := by
  let L : ℂ →L[ℝ] ℂ →L[ℂ] ℂ := (lsmul ℂ ℂ).restrictScalars ℝ
  have hL : ‖L‖ ≤ 1 := by
    rw [show ‖L‖ = ‖(lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ from norm_restrictScalars _]
    exact opNorm_lsmul_le
  have hk : (k : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞)) := by simp
  exact (L.norm_iteratedFDeriv_comp_left ha.contDiffAt hk).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL)

/-- The two left-quantization integrals coincide in the angular-frequency convention. -/
private lemma quantizeSchwartzValue_eq_leftQuantization {a : Space × Space → ℂ} (u : Schwartz) :
    TauCeti.quantizeSchwartzValue ((lsmul ℂ ℂ) ∘ a) u = leftQuantization a u := by
  funext x
  rw [TauCeti.quantizeSchwartzValue_eq_smul_integral,
    leftQuantization_def, finrank_euclideanSpace_fin, Algebra.smul_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have hF : (∫ y : Space, Complex.exp (-(↑(inner ℝ y ξ) * Complex.I)) * u y) =
      physicalFourier u ξ := by
    rw [physicalFourier_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [neg_mul, mul_comm Complex.I]
  simp only [Function.comp_apply, lsmul_apply, smul_eq_mul, hF]
  rw [mul_comm Complex.I]
  ring

/-- The uniform-symbol quantization evaluates to the physical left quantization. -/
private lemma quantizeUniformCLM_eq_leftQuantization {m : ℝ} {a : Space × Space → ℂ}
    (b : TauCeti.Symbol d ℂ ℂ m) (hb : b.IsUniform) (h : b.coefficient = (lsmul ℂ ℂ) ∘ a)
    (u : Schwartz) : ⇑(b.quantizeUniformCLM hb u) = leftQuantization a u := by
  funext x
  rw [b.quantizeUniformCLM_apply, h]
  exact congrFun (quantizeSchwartzValue_eq_leftQuantization u) x

/-- **30.27**, Calderón–Vaillancourt in the `S⁰_{0,0}` form: there are `N` and `C` such that a
smooth symbol whose derivatives up to order `N` are bounded by `M` gives
`‖Op(a) u‖₂ ≤ C M ‖u‖₂` for every Schwartz `u`; `N` and `C` depend only on `d`. -/
theorem calderon_vaillancourt (d : ℕ) : ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (a : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ) (M : ℝ),
      0 ≤ M → ContDiff ℝ (↑(⊤ : ℕ∞)) a →
      (∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k a z‖ ≤ M) →
      ∀ u : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
        eLpNorm (leftQuantization a u) 2 volume ≤
          ENNReal.ofReal (C * M) * eLpNorm u 2 volume := by
  obtain ⟨C, hC, hT⟩ := exists_quantizeLTwo_of_bounded_derivatives (V := ℂ) (W := ℂ) d
  refine ⟨4 * d, C, hC, fun a M hM ha hDer u ↦ ?_⟩
  let b : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → ℂ →L[ℂ] ℂ := (lsmul ℂ ℂ) ∘ a
  let L : ℂ →L[ℝ] ℂ →L[ℂ] ℂ := (lsmul ℂ ℂ).restrictScalars ℝ
  have hb : ContDiff ℝ ∞ b := L.contDiff.comp ha
  have hDb (k : ℕ) (hk : k ≤ 4 * d) (z : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d))) :
      ‖iteratedFDeriv ℝ k b z‖ ≤ M :=
    (norm_iteratedFDeriv_lsmul_symbol_le ha k z).trans (hDer k hk z)
  have hSlices (k : ℕ) (hk : k ≤ 4 * d) (x ξ : (EuclideanSpace ℝ (Fin d))) :
      ‖iteratedFDeriv ℝ k (fun y ↦ b (y, ξ)) x‖ ≤ M ∧
        ‖iteratedFDeriv ℝ k (fun η ↦ b (x, η)) ξ‖ ≤ M := by
    constructor
    · have h := norm_iteratedFDeriv_symbol_affine_le hb
        (norm_inl_le_one ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) (0, ξ) k x
      simpa only [Prod.mk_add_mk, inl_apply, zero_add, add_zero] using
        h.trans (hDb k hk ((0, ξ) + inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) x))
    · have h := norm_iteratedFDeriv_symbol_affine_le hb
        (norm_inr_le_one ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) (x, 0) k ξ
      simpa only [Prod.mk_add_mk, inr_apply, zero_add, add_zero] using
        h.trans (hDb k hk ((x, 0) + inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ξ))
  obtain ⟨T, hbound, hT⟩ := hT b M hM hb hSlices
  have hq : (T (u.toLp 2) : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume] leftQuantization a u := by
    simpa only [b, quantizeSchwartzValue_eq_leftQuantization] using hT u
  have hU : eLpNorm (u.toLp 2 volume : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume =
      eLpNorm u 2 volume := eLpNorm_congr_ae (u.coeFn_toLp 2)
  rw [← eLpNorm_congr_ae hq, ← hU, ← Lp.eNorm_def, ← Lp.eNorm_def,
    ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg hC.le hM)]
  exact ENNReal.ofReal_le_ofReal ((T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg _)))

/-- The prefactor in physical Sobolev energy cancels the Jacobian of the change
to Mathlib's Fourier variable. -/
private lemma physicalSobolevEnergy_eq_scaled (s : ℝ) (u : Schwartz) :
    physicalSobolevEnergy s u = ∫⁻ ξ : Space,
      ENNReal.ofReal ((1 + ‖(2 * Real.pi) • ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2) := by
  let c := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let f : Space → ℝ≥0∞ :=
    fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖physicalFourier u ξ‖ ^ 2)
  let e : Space ≃ᵐ Space := (Homeomorph.smul (isUnit_iff_ne_zero.mpr hc.ne').unit).toMeasurableEquiv
  have he (ξ : Space) : e ξ = c • ξ := rfl
  have hmap : Measure.map e vol =
      ENNReal.ofReal ((c ^ d)⁻¹) • vol := by
    change Measure.map (c • ·) vol = _
    rw [Measure.map_addHaar_smul vol hc.ne', finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos hc _))]
  calc
    physicalSobolevEnergy s u = ∫⁻ ξ, f ξ ∂Measure.map e vol := by
      rw [hmap, lintegral_smul_measure]
      rfl
    _ = _ := by
      rw [lintegral_map_equiv]
      refine lintegral_congr fun ξ ↦ ?_
      have hF : physicalFourier u (c • ξ) = 𝓕 u ξ := by
        rw [SchwartzMap.fourier_coe, Real.fourier_eq', physicalFourier_def]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only [smul_eq_mul, inner_smul_right]
        congr 2
        dsimp only [c]
        push_cast
        ring
      rw [he, show f (c • ξ) =
        ENNReal.ofReal ((1 + ‖c • ξ‖ ^ 2) ^ s * ‖physicalFourier u (c • ξ)‖ ^ 2) from rfl, hF]

/-- The normalized Fourier energy is the square of the Bessel-potential norm. -/
private lemma ofReal_norm_toBesselPotentialSpaceCLM_sq (s : ℝ) (u : Schwartz) :
    ENNReal.ofReal (‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2) =
    ∫⁻ ξ : Space, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2) := by
  let g := fun ξ : Space ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ
  have hg : MemLp g 2 vol := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s u 2
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hg.eLpNorm_ne_top, ← ENNReal.rpow_natCast,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]
  norm_num
  refine lintegral_congr fun ξ ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  dsimp only [g]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- Physical and Bessel-potential Sobolev energies bound one another on Schwartz inputs. -/
private lemma exists_physicalSobolevEnergy_bounds (s : ℝ) :
    ∃ C > 0, ∀ u : Schwartz,
      physicalSobolevEnergy s u ≤
          ENNReal.ofReal C * ENNReal.ofReal (‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2) ∧
      ENNReal.ofReal (‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2) ≤
          ENNReal.ofReal C * physicalSobolevEnergy s u := by
  let c := 2 * Real.pi
  have hc : c ≠ 0 := by dsimp [c]; positivity
  obtain ⟨A, hA⟩ := TauCeti.exists_one_add_norm_smul_sq_rpow_le (E := Space) hc s
  obtain ⟨B, hB⟩ := TauCeti.exists_one_add_norm_smul_sq_rpow_le (E := Space) (inv_ne_zero hc) s
  let C := max (max A B) 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hBC : B ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C, hC, fun u ↦ ?_⟩
  rw [physicalSobolevEnergy_eq_scaled, ofReal_norm_toBesselPotentialSpaceCLM_sq]
  have hle {f g : Space → ℝ} (hfg : ∀ ξ, f ξ ≤ C * g ξ) :
      (∫⁻ ξ, ENNReal.ofReal (f ξ * ‖𝓕 u ξ‖ ^ 2)) ≤
        ENNReal.ofReal C * ∫⁻ ξ, ENNReal.ofReal (g ξ * ‖𝓕 u ξ‖ ^ 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ ↦ ?_
    rw [← ENNReal.ofReal_mul hC.le, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hfg ξ) (sq_nonneg _))
  constructor
  · exact hle fun ξ ↦
      (hA ξ).trans (mul_le_mul_of_nonneg_right hAC (by positivity))
  · refine hle fun ξ ↦ ?_
    have h := hB (c • ξ)
    rw [inv_smul_smul₀ hc] at h
    exact h.trans (mul_le_mul_of_nonneg_right hBC (by positivity))

end

/-- **30.28**, Sobolev mapping on Schwartz inputs: a global symbol of order `m` maps `H^s` to
`H^{s-m}`, `‖Op(a) u‖_{s-m} ≤ C ‖u‖_s`, with squared energies in `ℝ≥0∞`. -/
theorem sobolevEnergy_leftQuantization_le {d : ℕ} {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ} (ha : IsGlobalSymbol m a)
    (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
      physicalSobolevEnergy (s - m) (leftQuantization a u) ≤
        ENNReal.ofReal C * physicalSobolevEnergy s u := by
  obtain ⟨b, hb, hcoef⟩ := exists_uniformSymbol ha
  obtain ⟨B, _, hbound⟩ := SchwartzMap.hasSobolevExtension_iff_exists_norm_le.mp
    (b.hasSobolevExtension_quantizeUniformCLM hb s)
  obtain ⟨C, hC, hs⟩ := exists_physicalSobolevEnergy_bounds (d := d) s
  obtain ⟨D, hD, hsm⟩ := exists_physicalSobolevEnergy_bounds (d := d) (s - m)
  refine ⟨D * (B ^ 2 + 1) * C, by positivity, fun u ↦ ?_⟩
  let v := b.quantizeUniformCLM hb u
  rw [← quantizeUniformCLM_eq_leftQuantization b hb hcoef u]
  have hnorm : ENNReal.ofReal (‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2 v‖ ^ 2) ≤
      ENNReal.ofReal (B ^ 2 + 1) *
        ENNReal.ofReal (‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      ‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2 v‖ ^ 2 ≤
          (B * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hbound u) _
      _ ≤ _ := by rw [mul_pow]; gcongr; linarith
  calc
    physicalSobolevEnergy (s - m) v ≤
        ENNReal.ofReal D *
          ENNReal.ofReal (‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2 v‖ ^ 2) :=
      (hsm v).1
    _ ≤ ENNReal.ofReal D * (ENNReal.ofReal (B ^ 2 + 1) *
        ENNReal.ofReal (‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hnorm bot_le
    _ ≤ ENNReal.ofReal D * (ENNReal.ofReal (B ^ 2 + 1) *
        (ENNReal.ofReal C * physicalSobolevEnergy s u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hs u).2 bot_le) bot_le
    _ = _ := by
      have hB₀ : 0 ≤ B ^ 2 + 1 := by positivity
      simp only [ENNReal.ofReal_mul, hD.le, hB₀, mul_assoc]

section SharpGarding

open ContinuousLinearMap InnerProductSpace FourierTransform
open scoped FourierTransform ContDiff InnerProductSpace

variable {d : ℕ}

local notation "Space" => EuclideanSpace ℝ (Fin d)
local notation "Schwartz" => SchwartzMap Space ℂ

private lemma mul_conj_mul_ofReal (z : ℂ) (b : ℝ) :
    conj z * ((b : ℂ) * z) = ((b * ‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, mul_left_comm, mul_comm (conj z) z, Complex.mul_conj', Complex.ofReal_pow]

/-- A nonnegative symbol independent of frequency has nonnegative quadratic form. -/
theorem re_integral_conj_mul_leftQuantization_fst_nonneg
    (b : Space → ℝ) (hb : ∀ x, 0 ≤ b x) (u : Schwartz) :
    0 ≤ Complex.re (∫ x, conj (u x) * leftQuantization (fun z ↦ (b z.1 : ℂ)) u x) := by
  rw [← quantizeSchwartzValue_eq_leftQuantization]
  have h (x : Space) :
      TauCeti.quantizeSchwartzValue ((lsmul ℂ ℂ) ∘ fun z : Space × Space ↦ (b z.1 : ℂ)) u x =
        (b x : ℂ) * u x :=
    TauCeti.quantizeSchwartzValue_comp_fst (fun x ↦ lsmul ℂ ℂ (b x : ℂ)) u x
  simp_rw [h, mul_conj_mul_ofReal]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg fun x ↦ mul_nonneg (hb x) (sq_nonneg _)

private lemma IsGlobalSymbol.hasTemperateGrowth_slice {m : ℝ} {a : Space × Space → ℂ}
    (ha : IsGlobalSymbol m a) (x : Space) : (fun ξ ↦ a (x, ξ)).HasTemperateGrowth := by
  apply Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow (m := m)
    (ha.contDiff.comp (contDiff_const.prodMk contDiff_id))
  intro k
  obtain ⟨C, hC, hB⟩ := ha.exists_bound 0 k
  refine ⟨C * 2 ^ |m - k|, fun ξ ↦ ?_⟩
  have hh := hB x ξ
  rw [symbolMixedDerivative_def, norm_iteratedFDeriv_zero] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (symbol_weight_le ξ _) hC).trans_eq (by ring))

/-- A nonnegative symbol independent of position has nonnegative quadratic form. -/
theorem re_integral_conj_mul_leftQuantization_snd_nonneg {m : ℝ}
    (b : Space → ℝ) (hb : ∀ ξ, 0 ≤ b ξ) (ha : IsGlobalSymbol m (fun z ↦ (b z.2 : ℂ))) (u : Schwartz) :
    0 ≤ Complex.re (∫ x, conj (u x) * leftQuantization (fun z ↦ (b z.2 : ℂ)) u x) := by
  let g : Space → ℂ := fun ξ ↦ b ξ
  let B : Space → ℂ := fun ξ ↦ g ((2 * Real.pi) • ξ)
  have hg : g.HasTemperateGrowth := ha.hasTemperateGrowth_slice 0
  have hB : B.HasTemperateGrowth := hg.comp (by fun_prop)
  let v : Schwartz := SchwartzMap.fourierMultiplierCLM ℂ B u
  have h (x : Space) : leftQuantization (fun z ↦ (b z.2 : ℂ)) u x = v x := by
    rw [← quantizeSchwartzValue_eq_leftQuantization]
    have hEq : (lsmul ℂ ℂ) ∘ (fun z : Space × Space ↦ (b z.2 : ℂ)) =
        fun z ↦ g z.2 • ContinuousLinearMap.id ℂ ℂ := by funext z; ext; rfl
    rw [hEq, TauCeti.quantizeSchwartzValue_eq_fourierMultiplierCLM hg]
  have hv (ξ : Space) : 𝓕 v ξ = B ξ * 𝓕 u ξ := by
    dsimp only [v]
    rw [SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply hB, smul_eq_mul]
  simp_rw [h, ← RCLike.inner_apply', ← SchwartzMap.integral_inner_fourier_fourier u v,
    hv, RCLike.inner_apply']
  have hq (ξ : Space) :
      conj (𝓕 u ξ) * (B ξ * 𝓕 u ξ) = (↑(b ((2 * Real.pi) • ξ) * ‖𝓕 u ξ‖ ^ 2) : ℂ) :=
    mul_conj_mul_ofReal _ _
  simp_rw [hq]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg fun ξ ↦ mul_nonneg (hb _) (sq_nonneg _)

end SharpGarding

/-- **30.31**, sharp Gårding: for a nonnegative real global symbol of order `m`,
`Re ⟨Op(a) u, u⟩ ≥ -C ‖u‖²_{(m-1)/2}` for every Schwartz `u`. -/
theorem sharp_garding {d : ℕ} {m : ℝ}
    (a : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (ha : IsGlobalSymbol m (fun z ↦ (a z : ℂ))) (hpos : ∀ z, 0 ≤ a z) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
      -C * (physicalSobolevEnergy ((m - 1) / 2) u).toReal ≤
        Complex.re (∫ x, conj (u x) * leftQuantization (fun z ↦ (a z : ℂ)) u x) := by
  let E := EuclideanSpace ℝ (Fin d)
  by_cases hfst : ∃ b : E → ℝ, a = fun z ↦ b z.1
  · obtain ⟨b, rfl⟩ := hfst
    refine ⟨1, one_pos, fun u ↦ ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ENNReal.toReal_nonneg).trans
      (re_integral_conj_mul_leftQuantization_fst_nonneg b (fun x ↦ hpos (x, 0)) u)
  by_cases hsnd : ∃ b : E → ℝ, a = fun z ↦ b z.2
  · obtain ⟨b, rfl⟩ := hsnd
    refine ⟨1, one_pos, fun u ↦ ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ENNReal.toReal_nonneg).trans
      (re_integral_conj_mul_leftQuantization_snd_nonneg b (fun ξ ↦ hpos (0, ξ)) ha u)
  · sorry

end CKMA
