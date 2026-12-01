/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import TauCeti.Analysis.Semigroups.Resolvent.Complex
public import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Dense generator ranges in reflexive spaces

On a reflexive space, an imaginary shift of the generator of a bounded
semigroup has dense range if it has no nonzero eigenvector. The argument
uses a separating functional and weak compactness of the Abel averages.
-/

noncomputable section

namespace CKMA

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti.Semigroups NormedSpace

public section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {M : ℝ}

/-- On a reflexive space, if an imaginary shift of the generator of a bounded semigroup
has nondense range, then that shift has a nonzero kernel. A dual functional separating
the range from a vector remains constant along its Abel averages, whose weak limit
along a subsequence is an eigenvector. -/
theorem exists_generator_eigenvector_of_not_dense_range_reflexive (hS : S.IsComplexLinear)
    (hM : S.HasGrowthBound 0 M) (hr : Function.Surjective (inclusionInDoubleDual ℂ X))
    {v : ℂ} (hv : v.re = 0)
    (hd : ¬ Dense (range fun x : (S.complexGenerator hS).domain ↦
      v • (x : X) - S.complexGenerator hS x)) :
    ∃ x : (S.complexGenerator hS).domain, (x : X) ≠ 0 ∧ S.complexGenerator hS x = v • (x : X) := by
  let A := S.complexGenerator hS
  let L : A.domain →ₗ[ℂ] X := v • A.domain.subtype - A.toFun
  let C := (LinearMap.range L).topologicalClosure
  obtain ⟨x, hx⟩ : ∃ x : X, x ∉ C := by
    by_contra! h
    apply hd
    exact h
  obtain ⟨f, hf, hfx⟩ := Submodule.exists_dual_forall_mem_eq_zero_eq_one
    (Submodule.isClosed_topologicalClosure (LinearMap.range L)) hx
  have hfA (u : A.domain) : f (v • (u : X) - A u) = 0 :=
    hf _ (Submodule.le_topologicalClosure _ ⟨u, rfl⟩)
  let ε (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1) |>.congr
      (fun n ↦ by simp [ε, Nat.cast_add])
  let z (n : ℕ) : ℂ := v + (ε n : ℂ)
  have hzre (n : ℕ) : (z n).re = ε n := by simp [z, hv]
  have hz (n : ℕ) : z n ∈ A.resolventSet :=
    S.mem_resolventSet_complexGenerator hS hM (by rw [hzre]; exact hε n)
  let y (n : ℕ) : X := (ε n : ℂ) • A.resolvent (z n) x
  have hy (n : ℕ) : ‖y n‖ ≤ M * ‖x‖ := by
    have hR : ‖A.resolvent (z n)‖ ≤ M / ε n := by
      simpa only [sub_zero, hzre] using
        S.norm_resolvent_complexGenerator_le hS hM (lambda := z n) (by rw [hzre]; exact hε n)
    calc
      ‖y n‖ = ε n * ‖A.resolvent (z n) x‖ := by
        simp only [y, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hε n)]
      _ ≤ ε n * (M / ε n * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((A.resolvent (z n)).le_of_opNorm_le hR x) (hε n).le
      _ = _ := by field_simp [(hε n).ne']
  have hfy (n : ℕ) : f (y n) = 1 := by
    let u : A.domain := ⟨A.resolvent (z n) x, LinearPMap.resolvent_mem_domain (hz n) x⟩
    have hu : z n • (u : X) - A u = x := LinearPMap.smul_sub_apply_resolvent (hz n) x
    have hy' : y n + (v • (u : X) - A u) = x := by
      rw [← hu]
      change (ε n : ℂ) • (u : X) + (v • (u : X) - A u) = (v + (ε n : ℂ)) • (u : X) - A u
      rw [add_smul]
      abel
    simpa only [map_add, hfA u, add_zero, hfx] using congrArg f hy'
  obtain ⟨_, ⟨a, -, rfl⟩, σ, hσ, hlim⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hr 0 (M * ‖x‖))
      (fun n ↦ mem_image_of_mem (toWeakSpace ℂ X) (mem_closedBall_zero_iff.mpr (hy n)))
  have heval (g : StrongDual ℂ X) : Tendsto (fun n ↦ g (y (σ n))) atTop (𝓝 (g a)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) g
  have hconst : Tendsto (fun n ↦ f (y (σ n))) atTop (𝓝 (1 : ℂ)) := by
    simpa only [hfy] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop (𝓝 1))
  have hfa : f a = 1 := tendsto_nhds_unique (heval f) hconst
  let w : ℂ := 1
  have hw : w ∈ A.resolventSet := S.mem_resolventSet_complexGenerator hS hM (by simp [w])
  let R := A.resolvent w
  let e (n : ℕ) := (ε n : ℂ) • (x - y n)
  have hId (n : ℕ) : R ((w - v) • y n) + R (e n) = y n := by
    let u : A.domain := ⟨A.resolvent (z n) x, LinearPMap.resolvent_mem_domain (hz n) x⟩
    have hu : z n • (u : X) - A u = x := LinearPMap.smul_sub_apply_resolvent (hz n) x
    have hre : w • (u : X) - A u = (w - z n) • (u : X) + x := by
      rw [← hu, sub_smul]
      abel
    have hRw : R ((w - z n) • (u : X) + x) = (u : X) := by
      rw [← hre]
      exact LinearPMap.resolvent_smul_sub_apply hw u
    rw [← map_add, show (w - v) • y n + e n =
        (ε n : ℂ) • ((w - z n) • (u : X) + x) by
      change (w - v) • ((ε n : ℂ) • (u : X)) + (ε n : ℂ) • (x - (ε n : ℂ) • (u : X)) =
        (ε n : ℂ) • ((w - (v + (ε n : ℂ))) • (u : X) + x)
      module, map_smul, hRw]
  have he₀ : Tendsto e atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n ↦ norm_nonneg _) (g := fun n ↦ ε n * (‖x‖ + M * ‖x‖))
    · intro n
      simp only [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hε n)]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_right (hy n) _)) (hε n).le
    · simpa only [zero_mul] using hε₀.mul_const (‖x‖ + M * ‖x‖)
  have haR : R ((w - v) • a) = a := by
    apply (inclusionInDoubleDualLi ℂ (E := X)).injective
    ext g
    change g (R ((w - v) • a)) = g a
    have h₁ := heval ((w - v) • (g.comp R))
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ← map_smul] at h₁
    have h₂ : Tendsto (fun n ↦ (g.comp R) (e (σ n))) atTop (𝓝 0) := by
      have h := ((g.comp R).continuous.tendsto 0).comp (he₀.comp hσ.tendsto_atTop)
      change Tendsto (fun n ↦ (g.comp R) (e (σ n))) atTop (𝓝 ((g.comp R) 0)) at h
      simpa only [map_zero] using h
    have h₃ : Tendsto (fun n ↦ g (y (σ n))) atTop (𝓝 (g (R ((w - v) • a)))) := by
      have h := h₁.add h₂
      rw [add_zero] at h
      refine h.congr fun n ↦ ?_
      simpa only [map_add, ContinuousLinearMap.comp_apply] using congrArg g (hId (σ n))
    exact tendsto_nhds_unique h₃ (heval g)
  have ha : a ∈ A.domain := haR ▸ LinearPMap.resolvent_mem_domain hw ((w - v) • a)
  have ha' : A ⟨a, ha⟩ = v • a := by
    let b : A.domain := ⟨R ((w - v) • a), LinearPMap.resolvent_mem_domain hw ((w - v) • a)⟩
    have h : w • (b : X) - A b = (w - v) • a :=
      LinearPMap.smul_sub_apply_resolvent hw ((w - v) • a)
    have hb : b = ⟨a, ha⟩ := Subtype.ext haR
    rw [hb] at h
    exact sub_right_inj.mp (by simpa only [Submodule.coe_mk, sub_smul] using h)
  refine ⟨⟨a, ha⟩, ?_, ha'⟩
  change a ≠ 0
  intro ha₀
  rw [ha₀, map_zero] at hfa
  exact zero_ne_one hfa

end

end CKMA
