/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Complex.LogOneAddNormSq
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Great Picard theorem

An essential singularity of a holomorphic function has at most one exceptional finite value.
The proof bounds holomorphic maps omitting 0 and 1 by the Ahlfors–Schwarz argument for an
explicit negatively curved conformal metric. Boundedness on arbitrarily small circles then
gives a removable singularity by the maximum modulus principle.

## Main definitions and results

* `CKMA.HasEssentialSingularityAt`: an isolated singularity without a meromorphic germ.
* `CKMA.great_picard`: infinitely many preimages of each nonexceptional value.
-/

public section

noncomputable section

namespace CKMA

open Filter Topology Set Metric Complex InnerProductSpace
open scoped Laplacian Gradient

/-- An essential isolated singularity, with the function holomorphic on its punctured disk. -/
@[expose]
def HasEssentialSingularityAt (f : ℂ → ℂ) (a : ℂ) (R : ℝ) : Prop :=
  0 < R ∧ DifferentiableOn ℂ f {z | 0 < ‖z - a‖ ∧ ‖z - a‖ < R} ∧ ¬ MeromorphicAt f a

/-- An essential singularity: holomorphy on the punctured disk and no meromorphic germ. -/
theorem hasEssentialSingularityAt_iff {f : ℂ → ℂ} {a : ℂ} {R : ℝ} :
    HasEssentialSingularityAt f a R ↔
      0 < R ∧ DifferentiableOn ℂ f {z | 0 < ‖z - a‖ ∧ ‖z - a‖ < R} ∧ ¬ MeromorphicAt f a :=
  Iff.rfl

/-! ## A conformal metric on the twice-punctured plane -/

private def picardWeightLog (t : ℝ) : ℝ :=
  Real.log (1 + Real.exp (t / 8)) - (7 / 16 : ℝ) * t

private theorem contDiff_picardWeightLog : ContDiff ℝ 2 picardWeightLog := by
  unfold picardWeightLog
  exact ((contDiff_const.add (Real.contDiff_exp.comp (contDiff_id.div_const _))).log
    (fun t ↦ (add_pos zero_lt_one (Real.exp_pos (t / 8))).ne')).sub
    (contDiff_const.mul contDiff_id)

private theorem deriv_deriv_picardWeightLog (t : ℝ) :
    deriv (deriv picardWeightLog) t = Real.exp (t / 8) / (64 * (1 + Real.exp (t / 8)) ^ 2) := by
  have ha (u : ℝ) : HasDerivAt (fun v : ℝ ↦ Real.exp (v / 8)) (Real.exp (u / 8) / 8) u := by
    simpa [div_eq_mul_inv, mul_comm] using ((hasDerivAt_id u).div_const 8).exp
  have hp (u : ℝ) : 1 + Real.exp (u / 8) ≠ 0 := (add_pos zero_lt_one (Real.exp_pos _)).ne'
  have hd : deriv picardWeightLog = fun u : ℝ ↦ Real.exp (u / 8) / (1 + Real.exp (u / 8)) / 8 -
      7 / 16 := by
    funext u
    have hh := (((ha u).const_add 1).log (hp u)).sub ((hasDerivAt_id u).const_mul (7 / 16))
    have hh' : HasDerivAt picardWeightLog
        (Real.exp (u / 8) / 8 / (1 + Real.exp (u / 8)) - 7 / 16 * 1) u := hh
    rw [hh'.deriv]
    ring
  rw [hd]
  have h := ((((ha t).div ((ha t).const_add 1) (hp t)).div_const 8).sub_const (7 / 16)).deriv
  refine h.trans ?_
  field_simp [hp t]
  ring

private def logModulusSq (f : ℂ → ℂ) (z : ℂ) : ℝ := Real.log (‖f z‖ ^ 2)

private theorem contDiffAt_logModulusSq {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hz : f z ≠ 0) : ContDiffAt ℝ 2 (logModulusSq f) z := by
  have hp : ‖f z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  exact ((hf.contDiffAt.restrict_scalars ℝ).norm_sq ℝ).log hp

private theorem laplacian_logModulusSq {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hz : f z ≠ 0) : Δ (logModulusSq f) z = 0 := by
  let q (w : ℂ) := ‖f w‖ ^ 2
  have hq : ContDiffAt ℝ 2 q z := (hf.contDiffAt.restrict_scalars ℝ).norm_sq ℝ
  have hp : q z ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  have hd : deriv Real.log = fun t : ℝ ↦ t⁻¹ := funext Real.deriv_log
  change Δ (Real.log ∘ q) z = _
  rw [ContDiffAt.laplacian_comp (Real.contDiffAt_log.mpr hp) hq, hd, deriv_inv,
    TauCeti.norm_gradient_norm_sq_sq_of_differentiableAt hf.differentiableAt,
    TauCeti.laplacian_norm_sq_of_analyticAt hf]
  dsimp only [q] at hp ⊢
  field_simp
  ring

private theorem norm_gradient_logModulusSq {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hz : f z ≠ 0) : ‖∇ (logModulusSq f) z‖ ^ 2 = 4 * ‖deriv f z‖ ^ 2 / ‖f z‖ ^ 2 := by
  let q (w : ℂ) := ‖f w‖ ^ 2
  have hq : ContDiffAt ℝ 2 q z := (hf.contDiffAt.restrict_scalars ℝ).norm_sq ℝ
  have hp : 0 < q z := pow_pos (norm_pos_iff.mpr hz) _
  have h := (hq.differentiableAt (by norm_num)).hasFDerivAt.log hp.ne'
  rw [TauCeti.norm_gradient_eq_norm_fderiv, show fderiv ℝ (logModulusSq f) z =
    (q z)⁻¹ • fderiv ℝ q z from h.fderiv, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hp.le), mul_pow, ← TauCeti.norm_gradient_eq_norm_fderiv,
    TauCeti.norm_gradient_norm_sq_sq_of_differentiableAt hf.differentiableAt]
  dsimp only [q] at hp ⊢
  field_simp

private def picardRoot (z : ℂ) : ℝ := Real.exp (Real.log (‖z‖ ^ 2) / 8)

private theorem picardRoot_pos (z : ℂ) : 0 < picardRoot z := Real.exp_pos _

private theorem picardRoot_pow_eight {z : ℂ} (hz : z ≠ 0) : picardRoot z ^ 8 = ‖z‖ ^ 2 := by
  rw [picardRoot, ← Real.exp_nat_mul]
  have h : (8 : ℝ) * (Real.log (‖z‖ ^ 2) / 8) = Real.log (‖z‖ ^ 2) := by ring
  norm_num only [Nat.cast_ofNat]
  rw [h, Real.exp_log (pow_pos (norm_pos_iff.mpr hz) 2)]

private def picardPotential (z : ℂ) : ℝ :=
  picardWeightLog (Real.log (‖z‖ ^ 2)) + picardWeightLog (Real.log (‖z - 1‖ ^ 2)) - Real.log 200

private def picardDensity (z : ℂ) : ℝ := Real.exp (picardPotential z)

private theorem picardDensity_pos (z : ℂ) : 0 < picardDensity z := Real.exp_pos _

private theorem laplacian_picardWeightLog {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hz : f z ≠ 0) :
    Δ (picardWeightLog ∘ logModulusSq f) z =
      ‖deriv f z‖ ^ 2 / (16 * picardRoot (f z) ^ 7 * (1 + picardRoot (f z)) ^ 2) := by
  rw [ContDiffAt.laplacian_comp contDiff_picardWeightLog.contDiffAt (contDiffAt_logModulusSq hf hz),
    deriv_deriv_picardWeightLog, norm_gradient_logModulusSq hf hz, laplacian_logModulusSq hf hz,
    mul_zero, add_zero]
  change picardRoot (f z) / (64 * (1 + picardRoot (f z)) ^ 2) *
    (4 * ‖deriv f z‖ ^ 2 / ‖f z‖ ^ 2) = _
  rw [← picardRoot_pow_eight hz]
  have hp := picardRoot_pos (f z)
  field_simp
  ring

private theorem picardDensity_sq (z : ℂ) :
    picardDensity z ^ 2 =
      (1 + picardRoot z) ^ 2 * (1 + picardRoot (z - 1)) ^ 2 /
        (200 ^ 2 * picardRoot z ^ 7 * picardRoot (z - 1) ^ 7) := by
  have h (w : ℂ) : (Real.exp (picardWeightLog (Real.log (‖w‖ ^ 2)))) ^ 2 =
      (1 + picardRoot w) ^ 2 / picardRoot w ^ 7 := by
    rw [picardWeightLog, Real.exp_sub]
    change (Real.exp (Real.log (1 + picardRoot w)) /
      Real.exp ((7 / 16 : ℝ) * Real.log (‖w‖ ^ 2))) ^ 2 = _
    rw [Real.exp_log (add_pos zero_lt_one (picardRoot_pos _)), div_pow, ← Real.exp_nat_mul]
    congr 2
    rw [picardRoot, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [picardDensity, picardPotential, Real.exp_sub, Real.exp_add, div_pow, mul_pow, h, h,
    Real.exp_log (by norm_num : (0 : ℝ) < 200)]
  field_simp

private theorem half_le_picardRoot_or {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    (1 / 2 : ℝ) ≤ picardRoot z ∨ (1 / 2 : ℝ) ≤ picardRoot (z - 1) := by
  by_contra! h
  have ht := norm_sub_le z (z - 1)
  have hEq : z - (z - 1) = 1 := by ring
  rw [hEq, norm_one] at ht
  have hb (w : ℂ) (hw : w ≠ 0) (h : picardRoot w < 1 / 2) : ‖w‖ < 1 / 2 := by
    have hh := pow_lt_pow_left₀ h (picardRoot_pos w).le (by norm_num : 8 ≠ 0)
    rw [picardRoot_pow_eight hw] at hh
    norm_num at hh
    nlinarith [norm_nonneg w]
  linarith [hb z h0 h.1, hb (z - 1) (sub_ne_zero.mpr h1) h.2]

private theorem picard_density_sq_le_term {a b : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hab : a ≤ b) :
    (1 + a) ^ 2 * (1 + b) ^ 2 / (200 ^ 2 * a ^ 7 * b ^ 7) ≤
      1 / (16 * a ^ 7 * (1 + a) ^ 2) := by
  have hb' : 0 < b := by linarith
  have h₁ : 16 * (1 + a) ^ 4 * (1 + b) ^ 2 ≤ 200 ^ 2 * b ^ 7 := by
    calc
      _ ≤ 16 * (1 + b) ^ 4 * (1 + b) ^ 2 := by gcongr
      _ = 16 * (1 + b) ^ 6 := by ring
      _ ≤ 16 * (3 * b) ^ 6 := by
        gcongr
        linarith
      _ = (16 * 3 ^ 6) * b ^ 6 := by ring
      _ ≤ (200 ^ 2 * b) * b ^ 6 := by
        have h : (16 * 3 ^ 6 : ℝ) ≤ 200 ^ 2 * b := by linarith
        exact mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring

  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ a ^ 7 by positivity)
  convert h using 1 <;> ring

private theorem picardDensity_sq_le_sum {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    picardDensity z ^ 2 ≤
      1 / (16 * picardRoot z ^ 7 * (1 + picardRoot z) ^ 2) +
      1 / (16 * picardRoot (z - 1) ^ 7 * (1 + picardRoot (z - 1)) ^ 2) := by
  let a := picardRoot z
  let b := picardRoot (z - 1)
  have ha : 0 < a := picardRoot_pos _
  have hb : 0 < b := picardRoot_pos _
  have h := half_le_picardRoot_or h0 h1
  rw [picardDensity_sq]
  change (1 + a) ^ 2 * (1 + b) ^ 2 / (200 ^ 2 * a ^ 7 * b ^ 7) ≤ _
  rcases le_total a b with hab | hba
  · have hb' : 1 / 2 ≤ b := h.elim (fun h ↦ h.trans hab) id
    exact (picard_density_sq_le_term ha hb' hab).trans (le_add_of_nonneg_right (by positivity))
  · have ha' : 1 / 2 ≤ a := h.elim id (fun h ↦ h.trans hba)
    have hh := picard_density_sq_le_term hb ha' hba
    rw [mul_comm ((1 + b) ^ 2), mul_right_comm (200 ^ 2 : ℝ)] at hh
    exact hh.trans (le_add_of_nonneg_left (by positivity))

private theorem contDiffAt_picardPotential {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (h0 : f z ≠ 0) (h1 : f z ≠ 1) : ContDiffAt ℝ 2 (picardPotential ∘ f) z := by
  have hm : AnalyticAt ℂ (fun w ↦ f w - 1) z := hf.sub analyticAt_const
  have hA := contDiff_picardWeightLog.contDiffAt.comp z (contDiffAt_logModulusSq hf h0)
  have hB := contDiff_picardWeightLog.contDiffAt.comp z
    (contDiffAt_logModulusSq hm (sub_ne_zero.mpr h1))
  exact (hA.add hB).sub contDiffAt_const

private theorem picard_laplacian_bound {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (h0 : f z ≠ 0) (h1 : f z ≠ 1) :
    (picardDensity (f z) * ‖deriv f z‖) ^ 2 ≤ Δ (picardPotential ∘ f) z := by
  let g (w : ℂ) := f w - 1
  have hg : AnalyticAt ℂ g z := hf.sub analyticAt_const
  have hg' : deriv g z = deriv f z := (hf.differentiableAt.hasDerivAt.sub_const 1).deriv
  have hA : ContDiffAt ℝ 2 (picardWeightLog ∘ logModulusSq f) z :=
    contDiff_picardWeightLog.contDiffAt.comp z (contDiffAt_logModulusSq hf h0)
  have hB : ContDiffAt ℝ 2 (picardWeightLog ∘ logModulusSq g) z :=
    contDiff_picardWeightLog.contDiffAt.comp z (contDiffAt_logModulusSq hg (sub_ne_zero.mpr h1))
  let A := picardWeightLog ∘ logModulusSq f
  let B := picardWeightLog ∘ logModulusSq g
  let c : ℂ → ℝ := fun _ ↦ Real.log 200
  have hc : ContDiffAt ℝ 2 c z := contDiffAt_const
  have hSum : ContDiffAt ℝ 2 (A + B) z := hA.add hB
  have hΔ : Δ (picardPotential ∘ f) z = Δ A z + Δ B z := by
    change Δ ((A + B) - c) z = _
    rw [hSum.laplacian_sub hc, show Δ c z = 0 from congrFun laplacian_const z,
      sub_zero, ContDiffAt.laplacian_add (f₁ := A) (f₂ := B) hA hB]
  rw [hΔ]
  dsimp only [A, B]
  rw [laplacian_picardWeightLog hf h0, laplacian_picardWeightLog hg (sub_ne_zero.mpr h1), hg',
    mul_pow]
  have h := mul_le_mul_of_nonneg_right (picardDensity_sq_le_sum h0 h1)
    (sq_nonneg ‖deriv f z‖)
  rw [add_mul] at h
  convert h using 1
  dsimp only [g]
  ring

private def picardDiskWeight (R : ℝ) (z : ℂ) : ℝ := R ^ 2 - ‖z‖ ^ 2

private theorem contDiffAt_log_picardDiskWeight {R : ℝ} {z : ℂ}
    (hz : 0 < picardDiskWeight R z) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log (picardDiskWeight R w)) z :=
  (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).log hz.ne'

private theorem laplacian_log_picardDiskWeight {R : ℝ} {z : ℂ}
    (hz : 0 < picardDiskWeight R z) :
    Δ (fun w : ℂ ↦ Real.log (picardDiskWeight R w)) z =
      -(4 * R ^ 2) / picardDiskWeight R z ^ 2 := by
  let q (w : ℂ) := ‖w‖ ^ 2
  let F (t : ℝ) := Real.log (R ^ 2 - t)
  have hp : R ^ 2 - q z ≠ 0 := hz.ne'
  have hF : ContDiffAt ℝ 2 F (q z) := (contDiffAt_const.sub contDiffAt_id).log hp
  have hd (t : ℝ) (ht : R ^ 2 - t ≠ 0) : HasDerivAt F (-(R ^ 2 - t)⁻¹) t := by
    have h := (((hasDerivAt_id t).const_sub (R ^ 2)).log ht)
    simpa only [F, neg_div, one_div, id_eq] using h
  have hLocal : deriv F =ᶠ[𝓝 (q z)] fun t : ℝ ↦ -(R ^ 2 - t)⁻¹ := by
    have hpos : 0 < R ^ 2 - q z := hz
    filter_upwards [(continuous_const.sub continuous_id).continuousAt.eventually
      (lt_mem_nhds hpos)] with t ht
    exact (hd t (show 0 < R ^ 2 - t from ht).ne').deriv
  have hdd : deriv (deriv F) (q z) = -(1 / (R ^ 2 - q z) ^ 2) := by
    rw [hLocal.deriv_eq]
    have h := ((((hasDerivAt_id (q z)).const_sub (R ^ 2)).inv hp).neg).deriv
    have hh : deriv (fun t : ℝ ↦ -(R ^ 2 - t)⁻¹) (q z) = -(-(-1) / (R ^ 2 - q z) ^ 2) := h
    simpa only [neg_neg] using hh
  have hq : ContDiffAt ℝ 2 q z := (contDiff_norm_sq ℝ).contDiffAt
  have hf : AnalyticAt ℂ (id : ℂ → ℂ) z := analyticAt_id
  have hId : deriv (id : ℂ → ℂ) z = 1 := (hasDerivAt_id z).deriv
  have hgrad : ‖∇ q z‖ ^ 2 = 4 * q z := by
    simpa only [q, hId, norm_one, one_pow, mul_one, id_eq] using
      TauCeti.norm_gradient_norm_sq_sq_of_differentiableAt hf.differentiableAt
  have hΔ : Δ q z = 4 := by
    simpa only [q, hId, norm_one, one_pow, mul_one, id_eq] using
      TauCeti.laplacian_norm_sq_of_analyticAt hf
  change Δ (F ∘ q) z = _
  rw [hF.laplacian_comp hq, hdd, (hd (q z) hp).deriv, hgrad, hΔ]
  change _ = -(4 * R ^ 2) / (R ^ 2 - q z) ^ 2
  field_simp
  ring

set_option maxHeartbeats 600000 in
private theorem picardDensity_mul_norm_deriv_le {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ z ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ f z)
    (h0 : ∀ z ∈ closedBall (0 : ℂ) R, f z ≠ 0)
    (h1 : ∀ z ∈ closedBall (0 : ℂ) R, f z ≠ 1) :
    ∀ z ∈ closedBall (0 : ℂ) (R / 2), picardDensity (f z) * ‖deriv f z‖ ≤ 4 / R := by
  let D := closedBall (0 : ℂ) R
  let Q := picardDiskWeight R
  let ρ (w : ℂ) := picardDensity (f w) * ‖deriv f w‖
  let W (w : ℂ) := Q w * ρ w
  have hρ (w : ℂ) : 0 ≤ ρ w := mul_nonneg (picardDensity_pos _).le (norm_nonneg _)
  have hQ (w : ℂ) (hw : w ∈ D) : 0 ≤ Q w := by
    have hn : ‖w‖ ≤ R := by simpa [D, mem_closedBall, dist_zero_right] using hw
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  have hContQ : Continuous Q :=
    continuous_const.sub ((continuous_norm : Continuous (norm : ℂ → ℝ)).pow 2)
  have hW : ContinuousOn W D := by
    intro w hw
    have hP := (contDiffAt_picardPotential (hf w hw) (h0 w hw) (h1 w hw)).continuousAt
    have hd := (hf w hw).deriv.continuousAt.norm
    have hExp : ContinuousAt (fun z ↦ picardDensity (f z)) w :=
      Real.continuous_exp.continuousAt.comp hP
    exact (hContQ.continuousAt.mul (hExp.mul hd)).continuousWithinAt
  obtain ⟨w, hw, hMax⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR.le⟩ hW
  have hMaxBound : W w ≤ 2 * R := by
    by_contra! hbig
    have hWpos : 0 < W w := (mul_pos (by norm_num) hR).trans hbig
    have hQpos : 0 < Q w := lt_of_le_of_ne (hQ w hw) fun h ↦
      hWpos.ne' (by simp [W, ← h])
    have hρpos : 0 < ρ w := lt_of_le_of_ne (hρ w) fun h ↦
      hWpos.ne' (by simp [W, ← h])
    have hderiv : deriv f w ≠ 0 := fun h ↦ hρpos.ne' (by simp [ρ, h])
    have hInterior : w ∈ ball (0 : ℂ) R := by
      have hw' : ‖w‖ ≤ R := by simpa [D, mem_closedBall, dist_zero_right] using hw
      rw [mem_ball, dist_zero_right]
      apply lt_of_le_of_ne hw'
      intro h
      simp [Q, picardDiskWeight, h] at hQpos
    let lQ (z : ℂ) := Real.log (Q z)
    let lP : ℂ → ℝ := picardPotential ∘ f
    let lD := (1 / 2 : ℝ) • logModulusSq (deriv f)
    let φ := lQ + lP + lD
    have hφEq (z : ℂ) (hzQ : 0 < Q z) (hzD : 0 < ‖deriv f z‖) : φ z = Real.log (W z) := by
      have hden := picardDensity_pos (f z)
      have hprod : 0 < ρ z := mul_pos hden hzD
      rw [show W z = Q z * ρ z from rfl, Real.log_mul hzQ.ne' hprod.ne']
      rw [show ρ z = picardDensity (f z) * ‖deriv f z‖ from rfl,
        Real.log_mul hden.ne' hzD.ne']
      dsimp only [φ, lP, lQ, lD, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        picardDensity, logModulusSq]
      rw [Real.log_exp, Real.log_pow]
      push_cast
      ring
    have hMaxφ : IsLocalMax φ w := by
      have hwQ : ∀ᶠ z in 𝓝 w, 0 < Q z :=
        hContQ.continuousAt.eventually (lt_mem_nhds hQpos)
      have hwD : ∀ᶠ z in 𝓝 w, 0 < ‖deriv f z‖ :=
        (hf w hw).deriv.continuousAt.norm.eventually (lt_mem_nhds (norm_pos_iff.mpr hderiv))
      filter_upwards [isOpen_ball.eventually_mem hInterior, hwQ, hwD] with z hz hzQ hzD
      rw [hφEq z hzQ hzD, hφEq w hQpos (norm_pos_iff.mpr hderiv)]
      exact (Real.log_le_log (mul_pos hzQ (mul_pos (picardDensity_pos _) hzD)))
        (hMax (ball_subset_closedBall hz))
    have hcQ : ContDiffAt ℝ 2 lQ w := contDiffAt_log_picardDiskWeight hQpos
    have hcP : ContDiffAt ℝ 2 lP w := contDiffAt_picardPotential (hf w hw) (h0 w hw) (h1 w hw)
    have hcD : ContDiffAt ℝ 2 (logModulusSq (deriv f)) w :=
      contDiffAt_logModulusSq (hf w hw).deriv hderiv
    have hcD' : ContDiffAt ℝ 2 lD w := hcD.const_smul (1 / 2 : ℝ)
    have hcφ : ContDiffAt ℝ 2 φ w := (hcQ.add hcP).add hcD'
    have hineq := TauCeti.laplacian_nonpos_of_isLocalMax hcφ hMaxφ
    have hcQP : ContDiffAt ℝ 2 (lQ + lP) w := hcQ.add hcP
    have hΔ : Δ φ w = -(4 * R ^ 2) / Q w ^ 2 + Δ lP w := by
      have hQ' : Δ lQ w = -(4 * R ^ 2) / Q w ^ 2 := laplacian_log_picardDiskWeight hQpos
      have hD' : Δ lD w = 0 := by
        dsimp only [lD]
        rw [laplacian_smul _ hcD, laplacian_logModulusSq (hf w hw).deriv hderiv, smul_zero]
      dsimp only [φ]
      rw [hcQP.laplacian_add hcD', hcQ.laplacian_add hcP, hQ', hD',
        add_zero]
    rw [hΔ] at hineq
    have hρsq : ρ w ^ 2 ≤ Δ lP w := picard_laplacian_bound (hf w hw) (h0 w hw) (h1 w hw)
    have hh : ρ w ^ 2 ≤ (4 * R ^ 2) / Q w ^ 2 := by
      rw [neg_div] at hineq
      linarith only [hineq, hρsq]
    have hb := (le_div_iff₀ (pow_pos hQpos 2)).mp hh
    have hb' : (W w) ^ 2 ≤ (2 * R) ^ 2 := by
      dsimp only [W]
      nlinarith
    exact not_lt_of_ge hb' (pow_lt_pow_left₀ hbig (mul_nonneg (by norm_num) hR.le) (by norm_num))
  intro z hz
  have hz' : ‖z‖ ≤ R / 2 := by simpa [mem_closedBall, dist_zero_right] using hz
  have hsub : z ∈ D := closedBall_subset_closedBall (by linarith) hz
  have hp : R ^ 2 / 2 ≤ Q z := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hz' 2
    dsimp only [Q, picardDiskWeight]
    nlinarith
  have hzBound : R ^ 2 / 2 * ρ z ≤ 2 * R :=
    (mul_le_mul_of_nonneg_right hp (hρ z)).trans ((hMax hsub).trans hMaxBound)
  have h : ρ z ≤ 2 * R / (R ^ 2 / 2) :=
    (le_div_iff₀ (by positivity)).mpr ((mul_comm (ρ z) (R ^ 2 / 2)).le.trans hzBound)
  have he : 2 * R / (R ^ 2 / 2) = 4 / R := by
    field_simp [hR.ne']
    norm_num
  exact h.trans_eq he

private theorem picardDensity_lower_on_ball {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1)
    (hz : ‖z‖ ≤ 4) : (1 / 5000 : ℝ) ≤ picardDensity z := by
  let a := picardRoot z
  let b := picardRoot (z - 1)
  have ha : 0 < a := picardRoot_pos z
  have hb : 0 < b := picardRoot_pos (z - 1)
  have hroot {w : ℂ} (hw : w ≠ 0) (hW : ‖w‖ ≤ 5) : picardRoot w ^ 7 ≤ 25 := by
    have hh := pow_le_pow_left₀ (norm_nonneg w) hW 2
    rw [← picardRoot_pow_eight hw] at hh
    rcases le_total (picardRoot w) 1 with h | h
    · exact (pow_le_one₀ (picardRoot_pos _).le h).trans (by norm_num)
    · apply (le_mul_of_one_le_right (by positivity : 0 ≤ picardRoot w ^ 7) h).trans
      rw [← pow_succ]
      norm_num at hh ⊢
      exact hh
  have hA : a ^ 7 ≤ 25 := hroot h0 (hz.trans (by norm_num))
  have hB : b ^ 7 ≤ 25 := hroot (sub_ne_zero.mpr h1)
    ((norm_sub_le z 1).trans (by rw [norm_one]; linarith))
  have hDiv : 0 < (200 : ℝ) ^ 2 * a ^ 7 * b ^ 7 := by positivity
  have hDle : (200 : ℝ) ^ 2 * a ^ 7 * b ^ 7 ≤ 5000 ^ 2 := by
    calc
      _ ≤ (200 : ℝ) ^ 2 * 25 * 25 := by gcongr
      _ = _ := by norm_num
  have hNum : 1 ≤ (1 + a) ^ 2 * (1 + b) ^ 2 := by
    calc
      (1 : ℝ) = 1 ^ 2 * 1 ^ 2 := by norm_num
      _ ≤ _ := by gcongr <;> linarith
  apply (sq_le_sq₀ (by norm_num) (picardDensity_pos z).le).mp
  rw [picardDensity_sq]
  change ((1 / 5000 : ℝ) ^ 2) ≤ (1 + a) ^ 2 * (1 + b) ^ 2 / _
  apply (le_div_iff₀ hDiv).mpr
  calc
    _ ≤ (1 / 5000 : ℝ) ^ 2 * (5000 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hDle (sq_nonneg _)
    _ = 1 := by norm_num
    _ ≤ _ := hNum

private def picardTestRadius : ℝ := 1000000

set_option maxHeartbeats 600000 in
private theorem picard_norm_le_three {f : ℂ → ℂ}
    (hf : ∀ z ∈ closedBall (0 : ℂ) picardTestRadius, AnalyticAt ℂ f z)
    (h0 : ∀ z ∈ closedBall (0 : ℂ) picardTestRadius, f z ≠ 0)
    (h1 : ∀ z ∈ closedBall (0 : ℂ) picardTestRadius, f z ≠ 1)
    (hcenter : ‖f 0‖ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ Real.pi) :
    ‖f z‖ ≤ 3 := by
  by_contra! hbig
  let g (t : ℝ) := f (t • z)
  have hBall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      t • z ∈ closedBall (0 : ℂ) (picardTestRadius / 2) := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    have hn := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
    dsimp only [picardTestRadius]
    linarith only [hn, hz, Real.pi_lt_four]
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      AnalyticAt ℂ f (t • z) :=
    hf _ (closedBall_subset_closedBall (by norm_num [picardTestRadius]) (hBall t ht))
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g (deriv f (t • z) * z) t := by
    have hv : HasDerivAt (fun s : ℝ ↦ s • z) z t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const z
    exact (hF t ht).differentiableAt.hasDerivAt.comp t hv
  have hc : ContinuousOn (fun t ↦ ‖g t‖) (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hD t ht).continuousAt.norm.continuousWithinAt
  have hg0 : ‖g 0‖ ≤ 2 := by simpa [g] using hcenter
  have hg1 : 3 < ‖g 1‖ := by simpa [g] using hbig
  let S := (Icc (0 : ℝ) 1) ∩ (fun t ↦ ‖g t‖) ⁻¹' Ici 3
  have hS : IsCompact S := by
    let B := Icc (0 : ℝ) 1
    let : CompactSpace B := isCompact_iff_compactSpace.mp isCompact_Icc
    let V : Set B := (fun t : B ↦ ‖g t.1‖) ⁻¹' Ici 3
    have hcV : IsCompact V := (isClosed_Ici.preimage hc.domRestrict).isCompact
    have he : Subtype.val '' V = S := by
      ext t
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v.2, hv⟩
      · intro ht
        exact ⟨⟨t, ht.1⟩, ht.2, rfl⟩
    rw [← he]
    exact hcV.image continuous_subtype_val
  obtain ⟨t, ht, htmin⟩ := hS.exists_isMinOn ⟨1, right_mem_Icc.mpr zero_le_one, hg1.le⟩
    continuous_id.continuousOn
  have hBound (u : ℝ) (hu : u ∈ Icc (0 : ℝ) t) : ‖g u‖ ≤ 3 := by
    by_contra! h
    have hcont : ContinuousOn (fun s ↦ ‖g s‖) (Icc (0 : ℝ) u) :=
      hc.mono (Icc_subset_Icc_right (hu.2.trans ht.1.2))
    obtain ⟨v, hv, hvg⟩ := intermediate_value_Icc hu.1 hcont
      ⟨hg0.trans (by norm_num), h.le⟩
    have hV : v ∈ S := ⟨⟨hv.1, hv.2.trans (hu.2.trans ht.1.2)⟩, hvg.ge⟩
    have hvu : v = u := le_antisymm hv.2 (hu.2.trans (htmin hV))
    exact h.ne' (hvu ▸ hvg)
  have htEq : ‖g t‖ = 3 :=
    le_antisymm (hBound t (right_mem_Icc.mpr ht.1.1)) ht.2
  have hDerivBound (s : ℝ) (hs : s ∈ Ico (0 : ℝ) t) :
      ‖deriv f (s • z) * z‖ ≤ 1 / 10 := by
    have hS1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans ht.1.2⟩
    have hsD : s • z ∈ closedBall (0 : ℂ) picardTestRadius :=
      closedBall_subset_closedBall (by norm_num [picardTestRadius]) (hBall s hS1)
    have hσ := picardDensity_lower_on_ball (h0 _ hsD) (h1 _ hsD)
      ((hBound s ⟨hs.1, hs.2.le⟩).trans (by norm_num))
    have hAd := picardDensity_mul_norm_deriv_le (by norm_num [picardTestRadius]) hf h0 h1 _
      (hBall s hS1)
    have hBd := (mul_le_mul_of_nonneg_right hσ (norm_nonneg (deriv f (s • z)))).trans hAd
    have hBd' : ‖deriv f (s • z)‖ ≤ 1 / 50 := by
      dsimp only [picardTestRadius] at hBd
      linarith
    rw [norm_mul]
    exact (mul_le_mul hBd' (hz.trans Real.pi_lt_four.le) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hdist := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs ↦ (hD s ⟨hs.1, hs.2.trans ht.1.2⟩).hasDerivWithinAt)
    hDerivBound t (right_mem_Icc.mpr ht.1.1)
  have hgap := (norm_sub_norm_le (g t) (g 0)).trans hdist
  rw [htEq] at hgap
  linarith only [hgap, hg0, ht.1.2]

/-- The Picard density has a positive uniform lower bound on each bounded disk, after
excluding the two omitted values. -/
private theorem picardDensity_lower_on_ball_radius {B : ℝ} (hB : 1 ≤ B)
    {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) (hz : ‖z‖ ≤ B) :
    (200 * (B + 1) ^ 2)⁻¹ ≤ picardDensity z := by
  let a := picardRoot z
  let b := picardRoot (z - 1)
  have ha : 0 < a := picardRoot_pos z
  have hb : 0 < b := picardRoot_pos (z - 1)
  have hroot {w : ℂ} (hw : w ≠ 0) (hW : ‖w‖ ≤ B + 1) :
      picardRoot w ^ 7 ≤ (B + 1) ^ 2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg w) hW 2
    rw [← picardRoot_pow_eight hw] at hh
    rcases le_total (picardRoot w) 1 with h | h
    · exact (pow_le_one₀ (picardRoot_pos _).le h).trans (one_le_pow₀ (by linarith))
    · exact (le_mul_of_one_le_right (by positivity : 0 ≤ picardRoot w ^ 7) h).trans
        (by simpa only [← pow_succ] using hh)
  have hA : a ^ 7 ≤ (B + 1) ^ 2 := hroot h0 (hz.trans (le_add_of_nonneg_right zero_le_one))
  have hB' : b ^ 7 ≤ (B + 1) ^ 2 := hroot (sub_ne_zero.mpr h1)
    ((norm_sub_le z 1).trans (by rw [norm_one]; linarith))
  have hDiv : 0 < (200 : ℝ) ^ 2 * a ^ 7 * b ^ 7 := by positivity
  have hDle : (200 : ℝ) ^ 2 * a ^ 7 * b ^ 7 ≤ (200 * (B + 1) ^ 2) ^ 2 := by
    calc
      _ ≤ (200 : ℝ) ^ 2 * (B + 1) ^ 2 * (B + 1) ^ 2 := by gcongr
      _ = _ := by ring
  have hNum : 1 ≤ (1 + a) ^ 2 * (1 + b) ^ 2 := by
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  have hM : 0 < 200 * (B + 1) ^ 2 := by positivity
  apply (sq_le_sq₀ (inv_nonneg.mpr hM.le) (picardDensity_pos z).le).mp
  rw [picardDensity_sq]
  change ((200 * (B + 1) ^ 2)⁻¹) ^ 2 ≤ (1 + a) ^ 2 * (1 + b) ^ 2 / _
  apply (le_div_iff₀ hDiv).mpr
  calc
    _ ≤ ((200 * (B + 1) ^ 2)⁻¹) ^ 2 * (200 * (B + 1) ^ 2) ^ 2 :=
       mul_le_mul_of_nonneg_left hDle (sq_nonneg _)
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hM.ne', one_pow]
    _ ≤ _ := hNum

/-- A continuous real function starting below a level and ending above it first reaches
that level at a point before which its values are bounded by the level. -/
private theorem exists_first_level_of_continuousOn {u : ℝ → ℝ} {M : ℝ}
    (hu : ContinuousOn u (Icc 0 1)) (h0 : u 0 ≤ M) (h1 : M ≤ u 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, u t = M ∧ ∀ s ∈ Icc (0 : ℝ) t, u s ≤ M := by
  let S := (Icc (0 : ℝ) 1) ∩ u ⁻¹' Ici M
  have hS : IsCompact S := hu.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc M
  obtain ⟨t, ht, hmin⟩ := hS.exists_isMinOn ⟨1, right_mem_Icc.2 zero_le_one, h1⟩
    continuous_id.continuousOn
  have hcont (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : u s ≤ M := by
    by_contra! h
    obtain ⟨w, hw, hwM⟩ := intermediate_value_Icc hs.1
      (hu.mono (Icc_subset_Icc_right (hs.2.trans ht.1.2))) ⟨h0, h.le⟩
    have hwS : w ∈ S := ⟨⟨hw.1, hw.2.trans (hs.2.trans ht.1.2)⟩, hwM.ge⟩
    have hws : w = s := le_antisymm hw.2 (hs.2.trans (hmin hwS))
    exact h.ne' (hws ▸ hwM)
  exact ⟨t, ht.1, le_antisymm (hcont t (right_mem_Icc.2 ht.1.1)) ht.2, hcont⟩

/-- Maps omitting zero and one on a disk with a common bound at the center remain
bounded by one more than that bound on a common smaller disk. -/
theorem exists_radius_norm_le_of_omits_zero_one {R B : ℝ} (hR : 0 < R) (hB : 1 ≤ B) :
    ∃ δ > 0, ∀ {f : ℂ → ℂ},
      (∀ z ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ f z) →
      (∀ z ∈ closedBall (0 : ℂ) R, f z ≠ 0) →
      (∀ z ∈ closedBall (0 : ℂ) R, f z ≠ 1) →
      ‖f 0‖ ≤ B → ∀ z ∈ closedBall (0 : ℂ) δ, ‖f z‖ ≤ B + 1 := by
  let C := (200 * (B + 2) ^ 2)⁻¹
  have hC : 0 < C := by dsimp [C]; positivity
  let δ := min (R / 2) (C * R / 8)
  have hδ : 0 < δ := lt_min (half_pos hR) (by positivity)
  refine ⟨δ, hδ, fun {f} hf h0 h1 hcenter z hz ↦ ?_⟩
  let g (t : ℝ) := f (t • z)
  have hz' := mem_closedBall_zero_iff.1 hz
  have hBall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      t • z ∈ closedBall (0 : ℂ) (R / 2) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hz'.trans (min_le_left _ _))
  have hBall' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • z ∈ closedBall (0 : ℂ) R :=
    closedBall_subset_closedBall (by linarith) (hBall t ht)
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (deriv f (t • z) * z) t := by
    have hv : HasDerivAt (fun s : ℝ ↦ s • z) z t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const z
    exact (hf _ (hBall' t ht)).differentiableAt.hasDerivAt.comp t hv
  have hc : ContinuousOn (fun t ↦ ‖g t‖) (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hD t ht).continuousAt.norm.continuousWithinAt
  by_contra! hbig
  have hg0 : ‖g 0‖ ≤ B := by simpa [g] using hcenter
  have hg1 : B + 1 ≤ ‖g 1‖ := by simpa [g] using hbig.le
  obtain ⟨t, ht, htEq, hbound⟩ := exists_first_level_of_continuousOn hc
    (hg0.trans (le_add_of_nonneg_right zero_le_one)) hg1
  have hDerivBound (s : ℝ) (hs : s ∈ Ico (0 : ℝ) t) : ‖deriv f (s • z) * z‖ ≤ 1 / 2 := by
    have hS1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans ht.2⟩
    have hσ := picardDensity_lower_on_ball_radius (show 1 ≤ B + 1 by linarith)
      (h0 _ (hBall' s hS1)) (h1 _ (hBall' s hS1)) (hbound s ⟨hs.1, hs.2.le⟩)
    have hρ := picardDensity_mul_norm_deriv_le hR hf h0 h1 _ (hBall s hS1)
    have hσ' : C ≤ picardDensity (f (s • z)) := by
      simpa only [C, show B + 1 + 1 = B + 2 by ring] using hσ
    have hDer : ‖deriv f (s • z)‖ ≤ 4 / R / C := (le_div_iff₀ hC).2
      ((mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right hσ' (norm_nonneg _)).trans hρ))
    rw [norm_mul]
    refine (mul_le_mul hDer (hz'.trans (min_le_right _ _)) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp [hC.ne', hR.ne']
    ring
  have hdist := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs ↦ (hD s ⟨hs.1, hs.2.trans ht.2⟩).hasDerivWithinAt)
    hDerivBound t (right_mem_Icc.2 ht.1)
  have hgap := (norm_sub_norm_le (g t) (g 0)).trans hdist
  rw [htEq] at hgap
  linarith [ht.2, hg0]

/-! ## Omitted values at an isolated singularity -/

private def picardPuncturedDisk (R : ℝ) : Set ℂ := ball (0 : ℂ) R \ {0}

private theorem isOpen_picardPuncturedDisk (R : ℝ) : IsOpen (picardPuncturedDisk R) :=
  isOpen_ball.sdiff isClosed_singleton

/-- A map omitting zero and one on a sufficiently large disk stays bounded near the
origin if its value there has norm at most two. -/
theorem norm_le_three_of_omits_zero_one {f : ℂ → ℂ}
    (hf : ∀ z ∈ closedBall (0 : ℂ) 1000000, AnalyticAt ℂ f z)
    (h0 : ∀ z ∈ closedBall (0 : ℂ) 1000000, f z ≠ 0)
    (h1 : ∀ z ∈ closedBall (0 : ℂ) 1000000, f z ≠ 1)
    (hcenter : ‖f 0‖ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖f z‖ ≤ 3 :=
  picard_norm_le_three hf h0 h1 hcenter (hz.trans (by linarith [Real.pi_gt_three]))

private theorem picard_norm_le_three_on_circle {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (picardPuncturedDisk R))
    (h0 : ∀ w ∈ picardPuncturedDisk R, f w ≠ 0)
    (h1 : ∀ w ∈ picardPuncturedDisk R, f w ≠ 1)
    {z : ℂ} (hz : z ≠ 0) (hr : ‖z‖ * Real.exp picardTestRadius < R)
    (hzf : ‖f z‖ ≤ 2) {y : ℂ} (hy : ‖y‖ = ‖z‖) : ‖f y‖ ≤ 3 := by
  let g (w : ℂ) := f (z * Complex.exp w)
  have hm (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) picardTestRadius) :
      z * Complex.exp w ∈ picardPuncturedDisk R := by
    refine ⟨?_, by simpa using mul_ne_zero hz (Complex.exp_ne_zero w)⟩
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_exp]
    have hRe : w.re ≤ picardTestRadius := (Complex.re_le_norm w).trans <|
      by simpa [mem_closedBall, dist_zero_right] using hw
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hRe) (norm_nonneg z)).trans_lt hr
  have hG (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) picardTestRadius) :
      AnalyticAt ℂ g w := by
    have hh : AnalyticAt ℂ (fun u : ℂ ↦ z * Complex.exp u) w := by fun_prop
    have ha : AnalyticAt ℂ f (z * Complex.exp w) :=
      hf.analyticOnNhd (isOpen_picardPuncturedDisk R) _ (hm w hw)
    exact ha.comp (f := fun u : ℂ ↦ z * Complex.exp u) hh
  have hw : ‖y / z‖ = 1 := by rw [norm_div, hy, div_self (norm_ne_zero_iff.mpr hz)]
  let v : ℂ := ((y / z).arg : ℂ) * Complex.I
  have hv : ‖v‖ ≤ Real.pi := by
    simpa only [v, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one] using
      Complex.abs_arg_le_pi (y / z)
  have hval : z * Complex.exp v = y := by
    have h := Complex.norm_mul_exp_arg_mul_I (y / z)
    rw [hw, Complex.ofReal_one, one_mul] at h
    change z * Complex.exp (((y / z).arg : ℂ) * Complex.I) = y
    rw [h, mul_div_left_comm, div_self hz, mul_one]
  have h := picard_norm_le_three hG (fun w hw ↦ h0 _ (hm w hw)) (fun w hw ↦ h1 _ (hm w hw))
    (by simpa [g] using hzf) hv
  simpa only [g, hval] using h

private theorem meromorphicAt_zero_of_bounded_picardDisk {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (picardPuncturedDisk r))
    {C : ℝ} (hC : ∀ z ∈ picardPuncturedDisk r, ‖f z‖ ≤ C) : MeromorphicAt f 0 := by
  let g := Function.update f 0 (limUnder (𝓝[≠] (0 : ℂ)) f)
  have hg : DifferentiableOn ℂ g (ball (0 : ℂ) r) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 hr) hf
      ⟨C, by rintro _ ⟨z, hz, rfl⟩; exact hC z hz⟩
  have hmer := (hg.analyticOnNhd isOpen_ball _ (mem_ball_self hr)).meromorphicAt
  have hEv : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
  exact hmer.congr (hEv.mono fun z hz ↦ Function.update_of_ne hz _ _)

private theorem norm_le_three_between_circles {f : ℂ → ℂ} {r s R : ℝ}
    (hs : 0 < s) (hr : r < R)
    (hf : DifferentiableOn ℂ f (picardPuncturedDisk R))
    (hInner : ∀ z : ℂ, ‖z‖ = s → ‖f z‖ ≤ 3)
    (hOuter : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ 3)
    {z : ℂ} (hzs : s < ‖z‖) (hzr : ‖z‖ < r) : ‖f z‖ ≤ 3 := by
  let A := ball (0 : ℂ) r \ closedBall 0 s
  let B := closedBall (0 : ℂ) r ∩ (ball 0 s)ᶜ
  have hA_open : IsOpen A := isOpen_ball.sdiff isClosed_closedBall
  have hB_closed : IsClosed B := isClosed_closedBall.inter isOpen_ball.isClosed_compl
  have hAB : A ⊆ B := fun w hw ↦ ⟨ball_subset_closedBall hw.1,
    fun hb ↦ hw.2 (ball_subset_closedBall hb)⟩
  have hCl : closure A ⊆ B := closure_minimal hAB hB_closed
  have hSub : B ⊆ picardPuncturedDisk R := by
    intro w hw
    have hn : ‖w‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hw.1
    have hsle : s ≤ ‖w‖ := by
      exact le_of_not_gt (fun h ↦ hw.2 (by simpa only [mem_ball, dist_zero_right] using h))
    exact ⟨by simpa only [mem_ball, dist_zero_right] using hn.trans_lt hr,
      notMem_singleton_iff.mpr (norm_pos_iff.mp (hs.trans_le hsle))⟩
  have hDiff : DiffContOnCl ℂ f A := (hf.mono (hCl.trans hSub)).diffContOnCl
  have hFront : ∀ w ∈ frontier A, ‖f w‖ ≤ 3 := by
    intro w hw
    have hB := hCl hw.1
    have hle : ‖w‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hB.1
    have hge : s ≤ ‖w‖ :=
      le_of_not_gt fun h ↦ hB.2 (by simpa only [mem_ball, dist_zero_right] using h)
    rcases eq_or_lt_of_le hle with h | h
    · exact hOuter w h
    rcases eq_or_lt_of_le hge with h' | h'
    · exact hInner w h'.symm
    have hh : w ∈ A :=
      ⟨by simpa only [mem_ball, dist_zero_right] using h,
        fun hmem ↦ (not_le_of_gt h') (by simpa only [mem_closedBall, dist_zero_right] using hmem)⟩
    exact (hw.2 (hA_open.interior_eq.symm ▸ hh)).elim
  have hz : z ∈ A :=
    ⟨by simpa only [mem_ball, dist_zero_right] using hzr,
      fun hmem ↦ (not_le_of_gt hzs) (by simpa only [mem_closedBall, dist_zero_right] using hmem)⟩
  exact Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset (sdiff_subset : A ⊆ _)) hDiff hFront (subset_closure hz)

private theorem meromorphicAt_zero_of_omitting_zero_one {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (picardPuncturedDisk R))
    (h0 : ∀ z ∈ picardPuncturedDisk R, f z ≠ 0)
    (h1 : ∀ z ∈ picardPuncturedDisk R, f z ≠ 1) : MeromorphicAt f 0 := by
  by_contra hmer
  have hsmall (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      ∃ z ∈ picardPuncturedDisk r, ‖f z‖ ≤ 2 := by
    by_contra hn
    have hlarge (z : ℂ) (hz : z ∈ picardPuncturedDisk r) : 2 < ‖f z‖ :=
      lt_of_not_ge fun h ↦ hn ⟨z, hz, h⟩
    have hsub : picardPuncturedDisk r ⊆ picardPuncturedDisk R :=
      fun z hz ↦ ⟨ball_subset_ball hrR hz.1, hz.2⟩
    have hi : DifferentiableOn ℂ (fun z ↦ (f z)⁻¹) (picardPuncturedDisk r) :=
      (hf.mono hsub).inv fun z hz ↦ h0 z (hsub hz)
    have hmi := meromorphicAt_zero_of_bounded_picardDisk hr hi (C := 1) fun z hz ↦ by
      rw [norm_inv]
      have h := inv_anti₀ zero_lt_one (show 1 ≤ ‖f z‖ by linarith [hlarge z hz])
      simpa only [inv_one] using h
    exact hmer (by simpa only [Pi.inv_def, inv_inv] using hmi.inv)
  have hcircles (t : ℝ) (ht : 0 < t) (htR : t ≤ R) :
      ∃ r : ℝ, 0 < r ∧ r < t ∧ ∀ y : ℂ, ‖y‖ = r → ‖f y‖ ≤ 3 := by
    let e := Real.exp picardTestRadius
    let δ := min t (R / (e + 1))
    have hδ : 0 < δ := lt_min ht (div_pos hR (add_pos (Real.exp_pos _) zero_lt_one))
    obtain ⟨z, hz, hz2⟩ := hsmall δ hδ ((min_le_left _ _).trans htR)
    have hNorm : ‖z‖ < δ := by simpa only [mem_ball, dist_zero_right] using hz.1
    have hne : z ≠ 0 := notMem_singleton_iff.mp hz.2
    have hProd : ‖z‖ * e < R := by
      have h := (lt_div_iff₀ (by exact add_pos (Real.exp_pos _) zero_lt_one)).mp
        (hNorm.trans_le (min_le_right _ _))
      nlinarith [norm_nonneg z]
    exact ⟨‖z‖, norm_pos_iff.mpr hne, hNorm.trans_le (min_le_left _ _),
      fun y hy ↦ picard_norm_le_three_on_circle hf h0 h1 hne hProd hz2 hy⟩
  obtain ⟨r, hr, hrR, hOuter⟩ := hcircles R hR le_rfl
  apply hmer (meromorphicAt_zero_of_bounded_picardDisk hr ?_ (C := 3) ?_)
  · exact hf.mono fun z hz ↦ ⟨ball_subset_ball hrR.le hz.1, hz.2⟩
  · intro z hz
    have hn : ‖z‖ < r := by simpa only [mem_ball, dist_zero_right] using hz.1
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr (notMem_singleton_iff.mp hz.2)
    obtain ⟨s, hs, hsz, hInner⟩ := hcircles ‖z‖ hpos (hn.le.trans hrR.le)
    exact norm_le_three_between_circles hs hrR hf hInner hOuter hsz hn

private theorem exists_radius_avoiding_finite_fiber {f : ℂ → ℂ} {a w : ℂ} {r : ℝ}
    (hr : 0 < r) (hfin : {z : ℂ | 0 < ‖z - a‖ ∧ ‖z - a‖ < r ∧ f z = w}.Finite) :
    ∃ t : ℝ, 0 < t ∧ t ≤ r ∧
      ∀ z : ℂ, 0 < ‖z - a‖ → ‖z - a‖ < t → f z ≠ w := by
  let S := {z : ℂ | 0 < ‖z - a‖ ∧ ‖z - a‖ < r ∧ f z = w}
  have ha : a ∈ Sᶜ := by simp [S]
  obtain ⟨d, hd, hD⟩ := Metric.mem_nhds_iff.mp (hfin.isClosed.isOpen_compl.mem_nhds ha)
  refine ⟨min d r, lt_min hd hr, min_le_right _ _, ?_⟩
  intro z h0 hz he
  have hb : z ∈ ball a d := by
    rw [mem_ball, dist_eq_norm]
    exact hz.trans_le (min_le_left _ _)
  exact hD hb ⟨h0, hz.trans_le (min_le_right _ _), he⟩

set_option maxHeartbeats 600000 in
/-- **40.29**, holomorphic Great Picard: all but at most one finite value have infinitely
many preimages in every punctured neighborhood. -/
theorem great_picard {f : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (hf : HasEssentialSingularityAt f a R) :
    ∃ exceptional : ℂ, ∀ w : ℂ, w ≠ exceptional → ∀ r : ℝ, 0 < r → r < R →
      {z : ℂ | 0 < ‖z - a‖ ∧ ‖z - a‖ < r ∧ f z = w}.Infinite := by
  rcases hasEssentialSingularityAt_iff.mp hf with ⟨hR, hfd, hmer⟩
  let Bad (w : ℂ) := ∃ r : ℝ, 0 < r ∧ r < R ∧
    {z : ℂ | 0 < ‖z - a‖ ∧ ‖z - a‖ < r ∧ f z = w}.Finite
  by_cases h : ∃ w, Bad w
  swap
  · refine ⟨0, fun w _ r hr hrR ↦ ?_⟩
    by_contra! hfin
    exact h ⟨w, r, hr, hrR, hfin⟩
  obtain ⟨w0, r0, hr0, hr0R, hfin0⟩ := h
  refine ⟨w0, fun w1 hw r1 hr1 hr1R ↦ ?_⟩
  by_contra! hfin1
  obtain ⟨t0, ht0, ht0r, havoid0⟩ := exists_radius_avoiding_finite_fiber hr0 hfin0
  obtain ⟨t1, ht1, ht1r, havoid1⟩ := exists_radius_avoiding_finite_fiber hr1 hfin1
  let t := min t0 t1
  let g (z : ℂ) := (f (a + z) - w0) / (w1 - w0)
  have hW : w1 - w0 ≠ 0 := sub_ne_zero.mpr hw
  have hmem {z : ℂ} (hz : z ∈ picardPuncturedDisk t) :
      0 < ‖a + z - a‖ ∧ ‖a + z - a‖ < t := by
    rw [add_sub_cancel_left]
    exact ⟨norm_pos_iff.mpr (notMem_singleton_iff.mp hz.2),
      by simpa only [mem_ball, dist_zero_right] using hz.1⟩
  have hg : DifferentiableOn ℂ g (picardPuncturedDisk t) := by
    have hmaps : MapsTo (fun z : ℂ ↦ a + z) (picardPuncturedDisk t)
        {w : ℂ | 0 < ‖w - a‖ ∧ ‖w - a‖ < R} := by
      intro z hz
      exact ⟨(hmem hz).1, ((hmem hz).2.trans_le (min_le_left _ _)).trans (ht0r.trans_lt hr0R)⟩
    have htr : DifferentiableOn ℂ (fun z : ℂ ↦ a + z) (picardPuncturedDisk t) := by
      fun_prop
    exact ((hfd.comp htr hmaps).sub (differentiableOn_const w0)).div_const _
  have hgz (z : ℂ) (hz : z ∈ picardPuncturedDisk t) : g z ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (havoid0 _ (hmem hz).1
      ((hmem hz).2.trans_le (min_le_left _ _)))) hW
  have hg1 (z : ℂ) (hz : z ∈ picardPuncturedDisk t) : g z ≠ 1 := by
    intro hz1
    have hEq : f (a + z) - w0 = w1 - w0 := by
      simpa only [g, one_mul] using (div_eq_iff hW).mp hz1
    exact havoid1 _ (hmem hz).1 ((hmem hz).2.trans_le (min_le_right _ _))
      (by simpa only [sub_add_cancel] using congrArg (· + w0) hEq)
  have hm := meromorphicAt_zero_of_omitting_zero_one (lt_min ht0 ht1) hg hgz hg1
  have hshift : MeromorphicAt g ((fun z : ℂ ↦ z - a) a) := by simpa only [sub_self] using hm
  have htrans : AnalyticAt ℂ (fun z : ℂ ↦ z - a) a := by fun_prop
  have hmg : MeromorphicAt (g ∘ (fun z : ℂ ↦ z - a)) a :=
    MeromorphicAt.comp_analyticAt (g := fun w : ℂ ↦ w - a) hshift htrans
  have hv := ((MeromorphicAt.const (w1 - w0) a).mul hmg).add (MeromorphicAt.const w0 a)
  apply hmer
  convert hv using 1
  funext z
  change f z = (w1 - w0) * ((f (a + (z - a)) - w0) / (w1 - w0)) + w0
  rw [add_sub_cancel, mul_div_left_comm, div_self hW, mul_one, sub_add_cancel]

end CKMA
