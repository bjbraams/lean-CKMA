/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# The Müntz–Szász theorem

The orthogonal residual of a real monomial from a finite span of other powers is
computed by partial fractions, using Mathlib's Lagrange interpolation and the Euler
integrals of powers on the unit interval. The squared error is a finite product of
squared ratios of exponent differences and sums.

If the reciprocals of the positive exponents are summable, the product stays
bounded below for a suitably chosen target exponent. Otherwise, integration of
the corresponding small squared residuals for derivatives gives uniform
approximations of the ordinary monomials, and Stone–Weierstrass gives density.

## Main result

* `CKMA.muntz_szasz`: the density criterion for the span of prescribed positive
  powers and the constant function in `C([0,1], ℝ)`.
-/

public section

noncomputable section

namespace CKMA

open Filter MeasureTheory Polynomial Set Topology
open scoped BigOperators

/-- A nonnegative real power as a continuous function on `[0,1]`. -/
@[expose]
def muntzMonomial (a : ℝ) (ha : 0 ≤ a) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ x.1 ^ a, (Real.continuous_rpow_const ha).comp continuous_subtype_val⟩

/-- The Müntz span includes the constant function as well as all prescribed powers. -/
@[expose]
def muntzSpan (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    Submodule ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
  Submodule.span ℝ (insert 1 (Set.range (fun n ↦ muntzMonomial (a n) (ha n))))

/-- Evaluation of a Müntz monomial. -/
@[simp]
lemma muntzMonomial_apply (a : ℝ) (ha : 0 ≤ a) (x : Set.Icc (0 : ℝ) 1) :
    muntzMonomial a ha x = x.1 ^ a :=
  rfl

/-- The Müntz span is the span of `1` and the prescribed powers. -/
lemma muntzSpan_def (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    muntzSpan a ha =
      Submodule.span ℝ (insert 1 (Set.range (fun n ↦ muntzMonomial (a n) (ha n)))) :=
  rfl

/-- Lagrange interpolation gives the partial fractions of the residual transform. -/
private theorem muntz_partialFractions (s : Finset ℝ) (q : ℝ)
    (hs : ∀ a ∈ s, 0 ≤ a) (hq : 0 ≤ q) (hqs : q ∉ s) :
    ∃ c : ℝ → ℝ, c q = 1 ∧ ∀ z : ℝ, 0 ≤ z →
      (∑ a ∈ insert q s, c a / (z + a + 1)) =
        ((∏ a ∈ s, (z - a)) / ((z + q + 1) * ∏ a ∈ s, (z + a + 1))) *
          ∏ a ∈ s, ((q - a) / (q + a + 1)) := by
  classical
  let t := insert q s
  let v (a : ℝ) := -a - 1
  let P := Lagrange.nodal s id
  let w (a : ℝ) := P.eval (v a) / ∏ b ∈ t.erase a, (v a - v b)
  let ξ := ∏ a ∈ s, (q - a) / (q + a + 1)
  have ht (a : ℝ) (ha : a ∈ t) : 0 ≤ a := by
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hq
    · exact hs a ha
  have hv : InjOn v t := by
    intro a _ b _ hab
    dsimp only [v] at hab
    linarith
  have hdeg : P.degree < ↑t.card := by
    dsimp only [P, t]
    rw [Lagrange.degree_nodal, Finset.card_insert_of_notMem hqs, Nat.cast_lt]
    exact Nat.lt_succ_self _
  have hI := Lagrange.eq_interpolate hv hdeg
  have hZ (z : ℝ) : (∏ a ∈ s, (z - a)) =
      ∑ a ∈ t, w a * ∏ b ∈ t.erase a, (z + b + 1) := by
    have he := congrArg (Polynomial.eval z) hI
    rw [Lagrange.interpolate_eq_sum, eval_finsetSum] at he
    have hV (a : ℝ) : z - v a = z + a + 1 := by dsimp only [v]; ring
    simpa only [P, w, Lagrange.eval_nodal, id_eq, eval_mul, eval_C,
      eval_prod, eval_sub, eval_X, hV] using he
  have hwq : w q = ∏ a ∈ s, (q + a + 1) / (q - a) := by
    dsimp only [w, P, t]
    rw [Lagrange.eval_nodal, Finset.erase_insert hqs, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    dsimp only [v, id_eq]
    rw [show -q - 1 - a = -(q + a + 1) by ring,
      show -q - 1 - (-a - 1) = -(q - a) by ring, neg_div_neg_eq]
  have hwξ : w q * ξ = 1 := by
    dsimp only [ξ]
    rw [hwq, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun a ha ↦ ?_
    have h₁ : 0 < q + a + 1 := by linarith [hs a ha]
    have h₂ : q - a ≠ 0 := sub_ne_zero.mpr (fun he ↦ hqs (he.symm ▸ ha))
    field_simp
  refine ⟨fun a ↦ w a * ξ, hwξ, fun z hz ↦ ?_⟩
  let D := ∏ b ∈ t, (z + b + 1)
  have hD₀ : 0 < D :=
    Finset.prod_pos fun b hb ↦ by linarith [ht b hb]
  have hD (a : ℝ) (ha : a ∈ t) : D = (z + a + 1) * ∏ b ∈ t.erase a, (z + b + 1) :=
    (Finset.mul_prod_erase _ _ ha).symm
  have hR : (∑ a ∈ t, w a * ξ / (z + a + 1)) = (∏ a ∈ s, (z - a)) * ξ / D := by
    apply (eq_div_iff hD₀.ne').2
    rw [Finset.sum_mul, hZ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hD a ha]
    have hden : 0 < z + a + 1 := by linarith [ht a ha]
    field_simp
  rw [hR, hD q (Finset.mem_insert_self _ _)]
  dsimp only [t, ξ]
  rw [Finset.erase_insert hqs]
  ring

/-- The integral of a product of two nonnegative powers on the unit interval. -/
private theorem integral_unit_rpow_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ x in (0 : ℝ)..1, x ^ a * x ^ b) = 1 / (a + b + 1) := by
  have he : (∫ x in (0 : ℝ)..1, x ^ a * x ^ b) = ∫ x in (0 : ℝ)..1, x ^ (a + b) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ (Real.rpow_add hx.1 _ _).symm
  rw [he, integral_rpow (Or.inl (by linarith : -1 < a + b)), Real.one_rpow,
    Real.zero_rpow (by linarith : a + b + 1 ≠ 0), sub_zero]

/-- A finite linear combination of nonnegative powers, evaluated on the line. -/
private noncomputable def muntzFiniteSum (s : Finset ℝ) (c : ℝ → ℝ) (x : ℝ) :=
  ∑ a ∈ s, c a * x ^ a

/-- A finite combination of nonnegative powers is continuous. -/
private theorem continuous_muntzFiniteSum {s : Finset ℝ} (hs : ∀ a ∈ s, 0 ≤ a)
    (c : ℝ → ℝ) : Continuous (muntzFiniteSum s c) :=
  continuous_finsetSum _ fun a ha ↦ (Real.continuous_rpow_const (hs a ha)).const_mul _

/-- Evaluate the pairing of a finite combination with one power. -/
private theorem integral_muntzFiniteSum_mul_rpow {s : Finset ℝ} (hs : ∀ a ∈ s, 0 ≤ a)
    (c : ℝ → ℝ) {z : ℝ} (hz : 0 ≤ z) :
    (∫ x in (0 : ℝ)..1, muntzFiniteSum s c x * x ^ z) =
      ∑ a ∈ s, c a / (z + a + 1) := by
  simp_rw [muntzFiniteSum, Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_unit_rpow_mul a z (hs a ha) hz]
    rw [add_comm a z, mul_one_div]
  intro a ha
  exact (((Real.continuous_rpow_const (hs a ha)).mul
    (Real.continuous_rpow_const hz)).const_mul _).intervalIntegrable _ _

/-- The target power minus a finite combination of prescribed powers. -/
private noncomputable def muntzResidual (s : Finset ℝ) (q : ℝ) (c : ℝ → ℝ) (x : ℝ) :=
  x ^ q - muntzFiniteSum s c x

/-- The residual is continuous for nonnegative exponents. -/
private theorem continuous_muntzResidual {s : Finset ℝ} (hs : ∀ a ∈ s, 0 ≤ a)
    {q : ℝ} (hq : 0 ≤ q) (c : ℝ → ℝ) : Continuous (muntzResidual s q c) :=
  (Real.continuous_rpow_const hq).sub (continuous_muntzFiniteSum hs c)

/-- Pair a function with the finite combination term by term. -/
private theorem integral_mul_muntzFiniteSum {s : Finset ℝ} (hs : ∀ a ∈ s, 0 ≤ a)
    (c : ℝ → ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0 : ℝ)..1, f x * muntzFiniteSum s c x) =
      ∑ a ∈ s, c a * ∫ x in (0 : ℝ)..1, f x * x ^ a := by
  simp_rw [muntzFiniteSum, Finset.mul_sum, mul_left_comm (f _)]
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun a _ ↦ intervalIntegral.integral_const_mul _ _
  intro a ha
  exact ((hf.mul (Real.continuous_rpow_const (hs a ha))).const_mul _).intervalIntegrable _ _

/-- The orthogonal residual has the squared integral given by the exponent product. -/
private theorem exists_muntzResidual_orthogonal {s : Finset ℝ} (hs : ∀ a ∈ s, 0 ≤ a)
    {q : ℝ} (hq : 0 ≤ q) (hqs : q ∉ s) :
    ∃ c : ℝ → ℝ, (∀ a ∈ s, (∫ x in (0 : ℝ)..1, muntzResidual s q c x * x ^ a) = 0) ∧
      (∫ x in (0 : ℝ)..1, muntzResidual s q c x ^ 2) =
        (∏ a ∈ s, (q - a) / (q + a + 1)) ^ 2 / (2 * q + 1) := by
  classical
  obtain ⟨w, hwq, hpf⟩ := muntz_partialFractions s q hs hq hqs
  let c (a : ℝ) := -w a
  let r := muntzResidual s q c
  have hrw (x : ℝ) : r x = muntzFiniteSum (insert q s) w x := by
    dsimp only [r, muntzResidual, muntzFiniteSum, c]
    rw [Finset.sum_insert hqs, hwq, one_mul]
    simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  have hins (a : ℝ) (ha : a ∈ insert q s) : 0 ≤ a := by
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hq
    · exact hs a ha
  have hm (z : ℝ) (hz : 0 ≤ z) :
      (∫ x in (0 : ℝ)..1, r x * x ^ z) =
        ((∏ a ∈ s, (z - a)) / ((z + q + 1) * ∏ a ∈ s, (z + a + 1))) *
          ∏ a ∈ s, ((q - a) / (q + a + 1)) := by
    simp_rw [hrw]
    rw [integral_muntzFiniteSum_mul_rpow hins w hz, hpf z hz]
  have horth (a : ℝ) (ha : a ∈ s) : (∫ x in (0 : ℝ)..1, r x * x ^ a) = 0 := by
    have hz : (∏ b ∈ s, (a - b)) = 0 :=
      Finset.prod_eq_zero ha (sub_self a)
    rw [hm a (hs a ha), hz, zero_div, zero_mul]
  refine ⟨c, horth, ?_⟩
  have hcont : Continuous r := continuous_muntzResidual hs hq c
  have hsq (x : ℝ) : r x ^ 2 = r x * x ^ q - r x * muntzFiniteSum s c x := by
    rw [← mul_sub, pow_two]
    rfl
  change (∫ x in (0 : ℝ)..1, r x ^ 2) = _
  simp_rw [hsq]
  have hi₁ : IntervalIntegrable (fun x ↦ r x * x ^ q) volume 0 1 :=
    (hcont.mul (Real.continuous_rpow_const hq)).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun x ↦ r x * muntzFiniteSum s c x) volume 0 1 :=
    (hcont.mul (continuous_muntzFiniteSum hs c)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi₁ hi₂, integral_mul_muntzFiniteSum hs c hcont, hm q hq]
  have hz : (∑ a ∈ s, c a * ∫ x in (0 : ℝ)..1, r x * x ^ a) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by rw [horth a ha, mul_zero]
  rw [hz, sub_zero, Finset.prod_div_distrib]
  have he : q + q + 1 = 2 * q + 1 := by ring
  have hprod : 0 < ∏ a ∈ s, (q + a + 1) :=
    Finset.prod_pos fun a ha ↦ by linarith [hs a ha]
  rw [he]
  field_simp

/-- An orthogonal residual minimizes the squared integral. -/
private theorem muntzResidual_minimal {s : Finset ℝ} (hs : ∀ a ∈ s, 0 ≤ a)
    {q : ℝ} (hq : 0 ≤ q) {c : ℝ → ℝ}
    (horth : ∀ a ∈ s, (∫ x in (0 : ℝ)..1, muntzResidual s q c x * x ^ a) = 0)
    (d : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, muntzResidual s q c x ^ 2) ≤
      ∫ x in (0 : ℝ)..1, muntzResidual s q d x ^ 2 := by
  let r := muntzResidual s q c
  let g := muntzFiniteSum s (fun a ↦ c a - d a)
  have hg (x : ℝ) : g x = muntzFiniteSum s c x - muntzFiniteSum s d x := by
    simp only [g, muntzFiniteSum, sub_mul, Finset.sum_sub_distrib]
  have he (x : ℝ) : muntzResidual s q d x ^ 2 =
      r x ^ 2 + 2 * (r x * g x) + g x ^ 2 := by
    rw [hg]
    dsimp only [r, muntzResidual]
    ring
  have hc : Continuous r := continuous_muntzResidual hs hq c
  have hg' : Continuous g := continuous_muntzFiniteSum hs _
  have hrg : (∫ x in (0 : ℝ)..1, r x * g x) = 0 := by
    rw [integral_mul_muntzFiniteSum hs _ hc]
    exact Finset.sum_eq_zero fun a ha ↦ by rw [horth a ha, mul_zero]
  simp_rw [he]
  have hiR : IntervalIntegrable (fun x ↦ r x ^ 2) volume 0 1 :=
    (hc.pow 2).intervalIntegrable _ _
  have hiG : IntervalIntegrable (fun x ↦ g x ^ 2) volume 0 1 :=
    (hg'.pow 2).intervalIntegrable _ _
  have hiRG : IntervalIntegrable (fun x ↦ 2 * (r x * g x)) volume 0 1 :=
    ((hc.mul hg').const_mul 2).intervalIntegrable _ _
  have hiadd : IntervalIntegrable (fun x ↦ r x ^ 2 + 2 * (r x * g x)) volume 0 1 :=
    hiR.add hiRG
  rw [intervalIntegral.integral_add hiadd hiG, intervalIntegral.integral_add hiR hiRG,
    intervalIntegral.integral_const_mul, hrg, mul_zero, add_zero]
  exact le_add_of_nonneg_right <| intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _

/-- The absolute ratio of one exponent difference to the corresponding shifted sum. -/
private noncomputable def muntzRatio (q a : ℝ) : ℝ := |(q - a) / (q + a + 1)|

/-- The deficit of the ratio from one controls the shifted reciprocal exponent. -/
private theorem inv_add_le_one_sub_muntzRatio {q a : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) :
    1 / (q + a + 1) ≤ 1 - muntzRatio q a := by
  have hp : 0 < q + a + 1 := by linarith
  rw [muntzRatio, abs_div, abs_of_pos hp, div_le_iff₀ hp, sub_mul, one_mul,
    div_mul_cancel₀ _ hp.ne']
  have h : |q - a| ≤ q + a := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- The ratio of two nonnegative exponents lies below one. -/
private theorem muntzRatio_le_one {q a : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) :
    muntzRatio q a ≤ 1 := by
  have h := inv_add_le_one_sub_muntzRatio hq ha
  have hp : 0 ≤ 1 / (q + a + 1) := by positivity
  linarith

/-- Divergence of the shifted reciprocals forces the ratios to have product zero. -/
private theorem tendsto_prod_muntzRatio_zero {q : ℝ} (hq : 0 ≤ q)
    {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hdiv : ¬ Summable fun i ↦ 1 / (q + b i + 1)) :
    Tendsto (fun n ↦ ∏ i ∈ Finset.range n, muntzRatio q (b i)) atTop (𝓝 0) := by
  let loss (i : ℕ) := 1 - muntzRatio q (b i)
  have hl (i : ℕ) : 0 ≤ loss i := sub_nonneg.mpr (muntzRatio_le_one hq (hb i))
  have hs : ¬ Summable loss := fun h ↦ hdiv <|
    h.of_nonneg_of_le (fun i ↦ by positivity [hb i])
      (fun i ↦ inv_add_le_one_sub_muntzRatio hq (hb i))
  have hat := (not_summable_iff_tendsto_nat_atTop_of_nonneg hl).mp hs
  have hExp := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hat)
  refine squeeze_zero (fun n ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (fun n ↦ ?_) hExp
  calc
    _ ≤ ∏ i ∈ Finset.range n, Real.exp (-loss i) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ ?_)
      have h := Real.add_one_le_exp (-loss i)
      dsimp only [loss] at h
      linarith
    _ = _ := by
      simp only [Function.comp_def, Real.exp_sum, ← Finset.sum_neg_distrib]

/-- The ratio is positive when the exponents are distinct. -/
private theorem muntzRatio_pos_of_ne {q a : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hne : q ≠ a) :
    0 < muntzRatio q a :=
  abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr hne) (by linarith))

/-- Summable deficits and positive ratios give a positive lower bound for all prefixes. -/
private theorem exists_pos_le_prod_muntzRatio {q : ℝ} (hq : 0 ≤ q)
    {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) (hne : ∀ i, q ≠ b i)
    (hs : Summable fun i ↦ 1 - muntzRatio q (b i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ ∏ i ∈ Finset.range n, muntzRatio q (b i) := by
  have hlog := Real.summable_log_one_add_of_summable hs.neg
  have he (i : ℕ) : 1 + -(1 - muntzRatio q (b i)) = muntzRatio q (b i) := by ring
  simp only [he] at hlog
  let c := Real.exp (∑' i : ℕ, Real.log (muntzRatio q (b i)))
  have ht := (Real.hasProd_of_hasSum_log (fun i ↦ muntzRatio_pos_of_ne hq (hb i) (hne i))
    hlog.hasSum).tendsto_prod_nat
  refine ⟨c, Real.exp_pos _, fun n ↦ le_of_tendsto ht ?_⟩
  refine (eventually_ge_atTop n).mono fun m hm ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Finset.prod_range_add]
  exact mul_le_of_le_one_right
    (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ muntzRatio_le_one hq (hb _))

/-- Squaring the ratio product recovers the product over the finite exponent image. -/
private theorem sq_prod_ratio_image {b : ℕ → ℝ} (hb : Function.Injective b)
    (q : ℝ) (N : ℕ) :
    (∏ a ∈ (Finset.range N).image b, (q - a) / (q + a + 1)) ^ 2 =
      (∏ i ∈ Finset.range N, muntzRatio q (b i)) ^ 2 := by
  classical
  rw [← sq_abs, Finset.abs_prod, Finset.prod_image (fun _ _ _ _ h ↦ hb h)]
  rfl

/-- Divergence yields a residual with arbitrarily small squared integral. -/
private theorem exists_small_muntzResidual {q : ℝ} (hq : 0 ≤ q)
    {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) (hbinj : Function.Injective b)
    (hdiv : ¬ Summable fun i ↦ 1 / (q + b i + 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (c : ℝ → ℝ),
      (∫ x in (0 : ℝ)..1, muntzResidual ((Finset.range N).image b) q c x ^ 2) < δ ^ 2 := by
  classical
  by_cases h : q ∈ Set.range b
  · obtain ⟨i, rfl⟩ := h
    let s := (Finset.range (i + 1)).image b
    have hi : b i ∈ s := Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self _))
    let c (a : ℝ) : ℝ := if a = b i then 1 else 0
    refine ⟨i + 1, c, ?_⟩
    have hw (x : ℝ) : muntzResidual s (b i) c x = 0 := by
      dsimp only [muntzResidual, muntzFiniteSum]
      rw [Finset.sum_eq_single (b i) (fun a _ hne ↦ by simp [c, hne])
        (fun hne ↦ (hne hi).elim)]
      simp [c]
    -- Fold the finite set so that the single-term residual identity applies.
    change (∫ x in (0 : ℝ)..1, muntzResidual s (b i) c x ^ 2) < δ ^ 2
    simp only [hw, zero_pow two_ne_zero, intervalIntegral.integral_zero]
    positivity
  have hp := (tendsto_prod_muntzRatio_zero hq hb hdiv).pow 2 |>.div_const (2 * q + 1)
  have he : ∀ᶠ N : ℕ in atTop,
      (∏ i ∈ Finset.range N, muntzRatio q (b i)) ^ 2 / (2 * q + 1) < δ ^ 2 := by
    have hev : ∀ᶠ y : ℝ in 𝓝 0, y < δ ^ 2 := Iio_mem_nhds (sq_pos_of_pos hδ)
    exact hp.eventually (p := fun y : ℝ ↦ y < δ ^ 2) (by
      simpa only [zero_pow two_ne_zero, zero_div] using hev)
  obtain ⟨N, hN⟩ := he.exists
  let s := (Finset.range N).image b
  have hs (a : ℝ) (ha : a ∈ s) : 0 ≤ a := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hb i
  have hqs : q ∉ s := by
    intro hq'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hq'
    exact h ⟨i, hi⟩
  obtain ⟨c, _, hc⟩ := exists_muntzResidual_orthogonal hs hq hqs
  refine ⟨N, c, ?_⟩
  rw [hc, sq_prod_ratio_image hbinj]
  exact hN

/-- A small squared integral controls all indefinite integrals on the unit interval. -/
private theorem abs_integral_le_of_sq_integral_lt {r : ℝ → ℝ} (hr : Continuous r)
    {δ : ℝ} (hδ : 0 < δ) (hint : (∫ t in (0 : ℝ)..1, r t ^ 2) < δ ^ 2)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |∫ t in (0 : ℝ)..y, r t| < δ := by
  have hb (t : ℝ) : (2 * δ) * |r t| ≤ δ ^ 2 + r t ^ 2 := by
    nlinarith [sq_nonneg (|r t| - δ), sq_abs (r t)]
  have hi : (∫ t in (0 : ℝ)..y, (2 * δ) * |r t|) ≤
      ∫ t in (0 : ℝ)..y, δ ^ 2 + r t ^ 2 :=
    intervalIntegral.integral_mono_on hy.1
      ((hr.abs.const_mul (2 * δ)).intervalIntegrable _ _)
      ((continuous_const.add (hr.pow 2)).intervalIntegrable _ _) fun t _ ↦ hb t
  have hsq : IntervalIntegrable (fun t ↦ r t ^ 2) volume 0 y :=
    (hr.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) hsq,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  have hi' : (∫ t in (0 : ℝ)..y, r t ^ 2) ≤ ∫ t in (0 : ℝ)..1, r t ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
      (.of_forall fun _ ↦ sq_nonneg _) ((hr.pow 2).intervalIntegrable _ _)
  have hy' : y * δ ^ 2 ≤ δ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hy.2
  have hA := intervalIntegral.abs_integral_le_integral_abs (f := r) (μ := volume) hy.1
  have hh : (2 * δ) * |∫ t in (0 : ℝ)..y, r t| < (2 * δ) * δ := by
    have hh := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2 * δ)
    linarith
  exact lt_of_mul_lt_mul_left hh (by positivity)

/-- An indefinite integral of a nonnegative real power with lower endpoint zero. -/
private theorem integral_zero_to_rpow {r y : ℝ} (hr : 0 ≤ r) :
    (∫ t in (0 : ℝ)..y, t ^ r) = y ^ (r + 1) / (r + 1) := by
  rw [integral_rpow (Or.inl (by linarith : -1 < r)),
    Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]

/-- Integrate the residual by shifting each exponent and dividing its coefficient. -/
private theorem integral_muntzResidual {s : Finset ℝ} (hs : ∀ a ∈ s, 0 ≤ a)
    {q : ℝ} (hq : 0 ≤ q) (c : ℝ → ℝ) (y : ℝ) :
    (∫ t in (0 : ℝ)..y, muntzResidual s q c t) =
      y ^ (q + 1) / (q + 1) - ∑ a ∈ s, c a * (y ^ (a + 1) / (a + 1)) := by
  have hres (t : ℝ) : muntzResidual s q c t = t ^ q - muntzFiniteSum s c t := rfl
  simp_rw [hres]
  rw [intervalIntegral.integral_sub
    ((Real.continuous_rpow_const hq).intervalIntegrable _ _)
    ((continuous_muntzFiniteSum hs c).intervalIntegrable _ _), integral_zero_to_rpow hq]
  simp_rw [muntzFiniteSum]
  rw [intervalIntegral.integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_zero_to_rpow (hs a ha)]
  intro a ha
  exact ((Real.continuous_rpow_const (hs a ha)).const_mul _).intervalIntegrable _ _

/-- The closed unit interval used for continuous monomials. -/
private abbrev MuntzInterval := Icc (0 : ℝ) 1

/-- A continuous real power on the unit interval, using exponent zero for negative input. -/
private noncomputable def unitPower (a : ℝ) : C(MuntzInterval, ℝ) :=
  muntzMonomial (max a 0) (le_max_right _ _)

/-- For nonnegative exponent the auxiliary power agrees with the prescribed monomial. -/
private theorem unitPower_apply {a : ℝ} (ha : 0 ≤ a) (x : MuntzInterval) :
    unitPower a x = x.1 ^ a := by
  simp only [unitPower, muntzMonomial_apply, max_eq_left ha]

/-- The auxiliary power with exponent zero is the constant one. -/
private theorem unitPower_zero : unitPower 0 = 1 := by
  ext x
  rw [unitPower_apply le_rfl, Real.rpow_zero, ContinuousMap.one_apply]

/-- Each listed power belongs to the Müntz span. -/
private theorem unitPower_mem_muntzSpan (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (i : ℕ) :
    unitPower (a i) ∈ muntzSpan a ha := by
  rw [muntzSpan_def]
  apply Submodule.subset_span
  exact Or.inr ⟨i, by simp only [unitPower, max_eq_left (ha i)]⟩

/-- Approximation by integrated residuals puts a natural power in the closure. -/
private theorem unitPower_nat_mem_closure_of_approx {V : Submodule ℝ C(MuntzInterval, ℝ)}
    (h : ∀ (k : ℕ) ⦃ε : ℝ⦄, 0 < ε →
      ∃ g ∈ V, ‖unitPower (k : ℝ) - g‖ < ε) : Dense (V : Set C(MuntzInterval, ℝ)) := by
  let Xmap : C(MuntzInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let A : Subalgebra ℝ C(MuntzInterval, ℝ) := (aeval Xmap).range
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hX : Xmap ∈ A := ⟨X, by simp⟩
    exact ⟨Xmap, ⟨Xmap, hX, rfl⟩, fun he ↦ hxy (Subtype.ext he)⟩
  have hm (k : ℕ) : unitPower (k : ℝ) ∈ V.topologicalClosure := by
    change unitPower (k : ℝ) ∈ (V.topologicalClosure : Set C(MuntzInterval, ℝ))
    rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨g, hg, hgn⟩ := h k hε
    exact ⟨g, hg, by simpa only [dist_eq_norm] using hgn⟩
  have hpower (k : ℕ) : Xmap ^ k = unitPower (k : ℝ) := by
    ext x
    rw [unitPower_apply (Nat.cast_nonneg k), Real.rpow_natCast]
    rfl
  have hA : (A : Set C(MuntzInterval, ℝ)) ⊆ V.topologicalClosure := by
    rintro f ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact map_add (aeval Xmap) p q ▸ V.topologicalClosure.add_mem hp hq
    | monomial n r =>
      -- Use the algebra-homomorphism form of the range witness.
      change (aeval Xmap) (monomial n r) ∈ V.topologicalClosure
      rw [aeval_monomial, ← Algebra.smul_def, hpower]
      exact V.topologicalClosure.smul_mem r (hm n)
  have hTop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hclosed : IsClosed (V.topologicalClosure : Set C(MuntzInterval, ℝ)) :=
    V.isClosed_topologicalClosure
  have hIncl := closure_minimal hA hclosed
  rw [← Subalgebra.topologicalClosure_coe, hTop, Submodule.topologicalClosure_coe] at hIncl
  exact dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun f ↦ hIncl (by simp))

/-- A positive scaling and nonnegative translation preserve reciprocal divergence. -/
private theorem not_summable_scaled_inverse_add {a : ℕ → ℝ} (ha0 : 0 < a 0)
    (hmono : Monotone a) (hdiv : ¬ Summable fun i ↦ (a i)⁻¹)
    {ρ q : ℝ} (hρ : 0 < ρ) (hq : 0 ≤ q) :
    ¬ Summable (fun i ↦ 1 / (q + ρ * a i)) := by
  intro hs
  let C := q / a 0 + ρ
  have hC : 0 < C := add_pos_of_nonneg_of_pos (div_nonneg hq ha0.le) hρ
  have hpos (i : ℕ) : 0 < a i := ha0.trans_le (hmono (Nat.zero_le i))
  have hle (i : ℕ) : (C * a i)⁻¹ ≤ 1 / (q + ρ * a i) := by
    rw [← one_div]
    refine one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos hq (mul_pos hρ (hpos i))) ?_
    have h := mul_le_mul_of_nonneg_left (hmono (Nat.zero_le i)) (div_nonneg hq ha0.le)
    rw [div_mul_cancel₀ _ ha0.ne'] at h
    dsimp only [C]
    rw [add_mul]
    linarith
  have hs' := hs.of_nonneg_of_le (fun i ↦ inv_nonneg.mpr (mul_nonneg hC.le (hpos i).le)) hle
  apply hdiv
  refine (hs'.mul_left C).congr fun i ↦ ?_
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]

/-- Reciprocal divergence implies uniform density by Stone–Weierstrass. -/
private theorem muntz_dense_of_not_summable (a : ℕ → ℝ) (ha0 : 0 < a 0)
    (hmono : StrictMono a) (hdiv : ¬ Summable fun i ↦ (a i)⁻¹) :
    Dense (muntzSpan a (fun n ↦ (ha0.trans_le (hmono.monotone (Nat.zero_le n))).le) :
      Set C(MuntzInterval, ℝ)) := by
  classical
  let ha (i : ℕ) := (ha0.trans_le (hmono.monotone (Nat.zero_le i))).le
  let V := muntzSpan a ha
  apply unitPower_nat_mem_closure_of_approx (V := V)
  intro k ε hε
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : (1 : C(MuntzInterval, ℝ)) ∈ V := by
      dsimp only [V]
      rw [muntzSpan_def]
      exact Submodule.subset_span (Set.mem_insert _ _)
    refine ⟨1, h1, ?_⟩
    simpa only [Nat.cast_zero, unitPower_zero, sub_self, norm_zero] using hε
  let ρ := max 1 (a 0)⁻¹
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ1
  have hρa : (a 0)⁻¹ ≤ ρ := le_max_right _ _
  let b (i : ℕ) := ρ * a i - 1
  let q := ρ * (k : ℝ) - 1
  have hb (i : ℕ) : 0 ≤ b i := by
    apply sub_nonneg.mpr
    rw [← inv_mul_cancel₀ ha0.ne']
    exact mul_le_mul hρa (hmono.monotone (Nat.zero_le i)) ha0.le hρ.le
  have hq : 0 ≤ q :=
    sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hρ1 (by exact_mod_cast hk))
  have hq1 : 0 < q + 1 := by linarith
  have hb' (i : ℕ) : b i + 1 = ρ * a i := sub_add_cancel _ _
  have hq' : q + 1 = ρ * k := sub_add_cancel _ _
  have hbinj : Function.Injective b :=
    (fun i j hij ↦ hmono.injective (mul_left_cancel₀ hρ.ne' (sub_left_inj.mp hij)))
  have hbdiv : ¬ Summable fun i ↦ 1 / (q + b i + 1) := by
    simpa only [add_assoc, hb'] using not_summable_scaled_inverse_add ha0 hmono.monotone hdiv hρ hq
  let δ := ε / (2 * (q + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N, c, hc⟩ := exists_small_muntzResidual hq hb hbinj hbdiv hδ
  let s := (Finset.range N).image b
  have hs (u : ℝ) (hu : u ∈ s) : 0 ≤ u := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact hb i
  let g : C(MuntzInterval, ℝ) :=
    ∑ i ∈ Finset.range N, (((q + 1) * c (b i)) / (b i + 1)) • unitPower (a i)
  have hg : g ∈ V :=
    V.sum_mem fun i _ ↦ V.smul_mem _ (unitPower_mem_muntzSpan a ha i)
  refine ⟨g, hg, ?_⟩
  have hεhalf : 0 ≤ ε / 2 := by positivity
  have hgn : ‖unitPower (k : ℝ) - g‖ ≤ ε / 2 := by
    rw [(unitPower (k : ℝ) - g).norm_le hεhalf]
    intro x
    let y := x.1 ^ ρ⁻¹
    have hy : y ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.rpow_nonneg x.2.1 _, Real.rpow_le_one x.2.1 x.2.2 (inv_nonneg.mpr hρ.le)⟩
    have hpow (z : ℝ) : y ^ (ρ * z) = x.1 ^ z := by
      dsimp only [y]
      rw [← Real.rpow_mul x.2.1, ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
    have hpowq : y ^ (q + 1) = x.1 ^ (k : ℝ) := by rw [hq', hpow]
    have hpowb (i : ℕ) : y ^ (b i + 1) = x.1 ^ (a i) := by rw [hb', hpow]
    have hint := integral_muntzResidual hs hq c y
    dsimp only [s] at hint
    rw [Finset.sum_image (fun _ _ _ _ he ↦ hbinj he), hpowq] at hint
    simp_rw [hpowb] at hint
    have hgx : g x = (q + 1) * ∑ i ∈ Finset.range N, c (b i) * (x.1 ^ a i / (b i + 1)) := by
      simp only [g, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
        unitPower_apply (ha _),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have herror : unitPower (k : ℝ) x - g x =
        (q + 1) * ∫ t in (0 : ℝ)..y, muntzResidual s q c t := by
      rw [hint, mul_sub, mul_div_cancel₀ _ hq1.ne', hgx, unitPower_apply (Nat.cast_nonneg k)]
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs, herror, abs_mul, abs_of_pos hq1]
    have hi := abs_integral_le_of_sq_integral_lt
      (continuous_muntzResidual hs hq c) hδ hc hy
    refine (mul_le_mul_of_nonneg_left hi.le hq1.le).trans_eq ?_
    dsimp only [δ]
    field_simp
  exact hgn.trans_lt (half_lt_self hε)

/-- Prepend the constant exponent to the positive exponent sequence. -/
private def muntzWithZero (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => a n

/-- Prepending zero preserves strict increase for positive exponents. -/
private theorem muntzWithZero_strictMono {a : ℕ → ℝ} (ha0 : 0 < a 0) (ha : StrictMono a) :
    StrictMono (muntzWithZero a) := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero => exact ha0
  | succ i => exact ha (Nat.lt_succ_self i)

/-- All exponents of the augmented sequence are nonnegative. -/
private theorem muntzWithZero_nonneg {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (i : ℕ) :
    0 ≤ muntzWithZero a i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact ha i

/-- The powers of the augmented sequence span the original Müntz space. -/
private theorem span_range_muntzWithZero (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    muntzSpan a ha = Submodule.span ℝ (Set.range fun i ↦ unitPower (muntzWithZero a i)) := by
  rw [muntzSpan_def]
  apply congrArg (Submodule.span ℝ)
  ext f
  constructor
  · intro hf
    rcases hf with (rfl | ⟨i, rfl⟩)
    · exact ⟨0, unitPower_zero⟩
    · exact ⟨i + 1, by simp only [muntzWithZero, unitPower, max_eq_left (ha i)]⟩
  · rintro ⟨i, rfl⟩
    cases i with
    | zero => exact Or.inl unitPower_zero
    | succ i => exact Or.inr ⟨i, by simp only [muntzWithZero, unitPower, max_eq_left (ha i)]⟩

/-- Each element of the span uses only a finite prefix of the augmented sequence. -/
private theorem exists_muntz_span_sum {a : ℕ → ℝ} {ha : ∀ i, 0 ≤ a i}
    {f : C(MuntzInterval, ℝ)} (hf : f ∈ muntzSpan a ha) :
    ∃ (N : ℕ) (c : ℕ → ℝ), f = ∑ i ∈ Finset.range N, c i • unitPower (muntzWithZero a i) := by
  rw [span_range_muntzWithZero] at hf
  obtain ⟨w, hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range w.support
  refine ⟨N, w, hw.symm.trans ?_⟩
  exact Finsupp.sum_of_support_subset w hN _ fun i _ ↦ zero_smul _ _

/-- A reciprocal bound for the deficit of the ratio from one. -/
private theorem one_sub_muntzRatio_le {q a : ℝ} (hq : 0 ≤ q) (ha : 0 < a) :
    1 - muntzRatio q a ≤ (2 * q + 1) * a⁻¹ := by
  have hd : 0 < q + a + 1 := by linarith
  calc
    _ ≤ (2 * q + 1) / (q + a + 1) := by
      rw [muntzRatio, abs_div, abs_of_pos hd]
      have h := div_le_div_of_nonneg_right (neg_le_abs (q - a)) hd.le
      rw [neg_sub] at h
      linarith [show (a - q) / (q + a + 1) + (2 * q + 1) / (q + a + 1) = 1 by
        rw [← add_div]
        field_simp
        ring]
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ ha (by linarith)) (by positivity)

/-- Squared uniform error bounds the squared error integral. -/
private theorem integral_muntzResidual_le_norm_sq {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : Function.Injective (muntzWithZero a)) {f : C(MuntzInterval, ℝ)} {q : ℝ} (hq : 0 ≤ q)
    {N : ℕ} (c : ℕ → ℝ)
    (hf : f = ∑ i ∈ Finset.range N, c i • unitPower (muntzWithZero a i)) :
    let b := muntzWithZero a
    let s := (Finset.range N).image b
    let d (u : ℝ) := c (Function.invFun b u)
    (∫ x in (0 : ℝ)..1, muntzResidual s q d x ^ 2) ≤ ‖unitPower q - f‖ ^ 2 := by
  classical
  intro b s d
  have hs (u : ℝ) (hu : u ∈ s) : 0 ≤ u := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact muntzWithZero_nonneg ha i
  have hc : Continuous (muntzResidual s q d) := continuous_muntzResidual hs hq d
  have hbnd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |muntzResidual s q d t| ≤ ‖unitPower q - f‖ := by
    have h := (unitPower q - f).norm_coe_le_norm ⟨t, ht⟩
    have hsum : muntzFiniteSum s d t = f ⟨t, ht⟩ := by
      rw [hf]
      simp only [s, muntzFiniteSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
      rw [Finset.sum_image (fun _ _ _ _ he ↦ hb he)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [unitPower_apply (muntzWithZero_nonneg ha i)]
        dsimp only [d]
        rw [Function.leftInverse_invFun hb i]
    simpa only [ContinuousMap.sub_apply, unitPower_apply hq, Real.norm_eq_abs,
      muntzResidual, hsum] using h
  have hI : (∫ x in (0 : ℝ)..1, muntzResidual s q d x ^ 2) ≤
      ∫ x in (0 : ℝ)..1, ‖unitPower q - f‖ ^ 2 :=
    intervalIntegral.integral_mono_on zero_le_one ((hc.pow 2).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun t ht ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbnd t ht) 2
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hI

/-- Reciprocal summability leaves a positive uniform distance from one power. -/
private theorem muntz_not_dense_of_summable (a : ℕ → ℝ) (ha0 : 0 < a 0)
    (hmono : StrictMono a) (hsum : Summable fun i ↦ (a i)⁻¹) :
    ¬ Dense (muntzSpan a (fun n ↦ (ha0.trans_le (hmono.monotone (Nat.zero_le n))).le) :
      Set C(MuntzInterval, ℝ)) := by
  classical
  let ha (i : ℕ) := (ha0.trans_le (hmono.monotone (Nat.zero_le i))).le
  let b := muntzWithZero a
  let q := a 0 / 2
  have hq : 0 < q := half_pos ha0
  have hqb (i : ℕ) : q ≠ b i := by
    cases i with
    | zero => exact hq.ne'
    | succ i => exact ((half_lt_self ha0).trans_le (hmono.monotone (Nat.zero_le i))).ne
  have hb (i : ℕ) : 0 ≤ b i := muntzWithZero_nonneg ha i
  have hbinj := (muntzWithZero_strictMono ha0 hmono).injective
  have hloss : Summable fun i ↦ 1 - muntzRatio q (b i) := by
    apply (summable_nat_add_iff 1).1
    -- The shift by one drops the constant exponent.
    change Summable fun i ↦ 1 - muntzRatio q (a i)
    exact (hsum.mul_left (2 * q + 1)).of_nonneg_of_le
      (fun i ↦ sub_nonneg.mpr (muntzRatio_le_one hq.le (ha i)))
      (fun i ↦ one_sub_muntzRatio_le hq.le (ha0.trans_le (hmono.monotone (Nat.zero_le i))))
  obtain ⟨m, hm, hprod⟩ := exists_pos_le_prod_muntzRatio hq.le hb hqb hloss
  have hq1 : 0 < 2 * q + 1 := by positivity
  let ε := m / Real.sqrt (2 * q + 1)
  have hε : 0 < ε := div_pos hm (Real.sqrt_pos.mpr hq1)
  have hε2 : ε ^ 2 = m ^ 2 / (2 * q + 1) := by
    dsimp only [ε]
    rw [div_pow, Real.sq_sqrt hq1.le]
  intro hdense
  obtain ⟨f, hf, hfV⟩ := (Metric.dense_iff.mp hdense) (unitPower q) ε hε
  have hfn : ‖unitPower q - f‖ < ε := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.mem_ball.mp hf
  obtain ⟨N, c, hfc⟩ := exists_muntz_span_sum hfV
  let s := (Finset.range N).image b
  let d (u : ℝ) := c (Function.invFun b u)
  have hs (u : ℝ) (hu : u ∈ s) : 0 ≤ u := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact hb i
  have hqs : q ∉ s := by
    intro ht
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht
    exact hqb i hi.symm
  obtain ⟨e, heorth, he⟩ := exists_muntzResidual_orthogonal hs hq.le hqs
  have hmin := muntzResidual_minimal hs hq.le heorth d
  rw [he, sq_prod_ratio_image hbinj] at hmin
  have h0 := integral_muntzResidual_le_norm_sq ha hbinj hq.le c hfc
  have hle : ε ^ 2 ≤ ‖unitPower q - f‖ ^ 2 := calc
    _ = m ^ 2 / (2 * q + 1) := hε2
    _ ≤ (∏ i ∈ Finset.range N, muntzRatio q (b i)) ^ 2 / (2 * q + 1) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hm.le (hprod N) 2) hq1.le
    _ ≤ _ := hmin.trans h0
  exact (not_lt_of_ge hle) (pow_lt_pow_left₀ hfn (norm_nonneg _) two_ne_zero)

/-- For a strictly increasing sequence of positive exponents, the span of one and
the corresponding real powers is uniformly dense in the real continuous functions
on the unit interval if and only if the reciprocal exponents are not summable. -/
theorem muntz_szasz (a : ℕ → ℝ) (ha0 : 0 < a 0) (hmono : StrictMono a) :
    Dense (muntzSpan a (fun n ↦ (ha0.trans_le (hmono.monotone (Nat.zero_le n))).le) :
      Set C(Set.Icc (0 : ℝ) 1, ℝ)) ↔ ¬ Summable (fun n ↦ (a n)⁻¹) :=
  ⟨fun h hs ↦ muntz_not_dense_of_summable a ha0 hmono hs h,
    muntz_dense_of_not_summable a ha0 hmono⟩

end CKMA
