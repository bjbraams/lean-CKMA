/-
Copyright (c) 2026 CKMA contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CKMA contributors
-/
module

public import CKMA.Analysis.Fourier.HilbertTransform.Endpoint

/-!
# Principal-value Hilbert transforms

Symmetric small-distance truncations use the kernel `1/(π(x-y))`. Their principal
value exists almost everywhere for every finite `p ≥ 1`, obeys a weak (1,1) estimate,
and on `L²` agrees a.e. with TauCeti's one-dimensional Riesz transform
`TauCeti.rieszTransform ℂ (1 : ℝ)`, the `L²` Fourier multiplier with symbol
`-i ξ / |ξ| = -i sign ξ` at Mathlib's Fourier normalization. TauCeti proves the weak `(1, 1)`
bound for its Riesz transforms (`TauCeti.exists_mul_volume_lt_enorm_rieszTransform_le`); with
the maximal inequality for symmetric truncations it gives weak-type control for all integrable
data. Poisson smoothing identifies the limit on `L²` and extends it to every `1 < p < ∞`.

Source: GAPS 27.35.

## Main definitions

* `CKMA.truncatedHilbertTransform`: symmetric small-distance truncation of the Hilbert transform.
* `CKMA.hilbertPrincipalValue`: principal-value limit as `ε → 0⁺`.

## Main results

* `CKMA.ae_tendsto_truncatedHilbertTransform`: almost-everywhere existence of the principal-value
  Hilbert transform on `Lᵖ` for `1 ≤ p < ∞` (**27.35**).
* `CKMA.rieszTransform_ae_eq_hilbertPrincipalValue`: on `L²` the principal value is TauCeti's
  Riesz transform, the Fourier multiplier `-i sign ξ`.
* `CKMA.hilbertPrincipalValue_weakType`: weak `(1, 1)` estimate for `hilbertPrincipalValue`.
-/

public section

noncomputable section

namespace CKMA

open MeasureTheory Filter Set Metric Complex Topology FourierTransform
open scoped ENNReal NNReal FourierTransform ComplexConjugate

/-- **27.35**: for `f ∈ Lᵖ`, `1 ≤ p < ∞`, the truncations converge almost everywhere, so the
principal value exists a.e. -/
theorem ae_tendsto_truncatedHilbertTransform {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p < ∞)
    {f : ℝ → ℂ} (hf : MemLp f p volume) :
    ∀ᵐ x ∂volume, Tendsto (fun ε ↦ truncatedHilbertTransform ε f x)
      (𝓝[>] 0) (𝓝 (hilbertPrincipalValue f x)) := by
  rcases hp.eq_or_lt with rfl | hp
  · exact ae_tendsto_truncatedHilbertTransform_of_integrable (memLp_one_iff_integrable.mp hf)
  · exact ae_tendsto_truncatedHilbertTransform_of_one_lt hp hpt hf

end CKMA
