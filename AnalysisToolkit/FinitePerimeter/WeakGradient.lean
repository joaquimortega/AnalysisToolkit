/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.FinitePerimeter.Defs
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace

/-!
# Weak gradients tested with vector fields

The weak derivative `TauCeti.HasWeakFDerivOn` is defined with scalar test functions and directional
derivatives. In many texts a vector field `G` is the weak gradient of `f` if
`∫ f div φ = -∫ ⟪G, φ⟫` for all smooth vector fields `φ` with compact support. Here the divergence
of `φ` is the trace of its derivative.

## Main results

* `hasWeakFDerivOn_innerSL_iff`: both definitions agree, on any open set and for any measure.
* `gradEnergy_eq_iInf_integral_mul_trace`: `gradEnergy` in terms of vector fields.

One implication is `TauCeti.HasWeakFDerivOn.integral_divergenceCLM_smul_eq_neg_integral`.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal ContDiff InnerProductSpace Distributions

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `G` is the weak gradient of `f` on the open set `Ω` if and only if both are locally integrable
on `Ω` and `∫ f div φ = -∫ ⟪G, φ⟫` for every smooth vector field `φ` with compact support in `Ω`.
The divergence is written as the trace of the derivative. -/
theorem hasWeakFDerivOn_innerSL_iff {μ : Measure E} {Ω : TopologicalSpace.Opens E} {f : E → ℝ}
    {G : E → E} :
    HasWeakFDerivOn μ Ω f (fun x ↦ innerSL ℝ (G x)) ↔
      LocallyIntegrableOn f Ω μ ∧ LocallyIntegrableOn G Ω μ ∧
        ∀ φ : E → E, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          ∫ x, f x * LinearMap.trace ℝ E (fderiv ℝ φ x) ∂μ = -∫ x, ⟪G x, φ x⟫_ℝ ∂μ := by
  constructor
  · intro h
    refine ⟨(hasWeakFDerivOn_iff.1 h 0).locallyIntegrableOn, h.locallyIntegrableOn_gradient,
      fun φ hφ hc hs ↦ ?_⟩
    have := h.integral_divergenceCLM_smul_eq_neg_integral ⟨φ, hφ, hc, hs⟩
    simpa [TestFunction.divergenceCLM_apply, mul_comm] using this
  · rintro ⟨hf, hG, h⟩
    refine hasWeakFDerivOn_iff.2 fun v ↦
      (hasWeakLineDerivOn_iff hf ?_).2 fun ψ hψ hψc hψs ↦ ?_
    · simpa [real_inner_comm, Function.comp_def] using (innerSL ℝ v).locallyIntegrableOn_comp hG
    · have hψd := hψ.differentiable (by simp)
      have key := h (fun x ↦ ψ x • v) (hψ.smul contDiff_const) hψc.smul_right
        ((tsupport_smul_subset_left _ _).trans hψs)
      have hd (x : E) : fderiv ℝ (fun y ↦ ψ y • v) x = (fderiv ℝ ψ x).smulRight v :=
        ((hψd x).hasFDerivAt.smul_const v).fderiv
      simp only [hd, inner_smul_right] at key
      simpa [(hψd _).lineDeriv_eq_fderiv, mul_comm] using key

/-- The Sobolev energy with weak gradients tested against vector fields: it is `∫ ‖G‖^p` for the
vector field `G` with `∫ f div φ = -∫ ⟪G, φ⟫` for all smooth `φ` with compact support, and `∞` if
there is none. -/
theorem gradEnergy_eq_iInf_integral_mul_trace (p : ℝ) (f : E → ℝ) :
    gradEnergy p f = ⨅ (G : E → E) (_ : LocallyIntegrable f ∧ LocallyIntegrable G ∧
      ∀ φ : E → E, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, f x * LinearMap.trace ℝ E (fderiv ℝ φ x) = -∫ x, ⟪G x, φ x⟫_ℝ),
      ∫⁻ x, ‖G x‖ₑ ^ p := by
  have hiff (G : E → E) : HasWeakFDerivOn volume ⊤ f (fun x ↦ innerSL ℝ (G x)) ↔
      LocallyIntegrable f ∧ LocallyIntegrable G ∧
      ∀ φ : E → E, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, f x * LinearMap.trace ℝ E (fderiv ℝ φ x) = -∫ x, ⟪G x, φ x⟫_ℝ := by
    simp [hasWeakFDerivOn_innerSL_iff, locallyIntegrableOn_univ]
  simp only [← hiff]
  refine le_antisymm (le_iInf₂ fun G hG ↦ ?_) (le_iInf₂ fun U hU ↦ ?_)
  · simp [hG.gradEnergy_eq, ← ofReal_norm]
  · have hU' (x : E) : innerSL ℝ ((InnerProductSpace.toDual ℝ E).symm (U x)) = U x :=
      (InnerProductSpace.toDual ℝ E).apply_symm_apply (U x)
    refine (iInf₂_le (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (U x))
      (by simpa only [hU'] using hU)).trans_eq ?_
    simp [← ofReal_norm]

end AnalysisToolkit
