/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.Wirtinger.Basic
public import AnalysisToolkit.Dbar.Hormander
import TauCeti.Analysis.Complex.Wirtinger.Weyl

/-!
# Holomorphic approximation with weighted `L²` estimates

## Main results

* `AnalysisToolkit.exists_holomorphic_lintegral_sub_le`: if `0 < Λ ≤ ∂∂̄ψ` on the open set `Ω`, a
  function `G` of class `C¹` on `Ω` is at weighted `L²` distance at most
  `(∫_Ω |∂̄G|² e^{-ψ} / Λ)^(1/2)` from a holomorphic function.

**Provenance.** `BeurlingInterpolation/Dbar/Solve.lean` of MR2218984 (same author, Apache-2.0). The
hypothesis is now written with `ddbar` (the source has `4 Λ ≤ Δψ`), and `G` is only assumed to be
`C¹` on `Ω`.
-/

public section

open MeasureTheory Set Complex TopologicalSpace
open scoped ENNReal Distributions

namespace AnalysisToolkit

/-- `IsWeakDbarSol` implies Tau Ceti's weak equation. -/
private theorem hasWeakConjWirtingerDerivOn_of_isWeakDbarSol {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {u g : ℂ → ℂ} (h : IsWeakDbarSol Ω u g) :
    TauCeti.HasWeakConjWirtingerDerivOn volume (⟨Ω, hΩ⟩ : Opens ℂ) u g := by
  refine TauCeti.hasWeakConjWirtingerDerivOn_iff.2 ⟨inferInstance, h.1, h.2.1, fun φ ↦ ?_⟩
  have hd : Differentiable ℝ (φ : ℂ → ℝ) := φ.contDiff.differentiable (by simp)
  have h3 := h.2.2 (cplx φ) (contDiff_cplx φ.contDiff) (hasCompactSupport_cplx φ.hasCompactSupport)
    ((closure_mono (Function.support_comp_subset ofReal_zero φ)).trans φ.tsupport_subset)
  have hv (v : ℂ) : Integrable fun z ↦ (fderiv ℝ (φ : ℂ → ℝ) z v : ℂ) * u z := by
    simpa only [real_smul] using
      TauCeti.integrable_fderiv_smul_of_locallyIntegrableOn h.1 φ v
  have e (z : ℂ) : u z * dbar (cplx φ) z = (1 / 2 : ℂ) * ((fderiv ℝ (φ : ℂ → ℝ) z 1 : ℂ) * u z +
      I * ((fderiv ℝ (φ : ℂ → ℝ) z I : ℂ) * u z)) := by
    simp only [dbar, fderiv_cplx, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
    ring
  have e' (z : ℂ) : g z * cplx φ z = (φ z : ℂ) * g z := mul_comm _ _
  simp only [e, e'] at h3
  rw [integral_const_mul, integral_add (hv 1) ((hv I).const_mul I), integral_const_mul] at h3
  simp only [(hd _).lineDeriv_eq_fderiv, real_smul, smul_eq_mul]
  linear_combination 2 * h3

/-- Holomorphic approximation from **Hörmander's theorem**. Let `ψ` be of class `C²` on the open set
`Ω` and `Λ` continuous with `0 < Λ ≤ ∂∂̄ψ`. For `G` of class `C¹` on `Ω` with
`∫_Ω |∂̄G|² e^{-ψ} / Λ < ∞` there is a holomorphic function `H` on `Ω` with
`∫_Ω |G - H|² e^{-ψ} ≤ ∫_Ω |∂̄G|² e^{-ψ} / Λ`. -/
theorem exists_holomorphic_lintegral_sub_le {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ Λ : ℂ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) (hΛ : ContinuousOn Λ Ω) (hΛ0 : ∀ z ∈ Ω, 0 < Λ z)
    (hΛψ : ∀ z ∈ Ω, Λ z ≤ ddbar ψ z) {G : ℂ → ℂ} (hG : ContDiffOn ℝ 1 G Ω)
    (hI : ∫⁻ z in Ω, ENNReal.ofReal (‖dbar G z‖ ^ 2 * Real.exp (-ψ z) / Λ z) < ∞) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧
      ∫⁻ z in Ω, ENNReal.ofReal (‖G z - H z‖ ^ 2 * Real.exp (-ψ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖dbar G z‖ ^ 2 * Real.exp (-ψ z) / Λ z) := by
  obtain ⟨U, hU, hUs⟩ := exists_isWeakDbarSol_lintegral_le hΩ hψ hΛ hΛ0 hΛψ
    ((continuousOn_dbar hΩ hG).aestronglyMeasurable hΩ.measurableSet) hI
  have hGs : TauCeti.HasWeakConjWirtingerDerivOn volume (⟨Ω, hΩ⟩ : Opens ℂ) G (dbar G) := by
    rw [funext (dbar_eq_conjWirtingerDeriv G)]
    exact TauCeti.hasWeakConjWirtingerDerivOn_of_contDiffOn hG
  -- `G - U` is weakly holomorphic, hence holomorphic by Weyl's lemma
  have h0 := hGs.sub (hasWeakConjWirtingerDerivOn_of_isWeakDbarSol hΩ hUs)
  rw [sub_self] at h0
  obtain ⟨H, hH, hae⟩ := h0.exists_differentiableOn_ae_eq
  refine ⟨H, hH, le_trans (lintegral_mono_ae ?_) hU⟩
  filter_upwards [hae] with z hz
  simp [← hz]

end AnalysisToolkit
