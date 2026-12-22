/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.WeakDbar
public import AnalysisToolkit.Dbar.Hormander

/-!
# Holomorphic approximation with weighted `L²` estimates

## Main results

* `AnalysisToolkit.exists_differentiableOn_setLIntegral_sub_le`: if `0 < Λ ≤ ∂∂̄ψ` on the open set
  `Ω`, a function `G` of class `C¹` on `Ω` is at weighted `L²` distance at most
  `(∫_Ω |∂̄G|² e^{-ψ} / Λ)^(1/2)` from a holomorphic function.

**Provenance.** `BeurlingInterpolation/Dbar/Solve.lean` of MR2218984 (same author, Apache-2.0). The
hypothesis is now written with `ddbar` (the source has `4 Λ ≤ Δψ`), and `G` is only assumed to be
`C¹` on `Ω`.
-/

public section

open MeasureTheory Set Complex
open scoped ENNReal

namespace AnalysisToolkit

/-- Holomorphic approximation from **Hörmander's theorem**. Let `ψ` be of class `C²` on the open set
`Ω` and `Λ` continuous with `0 < Λ ≤ ∂∂̄ψ`. For `G` of class `C¹` on `Ω` with
`∫_Ω |∂̄G|² e^{-ψ} / Λ < ∞` there is a holomorphic function `H` on `Ω` with
`∫_Ω |G - H|² e^{-ψ} ≤ ∫_Ω |∂̄G|² e^{-ψ} / Λ`. -/
theorem exists_differentiableOn_setLIntegral_sub_le {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ Λ : ℂ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) (hΛ : ContinuousOn Λ Ω) (hΛ0 : ∀ z ∈ Ω, 0 < Λ z)
    (hΛψ : ∀ z ∈ Ω, Λ z ≤ ddbar ψ z) {G : ℂ → ℂ} (hG : ContDiffOn ℝ 1 G Ω)
    (hI : ∫⁻ z in Ω, ENNReal.ofReal (‖dbar G z‖ ^ 2 * Real.exp (-ψ z) / Λ z) < ∞) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧
      ∫⁻ z in Ω, ENNReal.ofReal (‖G z - H z‖ ^ 2 * Real.exp (-ψ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖dbar G z‖ ^ 2 * Real.exp (-ψ z) / Λ z) := by
  obtain ⟨U, hUs, hU⟩ := exists_isWeakDbarSol_setLIntegral_le hΩ hψ hΛ hΛ0 hΛψ
    ((continuousOn_dbar hΩ hG).aestronglyMeasurable hΩ.measurableSet) hI
  -- `G - U` is weakly holomorphic, hence holomorphic by Weyl's lemma
  have h0 := (isWeakDbarSol_of_contDiffOn hΩ hG).sub hUs
  rw [sub_self] at h0
  obtain ⟨H, hH, hae⟩ := h0.exists_differentiableOn_ae_eq hΩ
  refine ⟨H, hH, le_trans (lintegral_mono_ae ?_) hU⟩
  filter_upwards [hae] with z hz
  simp [← hz]

end AnalysisToolkit
