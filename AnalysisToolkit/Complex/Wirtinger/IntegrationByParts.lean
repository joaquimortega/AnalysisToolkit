/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.Wirtinger.Basic

/-!
# Integration by parts for `∂` and `∂̄`

One of the two functions has compact support in an open set; the other is only smooth there. Also
integrability of a locally integrable function times a compactly supported one. For `∂∂̄` see
`integral_mul_ddbar` in `AnalysisToolkit.Complex.WeakLaplacian`.

**Provenance.** `OrtegaCerdaMultipliers/Foundations/Wirtinger.lean` of MR1949832 (first written for
MR1340337; same author, Apache-2.0); proofs updated to Lean v4.37.0-rc2, `lap` renamed to `ddbar`.
-/

public section

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

namespace AnalysisToolkit

/-- A locally integrable function on `Ω` times a continuous function with compact support in `Ω`
is integrable on `ℂ`. -/
theorem integrable_mul_of_locallyIntegrableOn {Ω : Set ℂ} {u φ : ℂ → ℂ}
    (hu : LocallyIntegrableOn u Ω) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) : Integrable (fun z ↦ u z * φ z) :=
  ((hu.integrableOn_compact_subset hs hc).mul_continuousOn hφ.continuousOn hc)
    |>.integrable_of_forall_notMem_eq_zero fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

/-- Integration by parts in a fixed real direction `v`. -/
theorem integral_mul_fderiv_eq_neg_fderiv_mul {Ω : Set ℂ} (hΩ : IsOpen Ω) {u α : ℂ → ℂ}
    (hu : ContDiffOn ℝ 1 u Ω) (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α)
    (hs : tsupport α ⊆ Ω) (v : ℂ) :
    ∫ z, u z * fderiv ℝ α z v = -∫ z, fderiv ℝ u z v * α z := by
  have hui : LocallyIntegrableOn u Ω := hu.continuousOn.locallyIntegrableOn hΩ.measurableSet
  have hdu : ContinuousOn (fun z ↦ fderiv ℝ u z v) Ω :=
    (hu.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hdα : Continuous (fun z ↦ fderiv ℝ α z v) :=
    (hα.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
  · exact integrable_mul_of_locallyIntegrableOn (hdu.locallyIntegrableOn hΩ.measurableSet)
      hα.continuous hc hs
  · exact integrable_mul_of_locallyIntegrableOn hui hdα (hc.fderiv_apply (𝕜 := ℝ) v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hs)
  · exact integrable_mul_of_locallyIntegrableOn hui hα.continuous hc hs
  · intro x hx
    exact (hu.differentiableOn one_ne_zero x (hs hx)).differentiableAt (hΩ.mem_nhds (hs hx))
  · intro x _
    exact hα.differentiable one_ne_zero x

/-- Integration by parts for a combination `a ∂_x + b ∂_y`. -/
private theorem integral_mul_comb_eq_neg {Ω : Set ℂ} (hΩ : IsOpen Ω) {u α : ℂ → ℂ}
    (hu : ContDiffOn ℝ 1 u Ω) (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α)
    (hs : tsupport α ⊆ Ω) (a b : ℂ) :
    ∫ z, u z * (a * fderiv ℝ α z 1 + b * fderiv ℝ α z I) =
      -∫ z, (a * fderiv ℝ u z 1 + b * fderiv ℝ u z I) * α z := by
  have hui : LocallyIntegrableOn u Ω := hu.continuousOn.locallyIntegrableOn hΩ.measurableSet
  have hdu : ∀ v, ContinuousOn (fun z ↦ fderiv ℝ u z v) Ω := fun v ↦
    (hu.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hdα : ∀ v, Continuous (fun z ↦ fderiv ℝ α z v) := fun v ↦
    (hα.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i : ∀ v, Integrable (fun z ↦ u z * fderiv ℝ α z v) := fun v ↦
    integrable_mul_of_locallyIntegrableOn hui (hdα v) (hc.fderiv_apply (𝕜 := ℝ) v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hs)
  have j : ∀ v, Integrable (fun z ↦ fderiv ℝ u z v * α z) := fun v ↦
    integrable_mul_of_locallyIntegrableOn ((hdu v).locallyIntegrableOn hΩ.measurableSet)
      hα.continuous hc hs
  calc ∫ z, u z * (a * fderiv ℝ α z 1 + b * fderiv ℝ α z I)
      = ∫ z, (a * (u z * fderiv ℝ α z 1) + b * (u z * fderiv ℝ α z I)) := by
        congr 1; ext z; ring
    _ = a * (∫ z, u z * fderiv ℝ α z 1) + b * (∫ z, u z * fderiv ℝ α z I) := by
        rw [integral_add ((i 1).const_mul a) ((i I).const_mul b), integral_const_mul,
          integral_const_mul]
    _ = -(a * (∫ z, fderiv ℝ u z 1 * α z) + b * (∫ z, fderiv ℝ u z I * α z)) := by
        rw [integral_mul_fderiv_eq_neg_fderiv_mul hΩ hu hα hc hs 1,
          integral_mul_fderiv_eq_neg_fderiv_mul hΩ hu hα hc hs I]
        ring
    _ = -∫ z, (a * fderiv ℝ u z 1 + b * fderiv ℝ u z I) * α z := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((j 1).const_mul a) ((j I).const_mul b)]
        congr 2; ext z; ring

/-- `∫ u ∂̄α = -∫ (∂̄u) α`, for `u` of class `C¹` on `Ω` and `α` with compact support in `Ω`. -/
theorem integral_mul_dbar {Ω : Set ℂ} (hΩ : IsOpen Ω) {u α : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u Ω)
    (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (hs : tsupport α ⊆ Ω) :
    ∫ z, u z * dbar α z = -∫ z, dbar u z * α z := by
  have h := integral_mul_comb_eq_neg hΩ hu hα hc hs (1 / 2) (1 / 2 * I)
  have e1 : (fun z ↦ u z * dbar α z) =
      fun z ↦ u z * ((1 / 2) * fderiv ℝ α z 1 + (1 / 2 * I) * fderiv ℝ α z I) := by
    ext z; simp only [dbar]; ring
  have e2 : (fun z ↦ dbar u z * α z) =
      fun z ↦ ((1 / 2) * fderiv ℝ u z 1 + (1 / 2 * I) * fderiv ℝ u z I) * α z := by
    ext z; simp only [dbar]; ring
  rw [e1, e2]
  exact h

/-- `∫ u ∂α = -∫ (∂u) α`, for `u` of class `C¹` on `Ω` and `α` with compact support in `Ω`. -/
theorem integral_mul_dz {Ω : Set ℂ} (hΩ : IsOpen Ω) {u α : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u Ω)
    (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (hs : tsupport α ⊆ Ω) :
    ∫ z, u z * dz α z = -∫ z, dz u z * α z := by
  have h := integral_mul_comb_eq_neg hΩ hu hα hc hs (1 / 2) (-(1 / 2) * I)
  have e1 : (fun z ↦ u z * dz α z) =
      fun z ↦ u z * ((1 / 2) * fderiv ℝ α z 1 + (-(1 / 2) * I) * fderiv ℝ α z I) := by
    ext z; simp only [dz]; ring
  have e2 : (fun z ↦ dz u z * α z) =
      fun z ↦ ((1 / 2) * fderiv ℝ u z 1 + (-(1 / 2) * I) * fderiv ℝ u z I) * α z := by
    ext z; simp only [dz]; ring
  rw [e1, e2]
  exact h

/-- `∫ ∂̄A = 0` for `A` of class `C¹` with compact support. -/
theorem integral_dbar_eq_zero {A : ℂ → ℂ} (hA : ContDiff ℝ 1 A) (hc : HasCompactSupport A) :
    ∫ z, dbar A z = 0 := by
  have h := integral_mul_dbar isOpen_univ (u := fun _ ↦ (1 : ℂ)) contDiffOn_const hA hc
    (subset_univ _)
  simpa [dbar] using h

/-- `∫ ∂A = 0` for `A` of class `C¹` with compact support. -/
theorem integral_dz_eq_zero {A : ℂ → ℂ} (hA : ContDiff ℝ 1 A) (hc : HasCompactSupport A) :
    ∫ z, dz A z = 0 := by
  have h := integral_mul_dz isOpen_univ (u := fun _ ↦ (1 : ℂ)) contDiffOn_const hA hc
    (subset_univ _)
  simpa [dz] using h

end AnalysisToolkit
