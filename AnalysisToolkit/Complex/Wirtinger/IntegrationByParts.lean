/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.Wirtinger.Laplacian

/-!
# Integration by parts for `∂`, `∂̄` and `∂∂̄`

One of the two functions has compact support in an open set; the other is only smooth there.

**Provenance.** `OrtegaCerdaMultipliers/Foundations/Wirtinger.lean` of MR1949832 (first written for
MR1340337; same author, Apache-2.0); proofs updated to Lean v4.37.0-rc2, `lap` renamed to `ddbar`.
-/

public section

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

namespace AnalysisToolkit

/-- A function continuous on an open set `Ω`, times a continuous function whose topological support
lies in `Ω`, is continuous on all of `ℂ`. -/
theorem continuous_mul_of_tsupport_subset {Ω : Set ℂ} (hΩ : IsOpen Ω) {h β : ℂ → ℂ}
    (hh : ContinuousOn h Ω) (hβ : Continuous β) (hs : tsupport β ⊆ Ω) :
    Continuous (fun x ↦ h x * β x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact (hh.continuousAt (hΩ.mem_nhds hx)).mul hβ.continuousAt
  · have hx' : x ∉ tsupport β := fun h' ↦ hx (hs h')
    rw [notMem_tsupport_iff_eventuallyEq] at hx'
    have : (fun _ ↦ (0 : ℂ)) =ᶠ[𝓝 x] fun x ↦ h x * β x := by
      filter_upwards [hx'] with y hy
      simp [hy]
    exact continuousAt_const.congr this

/-- A function continuous on the open set `Ω`, times a continuous function with compact support in
`Ω`, is integrable on `ℂ`. -/
theorem integrable_mul_of_tsupport_subset {Ω : Set ℂ} (hΩ : IsOpen Ω) {h β : ℂ → ℂ}
    (hh : ContinuousOn h Ω) (hβ : Continuous β) (hc : HasCompactSupport β)
    (hs : tsupport β ⊆ Ω) : Integrable (fun x ↦ h x * β x) :=
  (continuous_mul_of_tsupport_subset hΩ hh hβ hs).integrable_of_hasCompactSupport
    (hc.mul_left (f := h))

/-- Integration by parts in a fixed real direction `v`. -/
theorem integral_mul_fderiv_eq_neg {Ω : Set ℂ} (hΩ : IsOpen Ω) {u α : ℂ → ℂ}
    (hu : ContDiffOn ℝ 1 u Ω) (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α)
    (hs : tsupport α ⊆ Ω) (v : ℂ) :
    ∫ z, u z * fderiv ℝ α z v = -∫ z, fderiv ℝ u z v * α z := by
  have hdu : ContinuousOn (fun z ↦ fderiv ℝ u z v) Ω :=
    (hu.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hdα : Continuous (fun z ↦ fderiv ℝ α z v) :=
    (hα.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
  · exact integrable_mul_of_tsupport_subset hΩ hdu hα.continuous hc hs
  · exact integrable_mul_of_tsupport_subset hΩ hu.continuousOn hdα (hc.fderiv_apply (𝕜 := ℝ) v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hs)
  · exact integrable_mul_of_tsupport_subset hΩ hu.continuousOn hα.continuous hc hs
  · intro x hx
    exact (hu.differentiableOn one_ne_zero x (hs hx)).differentiableAt (hΩ.mem_nhds (hs hx))
  · intro x _
    exact hα.differentiable one_ne_zero x

/-- Integration by parts for a combination `a ∂_x + b ∂_y`. -/
theorem integral_mul_comb_eq_neg {Ω : Set ℂ} (hΩ : IsOpen Ω) {u α : ℂ → ℂ}
    (hu : ContDiffOn ℝ 1 u Ω) (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α)
    (hs : tsupport α ⊆ Ω) (a b : ℂ) :
    ∫ z, u z * (a * fderiv ℝ α z 1 + b * fderiv ℝ α z I) =
      -∫ z, (a * fderiv ℝ u z 1 + b * fderiv ℝ u z I) * α z := by
  have hdu : ∀ v, ContinuousOn (fun z ↦ fderiv ℝ u z v) Ω := fun v ↦
    (hu.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hdα : ∀ v, Continuous (fun z ↦ fderiv ℝ α z v) := fun v ↦
    (hα.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i : ∀ v, Integrable (fun z ↦ u z * fderiv ℝ α z v) := fun v ↦
    integrable_mul_of_tsupport_subset hΩ hu.continuousOn (hdα v) (hc.fderiv_apply (𝕜 := ℝ) v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hs)
  have j : ∀ v, Integrable (fun z ↦ fderiv ℝ u z v * α z) := fun v ↦
    integrable_mul_of_tsupport_subset hΩ (hdu v) hα.continuous hc hs
  calc ∫ z, u z * (a * fderiv ℝ α z 1 + b * fderiv ℝ α z I)
      = ∫ z, (a * (u z * fderiv ℝ α z 1) + b * (u z * fderiv ℝ α z I)) := by
        congr 1; ext z; ring
    _ = a * (∫ z, u z * fderiv ℝ α z 1) + b * (∫ z, u z * fderiv ℝ α z I) := by
        rw [integral_add ((i 1).const_mul a) ((i I).const_mul b), integral_const_mul,
          integral_const_mul]
    _ = -(a * (∫ z, fderiv ℝ u z 1 * α z) + b * (∫ z, fderiv ℝ u z I * α z)) := by
        rw [integral_mul_fderiv_eq_neg hΩ hu hα hc hs 1,
          integral_mul_fderiv_eq_neg hΩ hu hα hc hs I]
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

/-- `∫ g ∂∂̄U = ∫ (∂∂̄g) U` for functions of class `C²`, one of them with compact support. -/
theorem integral_mul_ddbar {g U : ℂ → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (hU : ContDiff ℝ 2 U) : ∫ z, g z * ddbar U z = ∫ z, ddbar g z * U z := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  push_cast
  have hU2 : ∀ z, (ddbar U z : ℂ) = dbar (dz (cplx U)) z := fun z ↦
    (dbar_dz_cplx hU.contDiffAt).symm
  have hg2 : ∀ z, (ddbar g z : ℂ) = dz (dbar (cplx g)) z := fun z ↦
    (dz_dbar_cplx hg.contDiffAt).symm
  simp_rw [hU2, hg2]
  have hgC : ContDiff ℝ 2 (cplx g) := contDiff_cplx hg
  have hUC : ContDiff ℝ 2 (cplx U) := contDiff_cplx hU
  have hgcC : HasCompactSupport (cplx g) := hasCompactSupport_cplx hgc
  -- first integration by parts (`∂̄`)
  have h1 := integral_mul_dbar isOpen_univ (u := dz (cplx U)) (α := cplx g)
    (contDiff_dz hUC).contDiffOn (hgC.of_le (by norm_num)) hgcC (subset_univ _)
  -- second integration by parts (`∂`)
  have h2 := integral_mul_dz isOpen_univ (u := cplx U) (α := dbar (cplx g))
    (hUC.of_le (by norm_num)).contDiffOn (contDiff_dbar hgC) (hasCompactSupport_dbar hgcC)
    (subset_univ _)
  calc ∫ z, (g z : ℂ) * dbar (dz (cplx U)) z = ∫ z, dbar (dz (cplx U)) z * cplx g z := by
        congr 1; ext z; simp only [cplx]; ring
    _ = -∫ z, dz (cplx U) z * dbar (cplx g) z := by rw [h1, neg_neg]
    _ = ∫ z, cplx U z * dz (dbar (cplx g)) z := h2.symm
    _ = ∫ z, dz (dbar (cplx g)) z * (U z : ℂ) := by
        congr 1; ext z; simp only [cplx]; ring


end AnalysisToolkit
