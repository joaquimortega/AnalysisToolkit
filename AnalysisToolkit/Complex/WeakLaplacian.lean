/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.Wirtinger.Defs
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# The Laplacian in the sense of distributions

Green's second identity against compactly supported `C²` functions, and Weyl's lemma in its
classical form, on a finite-dimensional real inner product space `E`.

* `AnalysisToolkit.integral_laplacian_smul_eq_integral_smul_laplacian`: `∫ Δχ • U = ∫ χ • ΔU`
  for `U` of class `C²` on an open set containing the support of `χ`; `…_mul_…` is the real form
  `∫ U Δχ = ∫ ΔU χ`, and `integral_mul_ddbar_of_contDiffOn` the `∂∂̄` form on `ℂ`.
* `AnalysisToolkit.integral_laplacian_smul_eq_zero_of_harmonicOnNhd`: `∫ Δχ • U = 0` for `U`
  harmonic.
* `AnalysisToolkit.exists_harmonicOnNhd_ae_eq_of_integral_laplacian_smul_eq_zero`,
  `AnalysisToolkit.harmonicOnNhd_of_integral_laplacian_smul_eq_zero`: Weyl's lemma for locally
  integrable and for continuous functions.

For the support, compact support and continuity of `Δ χ` use Tau Ceti's
`TauCeti.tsupport_laplacian_subset`, `TauCeti.laplacian_of_notMem_tsupport`,
`HasCompactSupport.laplacian` and `ContDiff.continuous_laplacian`
(`TauCeti.Analysis.InnerProductSpace.Laplacian.Basic`).

**Provenance.** `OrtegaCerdaMultipliers/Potential/{Fundamental,Weyl}.lean` of MR1949832 (same
author, Apache-2.0), there on `ℂ` with real values. The proofs are new: Green's identity is now
deduced from Tau Ceti's `integral_mul_laplacian_sub_mul_laplacian`, and Weyl's lemma from
`TauCeti.WeaklyHarmonicOn`.
-/

public section

open MeasureTheory Set InnerProductSpace TopologicalSpace
open scoped Laplacian Gradient RealInnerProductSpace

namespace AnalysisToolkit

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}

/-- Green's second identity for real functions. -/
private theorem integral_mul_laplacian_eq_real (hΩ : IsOpen Ω) {U χ : E → ℝ}
    (hU : ContDiffOn ℝ 2 U Ω) (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ω) : ∫ x, U x * Δ χ x ∂μ = ∫ x, χ x * Δ U x ∂μ := by
  have hU' : ∀ x ∈ tsupport χ, ContDiffAt ℝ 2 U x := fun x hx ↦
    hU.contDiffAt (hΩ.mem_nhds (hs hx))
  have h1 := TauCeti.integral_mul_laplacian_sub_mul_laplacian (μ := μ) (f := χ) (p := U)
    (h := fun _ ↦ 1) hU' (fun _ _ ↦ contDiffAt_const) hχ hc
  have h2 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := μ) hU'
    (hχ.of_le one_le_two) hc
  simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, mul_zero, sub_zero,
    mul_one, one_mul] at h1
  linarith

/-- **Green's second identity** against a compactly supported function: `∫ Δχ • U = ∫ χ • ΔU` if
`U` is `C²` on an open set containing the support of the `C²` function `χ`. -/
theorem integral_laplacian_smul_eq_integral_smul_laplacian (hΩ : IsOpen Ω) {U : E → F}
    {χ : E → ℝ} (hU : ContDiffOn ℝ 2 U Ω) (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ω) : ∫ x, Δ χ x • U x ∂μ = ∫ x, χ x • Δ U x ∂μ := by
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  have hsΔ : tsupport (Δ χ) ⊆ tsupport χ := TauCeti.tsupport_laplacian_subset χ
  have i₁ : Integrable (fun x ↦ Δ χ x • U x) μ :=
    (ContinuousOn.continuous_of_tsupport_subset
      (hχ.continuous_laplacian.continuousOn.smul hU.continuousOn) hΩ
      ((tsupport_smul_subset_left _ _).trans (hsΔ.trans hs))).integrable_of_hasCompactSupport
      hc.laplacian.smul_right
  have i₂ : Integrable (fun x ↦ χ x • Δ U x) μ :=
    (ContinuousOn.continuous_of_tsupport_subset
      (hχ.continuous.continuousOn.smul (hU.continuousOn_laplacian hΩ)) hΩ
      ((tsupport_smul_subset_left _ _).trans hs)).integrable_of_hasCompactSupport hc.smul_right
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun L ↦ ?_
  have hL : ∀ x, χ x * Δ (L ∘ U) x = L (χ x • Δ U x) := fun x ↦ by
    by_cases hx : x ∈ tsupport χ
    · rw [(hU.contDiffAt (hΩ.mem_nhds (hs hx))).laplacian_CLM_comp_left, map_smul, smul_eq_mul,
        Function.comp_apply]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [← L.integral_comp_comm i₁, ← L.integral_comp_comm i₂]
  simp_rw [← hL]
  rw [← integral_mul_laplacian_eq_real hΩ (L.contDiff.comp_contDiffOn hU) hχ hc hs]
  simp [mul_comm]

/-- **Green's second identity**, real form: `∫ U Δχ = ∫ ΔU χ` if `U` is `C²` on an open set
containing the support of the `C²` function `χ`. -/
theorem integral_mul_laplacian_eq_integral_laplacian_mul (hΩ : IsOpen Ω) {U χ : E → ℝ}
    (hU : ContDiffOn ℝ 2 U Ω) (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ω) : ∫ x, U x * Δ χ x ∂μ = ∫ x, Δ U x * χ x ∂μ := by
  simpa only [mul_comm] using integral_mul_laplacian_eq_real (μ := μ) hΩ hU hχ hc hs

/-- **Green's second identity** for `∂∂̄ = ¼ Δ` on the plane: `∫ U ∂∂̄χ = ∫ ∂∂̄U χ` if `U` is
`C²` on an open set containing the support of the `C²` function `χ`. -/
theorem integral_mul_ddbar_of_contDiffOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {U χ : ℂ → ℝ}
    (hU : ContDiffOn ℝ 2 U Ω) (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ω) : ∫ z, U z * ddbar χ z = ∫ z, ddbar U z * χ z := by
  simp only [ddbar, mul_left_comm (U _), mul_assoc, integral_const_mul,
    integral_mul_laplacian_eq_integral_laplacian_mul hΩ hU hχ hc hs]

/-- `∫ Δχ • U = 0` if `U` is harmonic on an open set containing the support of the `C²` function
`χ`. For test functions `χ` this is `InnerProductSpace.HarmonicOnNhd.weaklyHarmonicOn` of Tau
Ceti. -/
theorem integral_laplacian_smul_eq_zero_of_harmonicOnNhd (hΩ : IsOpen Ω) {U : E → F}
    {χ : E → ℝ} (hU : HarmonicOnNhd U Ω) (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ω) : ∫ x, Δ χ x • U x ∂μ = 0 := by
  rw [integral_laplacian_smul_eq_integral_smul_laplacian hΩ hU.contDiffOn hχ hc hs]
  refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport χ
  · simp [(hU x (hs hx)).2.self_of_nhds]
  · simp [image_eq_zero_of_notMem_tsupport hx]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A locally integrable function with `∫ Δχ • f = 0` for all smooth `χ` with compact support in
the open set `Ω` is weakly harmonic on `Ω` in the sense of `TauCeti.WeaklyHarmonicOn`. -/
theorem weaklyHarmonicOn_of_integral_laplacian_smul_eq_zero {Ω : Opens E} {f : E → F}
    (hf : LocallyIntegrableOn f Ω μ)
    (h : ∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
      ∫ x, Δ χ x • f x ∂μ = 0) :
    TauCeti.WeaklyHarmonicOn μ Ω f :=
  TauCeti.weaklyHarmonicOn_iff.2
    ⟨hf, fun φ ↦ h φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset⟩

/-- **Weyl's lemma**: a locally integrable function on the open set `Ω` with `∫ Δχ • f = 0` for
all smooth `χ` with compact support in `Ω` is a.e. equal on `Ω` to a harmonic function. -/
theorem exists_harmonicOnNhd_ae_eq_of_integral_laplacian_smul_eq_zero [FiniteDimensional ℝ F]
    (hΩ : IsOpen Ω) {f : E → F} (hf : LocallyIntegrableOn f Ω μ)
    (h : ∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
      ∫ x, Δ χ x • f x ∂μ = 0) :
    ∃ u : E → F, HarmonicOnNhd u Ω ∧ f =ᵐ[μ.restrict Ω] u :=
  (weaklyHarmonicOn_of_integral_laplacian_smul_eq_zero (Ω := ⟨Ω, hΩ⟩) hf h
    ).exists_harmonicOnNhd_ae_eq

/-- **Weyl's lemma** for continuous functions: a continuous function on the open set `Ω` with
`∫ Δχ • f = 0` for all smooth `χ` with compact support in `Ω` is harmonic on `Ω`. -/
theorem harmonicOnNhd_of_integral_laplacian_smul_eq_zero [FiniteDimensional ℝ F]
    (hΩ : IsOpen Ω) {f : E → F} (hf : ContinuousOn f Ω)
    (h : ∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
      ∫ x, Δ χ x • f x ∂μ = 0) :
    HarmonicOnNhd f Ω :=
  (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := μ) (Ω := ⟨Ω, hΩ⟩) hf).2
    (weaklyHarmonicOn_of_integral_laplacian_smul_eq_zero
      (hf.locallyIntegrableOn hΩ.measurableSet) h)

end AnalysisToolkit
