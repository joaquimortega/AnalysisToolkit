/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import AnalysisToolkit.Dbar.Several.WeaklyHolomorphic
import AnalysisToolkit.Dbar.Several.Duality
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Wirtinger.WholeSpace
import all AnalysisToolkit.Dbar.Several.BasicEstimate

/-!
# Hörmander's `L²` theorem for `∂̄` on `ℂⁿ`

## Main results

* `AnalysisToolkit.exists_contDiff_conjWirtingerDeriv_eq_of_le_leviForm`: for a smooth weight `φ`
  on `ℂⁿ` whose Levi form is at least `c ‖v‖²`, `0 < c`, and a smooth `∂̄`-closed `(0,1)`-form `g`,
  the equation `∂̄u = g` has a smooth solution with `∫ |u|² e^{-φ} ≤ c⁻¹ ∫ ‖g‖² e^{-φ}`.

The proof is split as follows: `Dbar.Several.BasicEstimate` (the basic estimate for test forms),
`Mollify` (compactly supported weak forms), `Estimate` (cut-off), `Duality` (the weak solution);
the regularity of the solution is proved here, from Weyl's lemma.

For one variable, `AnalysisToolkit.Dbar.Hormander` has any open set, a `C²` weight, a variable
lower bound and measurable data.

**Provenance.** MR2217685, `Hormander.lean` (same author, Apache-2.0).
-/

public section

open MeasureTheory Metric Set Complex Filter Topology TauCeti
open scoped ENNReal NNReal ContDiff ComplexConjugate Convolution

namespace AnalysisToolkit

variable {ι : Type*} [Fintype ι]

private theorem integrable_mul_conjWirtingerDeriv {w χ : EuclideanSpace ℂ ι → ℂ}
    (hw : LocallyIntegrable w) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (v : EuclideanSpace ℂ ι) :
    Integrable fun z ↦ w z * conjWirtingerDeriv χ z v :=
  hw.integrable_smul_right_of_hasCompactSupport
    ((contDiff_infty.1 hχ 1).continuous_conjWirtingerDeriv_apply v)
    (hasCompactSupport_conjWirtingerDeriv_apply hχc v)

section

variable [DecidableEq ι]

/-- The adjoint of the test form `e^{φ} ψ dz̄ⱼ`. -/
private theorem dbarAdj_single {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {ψ : EuclideanSpace ℂ ι → ℂ} (hψ : ContDiff ℝ ∞ ψ) (j : ι) (z : EuclideanSpace ℂ ι) :
    dbarAdj φ (Pi.single j fun x ↦ (Real.exp (φ x) : ℂ) * ψ x) z =
      -((Real.exp (φ z) : ℂ) * wirtingerDeriv ψ z (EuclideanSpace.single j 1)) := by
  have he : HasFDerivAt (fun x ↦ (Real.exp (φ x) : ℂ))
      (ofRealCLM.comp (Real.exp (φ z) • fderiv ℝ φ z)) z :=
    ofRealCLM.hasFDerivAt.comp z ((hφ.differentiable (by simp) z).hasFDerivAt.exp)
  have hφc : HasFDerivAt (fun x ↦ (φ x : ℂ)) (ofRealCLM.comp (fderiv ℝ φ z)) z :=
    ofRealCLM.hasFDerivAt.comp z (hφ.differentiable (by simp) z).hasFDerivAt
  have hm := he.mul (hψ.differentiable (by simp) z).hasFDerivAt
  rw [dbarAdj, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, wirtingerDeriv_apply, wirtingerDeriv_apply, wirtingerDeriv_apply,
      HasFDerivAt.fderiv (f := fun x ↦ (Real.exp (φ x) : ℂ) * ψ x) hm, hφc.fderiv]
    simp
    ring
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi]
    simp [wirtingerDeriv_apply]
  · simp

/-- A smooth solution of `∂̄u₀ = g` differs from a weak solution of the adjoint equation by a
function with `∂̄ = 0` in the sense of distributions. -/
private theorem integral_sub_mul_conjWirtingerDeriv {φ : EuclideanSpace ℂ ι → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {g : EuclideanSpace ℂ ι → (EuclideanSpace ℂ ι →L⋆[ℂ] ℂ)}
    {u₀ v : EuclideanSpace ℂ ι → ℂ} (hu₀ : ContDiff ℝ ∞ u₀)
    (hdu : ∀ z, conjWirtingerDeriv u₀ z = g z) (hv : LocallyIntegrable v)
    (hsol : ∀ α : ι → EuclideanSpace ℂ ι → ℂ, (∀ j, ContDiff ℝ ∞ (α j)) →
      (∀ j, HasCompactSupport (α j)) →
      ∫ z, v z * conj (dbarAdj φ α z) * Real.exp (-φ z) =
        ∫ z, (∑ j, g z (EuclideanSpace.single j 1) * conj (α j z)) * Real.exp (-φ z))
    {χ : EuclideanSpace ℂ ι → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (j : ι) :
    ∫ z, (v z - u₀ z) * conjWirtingerDeriv χ z (EuclideanSpace.single j 1) = 0 := by
  set ψ : EuclideanSpace ℂ ι → ℂ := fun x ↦ conj (χ x)
  have hψ : ContDiff ℝ ∞ ψ := conjCLE.contDiff.comp hχ
  have hψc : HasCompactSupport ψ := hχc.comp_left (map_zero _)
  set α : ι → EuclideanSpace ℂ ι → ℂ := Pi.single j fun x ↦ (Real.exp (φ x) : ℂ) * ψ x with hαdef
  have hexp : ContDiff ℝ ∞ fun x ↦ (Real.exp (φ x) : ℂ) := ofRealCLM.contDiff.comp hφ.exp
  have hα : ∀ i, ContDiff ℝ ∞ (α i) := by
    intro i
    by_cases hi : i = j
    · subst hi; rw [hαdef, Pi.single_eq_same]; exact hexp.mul hψ
    · rw [hαdef, Pi.single_eq_of_ne hi]; exact contDiff_const
  have hαc : ∀ i, HasCompactSupport (α i) := by
    intro i
    by_cases hi : i = j
    · subst hi; rw [hαdef, Pi.single_eq_same]; exact hψc.mul_left
    · rw [hαdef, Pi.single_eq_of_ne hi]; exact HasCompactSupport.zero
  have hconj : ∀ z, conj (wirtingerDeriv ψ z (EuclideanSpace.single j 1)) =
      conjWirtingerDeriv χ z (EuclideanSpace.single j 1) := by
    intro z
    have h : HasFDerivAt ψ ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ χ z)) z :=
      conjCLE.hasFDerivAt.comp z (hχ.differentiable (by simp) z).hasFDerivAt
    rw [wirtingerDeriv_apply, conjWirtingerDeriv_apply, h.fderiv]
    simp [map_ofNat]
  have hpt (w : EuclideanSpace ℂ ι → ℂ) (z : EuclideanSpace ℂ ι) :
      w z * conj (dbarAdj φ α z) * Real.exp (-φ z) =
        -(w z * conjWirtingerDeriv χ z (EuclideanSpace.single j 1)) := by
    have h1 := ofReal_exp_mul_exp_neg (φ z)
    rw [hαdef, dbarAdj_single hφ hψ, map_neg, map_mul, conj_ofReal, hconj]
    linear_combination (-(w z * conjWirtingerDeriv χ z (EuclideanSpace.single j 1))) * h1
  have hint : ∀ w : EuclideanSpace ℂ ι → ℂ, LocallyIntegrable w →
      Integrable fun z ↦ w z * conjWirtingerDeriv χ z (EuclideanSpace.single j 1) := fun w hw ↦
    integrable_mul_conjWirtingerDeriv hw hχ hχc _
  have h1 := hsol α hα hαc
  have h2 := integral_mul_conj_dbarAdj hφ hα hαc hu₀
  simp only [hdu] at h2
  rw [← h2] at h1
  simp only [hpt] at h1
  rw [integral_neg, integral_neg, neg_inj] at h1
  simp only [sub_mul]
  rw [integral_sub (hint v hv) (hint u₀ hu₀.continuous.locallyIntegrable), h1, sub_self]

/-- The same in every direction. -/
private theorem integral_sub_mul_conjWirtingerDeriv_apply {φ : EuclideanSpace ℂ ι → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {g : EuclideanSpace ℂ ι → (EuclideanSpace ℂ ι →L⋆[ℂ] ℂ)}
    {u₀ v : EuclideanSpace ℂ ι → ℂ} (hu₀ : ContDiff ℝ ∞ u₀)
    (hdu : ∀ z, conjWirtingerDeriv u₀ z = g z) (hv : LocallyIntegrable v)
    (hsol : ∀ α : ι → EuclideanSpace ℂ ι → ℂ, (∀ j, ContDiff ℝ ∞ (α j)) →
      (∀ j, HasCompactSupport (α j)) →
      ∫ z, v z * conj (dbarAdj φ α z) * Real.exp (-φ z) =
        ∫ z, (∑ j, g z (EuclideanSpace.single j 1) * conj (α j z)) * Real.exp (-φ z))
    {χ : EuclideanSpace ℂ ι → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (w : EuclideanSpace ℂ ι) :
    ∫ z, (v z - u₀ z) * conjWirtingerDeriv χ z w = 0 := by
  have hsum (z : EuclideanSpace ℂ ι) : (v z - u₀ z) * conjWirtingerDeriv χ z w =
      ∑ j, conj (w j) * ((v z - u₀ z) * conjWirtingerDeriv χ z (EuclideanSpace.single j 1)) := by
    conv_lhs => rw [← show ∑ j, w j • EuclideanSpace.single j (1 : ℂ) = w by
      simpa using (EuclideanSpace.basisFun ι ℂ).sum_repr w]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.map_smulₛₗ, smul_eq_mul]
    ring
  have hint (j : ι) : Integrable fun z ↦
      (v z - u₀ z) * conjWirtingerDeriv χ z (EuclideanSpace.single j 1) :=
    integrable_mul_conjWirtingerDeriv (hv.sub hu₀.continuous.locallyIntegrable) hχ hχc _
  simp only [hsum]
  rw [integral_finsetSum _ fun j _ ↦ (hint j).const_mul _]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul,
    integral_sub_mul_conjWirtingerDeriv hφ hu₀ hdu hv hsol hχ hχc, mul_zero]

end

/-- **Hörmander's `L²` theorem for `∂̄` on `ℂⁿ`.** Let `φ` be a smooth real function on `ℂⁿ` whose
Levi form is at least `c ‖v‖²` with `0 < c`, and `g` a smooth `∂̄`-closed `(0,1)`-form with
`∫ ‖g‖² e^{-φ} < ∞`. Then there is a smooth `u` with `∂̄u = g` and
`∫ |u|² e^{-φ} ≤ c⁻¹ ∫ ‖g‖² e^{-φ}`. -/
theorem exists_contDiff_conjWirtingerDeriv_eq_of_le_leviForm {φ : EuclideanSpace ℂ ι → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : 0 < c)
    (hφc : ∀ z v, c * ‖v‖ ^ 2 ≤ (leviForm φ z v v).re)
    {g : EuclideanSpace ℂ ι → (EuclideanSpace ℂ ι →L⋆[ℂ] ℂ)} (hg : IsDbarClosed g)
    (hint : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) :
    ∃ u : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ u ∧ (∀ z, conjWirtingerDeriv u z = g z) ∧
      Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) ∧
      ∫ z, ‖u z‖ ^ 2 * Real.exp (-φ z) ≤ c⁻¹ * ∫ z, ‖g z‖ ^ 2 * Real.exp (-φ z) := by
  classical
  obtain ⟨v, hvm, hvi, hbound, hsol⟩ :=
    exists_integral_mul_conj_dbarAdj_eq_of_le_leviForm hφ hc hφc hg hint
  have hv := (memLp_two_wMeas_iff hφ.continuous hvm).2 hvi
  obtain ⟨u₀, hu₀, hdu⟩ := exists_contDiff_conjWirtingerDeriv_eq hg.contDiff_apply
    hg.conjWirtingerDeriv_comm
  have hvloc := locallyIntegrable_of_wMeas hφ.continuous hv
  have hweak (χ : EuclideanSpace ℂ ι → ℂ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
      (w : EuclideanSpace ℂ ι) : ∫ z, (v z - u₀ z) * conjWirtingerDeriv χ z w = 0 :=
    integral_sub_mul_conjWirtingerDeriv_apply hφ hu₀ hdu hvloc hsol hχ hχc w
  obtain ⟨H, hH, hae⟩ := exists_differentiable_ae_eq_of_integral_mul_conjWirtingerDeriv_eq_zero
    (hvloc.sub hu₀.continuous.locallyIntegrable) hweak
  have hHs : ContDiff ℝ ∞ H :=
    (hH.contDiff_of_finiteDimensional (n := ∞)).restrict_scalars ℝ
  have huv : (fun z ↦ u₀ z + H z) =ᵐ[volume] v := by
    filter_upwards [hae] with z hz
    rw [← hz, Pi.sub_apply, add_sub_cancel]
  have hsq : (fun z ↦ ‖u₀ z + H z‖ ^ 2 * Real.exp (-φ z)) =ᵐ[volume]
      fun z ↦ ‖v z‖ ^ 2 * Real.exp (-φ z) := by
    filter_upwards [huv] with z hz
    rw [hz]
  refine ⟨fun z ↦ u₀ z + H z, hu₀.add hHs, fun z ↦ ?_, ?_, ?_⟩
  · have hH0 : conjWirtingerDeriv H z = 0 := (hH z).conjWirtingerDeriv_eq_zero
    change conjWirtingerDeriv (u₀ + H) z = g z
    rw [conjWirtingerDeriv_add (hu₀.differentiable (by simp) z) (hHs.differentiable (by simp) z),
      hdu, hH0, add_zero]
  · exact ((memLp_two_wMeas_iff hφ.continuous hvloc.aestronglyMeasurable).1 hv).congr hsq.symm
  · rwa [integral_congr_ae hsq]

end AnalysisToolkit
