/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import AnalysisToolkit.Dbar.Several.Defs
public import AnalysisToolkit.Dbar.Several.WeaklyHolomorphic
import AnalysisToolkit.Dbar.Several.Duality
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Wirtinger.WholeSpace
import all AnalysisToolkit.Dbar.Several.Defs
import all AnalysisToolkit.Dbar.Several.BasicEstimate

/-!
# Hörmander's `L²` theorem for `∂̄` on `ℂⁿ`

## Main results

* `AnalysisToolkit.exists_contDiff_conjWirtingerDeriv_eq_of_const_le_leviForm`: for a `C²` weight
  `φ` on `ℂⁿ` whose Levi form is at least `c ‖v‖²`, `0 < c`, and a smooth `∂̄`-closed
  `(0,1)`-form `g` with `∫ ‖g‖² e^{-φ} < ∞`, the equation `∂̄u = g` has a smooth solution with
  `∫ |u|² e^{-φ} ≤ c⁻¹ ∫ ‖g‖² e^{-φ}`.
* `AnalysisToolkit.exists_contDiff_conjWirtingerDeriv_eq_lintegral_le_of_const_le_leviForm`: the
  same with lower Lebesgue integrals and without the integrability hypothesis.
* `AnalysisToolkit.exists_contDiff_conjWirtingerDeriv_single_eq_of_const_le_leviForm`: the same
  in coordinates, `∂u/∂z̄ⱼ = fⱼ`.

Not covered: domains other than the whole of `ℂⁿ`, weights whose Levi form has no positive constant
lower bound (in particular weights that are only plurisubharmonic), and data that are not smooth;
for weakly closed data in `L²(e^{-φ})` there is a weak solution with the same bound,
`AnalysisToolkit.exists_integral_mul_conj_dbarAdj_eq_of_const_le_leviForm`.

The proof is split as follows: `Dbar.Several.BasicEstimate` (the basic estimate for test forms),
`Mollify` (compactly supported weak forms), `Estimate` (cut-off), `Duality` (the weak solution);
the regularity of the solution is proved here, from Weyl's lemma. The private lemmas of `Defs` and
`BasicEstimate` are read with `import all`.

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
    (hw : LocallyIntegrable w) (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (v : EuclideanSpace ℂ ι) :
    Integrable fun z ↦ w z * conjWirtingerDeriv χ z v :=
  hw.integrable_smul_right_of_hasCompactSupport
    ((hχ.of_le one_le_two).continuous_conjWirtingerDeriv_apply v)
    (hasCompactSupport_conjWirtingerDeriv_apply hχc v)

section

variable [DecidableEq ι]

/-- The adjoint of the test form `e^{φ} ψ dz̄ⱼ`. -/
private theorem dbarAdj_single {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ 2 φ)
    {ψ : EuclideanSpace ℂ ι → ℂ} (hψ : ContDiff ℝ 2 ψ) (j : ι) (z : EuclideanSpace ℂ ι) :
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
    (hφ : ContDiff ℝ 2 φ) {g : EuclideanSpace ℂ ι → (EuclideanSpace ℂ ι →L⋆[ℂ] ℂ)}
    {u₀ v : EuclideanSpace ℂ ι → ℂ} (hu₀ : ContDiff ℝ 2 u₀)
    (hdu : ∀ z, conjWirtingerDeriv u₀ z = g z) (hv : LocallyIntegrable v)
    (hsol : ∀ α : ι → EuclideanSpace ℂ ι → ℂ, (∀ j, ContDiff ℝ 2 (α j)) →
      (∀ j, HasCompactSupport (α j)) →
      ∫ z, v z * conj (dbarAdj φ α z) * Real.exp (-φ z) =
        ∫ z, (∑ j, g z (EuclideanSpace.single j 1) * conj (α j z)) * Real.exp (-φ z))
    {χ : EuclideanSpace ℂ ι → ℂ} (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ) (j : ι) :
    ∫ z, (v z - u₀ z) * conjWirtingerDeriv χ z (EuclideanSpace.single j 1) = 0 := by
  set ψ : EuclideanSpace ℂ ι → ℂ := fun x ↦ conj (χ x)
  have hψ : ContDiff ℝ 2 ψ := conjCLE.contDiff.comp hχ
  have hψc : HasCompactSupport ψ := hχc.comp_left (map_zero _)
  set α : ι → EuclideanSpace ℂ ι → ℂ := Pi.single j fun x ↦ (Real.exp (φ x) : ℂ) * ψ x with hαdef
  have hexp : ContDiff ℝ 2 fun x ↦ (Real.exp (φ x) : ℂ) := ofRealCLM.contDiff.comp hφ.exp
  have hα : ∀ i, ContDiff ℝ 2 (α i) := by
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
  have h2 := integral_mul_conj_dbarAdj (hφ.of_le one_le_two) (fun j ↦ (hα j).of_le one_le_two) hαc
    (hu₀.of_le one_le_two)
  simp only [hdu] at h2
  rw [← h2] at h1
  simp only [hpt] at h1
  rw [integral_neg, integral_neg, neg_inj] at h1
  simp only [sub_mul]
  rw [integral_sub (hint v hv) (hint u₀ hu₀.continuous.locallyIntegrable), h1, sub_self]

/-- The same in every direction. -/
private theorem integral_sub_mul_conjWirtingerDeriv_apply {φ : EuclideanSpace ℂ ι → ℝ}
    (hφ : ContDiff ℝ 2 φ) {g : EuclideanSpace ℂ ι → (EuclideanSpace ℂ ι →L⋆[ℂ] ℂ)}
    {u₀ v : EuclideanSpace ℂ ι → ℂ} (hu₀ : ContDiff ℝ 2 u₀)
    (hdu : ∀ z, conjWirtingerDeriv u₀ z = g z) (hv : LocallyIntegrable v)
    (hsol : ∀ α : ι → EuclideanSpace ℂ ι → ℂ, (∀ j, ContDiff ℝ 2 (α j)) →
      (∀ j, HasCompactSupport (α j)) →
      ∫ z, v z * conj (dbarAdj φ α z) * Real.exp (-φ z) =
        ∫ z, (∑ j, g z (EuclideanSpace.single j 1) * conj (α j z)) * Real.exp (-φ z))
    {χ : EuclideanSpace ℂ ι → ℂ} (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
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

/-- **Hörmander's `L²` theorem for `∂̄` on `ℂⁿ`.** Let `φ` be a `C²` real function on `ℂⁿ` whose
Levi form is at least `c ‖v‖²` with `0 < c`, and `g` a smooth `∂̄`-closed `(0,1)`-form with
`∫ ‖g‖² e^{-φ} < ∞`. Then there is a smooth `u` with `∂̄u = g` and
`∫ |u|² e^{-φ} ≤ c⁻¹ ∫ ‖g‖² e^{-φ}`.

Only the whole of `ℂⁿ`, weights with a positive constant lower bound of the Levi form (not weights
that are only plurisubharmonic) and smooth data are covered. In one variable
`AnalysisToolkit.exists_isWeakDbarSol_setLIntegral_le` has any open set, a variable lower bound
and measurable data. -/
theorem exists_contDiff_conjWirtingerDeriv_eq_of_const_le_leviForm {φ : EuclideanSpace ℂ ι → ℝ}
    (hφ : ContDiff ℝ 2 φ) {c : ℝ} (hc : 0 < c)
    (hφc : ∀ z v, c * ‖v‖ ^ 2 ≤ (leviForm φ z v v).re)
    {g : EuclideanSpace ℂ ι → (EuclideanSpace ℂ ι →L⋆[ℂ] ℂ)} (hgs : ContDiff ℝ ∞ g)
    (hg : IsDbarClosed g)
    (hint : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) :
    ∃ u : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ u ∧ (∀ z, conjWirtingerDeriv u z = g z) ∧
      Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) ∧
      ∫ z, ‖u z‖ ^ 2 * Real.exp (-φ z) ≤ c⁻¹ * ∫ z, ‖g z‖ ^ 2 * Real.exp (-φ z) := by
  classical
  obtain ⟨v, hvm, hvi, hbound, hsol⟩ :=
    exists_integral_mul_conj_dbarAdj_eq_of_const_le_leviForm hφ hc hφc
      hgs.continuous.aestronglyMeasurable (fun i j χ hχ hχc ↦
        hg.integral_mul_conjWirtingerDeriv_sub_eq_zero (contDiff_infty.1 hgs 1) i j
          (contDiff_infty.1 hχ 1) hχc) hint
  have hv := (memLp_two_wMeas_iff hφ.continuous hvm).2 hvi
  obtain ⟨u₀, hu₀, hdu⟩ := exists_contDiff_conjWirtingerDeriv_eq (contDiff_form_apply hgs) hg
  have hvloc := locallyIntegrable_of_wMeas hφ.continuous hv
  have hweak (χ : EuclideanSpace ℂ ι → ℂ) (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
      (w : EuclideanSpace ℂ ι) : ∫ z, (v z - u₀ z) * conjWirtingerDeriv χ z w = 0 :=
    integral_sub_mul_conjWirtingerDeriv_apply hφ (hu₀.of_le (by simp)) hdu hvloc hsol hχ hχc w
  obtain ⟨H, hH, hae⟩ := exists_differentiable_ae_eq_of_integral_mul_conjWirtingerDeriv_eq_zero
    (hvloc.sub hu₀.continuous.locallyIntegrable) fun χ hχ ↦ hweak χ (hχ.of_le (by simp))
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

/-- **Hörmander's `L²` theorem for `∂̄` on `ℂⁿ`, without integrability hypothesis.** Let `φ` be a
`C²` real function on `ℂⁿ` whose Levi form is at least `c ‖v‖²` with `0 < c`, and `g` a smooth
`∂̄`-closed `(0,1)`-form. Then there is a smooth `u` with `∂̄u = g` and
`∫⁻ |u|² e^{-φ} ≤ c⁻¹ ∫⁻ ‖g‖² e^{-φ}`, where the right side may be `∞`. -/
theorem exists_contDiff_conjWirtingerDeriv_eq_lintegral_le_of_const_le_leviForm
    {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ 2 φ) {c : ℝ} (hc : 0 < c)
    (hφc : ∀ z v, c * ‖v‖ ^ 2 ≤ (leviForm φ z v v).re)
    {g : EuclideanSpace ℂ ι → (EuclideanSpace ℂ ι →L⋆[ℂ] ℂ)} (hgs : ContDiff ℝ ∞ g)
    (hg : IsDbarClosed g) :
    ∃ u : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ u ∧ (∀ z, conjWirtingerDeriv u z = g z) ∧
      ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-φ z)) ≤
        ENNReal.ofReal c⁻¹ * ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-φ z)) := by
  by_cases hint : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)
  · obtain ⟨u, h1, h2, h3, h4⟩ :=
      exists_contDiff_conjWirtingerDeriv_eq_of_const_le_leviForm hφ hc hφc hgs hg hint
    refine ⟨u, h1, h2, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal h3 (.of_forall fun z ↦ by positivity),
      ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun z ↦ by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h4
  · obtain ⟨u, h1, h2⟩ :=
      exists_contDiff_conjWirtingerDeriv_eq (contDiff_form_apply hgs) hg
    refine ⟨u, h1, h2, ?_⟩
    have hc' : Continuous fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z) :=
      (hgs.continuous.norm.pow 2).mul hφ.continuous.neg.rexp
    have : ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-φ z)) = ⊤ := by
      by_contra h
      exact hint ⟨hc'.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (.of_forall fun z ↦ by positivity)).2 (lt_top_iff_ne_top.2 h)⟩
    rw [this, ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 hc)).ne']
    exact le_top

/-- **Hörmander's `L²` theorem in coordinates.** Let `φ` be a `C²` real function on `ℂⁿ` whose Levi
form is at least `c ‖v‖²` with `0 < c`, and `fⱼ` smooth functions with `∂fⱼ/∂z̄ᵢ = ∂fᵢ/∂z̄ⱼ` and
`∫ (∑ |fⱼ|²) e^{-φ} < ∞`. Then there is a smooth `u` with `∂u/∂z̄ⱼ = fⱼ` for all `j` and
`∫ |u|² e^{-φ} ≤ c⁻¹ ∫ (∑ |fⱼ|²) e^{-φ}`. -/
theorem exists_contDiff_conjWirtingerDeriv_single_eq_of_const_le_leviForm [DecidableEq ι]
    {φ : EuclideanSpace ℂ ι → ℝ} (hφ : ContDiff ℝ 2 φ) {c : ℝ} (hc : 0 < c)
    (hφc : ∀ z v, c * ‖v‖ ^ 2 ≤ (leviForm φ z v v).re)
    {f : ι → EuclideanSpace ℂ ι → ℂ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (h : ∀ z i j, conjWirtingerDeriv (f j) z (EuclideanSpace.single i 1) =
      conjWirtingerDeriv (f i) z (EuclideanSpace.single j 1))
    (hint : Integrable fun z ↦ (∑ j, ‖f j z‖ ^ 2) * Real.exp (-φ z)) :
    ∃ u : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ u ∧
      (∀ z j, conjWirtingerDeriv u z (EuclideanSpace.single j 1) = f j z) ∧
      Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-φ z)) ∧
      ∫ z, ‖u z‖ ^ 2 * Real.exp (-φ z) ≤
        c⁻¹ * ∫ z, (∑ j, ‖f j z‖ ^ 2) * Real.exp (-φ z) := by
  set g : EuclideanSpace ℂ ι → (EuclideanSpace ℂ ι →L⋆[ℂ] ℂ) := fun z ↦ ofCoeff fun j ↦ f j z
  have hs (j : ι) : (fun z ↦ g z (EuclideanSpace.single j 1)) = f j :=
    funext fun z ↦ ofCoeff_single (fun j ↦ f j z) j
  have hgs : ContDiff ℝ ∞ g := contDiff_ofCoeff hf
  have hg : IsDbarClosed g := (isDbarClosed_iff_single (hgs.differentiable (by simp))).2
    fun z i j ↦ by rw [hs, hs]; exact h z i j
  have hn (z : EuclideanSpace ℂ ι) : ‖g z‖ ^ 2 = ∑ j, ‖f j z‖ ^ 2 := by
    rw [norm_sq_eq_sum_norm_sq_apply_single]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hs j]
  obtain ⟨u, h1, h2, h3, h4⟩ := exists_contDiff_conjWirtingerDeriv_eq_of_const_le_leviForm hφ hc
    hφc hgs hg (by simpa only [hn] using hint)
  exact ⟨u, h1, fun z j ↦ by rw [h2]; exact congrFun (hs j) z, h3, by simpa only [hn] using h4⟩

end AnalysisToolkit
