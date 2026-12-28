/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

/-!
# Weakly holomorphic functions on `ℂⁿ`, and `∂̄`-closed forms

The operator `∂̄` is `TauCeti.conjWirtingerDeriv`; a `(0,1)`-form on `V` is a map
`V → (V →L⋆[ℂ] ℂ)`.

## Main definitions and results

* `AnalysisToolkit.IsDbarClosed`: a smooth `∂̄`-closed `(0,1)`-form.
* `AnalysisToolkit.integral_mul_conjWirtingerDeriv_eq_neg`: integration by parts for `∂̄`.
* `AnalysisToolkit.exists_differentiable_ae_eq_of_integral_mul_conjWirtingerDeriv_eq_zero`: **Weyl's
  lemma** for `∂̄` in several variables: a locally integrable function with `∂̄u = 0` in the sense
  of distributions is almost everywhere equal to an entire function.

In one variable Weyl's lemma is Tau Ceti's
`TauCeti.HasWeakConjWirtingerDerivOn.exists_differentiableOn_ae_eq`; the proof here goes through its
Weyl lemma for the Laplacian.

**Provenance.** MR2217685, `WeaklyHolomorphic.lean` (same author, Apache-2.0); integration by
parts is now on any finite dimensional complex space with a Haar measure.
-/

public section

open MeasureTheory Metric Set Complex Filter Topology TauCeti
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace AnalysisToolkit

variable {ι : Type*} [Fintype ι]

/-- A `(0,1)`-form `g`, given as a map to the antilinear maps, is smooth and `∂̄`-closed:
`∂̄ᵥ(g w) = ∂̄_w(g v)` at every point, for all vectors `v`, `w`. -/
structure IsDbarClosed {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (g : V → (V →L⋆[ℂ] F)) : Prop where
  /-- The form has smooth coefficients. -/
  contDiff : ContDiff ℝ ∞ g
  /-- The form is `∂̄`-closed. -/
  conjWirtingerDeriv_comm : ∀ z v w,
    conjWirtingerDeriv (fun y ↦ g y w) z v = conjWirtingerDeriv (fun y ↦ g y v) z w

/-- The values of a smooth `∂̄`-closed form on a fixed vector are smooth. -/
theorem IsDbarClosed.contDiff_apply {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : V → (V →L⋆[ℂ] F)} (hg : IsDbarClosed g)
    (w : V) : ContDiff ℝ ∞ fun z ↦ g z w :=
  ((ContinuousLinearMap.apply' F (starRingEnd ℂ) w).restrictScalars ℝ).contDiff.comp hg.contDiff

/-- `∂̄u` of a smooth function `u` is a smooth `∂̄`-closed form. -/
theorem isDbarClosed_conjWirtingerDeriv {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : V → F} (hu : ContDiff ℝ ∞ u) :
    IsDbarClosed (conjWirtingerDeriv u) := by
  let Φ : (V →L[ℝ] F) →L[ℝ] (V →L⋆[ℂ] F) := LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.complexAntilinearPart
      map_add' := ContinuousLinearMap.complexAntilinearPart_add
      map_smul' := ContinuousLinearMap.complexAntilinearPart_smul } 1 fun Ψ ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      change ‖Ψ.complexAntilinearPart v‖ ≤ _
      have h₁ := Ψ.le_opNorm v
      have h₂ := Ψ.le_opNorm (I • v)
      rw [norm_smul, norm_I, one_mul] at h₂
      have h₃ := norm_add_le (Ψ v) (I • Ψ (I • v))
      rw [norm_smul I, norm_I, one_mul] at h₃
      rw [ContinuousLinearMap.complexAntilinearPart_apply, norm_smul, norm_inv, Real.norm_two]
      linarith
  have h : conjWirtingerDeriv u = fun z ↦ Φ (fderiv ℝ u z) :=
    funext (conjWirtingerDeriv_eq_complexAntilinearPart u)
  refine ⟨?_, fun z v w ↦
    conjWirtingerDeriv_conjWirtingerDeriv_comm (contDiff_infty.1 hu 2).contDiffAt w v⟩
  rw [h]
  exact Φ.contDiff.comp (hu.fderiv_right (by simp))

/-- `∂_v f` has compact support if `f` has. -/
private theorem hasCompactSupport_wirtingerDeriv_apply {f : EuclideanSpace ℂ ι → ℂ}
    (hf : HasCompactSupport f) (v : EuclideanSpace ℂ ι) :
    HasCompactSupport fun z ↦ wirtingerDeriv f z v := by
  simp only [wirtingerDeriv_apply]
  exact ((hf.fderiv_apply ℝ v).sub ((hf.fderiv_apply ℝ (I • v)).smul_left
    (f := fun _ ↦ I))).smul_left (f := fun _ ↦ (2 : ℂ)⁻¹)

/-- `∂̄_v f` has compact support if `f` has. -/
private theorem hasCompactSupport_conjWirtingerDeriv_apply {f : EuclideanSpace ℂ ι → ℂ}
    (hf : HasCompactSupport f) (v : EuclideanSpace ℂ ι) :
    HasCompactSupport fun z ↦ conjWirtingerDeriv f z v := by
  simp only [conjWirtingerDeriv_apply]
  exact ((hf.fderiv_apply ℝ v).add ((hf.fderiv_apply ℝ (I • v)).smul_left
    (f := fun _ ↦ I))).smul_left (f := fun _ ↦ (2 : ℂ)⁻¹)

/-- **Integration by parts for `∂̄`**: `∫ u ∂̄ᵥχ = -∫ (∂̄ᵥu) χ` for `C¹` functions `u`, `χ` on a
finite dimensional complex space, one of which, `χ`, has compact support. -/
theorem integral_mul_conjWirtingerDeriv_eq_neg {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
    [μ.IsAddHaarMeasure] {u χ : V → ℂ} (hu : ContDiff ℝ 1 u) (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) (v : V) :
    ∫ z, u z * conjWirtingerDeriv χ z v ∂μ = -∫ z, conjWirtingerDeriv u z v * χ z ∂μ := by
  have hdu (w : V) : Continuous fun z ↦ fderiv ℝ u z w :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdχ (w : V) : Continuous fun z ↦ fderiv ℝ χ z w :=
    (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi₁ (w : V) : Integrable (fun z ↦ u z * fderiv ℝ χ z w) μ :=
    (hu.continuous.mul (hdχ w)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ w).mul_left
  have hi₂ (w : V) : Integrable (fun z ↦ fderiv ℝ u z w * χ z) μ :=
    ((hdu w).mul hχ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have key (w : V) : ∫ z, u z * fderiv ℝ χ z w ∂μ = -∫ z, fderiv ℝ u z w * χ z ∂μ :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hi₂ w) (hi₁ w)
      ((hu.continuous.mul hχ.continuous).integrable_of_hasCompactSupport hc.mul_left)
      (fun x _ ↦ hu.differentiable one_ne_zero x) (fun x _ ↦ hχ.differentiable one_ne_zero x)
  have h₁ : (fun z ↦ u z * conjWirtingerDeriv χ z v) = fun z ↦
      (2 : ℂ)⁻¹ * (u z * fderiv ℝ χ z v) + (2 : ℂ)⁻¹ * I * (u z * fderiv ℝ χ z (I • v)) := by
    funext z
    rw [conjWirtingerDeriv_apply]
    simp only [smul_eq_mul]
    ring
  have h₂ : (fun z ↦ conjWirtingerDeriv u z v * χ z) = fun z ↦
      (2 : ℂ)⁻¹ * (fderiv ℝ u z v * χ z) + (2 : ℂ)⁻¹ * I * (fderiv ℝ u z (I • v) * χ z) := by
    funext z
    rw [conjWirtingerDeriv_apply]
    simp only [smul_eq_mul]
    ring
  rw [h₁, h₂, integral_add ((hi₁ _).const_mul _) ((hi₁ _).const_mul _),
    integral_add ((hi₂ _).const_mul _) ((hi₂ _).const_mul _)]
  simp only [integral_const_mul, key]
  ring

/-- The Laplacian on `ℂⁿ` as twice the sum of the `∂̄ⱼ` of the derivatives `2 ∂ⱼ`. -/
private theorem laplacian_eq_sum_conjWirtingerDeriv [DecidableEq ι]
    {f : EuclideanSpace ℂ ι → ℝ} (hf : ContDiff ℝ ∞ f) (z : EuclideanSpace ℂ ι) :
    ((Laplacian.laplacian f z : ℝ) : ℂ) = 2 * ∑ j, conjWirtingerDeriv
      (fun y ↦ (fderiv ℝ f y (EuclideanSpace.single j 1) : ℂ)
        - I * (fderiv ℝ f y (I • EuclideanSpace.single j 1) : ℂ)) z
      (EuclideanSpace.single j 1) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hz : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    (hd.differentiable (by simp) z).hasFDerivAt
  have hs : IsSymmSndFDerivAt ℝ f z :=
    (contDiff_infty.1 hf 2).contDiffAt.isSymmSndFDerivAt (by simp)
  have key (a : EuclideanSpace ℂ ι) : conjWirtingerDeriv
      (fun y ↦ (fderiv ℝ f y a : ℂ) - I * (fderiv ℝ f y (I • a) : ℂ)) z a =
      (2 : ℂ)⁻¹ * ((fderiv ℝ (fderiv ℝ f) z a a : ℂ)
        + (fderiv ℝ (fderiv ℝ f) z (I • a) (I • a) : ℂ)) := by
    have hb (b : EuclideanSpace ℂ ι) := ofRealCLM.hasFDerivAt.comp z
      (hz.clm_apply (hasFDerivAt_const b z))
    have h' : HasFDerivAt (fun y ↦ (fderiv ℝ f y a : ℂ) - I * (fderiv ℝ f y (I • a) : ℂ)) _ z :=
      (hb a).sub ((hb (I • a)).const_mul I)
    rw [conjWirtingerDeriv_apply, h'.fderiv]
    simp [hs (I • a) a]
    ring_nf
    simp
  let b : OrthonormalBasis ((_ : ι) × Fin 2) ℝ (EuclideanSpace ℂ ι) :=
    Pi.orthonormalBasis fun _ ↦ Complex.orthonormalBasisOneI
  have hb (j : ι) (k : Fin 2) :
      b ⟨j, k⟩ = EuclideanSpace.single j (Complex.orthonormalBasisOneI k) := by
    simp [b, Pi.orthonormalBasis_apply]
  have hI (j : ι) :
      (I • EuclideanSpace.single j 1 : EuclideanSpace ℂ ι) = EuclideanSpace.single j I := by
    ext i; simp
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  simp only [iteratedFDeriv_two_apply, Fintype.sum_sigma, Fin.sum_univ_two,
    hb, Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← hI, Finset.mul_sum]
  push_cast
  exact Finset.sum_congr rfl fun j _ ↦ by rw [key]; ring

/-- A function with `∂̄u = 0` in the sense of distributions is weakly harmonic. -/
private theorem weaklyHarmonicOn_of_integral_mul_conjWirtingerDeriv_eq_zero
    {u : EuclideanSpace ℂ ι → ℂ} (hu : LocallyIntegrable u)
    (h : ∀ χ : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ v,
      ∫ z, u z * conjWirtingerDeriv χ z v = 0) :
    WeaklyHarmonicOn volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℂ ι)) u := by
  classical
  refine weaklyHarmonicOn_iff.2 ⟨hu.locallyIntegrableOn _, fun φ ↦ ?_⟩
  have hf : ContDiff ℝ ∞ (φ : EuclideanSpace ℂ ι → ℝ) := φ.contDiff
  have hd : ContDiff ℝ ∞ (fderiv ℝ (φ : EuclideanSpace ℂ ι → ℝ)) := hf.fderiv_right (by simp)
  set χ : ι → EuclideanSpace ℂ ι → ℂ := fun j y ↦
    (fderiv ℝ (φ : EuclideanSpace ℂ ι → ℝ) y (EuclideanSpace.single j 1) : ℂ)
      - I * (fderiv ℝ (φ : EuclideanSpace ℂ ι → ℝ) y (I • EuclideanSpace.single j 1) : ℂ)
    with hχdef
  have hχ (j : ι) : ContDiff ℝ ∞ (χ j) := by
    have h (a : EuclideanSpace ℂ ι) :
        ContDiff ℝ ∞ fun y ↦ (fderiv ℝ (φ : EuclideanSpace ℂ ι → ℝ) y a : ℂ) :=
      ofRealCLM.contDiff.comp (hd.clm_apply contDiff_const)
    exact (h _).sub (contDiff_const.mul (h _))
  have hχc (j : ι) : HasCompactSupport (χ j) := by
    have h (a : EuclideanSpace ℂ ι) :
        HasCompactSupport fun y ↦ (fderiv ℝ (φ : EuclideanSpace ℂ ι → ℝ) y a : ℂ) :=
      (φ.hasCompactSupport.fderiv_apply ℝ a).comp_left ofReal_zero
    exact (h _).sub ((h _).mul_left (f := fun _ ↦ I))
  have hi (j : ι) : Integrable fun z ↦
      u z * conjWirtingerDeriv (χ j) z (EuclideanSpace.single j 1) :=
    hu.integrable_smul_right_of_hasCompactSupport
      ((contDiff_infty.1 (hχ j) 1).continuous_conjWirtingerDeriv_apply _)
      (hasCompactSupport_conjWirtingerDeriv_apply (hχc j) _)
  have heq : (fun x ↦ Laplacian.laplacian (φ : EuclideanSpace ℂ ι → ℝ) x • u x) = fun x ↦
      ∑ j, 2 * (u x * conjWirtingerDeriv (χ j) x (EuclideanSpace.single j 1)) := by
    funext x
    rw [real_smul, laplacian_eq_sum_conjWirtingerDeriv hf x, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [hχdef]; ring
  rw [heq, integral_finsetSum _ fun j _ ↦ (hi j).const_mul 2]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [integral_const_mul, h (χ j) (hχ j) (hχc j), mul_zero]

/-- A `C¹` function with `∂̄u = 0` in the sense of distributions is holomorphic. -/
private theorem differentiable_of_integral_mul_conjWirtingerDeriv_eq_zero
    {u : EuclideanSpace ℂ ι → ℂ} (hu : ContDiff ℝ 1 u)
    (h : ∀ χ : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ v,
      ∫ z, u z * conjWirtingerDeriv χ z v = 0) :
    Differentiable ℂ u := by
  refine fun z ↦ (differentiableAt_iff_conjWirtingerDeriv_eq_zero
    (hu.differentiable one_ne_zero z)).2 (ContinuousLinearMap.ext fun v ↦ ?_)
  have hcont := hu.continuous_conjWirtingerDeriv_apply v
  have hae : ∀ᵐ x : EuclideanSpace ℂ ι, conjWirtingerDeriv u x v = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont.locallyIntegrable fun g hg hgc ↦ ?_
    set χ : EuclideanSpace ℂ ι → ℂ := fun x ↦ (g x : ℂ)
    have hχ : ContDiff ℝ ∞ χ := ofRealCLM.contDiff.comp hg
    have hχc : HasCompactSupport χ := hgc.comp_left ofReal_zero
    have h0 := h χ hχ hχc v
    rw [integral_mul_conjWirtingerDeriv_eq_neg hu (contDiff_infty.1 hχ 1) hχc,
      neg_eq_zero] at h0
    rw [← h0]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [χ, mul_comm])
  exact congrFun ((hcont.ae_eq_iff_eq volume continuous_const).1 hae) z

/-- Weyl's lemma: a locally integrable function with `∂̄u = 0` in the sense of distributions is
almost everywhere equal to an entire function. -/
theorem exists_differentiable_ae_eq_of_integral_mul_conjWirtingerDeriv_eq_zero
    {u : EuclideanSpace ℂ ι → ℂ} (hu : LocallyIntegrable u)
    (h : ∀ χ : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ v,
      ∫ z, u z * conjWirtingerDeriv χ z v = 0) :
    ∃ H : EuclideanSpace ℂ ι → ℂ, Differentiable ℂ H ∧ u =ᵐ[volume] H := by
  obtain ⟨H, hH, huH⟩ :=
    (weaklyHarmonicOn_of_integral_mul_conjWirtingerDeriv_eq_zero hu h).exists_harmonicOnNhd_ae_eq
  replace huH : u =ᵐ[volume] H := by simpa using huH
  have hH2 : ContDiff ℝ 2 H := contDiff_iff_contDiffAt.2 fun x ↦ (hH x (by simp)).1
  refine ⟨H, differentiable_of_integral_mul_conjWirtingerDeriv_eq_zero (hH2.of_le one_le_two)
    fun χ hχ hχc v ↦ ?_, huH⟩
  rw [← h χ hχ hχc v]
  exact integral_congr_ae (huH.mono fun x hx ↦ by simp only [hx])

end AnalysisToolkit
