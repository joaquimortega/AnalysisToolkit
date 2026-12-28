/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weyl's lemma for `∂̄` in several variables

The operator `∂̄` is `TauCeti.conjWirtingerDeriv`.

## Main results

* `AnalysisToolkit.integral_mul_conjWirtingerDeriv_eq_neg`: integration by parts for `∂̄`.
* `AnalysisToolkit.exists_differentiableOn_ae_eq_of_integral_mul_conjWirtingerDeriv_eq_zero`:
  **Weyl's lemma** for `∂̄` in several variables: a locally integrable function on an open set of
  `ℂⁿ` with `∂̄u = 0` in the sense of distributions is almost everywhere equal to a holomorphic
  function.
* `AnalysisToolkit.exists_differentiable_ae_eq_of_integral_mul_conjWirtingerDeriv_eq_zero`: the
  case of the whole space.

In one variable Weyl's lemma is Tau Ceti's
`TauCeti.HasWeakConjWirtingerDerivOn.exists_differentiableOn_ae_eq`; the proof here goes through its
Weyl lemma for the Laplacian. This module is not Tau Ceti's
`TauCeti.Analysis.Complex.WeaklyHolomorphic`, which is about holomorphy of functions with values in
a Banach space tested by linear functionals.

The file has private lemmas, on supports of derivatives and on convergence in `L²`, that other
modules of this folder read with `import all`.

**Provenance.** MR2217685, `WeaklyHolomorphic.lean` (same author, Apache-2.0); integration by
parts is now on any complex normed space with a Haar measure and on open sets, and so is Weyl's
lemma on open sets.
-/

public section

open MeasureTheory Metric Set Complex Filter Topology TauCeti
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace AnalysisToolkit

variable {ι : Type*} [Fintype ι]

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

/-- **Integration by parts for `∂̄`**: `∫ u ∂̄ᵥχ = -∫ (∂̄ᵥu) χ` if `u` is `C¹` on the open set
`U` of a complex normed space with a Haar measure and `χ` is a `C¹` function with compact support
in `U`. (If the space is not finite dimensional then `χ = 0`.) -/
theorem integral_mul_conjWirtingerDeriv_eq_neg {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
    [μ.IsAddHaarMeasure] {U : Set V} (hU : IsOpen U) {u χ : V → ℂ} (hu : ContDiffOn ℝ 1 u U)
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) (v : V) :
    ∫ z, u z * conjWirtingerDeriv χ z v ∂μ = -∫ z, conjWirtingerDeriv u z v * χ z ∂μ := by
  rcases hc.eq_zero_or_finiteDimensional (𝕜 := ℂ) hχ.continuous with rfl | _
  · simp [conjWirtingerDeriv_apply]
  have hdχ (w : V) : Continuous fun z ↦ fderiv ℝ χ z w :=
    (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdu (w : V) : ContinuousOn (fun z ↦ fderiv ℝ u z w) U :=
    (hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hcont {a b : V → ℂ} (ha : ContinuousOn a U) (hb : Continuous b)
      (hbs : tsupport b ⊆ tsupport χ) (hbc : HasCompactSupport b) :
      Integrable (fun z ↦ a z * b z) μ :=
    ((ha.mul hb.continuousOn).continuous_of_tsupport_subset hU
      (tsupport_mul_subset_right.trans (hbs.trans hs))).integrable_of_hasCompactSupport hbc.mul_left
  have hi₀ : Integrable (fun z ↦ u z * χ z) μ :=
    hcont hu.continuousOn hχ.continuous subset_rfl hc
  have hi₁ (w : V) : Integrable (fun z ↦ u z * fderiv ℝ χ z w) μ :=
    hcont hu.continuousOn (hdχ w) (tsupport_fderiv_apply_subset ℝ w) (hc.fderiv_apply ℝ w)
  have hi₂ (w : V) : Integrable (fun z ↦ fderiv ℝ u z w * χ z) μ :=
    hcont (hdu w) hχ.continuous subset_rfl hc
  have key (w : V) : ∫ z, u z * fderiv ℝ χ z w ∂μ = -∫ z, fderiv ℝ u z w * χ z ∂μ :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hi₂ w) (hi₁ w) hi₀
      (fun x hx ↦ (hu.contDiffAt (hU.mem_nhds (hs hx))).differentiableAt one_ne_zero)
      (fun x _ ↦ hχ.differentiable one_ne_zero x)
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

/-- A function with `∂̄u = 0` in the sense of distributions on an open set is weakly harmonic
there. -/
private theorem weaklyHarmonicOn_of_integral_mul_conjWirtingerDeriv_eq_zero
    {U : TopologicalSpace.Opens (EuclideanSpace ℂ ι)} {u : EuclideanSpace ℂ ι → ℂ}
    (hu : LocallyIntegrableOn u U)
    (h : ∀ χ : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ U → ∀ v, ∫ z, u z * conjWirtingerDeriv χ z v = 0) :
    WeaklyHarmonicOn volume U u := by
  classical
  refine weaklyHarmonicOn_iff.2 ⟨hu, fun φ ↦ ?_⟩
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
  have hχs (j : ι) : tsupport (χ j) ⊆ U := by
    refine (closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport _)).trans φ.tsupport_subset
    by_contra hy'
    exact hy (by simp [hχdef, fderiv_of_notMem_tsupport ℝ hy'])
  have hi (j : ι) : Integrable fun z ↦
      u z * conjWirtingerDeriv (χ j) z (EuclideanSpace.single j 1) := by
    have hd := (contDiff_infty.1 (hχ j) 1).continuous_conjWirtingerDeriv_apply
      (EuclideanSpace.single j 1)
    have hsub : Function.support (fun z ↦
        u z * conjWirtingerDeriv (χ j) z (EuclideanSpace.single j 1)) ⊆ tsupport (χ j) := by
      intro y hy
      by_contra hy'
      exact hy (by simp [conjWirtingerDeriv_of_notMem_tsupport hy'])
    exact (integrableOn_iff_integrable_of_support_subset hsub).1
      ((hu.integrableOn_compact_subset (hχs j) (hχc j).isCompact).mul_continuousOn
        hd.continuousOn (hχc j).isCompact)
  have heq : (fun x ↦ Laplacian.laplacian (φ : EuclideanSpace ℂ ι → ℝ) x • u x) = fun x ↦
      ∑ j, 2 * (u x * conjWirtingerDeriv (χ j) x (EuclideanSpace.single j 1)) := by
    funext x
    rw [real_smul, laplacian_eq_sum_conjWirtingerDeriv hf x, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [hχdef]; ring
  rw [heq, integral_finsetSum _ fun j _ ↦ (hi j).const_mul 2]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [integral_const_mul, h (χ j) (hχ j) (hχc j) (hχs j), mul_zero]

/-- A `C¹` function on an open set with `∂̄u = 0` in the sense of distributions is holomorphic
there. -/
private theorem differentiableOn_of_integral_mul_conjWirtingerDeriv_eq_zero
    {U : Set (EuclideanSpace ℂ ι)} (hU : IsOpen U) {u : EuclideanSpace ℂ ι → ℂ}
    (hu : ContDiffOn ℝ 1 u U)
    (h : ∀ χ : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ U → ∀ v, ∫ z, u z * conjWirtingerDeriv χ z v = 0) :
    DifferentiableOn ℂ u U := by
  have hd (z) (hz : z ∈ U) : DifferentiableAt ℝ u z :=
    (hu.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  intro z hz
  refine ((differentiableAt_iff_conjWirtingerDeriv_eq_zero (hd z hz)).2
    (ContinuousLinearMap.ext fun v ↦ ?_)).differentiableWithinAt
  have hcont : ContinuousOn (fun x ↦ conjWirtingerDeriv u x v) U := by
    have h' : (fun x ↦ conjWirtingerDeriv u x v) =
        fun x ↦ (2 : ℂ)⁻¹ * (fderiv ℝ u x v + I * fderiv ℝ u x (I • v)) := by
      funext x
      rw [conjWirtingerDeriv_apply]
      simp only [smul_eq_mul]
    have hf := hu.continuousOn_fderiv_of_isOpen hU le_rfl
    rw [h']
    exact continuousOn_const.mul ((hf.clm_apply continuousOn_const).add
      (continuousOn_const.mul (hf.clm_apply continuousOn_const)))
  have hae : ∀ᵐ x : EuclideanSpace ℂ ι, x ∈ U → conjWirtingerDeriv u x v = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hcont.locallyIntegrableOn hU.measurableSet) fun g hg hgc hgs ↦ ?_
    set χ : EuclideanSpace ℂ ι → ℂ := fun x ↦ (g x : ℂ)
    have hχ : ContDiff ℝ ∞ χ := ofRealCLM.contDiff.comp hg
    have hχc : HasCompactSupport χ := hgc.comp_left ofReal_zero
    have hχs : tsupport χ ⊆ U := (tsupport_comp_subset ofReal_zero g).trans hgs
    have h0 := h χ hχ hχc hχs v
    rw [integral_mul_conjWirtingerDeriv_eq_neg hU hu (contDiff_infty.1 hχ 1) hχc hχs,
      neg_eq_zero] at h0
    rw [← h0]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [χ, mul_comm])
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hU.measurableSet).2 hae) hU hcont
    continuousOn_const hz

/-- **Weyl's lemma** for `∂̄` on an open set `U` of `ℂⁿ`: let `u` be locally integrable on `U`
with `∫ u ∂̄ᵥχ = 0` for every vector `v` and every smooth `χ` with compact support in `U`. Then
`u` is almost everywhere on `U` equal to a function which is holomorphic on `U`. -/
theorem exists_differentiableOn_ae_eq_of_integral_mul_conjWirtingerDeriv_eq_zero
    {U : Set (EuclideanSpace ℂ ι)} (hU : IsOpen U) {u : EuclideanSpace ℂ ι → ℂ}
    (hu : LocallyIntegrableOn u U)
    (h : ∀ χ : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ U → ∀ v, ∫ z, u z * conjWirtingerDeriv χ z v = 0) :
    ∃ H : EuclideanSpace ℂ ι → ℂ, DifferentiableOn ℂ H U ∧ u =ᵐ[volume.restrict U] H := by
  obtain ⟨H, hH, huH⟩ := (weaklyHarmonicOn_of_integral_mul_conjWirtingerDeriv_eq_zero
    (U := ⟨U, hU⟩) hu h).exists_harmonicOnNhd_ae_eq
  change u =ᵐ[volume.restrict U] H at huH
  have hH2 : ContDiffOn ℝ 2 H U := fun x hx ↦ (hH x hx).1.contDiffWithinAt
  refine ⟨H, differentiableOn_of_integral_mul_conjWirtingerDeriv_eq_zero hU
    (hH2.of_le one_le_two) fun χ hχ hχc hχs v ↦ ?_, huH⟩
  rw [← h χ hχ hχc hχs v]
  refine integral_congr_ae (((ae_restrict_iff' hU.measurableSet).1 huH).mono fun x hx ↦ ?_)
  by_cases hxU : x ∈ U
  · simp only [hx hxU]
  · simp [conjWirtingerDeriv_of_notMem_tsupport fun h ↦ hxU (hχs h)]

/-- **Weyl's lemma** for `∂̄` on `ℂⁿ`: a locally integrable function with `∂̄u = 0` in the sense
of distributions is almost everywhere equal to an entire function. -/
theorem exists_differentiable_ae_eq_of_integral_mul_conjWirtingerDeriv_eq_zero
    {u : EuclideanSpace ℂ ι → ℂ} (hu : LocallyIntegrable u)
    (h : ∀ χ : EuclideanSpace ℂ ι → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ v,
      ∫ z, u z * conjWirtingerDeriv χ z v = 0) :
    ∃ H : EuclideanSpace ℂ ι → ℂ, Differentiable ℂ H ∧ u =ᵐ[volume] H := by
  obtain ⟨H, hH, huH⟩ := exists_differentiableOn_ae_eq_of_integral_mul_conjWirtingerDeriv_eq_zero
    isOpen_univ (hu.locallyIntegrableOn _) fun χ hχ hχc _ v ↦ h χ hχ hχc v
  exact ⟨H, differentiableOn_univ.1 hH, by simpa using huH⟩

/-! ### `L²` convergence, for the other modules of this folder -/

/-- `L²(dV)` convergence of a sequence of functions. -/
private def TendstoL2 {E : Type*} [NormedAddCommGroup E] (f : ℕ → EuclideanSpace ℂ ι → E)
    (g : EuclideanSpace ℂ ι → E) : Prop :=
  Tendsto (fun k ↦ eLpNorm (f k - g) 2 volume) atTop (𝓝 0)

/-- Weighted `L²` norms converge along `L²` convergent sequences with a common compact support. -/
private theorem tendsto_integral_sq_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → EuclideanSpace ℂ ι → E} {g : EuclideanSpace ℂ ι → E}
    {K : Set (EuclideanSpace ℂ ι)} (hK : IsCompact K) {w : EuclideanSpace ℂ ι → ℝ}
    (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) (hf : ∀ k, MemLp (f k) 2 volume)
    (hg : MemLp g 2 volume) (hfs : ∀ k, ∀ z ∉ K, f k z = 0) (hgs : ∀ z ∉ K, g z = 0)
    (h : TendstoL2 f g) :
    Tendsto (fun k ↦ ∫ z, ‖f k z‖ ^ 2 * w z) atTop (𝓝 (∫ z, ‖g z‖ ^ 2 * w z)) := by
  set s : EuclideanSpace ℂ ι → ℝ := K.indicator fun z ↦ Real.sqrt (w z) with hs
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hw.sqrt).continuousOn
  have hsm : AEStronglyMeasurable s volume :=
    (hw.sqrt).aestronglyMeasurable.indicator hK.measurableSet
  have hsC : ∀ z, ‖s z‖ ≤ max C 0 := by
    intro z
    by_cases hz : z ∈ K
    · rw [hs, indicator_of_mem hz]; exact (hC z hz).trans (le_max_left _ _)
    · rw [hs, indicator_of_notMem hz, norm_zero]; exact le_max_right _ _
  have hsL : MemLp s ∞ volume := memLp_top_of_bound hsm _ (.of_forall hsC)
  have hmem : ∀ u : EuclideanSpace ℂ ι → E, MemLp u 2 volume → MemLp (fun z ↦ s z • u z) 2 volume :=
    fun u hu ↦ MemLp.smul hsL hu
  have hnorm : ∀ u : EuclideanSpace ℂ ι → E, (∀ z ∉ K, u z = 0) → ∀ hu : MemLp u 2 volume,
      ∫ z, ‖u z‖ ^ 2 * w z = ‖(hmem u hu).toLp _‖ ^ 2 := by
    intro u hus hu
    have h2 : ∫ z, ‖u z‖ ^ 2 * w z = ∫ z, ‖s z • u z‖ ^ 2 := by
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ K
      · dsimp only
        rw [hs, indicator_of_mem hz, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (hw0 z), mul_comm]
      · simp [hus z hz]
    rw [h2, MemLp.norm_toLp_sq]
  have hlim : Tendsto (fun k ↦ (hmem _ (hf k)).toLp _) atTop (𝓝 ((hmem g hg).toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    have hb : Tendsto (fun k ↦ ENNReal.ofReal (max C 0) * eLpNorm (f k - g) 2 volume) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ zero_le)
      fun k ↦ ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hmem _ (hf k)).sub (hmem g hg)).aestronglyMeasurable (.of_forall fun z ↦ ?_) 2
    simp only [Pi.sub_apply, ← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_right (hsC z) (norm_nonneg _)
  rw [hnorm g hgs hg]
  simp only [fun k ↦ hnorm (f k) (hfs k) (hf k)]
  exact hlim.norm.pow 2

/-- `L²` convergence is additive. -/
private theorem TendstoL2.add {f₁ f₂ : ℕ → EuclideanSpace ℂ ι → ℂ} {g₁ g₂ : EuclideanSpace ℂ ι → ℂ}
    (h₁ : TendstoL2 f₁ g₁) (h₂ : TendstoL2 f₂ g₂) :
    TendstoL2 (fun k z ↦ f₁ k z + f₂ k z) fun z ↦ g₁ z + g₂ z := by
  have h := Filter.Tendsto.add h₁ h₂
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun k ↦ ?_
  have he : ((fun z ↦ f₁ k z + f₂ k z) - fun z ↦ g₁ z + g₂ z) = (f₁ k - g₁) + (f₂ k - g₂) := by
    ext z; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [he]
  exact eLpNorm_add_le one_le_two

/-- `L²` convergence passes to finite sums. -/
private theorem TendstoL2.sum {κ : Type*} (s : Finset κ) {f : κ → ℕ → EuclideanSpace ℂ ι → ℂ}
    {g : κ → EuclideanSpace ℂ ι → ℂ} (h : ∀ i, TendstoL2 (f i) (g i)) :
    TendstoL2 (fun k z ↦ ∑ i ∈ s, f i k z) fun z ↦ ∑ i ∈ s, g i z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h (_ : ℕ) : ((fun _ : EuclideanSpace ℂ ι ↦ (0 : ℂ)) - fun _ ↦ 0) = 0 := sub_self _
    simp only [Finset.sum_empty]
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [h k, eLpNorm_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

/-- Multiplication by a continuous function of functions supported in a compact set. -/
private theorem memLp_continuous_mul {a u : EuclideanSpace ℂ ι → ℂ}
    {K : Set (EuclideanSpace ℂ ι)} (hK : IsCompact K) (ha : Continuous a) (hu : MemLp u 2 volume)
    (hus : ∀ z ∉ K, u z = 0) : MemLp (fun z ↦ a z * u z) 2 volume := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  refine hu.of_le_mul (c := C) (ha.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ K
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)
  · simp [hus z hz]

/-- `L²` convergence with a common compact support is preserved by a continuous factor. -/
private theorem TendstoL2.continuous_mul {a g : EuclideanSpace ℂ ι → ℂ}
    {f : ℕ → EuclideanSpace ℂ ι → ℂ} {K : Set (EuclideanSpace ℂ ι)} (hK : IsCompact K)
    (ha : Continuous a) (hf : ∀ k, MemLp (f k) 2 volume) (hg : MemLp g 2 volume)
    (hfs : ∀ k, ∀ z ∉ K, f k z = 0) (hgs : ∀ z ∉ K, g z = 0) (h : TendstoL2 f g) :
    TendstoL2 (fun k z ↦ a z * f k z) fun z ↦ a z * g z := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  have hb : Tendsto (fun k ↦ ENNReal.ofReal C * eLpNorm (f k - g) 2 volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ zero_le)
    fun k ↦ ?_
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((memLp_continuous_mul hK ha (hf k) (hfs k)).sub
    (memLp_continuous_mul hK ha hg hgs)).aestronglyMeasurable (.of_forall fun z ↦ ?_) 2
  simp only [Pi.sub_apply, ← mul_sub, norm_mul]
  by_cases hz : z ∈ K
  · exact mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)
  · simp [hfs k z hz, hgs z hz]

/-- A compactly supported `L²` function is square integrable for any continuous weight. -/
private theorem integrable_sq_mul_weight {u : EuclideanSpace ℂ ι → ℂ}
    {K : Set (EuclideanSpace ℂ ι)} (hK : IsCompact K) {w : EuclideanSpace ℂ ι → ℝ}
    (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) (hu : MemLp u 2 volume)
    (hus : ∀ z ∉ K, u z = 0) : Integrable fun z ↦ ‖u z‖ ^ 2 * w z := by
  have h := memLp_continuous_mul hK
    (show Continuous fun z ↦ (Real.sqrt (w z) : ℂ) by fun_prop) hu hus
  rw [memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable] at h
  refine h.congr (.of_forall fun z ↦ ?_)
  dsimp only
  rw [norm_mul, mul_pow, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hw0 z), mul_comm]

/-- Weighted norms of finite families converge along `L²` convergent sequences. -/
private theorem tendsto_integral_sum_sq_weight {κ : Type*} [Fintype κ]
    {u : κ → ℕ → EuclideanSpace ℂ ι → ℂ} {g : κ → EuclideanSpace ℂ ι → ℂ}
    {K : Set (EuclideanSpace ℂ ι)} (hK : IsCompact K) {w : EuclideanSpace ℂ ι → ℝ}
    (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) (hu : ∀ i k, MemLp (u i k) 2 volume)
    (hg : ∀ i, MemLp (g i) 2 volume) (hus : ∀ i k, ∀ z ∉ K, u i k z = 0)
    (hgs : ∀ i, ∀ z ∉ K, g i z = 0) (h : ∀ i, TendstoL2 (u i) (g i)) :
    Tendsto (fun k ↦ ∫ z, (∑ i, ‖u i k z‖ ^ 2) * w z) atTop
      (𝓝 (∫ z, (∑ i, ‖g i z‖ ^ 2) * w z)) := by
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ ↦ integrable_sq_mul_weight hK hw hw0 (hg i) (hgs i)]
  simp only [fun k ↦ integral_finsetSum Finset.univ fun i _ ↦
    integrable_sq_mul_weight hK hw hw0 (hu i k) (hus i k)]
  exact tendsto_finsetSum _ fun i _ ↦
    tendsto_integral_sq_weight hK hw hw0 (hu i) (hg i) (hus i) (hgs i) (h i)

end AnalysisToolkit
