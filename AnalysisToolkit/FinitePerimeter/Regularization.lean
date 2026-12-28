/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.FinitePerimeter.Defs
public import TauCeti.Analysis.BoundedVariation.Convolution
import TauCeti.Analysis.BoundedVariation.TotalVariation
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Subsequence

/-!
# Mollification and the energies

The mollifications `φ ⋆ f` with normalized smooth bumps `φ` do not increase the Sobolev energy
`∫ ‖∇f‖^p`, the total variation and the double integrals with a radial weight; the energy for
`p > 1` and the double integrals are lower semicontinuous along bumps of shrinking radius. The
corresponding statements for the total variation are in Tau Ceti
(`ContDiffBump.totalVariationOn_normed_convolution_le`,
`TauCeti.tendsto_lintegral_enorm_fderiv_normed_convolution`).

## Main results

* `fderiv_normed_convolution`: the derivative of `φ ⋆ f` is the mollification of the weak
  derivative.
* `lintegral_eNorm_fderiv_normed_convolution_rpow_le`, `interaction_normed_convolution_le`,
  `lintegral_eNorm_fderiv_normed_convolution_le_totalVariationOn`: mollification does not increase
  the energies.
* `gradEnergy_le_liminf_normed_convolution`, `interaction_le_liminf_normed_convolution`: lower
  semicontinuity.

For `p > 1` the lower semicontinuity of the energy follows from the weak compactness of bounded sets
of `L^p`.

**Provenance.** MR4805837, `LinearStatistics/Regularization.lean` (same author, Apache-2.0), with
any bump instead of a fixed sequence and with `TauCeti.HasWeakFDerivOn`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TauCeti
open scoped ENNReal NNReal ContDiff InnerProductSpace Convolution Distributions
open ContinuousLinearMap (lsmul)

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma contDiff_mollification (φ : ContDiffBump (0 : E)) {f : E → ℝ}
    (hf : LocallyIntegrable f) :
    ContDiff ℝ ∞ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed hf

/-- **Jensen's inequality** for a weight of integral one. -/
private lemma rpow_lintegral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w g : α → ℝ≥0∞} (hw : Measurable w) (hg : AEMeasurable g μ) (h1 : ∫⁻ x, w x ∂μ = 1)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, w x * g x ∂μ) ^ p ≤ ∫⁻ x, w x * g x ^ p ∂μ := by
  have h := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul (μ := μ.withDensity w) (u := g) hp
  rwa [withDensity_apply _ .univ, Measure.restrict_univ, h1, ENNReal.one_rpow, one_mul,
    lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable hg,
    lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable (hg.pow_const p)] at h

private lemma lintegral_eNorm_normed (φ : ContDiffBump (0 : E)) :
    ∫⁻ z : E, ‖φ.normed volume z‖ₑ = 1 := by
  simp_rw [Real.eNorm_of_nonneg (φ.nonneg_normed _)]
  rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
    (.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]

private lemma measurable_eNorm_normed (φ : ContDiffBump (0 : E)) :
    Measurable fun z : E ↦ ‖φ.normed volume z‖ₑ :=
  φ.continuous_normed.eNorm.measurable

/-- The derivative of the mollification of a weakly differentiable function is the mollification of
its weak derivative.

Tau Ceti has close results: `TauCeti.HasWeakFDerivOn.fderiv_normed_convolution_indicator_apply`
(`L^p` functions with weak derivative in `L^q`) and
`TauCeti.hasWeakLineDerivOn_top_iff_convolution`. -/
theorem fderiv_normed_convolution {f : E → ℝ} {U : E → E →L[ℝ] ℝ}
    (h : HasWeakFDerivOn volume ⊤ f U) (φ : ContDiffBump (0 : E)) (x : E) :
    fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) x =
      ∫ t, φ.normed volume t • U (x - t) := by
  set ρ := φ.normed volume
  have hρ : ContDiff ℝ ∞ ρ := φ.contDiff_normed
  have hρc : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hρ1 : ContDiff ℝ 1 ρ := φ.contDiff_normed
  have hf : LocallyIntegrable f := locallyIntegrableOn_univ.1 (by simpa using h.locallyIntegrableOn)
  have hU : LocallyIntegrable U :=
    locallyIntegrableOn_univ.1 (by simpa using h.locallyIntegrableOn_deriv)
  have hex : ConvolutionExistsAt ρ U x (lsmul ℝ ℝ) volume :=
    hρc.convolutionExists_left _ hρ1.continuous hU x
  have hex' : Integrable fun t ↦ ρ t • U (x - t) := hex.integrable
  ext v
  -- the test function `y ↦ ρ (x - y)`
  set ψ : E → ℝ := fun y ↦ ρ (x - y)
  have hψs : ContDiff ℝ ∞ ψ := hρ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hρc.comp_homeomorph (Homeomorph.subLeft x)
  have hline (y : E) : lineDeriv ℝ ψ y v = -fderiv ℝ ρ (x - y) v := by
    have hd : HasFDerivAt ψ ((fderiv ℝ ρ (x - y)).comp (-ContinuousLinearMap.id ℝ E)) y :=
      ((hρ1.differentiable one_ne_zero (x - y)).hasFDerivAt).comp y
        ((hasFDerivAt_id y).const_sub x)
    rw [(hd.differentiableAt).lineDeriv_eq_fderiv, hd.fderiv]
    simp
  have hw := (hasWeakFDerivOn_iff.1 h v).integral_lineDeriv_smul_eq_neg_integral_smul
    ⟨ψ, hψs, hψc, by simp⟩
  simp only [TestFunction.coe_mk, hline, neg_smul, integral_neg, neg_inj] at hw
  have hderiv : fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, volume] f) x v = ∫ t, fderiv ℝ ρ t v • f (x - t) := by
    have hd := hρc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hρ1 hf x (μ := volume)
    have hex'' : ConvolutionExistsAt (fderiv ℝ ρ) f x ((lsmul ℝ ℝ).precompL E) volume :=
      (hρc.fderiv ℝ).convolutionExists_left _ (hρ1.continuous_fderiv one_ne_zero) hf x
    rw [hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex''.integrable]
    simp
  rw [hderiv, ContinuousLinearMap.integral_apply hex',
    ← integral_sub_left_eq_self (fun t ↦ fderiv ℝ ρ t v • f (x - t)) volume x,
    ← integral_sub_left_eq_self (fun t ↦ (ρ t • U (x - t)) v) volume x]
  simp only [sub_sub_cancel]
  exact hw

/-- Mollification does not increase the Sobolev energy. -/
theorem lintegral_eNorm_fderiv_normed_convolution_rpow_le (φ : ContDiffBump (0 : E)) {f : E → ℝ}
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, ‖fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) x‖ₑ ^ p ≤ gradEnergy p f := by
  refine le_iInf₂ fun U hU ↦ ?_
  have hUm : AEStronglyMeasurable U volume := by
    simpa using hU.locallyIntegrableOn_deriv.aestronglyMeasurable
  set G := hUm.mk U
  have hG : StronglyMeasurable G := hUm.stronglyMeasurable_mk
  have hae : U =ᵐ[volume] G := hUm.ae_eq_mk
  have hUG : ∫⁻ x, ‖U x‖ₑ ^ p = ∫⁻ x, ‖G x‖ₑ ^ p :=
    lintegral_congr_ae (hae.mono fun x hx ↦ by simp only [hx])
  rw [hUG]
  set w : E → ℝ≥0∞ := fun z ↦ ‖φ.normed volume z‖ₑ
  have hw : Measurable w := measurable_eNorm_normed φ
  have hGm : Measurable fun q : E × E ↦ ‖G (q.1 - q.2)‖ₑ :=
    (hG.comp_measurable (measurable_fst.sub measurable_snd)).eNorm
  have hpt (x : E) : ‖fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) x‖ₑ ^ p ≤
      ∫⁻ z, w z * ‖G (x - z)‖ₑ ^ p := by
    refine le_trans (ENNReal.rpow_le_rpow ?_ (zero_le_one.trans hp))
      (rpow_lintegral_mul_le hw (show AEMeasurable (fun z ↦ ‖G (x - z)‖ₑ) volume from
        (hGm.comp measurable_prodMk_left).aemeasurable) (lintegral_eNorm_normed φ) hp)
    rw [fderiv_normed_convolution hU φ x]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr_ae ?_)
    filter_upwards [(Measure.measurePreserving_sub_left
      (volume : Measure E) x).quasiMeasurePreserving.ae_eq_comp hae] with z hz
    simp only [Function.comp_apply] at hz
    rw [eNorm_smul, hz]
  refine (lintegral_mono hpt).trans_eq ?_
  have hm : Measurable (Function.uncurry fun x z : E ↦ w z * ‖G (x - z)‖ₑ ^ p) :=
    (hw.comp measurable_snd).mul (hGm.pow_const p)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have (z : E) : ∫⁻ x, w z * ‖G (x - z)‖ₑ ^ p = w z * ∫⁻ x, ‖G x‖ₑ ^ p := by
    rw [lintegral_const_mul _ (show Measurable fun x ↦ ‖G (x - z)‖ₑ ^ p from
        (hGm.comp measurable_prodMk_right).pow_const p),
      lintegral_sub_right_eq_self (fun x ↦ ‖G x‖ₑ ^ p)]
  simp_rw [this]
  rw [lintegral_mul_const _ hw, lintegral_eNorm_normed, one_mul]

/-- The integral of the derivative of a mollification is at most the total variation of the
function. -/
theorem lintegral_eNorm_fderiv_normed_convolution_le_totalVariationOn (φ : ContDiffBump (0 : E))
    {f : E → ℝ} (hf : LocallyIntegrable f) :
    ∫⁻ x, ‖fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) x‖ₑ ≤
      totalVariationOn volume ⊤ f := by
  set F := φ.normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hF1 : ContDiff ℝ 1 F := (contDiff_mollification φ hf).of_le (by exact_mod_cast le_top)
  have hw : HasWeakFDerivOn volume ⊤ F (fderiv ℝ F) :=
    hasWeakFDerivOn_of_differentiableOn
      ((hF1.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      fun x _ ↦ hF1.differentiable one_ne_zero x
  have h := hw.totalVariationOn_eq_setLIntegral_enorm
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h
  rw [← h]
  exact φ.totalVariationOn_normed_convolution_le (hf.locallyIntegrableOn _)
    fun _ _ ↦ subset_univ _

/-- The integrals of functions against a derivative of a test function converge when the functions
converge in `L^1` on compact sets. -/
private lemma tendsto_integral_fderiv_smul_of_tendsto_setLIntegral {F : ℕ → E → ℝ} {f : E → ℝ}
    (hF : ∀ n, LocallyIntegrable (F n)) (hf : LocallyIntegrable f)
    (hlim : ∀ K : Set E, IsCompact K →
      Tendsto (fun n ↦ ∫⁻ x in K, ‖F n x - f x‖ₑ) atTop (𝓝 0))
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (v : E) :
    Tendsto (fun n ↦ ∫ x, fderiv ℝ g x v • F n x) atTop (𝓝 (∫ x, fderiv ℝ g x v • f x)) := by
  have hdc : Continuous fun x ↦ fderiv ℝ g x v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hds : HasCompactSupport fun x ↦ fderiv ℝ g x v := hgs.fderiv_apply (𝕜 := ℝ) v
  have hfd (u : E → ℝ) (hu : LocallyIntegrable u) : Integrable fun x ↦ fderiv ℝ g x v • u x :=
    hu.integrable_smul_left_of_hasCompactSupport hdc hds
  obtain ⟨M, hM⟩ := hds.exists_bound_of_continuous hdc
  refine tendsto_integral_of_L1 _ (hfd f hf).aestronglyMeasurable
    (.of_forall fun n ↦ hfd _ (hF n)) ?_
  have h0 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) (hlim _ hds)
    (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun n ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← setLIntegral_eq_of_support_subset (s := tsupport fun x ↦ fderiv ℝ g x v)]
  · refine lintegral_mono fun x ↦ ?_
    rw [← smul_sub, eNorm_smul]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM x)
  · refine Function.support_subset_iff'.2 fun x hx ↦ ?_
    simp [image_eq_zero_of_notMem_tsupport (f := fun x ↦ fderiv ℝ g x v) hx]

/-- Integration by parts of a `C¹` function against a test function, with the gradient. -/
private lemma integral_fderiv_smul_eq_neg_integral_mul_inner_gradient {F g : E → ℝ}
    (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) (v : E) :
    ∫ x, fderiv ℝ g x v • F x = -∫ x, g x * ⟪gradient F x, v⟫_ℝ := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
  have hw : HasWeakFDerivOn volume ⊤ F (fderiv ℝ F) :=
    hasWeakFDerivOn_of_differentiableOn
      ((hF.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      fun x _ ↦ hF.differentiable one_ne_zero x
  have h := (hasWeakFDerivOn_iff.1 hw v).integral_lineDeriv_smul_eq_neg_integral_smul
    ⟨g, hg, hgs, by simp⟩
  simp only [TestFunction.coe_mk, ((hg1.differentiable one_ne_zero) _).lineDeriv_eq_fderiv] at h
  simpa only [gradient, InnerProductSpace.toDual_symm_apply, smul_eq_mul] using h

/-- If `C¹` functions converge to `f` in `L^1` on compact sets and their gradients converge weakly
to `H`, then `H` represents the weak derivative of `f`. -/
private lemma hasWeakFDerivOn_of_tendsto_integral_mul_inner_gradient {F : ℕ → E → ℝ} {f : E → ℝ}
    {H : E → E} (hF : ∀ n, ContDiff ℝ 1 (F n)) (hf : LocallyIntegrable f)
    (hH : LocallyIntegrable H)
    (hlim : ∀ K : Set E, IsCompact K →
      Tendsto (fun n ↦ ∫⁻ x in K, ‖F n x - f x‖ₑ) atTop (𝓝 0))
    (hgrad : ∀ g : E → ℝ, Continuous g → HasCompactSupport g → ∀ v : E,
      Tendsto (fun n ↦ ∫ x, g x * ⟪gradient (F n) x, v⟫_ℝ) atTop (𝓝 (∫ x, g x * ⟪H x, v⟫_ℝ))) :
    HasWeakFDerivOn volume ⊤ f (fun x ↦ innerSL ℝ (H x)) := by
  refine hasWeakFDerivOn_of_forall_integral_fderiv_smul hf ?_ (fun g hg hgs v ↦ ?_) ⊤
  · exact fun x ↦ (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).integrableAtFilter_comp (hH x)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
  have h1 := tendsto_integral_fderiv_smul_of_tendsto_setLIntegral
    (fun n ↦ (hF n).continuous.locallyIntegrable) hf hlim hg1 hgs v
  have h2 : Tendsto (fun n ↦ ∫ x, fderiv ℝ g x v • F n x) atTop
      (𝓝 (-∫ x, g x * ⟪H x, v⟫_ℝ)) :=
    (hgrad g hg.continuous hgs v).neg.congr fun n ↦
      (integral_fderiv_smul_eq_neg_integral_mul_inner_gradient (hF n) hg hgs v).symm
  simpa only [innerSL_apply_apply, smul_eq_mul] using tendsto_nhds_unique h1 h2

/-- `C¹` functions with gradients bounded in `L^p`, `p > 1`, have a subsequence whose gradients
converge weakly, to a field that satisfies the same bound. -/
private lemma exists_strictMono_tendsto_integral_mul_inner_gradient {F : ℕ → E → ℝ}
    (hF : ∀ n, ContDiff ℝ 1 (F n)) {p : ℝ} (hp : 1 < p) {c : ℝ≥0∞} (hctop : c ≠ ⊤)
    (hle : ∀ n, ∫⁻ x, ‖fderiv ℝ (F n) x‖ₑ ^ p ≤ c) :
    ∃ H : E → E, LocallyIntegrable H ∧ ∫⁻ x, ‖H x‖ₑ ^ p ≤ c ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ g : E → ℝ, Continuous g → HasCompactSupport g → ∀ v : E,
        Tendsto (fun k ↦ ∫ x, g x * ⟪gradient (F (σ k)) x, v⟫_ℝ) atTop
          (𝓝 (∫ x, g x * ⟪H x, v⟫_ℝ)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set P : ℝ≥0∞ := ENNReal.ofReal p
  set Q : ℝ≥0∞ := ENNReal.ofReal p.conjExponent
  have hpq := Real.HolderConjugate.conjExponent hp
  have : P.HolderConjugate Q := hpq.ennrealOfReal
  have : Fact (1 ≤ P) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
  have : Fact (1 ≤ Q) := ⟨ENNReal.one_le_ofReal.2 hpq.symm.lt.le⟩
  have hPr : P.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hP0 : P ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have heL (u : E → E) (hum : AEStronglyMeasurable u volume) :
      eLpNorm u P volume = (∫⁻ x, ‖u x‖ₑ ^ p) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 ENNReal.ofReal_ne_top hum, hPr]
  have hnorm (n : ℕ) (x : E) : ‖gradient (F n) x‖ₑ = ‖fderiv ℝ (F n) x‖ₑ := by
    rw [← ofReal_norm, norm_gradient_eq_norm_fderiv, ofReal_norm]
  have hgc (n : ℕ) : Continuous (gradient (F n)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp ((hF n).continuous_fderiv one_ne_zero)
  set C : ℝ≥0 := (c ^ (1 / p)).toNNReal
  have hC : (C : ℝ≥0∞) = c ^ (1 / p) :=
    ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hctop)
  have hu (n : ℕ) : eLpNorm (gradient (F n)) P volume ≤ C := by
    rw [heL _ (hgc _).aestronglyMeasurable, hC]
    simp only [hnorm]
    exact ENNReal.rpow_le_rpow (hle n) (by positivity)
  obtain ⟨H, hH, hHC, σ, hσ, hlim⟩ :=
    MeasureTheory.Lp.exists_strictMono_tendsto_integral_inner_of_eLpNorm_le
      (μ := (volume : Measure E)) (p := P) (q := Q) ENNReal.ofReal_ne_top C hu
  rw [heL _ hH.aestronglyMeasurable, hC] at hHC
  refine ⟨H, hH.locallyIntegrable Fact.out,
    (ENNReal.rpow_le_rpow_iff (by positivity : (0 : ℝ) < 1 / p)).1 hHC, σ, hσ,
    fun g hg hgs v ↦ ?_⟩
  have hgv : MemLp (fun x ↦ g x • v) Q volume :=
    (hg.smul continuous_const).memLp_of_hasCompactSupport hgs.smul_right
  have hcongr (u : E → E) : ∫ x, ⟪u x, hgv.toLp _ x⟫_ℝ = ∫ x, g x * ⟪u x, v⟫_ℝ := by
    refine integral_congr_ae (hgv.coeFn_toLp.mono fun x hx ↦ ?_)
    simp only [hx, real_inner_smul_right]
  simpa only [hcongr] using hlim (hgv.toLp _)

/-- **Lower semicontinuity of the Sobolev energy** along mollifications, for `p > 1`. For `p = 1`
it is false: the right side is then the total variation, and `gradEnergy 1 f = ∞` for the indicator
of a ball in dimension `d ≥ 1`. -/
theorem gradEnergy_le_liminf_normed_convolution {φ : ℕ → ContDiffBump (0 : E)}
    (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0)) {f : E → ℝ} (hf : LocallyIntegrable f)
    {p : ℝ} (hp : 1 < p) :
    gradEnergy p f ≤ liminf (fun n ↦
      ∫⁻ x, ‖fderiv ℝ ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f) x‖ₑ ^ p) atTop := by
  set F : ℕ → E → ℝ := fun n ↦ (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hF (n : ℕ) : ContDiff ℝ 1 (F n) :=
    (contDiff_mollification (φ n) hf).of_le (by exact_mod_cast le_top)
  -- the right side is the liminf of the energies of the mollifications `F n`
  change _ ≤ liminf (fun n ↦ ∫⁻ x, ‖fderiv ℝ (F n) x‖ₑ ^ p) atTop
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | hctop
  · exact le_top
  obtain ⟨ns, hns, hle⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt
    (by isBoundedDefault) hc)
  obtain ⟨H, hH, hHc, σ, hσ, hlim⟩ :=
    exists_strictMono_tendsto_integral_mul_inner_gradient (fun k ↦ hF (ns k)) hp hctop
      fun k ↦ (hle k).le
  have hHw : HasWeakFDerivOn volume ⊤ f (fun x ↦ innerSL ℝ (H x)) :=
    hasWeakFDerivOn_of_tendsto_integral_mul_inner_gradient (fun k ↦ hF (ns (σ k))) hf hH
      (fun K hK ↦ (TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hφ hf hK).comp
        (hns.tendsto_atTop.comp hσ.tendsto_atTop)) hlim
  rw [hHw.gradEnergy_eq]
  have h : ∫⁻ x, ‖innerSL ℝ (H x)‖ₑ ^ p = ∫⁻ x, ‖H x‖ₑ ^ p :=
    lintegral_congr fun x ↦ by rw [← ofReal_norm, innerSL_apply_norm, ofReal_norm]
  rwa [h]

/-- The weight `g(|x - y|) / |x - y|^p` of the double integral with a radial function `g`. -/
private def radialWeight (p : ℝ) (g : ℝ → ℝ≥0∞) (x y : E) : ℝ≥0∞ :=
  (edist x y ^ p)⁻¹ * g (dist x y)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma measurable_radialWeight [SecondCountableTopology E] (p : ℝ) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) : Measurable (Function.uncurry (radialWeight (E := E) p g)) :=
  ((measurable_fst.edist measurable_snd).pow_const p).inv.mul
    (hg.comp (measurable_fst.dist measurable_snd))

private lemma interaction_eq_radialWeight (p : ℝ) (g : ℝ → ℝ≥0∞) (u : E → ℝ) :
    interaction p (fun x y ↦ g (dist x y)) u =
      ∫⁻ x, ∫⁻ y, ‖u x - u y‖ₑ ^ p * radialWeight p g x y := by
  simp only [interaction, radialWeight, div_eq_mul_inv, mul_assoc]

private lemma mollification_congr (φ : ContDiffBump (0 : E)) {f f' : E → ℝ}
    (h : f =ᵐ[volume] f') :
    φ.normed volume ⋆[lsmul ℝ ℝ, volume] f = φ.normed volume ⋆[lsmul ℝ ℝ, volume] f' := by
  funext x
  refine integral_congr_ae ?_
  have := (Measure.measurePreserving_sub_left
    (volume : Measure E) x).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [this] with z hz
  simp only [Function.comp_apply] at hz
  rw [hz]

/-- The difference of two values of a mollification is controlled, in `L^p`, by the mean of the
differences of the translates of the function. -/
private lemma eNorm_normed_convolution_sub_rpow_le (φ : ContDiffBump (0 : E)) {f : E → ℝ}
    (hf : LocallyIntegrable f) (hfm : Measurable f) {p : ℝ} (hp : 1 ≤ p) (x y : E) :
    ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) x -
        (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) y‖ₑ ^ p ≤
      ∫⁻ z, ‖φ.normed volume z‖ₑ * ‖f (x - z) - f (y - z)‖ₑ ^ p := by
  set u := φ.normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hex (x : E) : Integrable fun z ↦ φ.normed volume z * f (x - z) := by
    have h : ConvolutionExistsAt (φ.normed volume) f x (lsmul ℝ ℝ) volume :=
      φ.hasCompactSupport_normed.convolutionExists_left _ φ.continuous_normed hf x
    exact h.integrable
  have hdm : Measurable fun z ↦ ‖f (x - z) - f (y - z)‖ₑ :=
    ((hfm.comp (measurable_const.sub measurable_id)).sub
      (hfm.comp (measurable_const.sub measurable_id))).eNorm
  have hle : ‖u x - u y‖ₑ ≤ ∫⁻ z, ‖φ.normed volume z‖ₑ * ‖f (x - z) - f (y - z)‖ₑ := by
    have hux (x : E) : u x = ∫ z, φ.normed volume z * f (x - z) := rfl
    rw [hux, hux, ← integral_sub (hex x) (hex y)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun z ↦ ?_)
    rw [← mul_sub, eNorm_mul]
  exact (ENNReal.rpow_le_rpow hle (zero_le_one.trans hp)).trans
    (rpow_lintegral_mul_le (measurable_eNorm_normed φ) hdm.aemeasurable
      (lintegral_eNorm_normed φ) hp)

/-- A mean of translates along the diagonal does not change a double integral. -/
private lemma lintegral_lintegral_lintegral_mul_sub_sub {w : E → ℝ≥0∞}
    (hw : Measurable w) (h1 : ∫⁻ z, w z = 1) {F : E → E → ℝ≥0∞}
    (hFm : Measurable (Function.uncurry F)) :
    ∫⁻ x, ∫⁻ y, ∫⁻ z, w z * F (x - z) (y - z) = ∫⁻ x, ∫⁻ y, F x y := by
  have hmeas : Measurable fun q : (E × E) × E ↦ w q.2 * F (q.1.1 - q.2) (q.1.2 - q.2) :=
    (hw.comp measurable_snd).mul (hFm.comp (f := fun q : (E × E) × E ↦
      (q.1.1 - q.2, q.1.2 - q.2)) (by fun_prop))
  have hswap (x : E) : ∫⁻ y, ∫⁻ z, w z * F (x - z) (y - z) =
      ∫⁻ z, ∫⁻ y, w z * F (x - z) (y - z) :=
    lintegral_lintegral_swap (hmeas.comp (f := fun q : E × E ↦ ((x, q.1), q.2))
      (by fun_prop)).aemeasurable
  simp_rw [hswap]
  have hm3 : Measurable (Function.uncurry fun x z ↦ ∫⁻ y, w z * F (x - z) (y - z)) :=
    Measurable.lintegral_prod_right' (f := fun q : (E × E) × E ↦
      w q.1.2 * F (q.1.1 - q.1.2) (q.2 - q.1.2))
      (hmeas.comp (f := fun q : (E × E) × E ↦ ((q.1.1, q.2), q.1.2)) (by fun_prop))
  rw [lintegral_lintegral_swap hm3.aemeasurable]
  have hz (z : E) : ∫⁻ x, ∫⁻ y, w z * F (x - z) (y - z) = w z * ∫⁻ x, ∫⁻ y, F x y := by
    have h1 (x : E) : ∫⁻ y, w z * F (x - z) (y - z) = w z * ∫⁻ y, F (x - z) y := by
      rw [lintegral_const_mul _ (show Measurable fun y ↦ F (x - z) (y - z) from
        hFm.comp (f := fun y ↦ (x - z, y - z)) (by fun_prop)),
        lintegral_sub_right_eq_self (fun y ↦ F (x - z) y)]
    simp_rw [h1]
    have hm1 : Measurable fun x ↦ ∫⁻ y, F x y := Measurable.lintegral_prod_right' hFm
    rw [lintegral_const_mul _ (show Measurable fun x ↦ ∫⁻ y, F (x - z) y from
        hm1.comp (measurable_id.sub_const z)),
      lintegral_sub_right_eq_self (fun x ↦ ∫⁻ y, F x y)]
  simp_rw [hz]
  rw [lintegral_mul_const _ hw, h1, one_mul]

/-- Mollification does not increase the double integral with a radial weight. -/
theorem interaction_normed_convolution_le (φ : ContDiffBump (0 : E)) {f : E → ℝ}
    (hf : LocallyIntegrable f) {p : ℝ} (hp : 1 ≤ p) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    interaction p (fun x y ↦ g (dist x y)) (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) ≤
      interaction p (fun x y ↦ g (dist x y)) f := by
  have hm := hf.aestronglyMeasurable
  set f' := hm.mk f
  have hae : f =ᵐ[volume] f' := hm.ae_eq_mk
  have hf' : LocallyIntegrable f' := fun x ↦ by
    obtain ⟨V, hV, hi⟩ := hf x
    exact ⟨V, hV, hi.congr_fun_ae (ae_restrict_of_ae hae)⟩
  have hfm : Measurable f' := hm.stronglyMeasurable_mk.measurable
  rw [mollification_congr φ hae, interaction_congr_ae p _ hae]
  set w : E → ℝ≥0∞ := fun z ↦ ‖φ.normed volume z‖ₑ
  have hw : Measurable w := measurable_eNorm_normed φ
  set c : E → E → ℝ≥0∞ := radialWeight p g with hc
  have hcm : Measurable (Function.uncurry c) := measurable_radialWeight p hg
  set F : E → E → ℝ≥0∞ := fun x y ↦ ‖f' x - f' y‖ₑ ^ p * c x y with hF
  have hFm : Measurable (Function.uncurry F) :=
    (((hfm.comp measurable_fst).sub (hfm.comp measurable_snd)).eNorm.pow_const p).mul hcm
  rw [interaction_eq_radialWeight, interaction_eq_radialWeight, ← hc]
  set u := φ.normed volume ⋆[lsmul ℝ ℝ, volume] f'
  have htrans (x y z : E) : F (x - z) (y - z) = ‖f' (x - z) - f' (y - z)‖ₑ ^ p * c x y := by
    simp only [hF, hc, radialWeight, edist_sub_right, dist_sub_right]
  have hpt (x y : E) : ‖u x - u y‖ₑ ^ p * c x y ≤ ∫⁻ z, w z * F (x - z) (y - z) := by
    refine (mul_le_mul_left (eNorm_normed_convolution_sub_rpow_le φ hf' hfm hp x y)
      (c x y)).trans_eq ?_
    have hdm : Measurable fun z ↦ ‖f' (x - z) - f' (y - z)‖ₑ :=
      ((hfm.comp (measurable_const.sub measurable_id)).sub
        (hfm.comp (measurable_const.sub measurable_id))).eNorm
    rw [← lintegral_mul_const'' (f := fun z ↦ w z * ‖f' (x - z) - f' (y - z)‖ₑ ^ p) _
      (hw.mul (hdm.pow_const p)).aemeasurable]
    simp_rw [htrans, w, mul_assoc]
  refine (lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y).trans_eq ?_
  exact lintegral_lintegral_lintegral_mul_sub_sub hw (lintegral_eNorm_normed φ) hFm

/-- The double integral is lower semicontinuous under almost everywhere convergence. -/
private lemma interaction_le_liminf_of_ae_tendsto {u : ℕ → E → ℝ} (hr : ∀ n, Measurable (u n))
    {f : E → ℝ} (hlim : ∀ᵐ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x))) (p : ℝ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    interaction p (fun x y ↦ g (dist x y)) f ≤
      liminf (fun n ↦ interaction p (fun x y ↦ g (dist x y)) (u n)) atTop := by
  have hcm : Measurable (Function.uncurry (radialWeight (E := E) p g)) :=
    measurable_radialWeight p hg
  simp_rw [interaction_eq_radialWeight]
  set c : E → E → ℝ≥0∞ := radialWeight p g
  set F : ℕ → E → E → ℝ≥0∞ := fun n x y ↦ ‖u n x - u n y‖ₑ ^ p * c x y
  have hFm (n : ℕ) : Measurable (Function.uncurry (F n)) :=
    ((((hr n).comp measurable_fst).sub ((hr n).comp measurable_snd)).eNorm.pow_const p).mul hcm
  have hpt : ∀ᵐ x, ∀ᵐ y, ‖f x - f y‖ₑ ^ p * c x y ≤ liminf (fun n ↦ F n x y) atTop := by
    filter_upwards [hlim] with x hx
    filter_upwards [hlim] with y hy
    have h : Tendsto (fun n ↦ ‖u n x - u n y‖ₑ ^ p) atTop (𝓝 (‖f x - f y‖ₑ ^ p)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp (hx.sub hy).eNorm
    rcases eq_or_ne (‖f x - f y‖ₑ ^ p) 0 with h0 | h0
    · simp [h0]
    · exact (ENNReal.Tendsto.mul_const h (.inl h0)).liminf_eq.ge
  calc ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p * c x y
      ≤ ∫⁻ x, liminf (fun n ↦ ∫⁻ y, F n x y) atTop := by
        refine lintegral_mono_ae (hpt.mono fun x hx ↦ (lintegral_mono_ae hx).trans ?_)
        exact lintegral_liminf_le fun n ↦ (hFm n).comp measurable_prodMk_left
    _ ≤ liminf (fun n ↦ ∫⁻ x, ∫⁻ y, F n x y) atTop :=
        lintegral_liminf_le fun n ↦ Measurable.lintegral_prod_right' (hFm n)

/-- The double integral is lower semicontinuous along mollifications with bumps of shrinking
radius. -/
theorem interaction_le_liminf_normed_convolution {φ : ℕ → ContDiffBump (0 : E)}
    (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0)) {f : E → ℝ} (hf : LocallyIntegrable f)
    (p : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    interaction p (fun x y ↦ g (dist x y)) f ≤
      liminf (fun n ↦ interaction p (fun x y ↦ g (dist x y))
        ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f)) atTop := by
  have hc (n : ℕ) := (contDiff_mollification (φ n) hf).continuous
  refine le_of_forall_gt_imp_ge_of_dense fun c hc' ↦ ?_
  obtain ⟨ns, hns, hle⟩ := extraction_of_frequently_atTop
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hc')
  obtain ⟨σ, -, hae⟩ := TauCeti.exists_subseq_ae_tendsto_of_tendsto_setLIntegral_enorm_sub
    (fun k ↦ (hc (ns k)).aestronglyMeasurable) hf.aestronglyMeasurable fun K hK ↦
      (TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hφ hf hK).comp hns.tendsto_atTop
  exact (interaction_le_liminf_of_ae_tendsto (fun k ↦ (hc (ns (σ k))).measurable) hae p hg).trans
    (liminf_le_of_frequently_le' (.of_forall fun k ↦ (hle (σ k)).le))

end AnalysisToolkit
