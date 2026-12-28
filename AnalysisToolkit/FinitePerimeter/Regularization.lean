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

private lemma lintegral_enorm_normed (φ : ContDiffBump (0 : E)) :
    ∫⁻ z : E, ‖φ.normed volume z‖ₑ = 1 := by
  simp_rw [Real.eNorm_of_nonneg (φ.nonneg_normed _)]
  rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
    (.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]

private lemma measurable_enorm_normed (φ : ContDiffBump (0 : E)) :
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
  have hw : Measurable w := measurable_enorm_normed φ
  have hGm : Measurable fun q : E × E ↦ ‖G (q.1 - q.2)‖ₑ :=
    (hG.comp_measurable (measurable_fst.sub measurable_snd)).eNorm
  have hpt (x : E) : ‖fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) x‖ₑ ^ p ≤
      ∫⁻ z, w z * ‖G (x - z)‖ₑ ^ p := by
    refine le_trans (ENNReal.rpow_le_rpow ?_ (zero_le_one.trans hp))
      (rpow_lintegral_mul_le hw (show AEMeasurable (fun z ↦ ‖G (x - z)‖ₑ) volume from
        (hGm.comp measurable_prodMk_left).aemeasurable) (lintegral_enorm_normed φ) hp)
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
  rw [lintegral_mul_const _ hw, lintegral_enorm_normed, one_mul]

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
  change _ ≤ liminf (fun n ↦ ∫⁻ x, ‖fderiv ℝ (F n) x‖ₑ ^ p) atTop
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | hctop
  · exact le_top
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨ns, hns, hle⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt
    (by isBoundedDefault) hc)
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
  have hu (k : ℕ) : eLpNorm (gradient (F (ns k))) P volume ≤ C := by
    rw [heL _ (hgc _).aestronglyMeasurable, hC]
    simp only [hnorm]
    exact ENNReal.rpow_le_rpow (hle k).le (by positivity)
  obtain ⟨H, hH, hHC, σ, hσ, hlim⟩ :=
    MeasureTheory.Lp.exists_strictMono_tendsto_integral_inner_of_eLpNorm_le
      (μ := (volume : Measure E)) (p := P) (q := Q) ENNReal.ofReal_ne_top C hu
  have hHw : HasWeakFDerivOn volume ⊤ f (fun x ↦ innerSL ℝ (H x)) := by
    refine hasWeakFDerivOn_of_forall_integral_fderiv_smul hf ?_ (fun g hg hgs v ↦ ?_) ⊤
    · exact fun x ↦ (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).integrableAtFilter_comp
        (hH.locallyIntegrable Fact.out x)
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
    have hdc : Continuous fun x ↦ fderiv ℝ g x v :=
      (hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hds : HasCompactSupport fun x ↦ fderiv ℝ g x v := hgs.fderiv_apply (𝕜 := ℝ) v
    have hfd (u : E → ℝ) (hu : LocallyIntegrable u) :
        Integrable fun x ↦ fderiv ℝ g x v • u x :=
      hu.integrable_smul_left_of_hasCompactSupport hdc hds
    -- the limit of the left hand sides
    have h2 : Tendsto (fun n ↦ ∫ x, fderiv ℝ g x v • F n x) atTop
        (𝓝 (∫ x, fderiv ℝ g x v • f x)) := by
      obtain ⟨M, hM⟩ := hds.exists_bound_of_continuous hdc
      refine tendsto_integral_of_L1 _ (hfd f hf).aestronglyMeasurable
        (.of_forall fun n ↦ hfd _ (hF n).continuous.locallyIntegrable) ?_
      have h0 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M)
        (TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hφ hf hds)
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
    -- the limit of the right hand sides
    have hgv : MemLp (fun x ↦ g x • v) Q volume :=
      (hg.continuous.smul continuous_const).memLp_of_hasCompactSupport hgs.smul_right
    have h1 := hlim (hgv.toLp _)
    have hcongr (u : E → E) : ∫ x, ⟪u x, hgv.toLp _ x⟫_ℝ = ∫ x, g x * ⟪u x, v⟫_ℝ := by
      refine integral_congr_ae (hgv.coeFn_toLp.mono fun x hx ↦ ?_)
      simp only [hx, real_inner_smul_right]
    simp only [hcongr] at h1
    have hparts (n : ℕ) :
        ∫ x, fderiv ℝ g x v • F n x = -∫ x, g x * ⟪gradient (F n) x, v⟫_ℝ := by
      have hw : HasWeakFDerivOn volume ⊤ (F n) (fderiv ℝ (F n)) :=
        hasWeakFDerivOn_of_differentiableOn
          (((hF n).continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
          fun x _ ↦ (hF n).differentiable one_ne_zero x
      have h := (hasWeakFDerivOn_iff.1 hw v).integral_lineDeriv_smul_eq_neg_integral_smul
        ⟨g, hg, hgs, by simp⟩
      simp only [TestFunction.coe_mk,
        ((hg1.differentiable one_ne_zero) _).lineDeriv_eq_fderiv] at h
      simpa only [gradient, InnerProductSpace.toDual_symm_apply, smul_eq_mul] using h
    have h3 := h2.comp (hns.tendsto_atTop.comp hσ.tendsto_atTop)
    have h4 : Tendsto (fun k ↦ ∫ x, fderiv ℝ g x v • F (ns (σ k)) x) atTop
        (𝓝 (-∫ x, g x * ⟪H x, v⟫_ℝ)) :=
      h1.neg.congr fun k ↦ (hparts _).symm
    simpa only [innerSL_apply_apply, smul_eq_mul] using tendsto_nhds_unique h3 h4
  rw [hHw.gradEnergy_eq]
  have h5 := hHC
  rw [heL _ hH.aestronglyMeasurable, hC] at h5
  have h6 : ∫⁻ x, ‖innerSL ℝ (H x)‖ₑ ^ p = ∫⁻ x, ‖H x‖ₑ ^ p :=
    lintegral_congr fun x ↦ by rw [← ofReal_norm, innerSL_apply_norm, ofReal_norm]
  rw [h6]
  exact (ENNReal.rpow_le_rpow_iff (by positivity : (0 : ℝ) < 1 / p)).1 h5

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
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  set w : E → ℝ≥0∞ := fun z ↦ ‖φ.normed volume z‖ₑ
  have hw : Measurable w := measurable_enorm_normed φ
  set c : E → E → ℝ≥0∞ := radialWeight p g with hc
  have hcm : Measurable (Function.uncurry c) := measurable_radialWeight p hg
  set F : E → E → ℝ≥0∞ := fun x y ↦ ‖f' x - f' y‖ₑ ^ p * c x y with hF
  have hFm : Measurable (Function.uncurry F) :=
    (((hfm.comp measurable_fst).sub (hfm.comp measurable_snd)).eNorm.pow_const p).mul hcm
  rw [interaction_eq_radialWeight, interaction_eq_radialWeight, ← hc]
  set u := φ.normed volume ⋆[lsmul ℝ ℝ, volume] f'
  have hex (x : E) : Integrable fun z ↦ φ.normed volume z * f' (x - z) := by
    have h : ConvolutionExistsAt (φ.normed volume) f' x (lsmul ℝ ℝ) volume :=
      φ.hasCompactSupport_normed.convolutionExists_left _ φ.continuous_normed hf' x
    exact h.integrable
  have htrans (x y z : E) : F (x - z) (y - z) = ‖f' (x - z) - f' (y - z)‖ₑ ^ p * c x y := by
    simp only [hF, hc, radialWeight, edist_sub_right, dist_sub_right]
  have hpt (x y : E) : ‖u x - u y‖ₑ ^ p * c x y ≤ ∫⁻ z, w z * F (x - z) (y - z) := by
    have hdm : Measurable fun z ↦ ‖f' (x - z) - f' (y - z)‖ₑ :=
      ((hfm.comp (measurable_const.sub measurable_id)).sub
        (hfm.comp (measurable_const.sub measurable_id))).eNorm
    have hle : ‖u x - u y‖ₑ ≤ ∫⁻ z, w z * ‖f' (x - z) - f' (y - z)‖ₑ := by
      have hux (x : E) : u x = ∫ z, φ.normed volume z * f' (x - z) := rfl
      rw [hux, hux, ← integral_sub (hex x) (hex y)]
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun z ↦ ?_)
      rw [← mul_sub, eNorm_mul]
    have hj := (ENNReal.rpow_le_rpow hle hp0).trans
      (rpow_lintegral_mul_le hw hdm.aemeasurable (lintegral_enorm_normed φ) hp)
    refine (mul_le_mul_left hj (c x y)).trans_eq ?_
    rw [← lintegral_mul_const'' _ (by fun_prop)]
    simp_rw [htrans, mul_assoc]
  have hmeas : Measurable fun q : (E × E) × E ↦ w q.2 * F (q.1.1 - q.2) (q.1.2 - q.2) :=
    (hw.comp measurable_snd).mul (hFm.comp (f := fun q : (E × E) × E ↦
      (q.1.1 - q.2, q.1.2 - q.2)) (by fun_prop))
  refine (lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y).trans_eq ?_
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
  rw [lintegral_mul_const _ hw, lintegral_enorm_normed, one_mul]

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

/-- If `u n → f` in `L¹` on the compact sets and `P n` holds for infinitely many `n`, then some
subsequence with `P` converges almost everywhere. -/
private lemma exists_strictMono_ae_tendsto {u : ℕ → E → ℝ} (hu : ∀ n, AEStronglyMeasurable (u n))
    {f : E → ℝ} (hf : AEStronglyMeasurable f)
    (h : ∀ K : Set E, IsCompact K → Tendsto (fun n ↦ ∫⁻ x in K, ‖u n x - f x‖ₑ) atTop (𝓝 0))
    {P : ℕ → Prop} (hP : ∃ᶠ n in atTop, P n) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ (∀ k, P (ns k)) ∧
      ∀ᵐ x, Tendsto (fun k ↦ u (ns k) x) atTop (𝓝 (f x)) := by
  obtain ⟨ns, hns, hk⟩ := extraction_forall_of_frequently fun k : ℕ ↦ hP.and_eventually
    ((h _ (isCompact_closedBall (0 : E) k)).eventually_le_const
      (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top : (0 : ℝ≥0∞) < 2⁻¹) k))
  refine ⟨ns, hns, fun k ↦ (hk k).1, ?_⟩
  set F : ℕ → E → ℝ≥0∞ := fun k ↦
    (Metric.closedBall (0 : E) k).indicator fun x ↦ ‖u (ns k) x - f x‖ₑ
  have hF (k : ℕ) : AEMeasurable (F k) :=
    ((hu _).sub hf).eNorm.indicator measurableSet_closedBall
  have hsum : ∫⁻ x, ∑' k, F k x ≠ ⊤ := by
    rw [lintegral_tsum hF]
    refine ne_top_of_le_ne_top (?_ : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k ≠ ⊤) (tsum_le_tsum fun k ↦ ?_)
    · simp [ENNReal.tsum_geometric]
    · rw [lintegral_indicator measurableSet_closedBall]
      exact (hk k).2
  filter_upwards [ae_lt_top' (.tsum hF) hsum] with x hx
  rw [tendsto_iff_edist_tendsto_0]
  refine (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne).congr' ?_
  filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with k hkx
  rw [eDist_eq_eNorm_sub]
  exact indicator_of_mem (by simpa using Nat.ceil_le.1 hkx) _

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
  obtain ⟨ns, -, hle, hae⟩ := exists_strictMono_ae_tendsto (fun n ↦ (hc n).aestronglyMeasurable)
    hf.aestronglyMeasurable
    (fun K hK ↦ TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hφ hf hK)
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hc')
  exact (interaction_le_liminf_of_ae_tendsto (fun k ↦ (hc (ns k)).measurable) hae p hg).trans
    (liminf_le_of_frequently_le' (.of_forall fun k ↦ (hle k).le))

end AnalysisToolkit
