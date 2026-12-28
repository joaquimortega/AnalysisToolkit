/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.FinitePerimeter.Constants
public import AnalysisToolkit.FinitePerimeter.Regularization
public import TauCeti.Analysis.BoundedVariation.TotalVariation
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# The theorems of Bourgain–Brezis–Mironescu and of Dávila

For radial mollifiers `ϱ i` on a Euclidean space of dimension `d ≥ 1` and a locally integrable `f`,
the double integrals `∫∫ |f x - f y|^p / |x - y|^p ϱ i |x - y|` tend to `K_{d,p} ∫ ‖Df‖^p` if
`1 < p`, and to `K_{d,1}` times the total variation of `f` if `p = 1`.

## Main results

* `interaction_le_of_contDiff`, `interaction_le_gradEnergy`, `interaction_le_totalVariationOn`: the
  upper bounds.
* `lintegral_fderiv_le_liminf_interaction`: the lower bound for a `C¹` function.
* `tendsto_interaction_of_isRadialMollifier`, `tendsto_interaction_one_of_isRadialMollifier`.

The upper bound is proved for smooth functions (Jensen's inequality, Fubini, polar coordinates) and
passes to the mollifications; the lower bound for smooth functions follows from Fatou's lemma.

**Provenance.** MR4805837, `LinearStatistics/NormRepresentation.lean` (same author, Apache-2.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal ContDiff InnerProductSpace Convolution
open ContinuousLinearMap (lsmul)

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma eNorm_gradient_eq (F : E → ℝ) (x : E) : ‖gradient F x‖ₑ = ‖fderiv ℝ F x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, gradient, LinearIsometryEquiv.norm_map]

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma continuous_gradient_of_contDiff {F : E → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (gradient F) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hF.continuous_fderiv one_ne_zero)

omit [Nontrivial E] in
/-- The change of variables `y = x + h` in the double integral with a radial weight. -/
private lemma interaction_radial_eq (p : ℝ) (g : ℝ → ℝ≥0∞) (f : E → ℝ) :
    interaction p (fun x y ↦ g (dist x y)) f =
      ∫⁻ x, ∫⁻ h : E, ‖f x - f (x + h)‖ₑ ^ p / ‖h‖ₑ ^ p * g ‖h‖ := by
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_add_left_eq_self (μ := volume) _ x]
  simp only [edist_dist, dist_self_add_right, ofReal_norm]

/-- The integral of a radial weight against the `p`-th power of a linear form of the direction. -/
private lemma lintegral_radial_mul_inner {p : ℝ} (hp : 0 < p) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (v : E) :
    ∫⁻ h : E, g ‖h‖ * ‖⟪v, ‖h‖⁻¹ • h⟫_ℝ‖ₑ ^ p =
      (∫⁻ h : E, g ‖h‖) *
        (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * ‖v‖ₑ ^ p) := by
  rw [lintegral_comp_norm_mul_comp_direction hg (F := fun w : E ↦ ‖⟪v, w⟫_ℝ‖ₑ ^ p) (by fun_prop),
    lintegral_eNorm_inner_rpow hp v]

/-- The upper bound for a smooth function:
`∬ |F(x)-F(y)|^p / |x-y|^p g(|x-y|) ≤ K_{d,p} (∫ g(|x|) dx) ∫ |∇F|^p`. -/
theorem interaction_le_of_contDiff {F : E → ℝ} (hF : ContDiff ℝ 1 F) {p : ℝ} (hp : 1 ≤ p)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    interaction p (fun x y ↦ g (dist x y)) F ≤
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * (∫⁻ x : E, g ‖x‖) *
        ∫⁻ x, ‖fderiv ℝ F x‖ₑ ^ p := by
  simp only [← eNorm_gradient_eq]
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hgr : Continuous (gradient F) := continuous_gradient_of_contDiff hF
  have hFm : Measurable F := hF.continuous.measurable
  have hm1 : Measurable (Function.uncurry fun x h : E ↦
      ‖F x - F (x + h)‖ₑ ^ p / ‖h‖ₑ ^ p * g ‖h‖) :=
    ((((hFm.comp measurable_fst).sub (hFm.comp (measurable_fst.add measurable_snd))).eNorm.pow_const
      p).div (measurable_snd.eNorm.pow_const p)).mul (hg.comp measurable_snd.norm)
  have hm2 : Measurable (Function.uncurry fun h x : E ↦
      g ‖h‖ * ‖⟪gradient F x, ‖h‖⁻¹ • h⟫_ℝ‖ₑ ^ p) :=
    (hg.comp measurable_fst.norm).mul
      (((hgr.measurable.comp measurable_snd).inner
        (measurable_fst.norm.inv.smul measurable_fst)).eNorm.pow_const p)
  have key (h : E) : ∫⁻ x, ‖F x - F (x + h)‖ₑ ^ p / ‖h‖ₑ ^ p * g ‖h‖ ≤
      ∫⁻ x, g ‖h‖ * ‖⟪gradient F x, ‖h‖⁻¹ • h⟫_ℝ‖ₑ ^ p := by
    rcases eq_or_ne h 0 with rfl | hh
    · simp [ENNReal.zero_rpow_of_pos hp0]
    have hdir (x : E) : ‖⟪gradient F x, ‖h‖⁻¹ • h⟫_ℝ‖ₑ ^ p =
        ‖⟪gradient F x, h⟫_ℝ‖ₑ ^ p * (‖h‖ₑ ^ p)⁻¹ := by
      rw [real_inner_smul_right, eNorm_mul, eNorm_inv (norm_ne_zero_iff.2 hh), eNorm_norm,
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.inv_rpow, mul_comm]
    calc ∫⁻ x, ‖F x - F (x + h)‖ₑ ^ p / ‖h‖ₑ ^ p * g ‖h‖
        = (∫⁻ x, ‖F x - F (x + h)‖ₑ ^ p) * ((‖h‖ₑ ^ p)⁻¹ * g ‖h‖) := by
          rw [← lintegral_mul_const]
          · simp only [div_eq_mul_inv, mul_assoc]
          · fun_prop
      _ ≤ (∫⁻ x, ‖⟪gradient F x, h⟫_ℝ‖ₑ ^ p) * ((‖h‖ₑ ^ p)⁻¹ * g ‖h‖) := by
          gcongr ?_ * _
          simp_rw [inner_gradient_left]
          refine (lintegral_congr fun x ↦ by rw [eNorm_sub_rev]).trans_le ?_
          simpa only [Measure.restrict_univ] using
            hF.setLIntegral_enorm_comp_add_sub_rpow_le (mu := volume) (K := univ) hp h .univ
              fun _ _ _ _ ↦ mem_univ _
      _ = ∫⁻ x, g ‖h‖ * ‖⟪gradient F x, ‖h‖⁻¹ • h⟫_ℝ‖ₑ ^ p := by
          rw [← lintegral_mul_const]
          · exact lintegral_congr fun x ↦ by rw [hdir]; ring
          · exact ((hgr.measurable.inner_const).eNorm.pow_const p)
  rw [interaction_radial_eq, lintegral_lintegral_swap hm1.aemeasurable]
  refine (lintegral_mono key).trans_eq ?_
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  simp only [lintegral_radial_mul_inner hp0 hg]
  rw [lintegral_const_mul, lintegral_const_mul]
  · ring
  · exact hgr.measurable.eNorm.pow_const p
  · exact (hgr.measurable.eNorm.pow_const p).const_mul _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] in
/-- A sequence of smooth bumps with radii tending to zero and bounded eccentricity. -/
private lemma exists_contDiffBump_seq : ∃ φ : ℕ → ContDiffBump (0 : E),
    Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) ∧ ∀ᶠ n in atTop, (φ n).rOut ≤ 2 * (φ n).rIn := by
  refine ⟨fun n ↦ ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, ?_⟩,
    tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n ↦ le_of_eq (by field_simp)⟩
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])

/-- The double integral of a locally integrable function with a radial weight is at most
`K_{d,p} (∫ g ‖x‖ dx) ∫ ‖Df‖^p`. -/
theorem interaction_le_gradEnergy {f : E → ℝ} (hf : LocallyIntegrable f) {p : ℝ} (hp : 1 ≤ p)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    interaction p (fun x y ↦ g (dist x y)) f ≤
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * (∫⁻ x : E, g ‖x‖) * gradEnergy p f := by
  obtain ⟨φ, hφ, hκ⟩ := exists_contDiffBump_seq (E := E)
  refine (interaction_le_liminf_normed_convolution hφ hκ hf p hg).trans
    (liminf_le_of_frequently_le' (.of_forall fun n ↦ ?_))
  have hF : ContDiff ℝ 1 ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (φ n).contDiff_normed hf
  refine (interaction_le_of_contDiff hF hp hg).trans ?_
  gcongr
  exact lintegral_eNorm_fderiv_normed_convolution_rpow_le (φ n) hp

/-- The bound for `p = 1` with the total variation. -/
theorem interaction_le_totalVariationOn {f : E → ℝ} (hf : LocallyIntegrable f) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    interaction 1 (fun x y ↦ g (dist x y)) f ≤
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) 1) * (∫⁻ x : E, g ‖x‖) *
        totalVariationOn volume ⊤ f := by
  obtain ⟨φ, hφ, hκ⟩ := exists_contDiffBump_seq (E := E)
  refine (interaction_le_liminf_normed_convolution hφ hκ hf 1 hg).trans
    (liminf_le_of_frequently_le' (.of_forall fun n ↦ ?_))
  have hF : ContDiff ℝ 1 ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (φ n).contDiff_normed hf
  refine (interaction_le_of_contDiff hF le_rfl hg).trans ?_
  gcongr
  simpa only [ENNReal.rpow_one] using
    lintegral_eNorm_fderiv_normed_convolution_le_totalVariationOn (φ n) hf

variable {ι : Type*} {l : Filter ι}

omit [Nontrivial E] in
/-- The mass of a radial mollifier in a ball around the origin tends to one. -/
private lemma tendsto_setLIntegral_ball {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsRadialMollifier E l ϱ)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ ∫⁻ x in Metric.ball (0 : E) δ, ϱ i ‖x‖) l (𝓝 1) := by
  have h0 := hϱ.tendsto_compl_ball δ hδ
  have h := ENNReal.Tendsto.sub hϱ.tendsto_lintegral h0 (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h
  refine h.congr' ?_
  filter_upwards [h0.eventually_lt_const zero_lt_one] with i hi
  rw [← lintegral_add_compl (μ := volume) (fun x : E ↦ ϱ i ‖x‖)
    (measurableSet_ball (x := (0 : E)) (ε := δ)),
    ENNReal.add_sub_cancel_right (hi.trans ENNReal.one_lt_top).ne]

/-- The lower bound at a point of differentiability, for one direction defect `η`. -/
private lemma ofReal_le_liminf_lintegral {F : E → ℝ} {x v : E} (hv : HasGradientAt F v x)
    {p : ℝ} (hp : 0 < p) {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsRadialMollifier E l ϱ) {η : ℝ} (hη : 0 < η) :
    ∫⁻ ξ : Metric.sphere (0 : E) 1,
        ENNReal.ofReal (|⟪v, (ξ : E)⟫_ℝ| - η) ^ p ∂uniformSphereMeasure E ≤
      liminf (fun i ↦ ∫⁻ h : E, ‖F x - F (x + h)‖ₑ ^ p / ‖h‖ₑ ^ p * ϱ i ‖h‖) l := by
  set Φ : E → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (|⟪v, w⟫_ℝ| - η) ^ p with hΦ
  set c := ∫⁻ ξ : Metric.sphere (0 : E) 1, Φ ξ ∂uniformSphereMeasure E with hc
  change c ≤ _
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hasGradientAt_iff_isLittleO_nhds_zero.1 hv).def hη)
  have hΦm : Measurable Φ := by
    simp only [hΦ]
    fun_prop
  have hle (i : ι) : (∫⁻ h in Metric.ball (0 : E) δ, ϱ i ‖h‖) * c ≤
      ∫⁻ h : E, ‖F x - F (x + h)‖ₑ ^ p / ‖h‖ₑ ^ p * ϱ i ‖h‖ := by
    have hgm : Measurable ((Iio δ).indicator (ϱ i)) :=
      (hϱ.measurable i).indicator measurableSet_Iio
    have hind (h : E) : (Iio δ).indicator (ϱ i) ‖h‖ =
        (Metric.ball (0 : E) δ).indicator (fun h ↦ ϱ i ‖h‖) h := by
      by_cases hh : ‖h‖ < δ <;> simp [hh]
    have h1 := lintegral_comp_norm_mul_comp_direction (E := E) hgm hΦm
    rw [← hc] at h1
    simp only [hind] at h1
    rw [lintegral_indicator measurableSet_ball] at h1
    rw [← h1]
    refine lintegral_mono fun h ↦ ?_
    rcases eq_or_ne h 0 with rfl | hh
    · simp [hΦ, ENNReal.ofReal_of_nonpos, hη.le, ENNReal.zero_rpow_of_pos hp]
    by_cases hmem : h ∈ Metric.ball (0 : E) δ
    swap
    · simp [indicator_of_notMem hmem]
    rw [indicator_of_mem hmem, mul_comm]
    gcongr ?_ * _
    have hh' : 0 < ‖h‖ := norm_pos_iff.2 hh
    have h2 : |⟪v, ‖h‖⁻¹ • h⟫_ℝ| - η ≤ ‖F x - F (x + h)‖ / ‖h‖ := by
      have h3 : |⟪v, h⟫_ℝ| - ‖F x - F (x + h)‖ ≤ η * ‖h‖ := by
        refine le_trans ?_ (hball h hmem)
        rw [← Real.norm_eq_abs, norm_sub_rev (F x), norm_sub_rev (F (x + h) - F x)]
        exact norm_sub_norm_le _ _
      rw [real_inner_smul_right, abs_mul, abs_inv, abs_norm, le_div_iff₀ hh', sub_mul,
        mul_right_comm, inv_mul_cancel₀ hh'.ne', one_mul]
      linarith
    have h4 : ‖F x - F (x + h)‖ₑ ^ p / ‖h‖ₑ ^ p =
        ENNReal.ofReal (‖F x - F (x + h)‖ / ‖h‖) ^ p := by
      rw [ENNReal.ofReal_div_of_pos hh', ofReal_norm, ofReal_norm,
        ENNReal.div_rpow_of_nonneg _ _ hp.le]
    rw [h4]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h2) hp.le
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hlim : Tendsto (fun i ↦ (∫⁻ h in Metric.ball (0 : E) δ, ϱ i ‖h‖) * c) l (𝓝 (1 * c)) :=
    ENNReal.Tendsto.mul_const (tendsto_setLIntegral_ball hϱ hδ) (Or.inl one_ne_zero)
  rw [one_mul] at hlim
  exact hlim.liminf_eq.ge.trans (liminf_le_liminf (.of_forall hle))

/-- The lower bound for a smooth function:
`K_{d,p} ∫ |∇F|^p ≤ liminf ∬ |F(x)-F(y)|^p / |x-y|^p ϱ_i(|x-y|)`. -/
theorem lintegral_fderiv_le_liminf_interaction [l.IsCountablyGenerated] {F : E → ℝ}
    (hF : ContDiff ℝ 1 F) {p : ℝ} (hp : 1 ≤ p) {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsRadialMollifier E l ϱ) :
    ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * ∫⁻ x, ‖fderiv ℝ F x‖ₑ ^ p ≤
      liminf (fun i ↦ interaction p (fun x y ↦ ϱ i (dist x y)) F) l := by
  simp only [← eNorm_gradient_eq]
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hgr : Continuous (gradient F) := continuous_gradient_of_contDiff hF
  have hFm : Measurable F := hF.continuous.measurable
  set I : ι → E → ℝ≥0∞ := fun i x ↦ ∫⁻ h : E, ‖F x - F (x + h)‖ₑ ^ p / ‖h‖ₑ ^ p * ϱ i ‖h‖
  have hIm (i : ι) : Measurable (I i) := by
    refine Measurable.lintegral_prod_right' (f := fun q : E × E ↦
      ‖F q.1 - F (q.1 + q.2)‖ₑ ^ p / ‖q.2‖ₑ ^ p * ϱ i ‖q.2‖) ?_
    exact ((((hFm.comp measurable_fst).sub (hFm.comp
      (measurable_fst.add measurable_snd))).eNorm.pow_const p).div
      (measurable_snd.eNorm.pow_const p)).mul ((hϱ.measurable i).comp measurable_snd.norm)
  have key (x : E) : ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * ‖gradient F x‖ₑ ^ p ≤
      liminf (fun i ↦ I i x) l := by
    refine le_of_tendsto (tendsto_lintegral_ofReal_abs_inner_sub_rpow hp0 (gradient F x)) ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact ofReal_le_liminf_lintegral (hF.differentiable one_ne_zero x).hasGradientAt hp0 hϱ hη
  simp only [interaction_radial_eq]
  rw [← lintegral_const_mul _ (hgr.measurable.eNorm.pow_const p)]
  exact (lintegral_mono key).trans (lintegral_liminf_le' fun i ↦ (hIm i).aemeasurable)

/-- The common part of the theorems of Bourgain, Brezis and Mironescu and of Dávila: an energy
`En` with an exact upper bound, a lower bound at the level of the regularizations and lower
semicontinuity along them is represented by the double integrals. -/
private lemma tendsto_interaction_of_approx {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : LocallyIntegrable f) {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsRadialMollifier E l ϱ) {En : ℝ≥0∞}
    {φ : ℕ → ContDiffBump (0 : E)} {Enₙ : ℕ → ℝ≥0∞} (hsc : En ≤ liminf Enₙ atTop)
    (hlow : ∀ n, ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * Enₙ n ≤
      liminf (fun i ↦ interaction p (fun x y ↦ ϱ i (dist x y))
        ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f)) l)
    (hup : ∀ i, interaction p (fun x y ↦ ϱ i (dist x y)) f ≤
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * (∫⁻ x : E, ϱ i ‖x‖) * En) :
    Tendsto (fun i ↦ interaction p (fun x y ↦ ϱ i (dist x y)) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * En)) := by
  set K := ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p)
  have hK0 : K ≠ 0 :=
    (ENNReal.ofReal_pos.2 (bbmConst_pos Module.finrank_pos (zero_lt_one.trans_le hp))).ne'
  have hKt : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlim : Tendsto (fun i ↦ K * (∫⁻ x : E, ϱ i ‖x‖) * En) l (𝓝 (K * En)) := by
    have h := ENNReal.Tendsto.const_mul hϱ.tendsto_lintegral (Or.inr hKt)
    rw [mul_one] at h
    exact ENNReal.Tendsto.mul_const h (Or.inl hK0)
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · refine (mul_le_mul_right hsc K).trans ?_
    rw [← ENNReal.liminf_const_mul_of_ne_top hKt]
    exact liminf_le_of_frequently_le' (.of_forall fun n ↦ (hlow n).trans (liminf_le_liminf
      (.of_forall fun i ↦ interaction_normed_convolution_le (φ n) hf hp (hϱ.measurable i))))
  · rw [← hlim.limsup_eq]
    exact limsup_le_limsup (.of_forall hup)

/-- **Theorem of Bourgain, Brezis and Mironescu** on a Euclidean space, `1 < p < ∞`: for radial
mollifiers the double integrals tend to `K_{d,p} ∫ ‖Df‖^p`. The limit is `∞` if `f` has no weak
derivative in `L^p`. -/
theorem tendsto_interaction_of_isRadialMollifier [l.IsCountablyGenerated] {f : E → ℝ}
    (hf : LocallyIntegrable f) {p : ℝ} (hp : 1 < p) {ϱ : ι → ℝ → ℝ≥0∞}
    (hϱ : IsRadialMollifier E l ϱ) :
    Tendsto (fun i ↦ interaction p (fun x y ↦ ϱ i (dist x y)) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * gradEnergy p f)) := by
  obtain ⟨φ, hφ, -⟩ := exists_contDiffBump_seq (E := E)
  refine tendsto_interaction_of_approx hp.le hf hϱ (gradEnergy_le_liminf hφ hf hp)
    (fun n ↦ lintegral_fderiv_le_liminf_interaction ?_ hp.le hϱ)
    fun i ↦ interaction_le_gradEnergy hf hp.le (hϱ.measurable i)
  exact (φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (φ n).contDiff_normed hf

/-- **Theorem of Dávila** on a Euclidean space: for radial mollifiers and `p = 1` the double
integrals tend to `K_{d,1}` times the total variation; the limit is `∞` if `f` is not of bounded
variation. -/
theorem tendsto_interaction_one_of_isRadialMollifier [l.IsCountablyGenerated] {f : E → ℝ}
    (hf : LocallyIntegrable f) {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsRadialMollifier E l ϱ) :
    Tendsto (fun i ↦ interaction 1 (fun x y ↦ ϱ i (dist x y)) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) 1) * totalVariationOn volume ⊤ f)) := by
  obtain ⟨φ, hφ, -⟩ := exists_contDiffBump_seq (E := E)
  refine tendsto_interaction_of_approx (φ := φ) le_rfl hf hϱ
    (TauCeti.tendsto_lintegral_enorm_fderiv_normed_convolution hφ hf).liminf_eq.ge
    (fun n ↦ ?_) fun i ↦ interaction_le_totalVariationOn hf (hϱ.measurable i)
  simpa only [ENNReal.rpow_one] using lintegral_fderiv_le_liminf_interaction
    ((φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (φ n).contDiff_normed hf) le_rfl hϱ

end AnalysisToolkit
