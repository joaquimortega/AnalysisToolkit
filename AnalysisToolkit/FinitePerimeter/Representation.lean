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

For radial mollifiers `ϱ i` on a Euclidean space of dimension `d` and a locally integrable `f`,
the double integrals `∫∫ |f x - f y|^p / |x - y|^p ϱ i |x - y|` tend to `K_{d,p} ∫ ‖Df‖^p` if
`1 < p`, and to `K_{d,1}` times the total variation of `f` if `p = 1`.

## Main results

* `interaction_le_gradEnergy`, `interaction_le_of_differentiable`,
  `interaction_le_totalVariationOn`: the upper bounds.
* `lintegral_eNorm_fderiv_rpow_le_liminf_interaction`: the lower bound with the pointwise
  derivative.
* `tendsto_lintegral_ofReal_abs_inner_sub_rpow`: truncated means on the sphere.
* `tendsto_interaction_of_isRadialMollifier`, `tendsto_interaction_one_of_isRadialMollifier`.

The upper bound is proved for smooth functions (Jensen's inequality, Fubini, polar coordinates) and
passes to the mollifications; the lower bound at the points of differentiability passes to the
integral by Fatou's lemma. The mollifiers are along any filter; for Fatou's lemma it is replaced by
one that is countably generated.

**Provenance.** MR4805837, `LinearStatistics/NormRepresentation.lean` (same author, Apache-2.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal ContDiff InnerProductSpace Convolution
open ContinuousLinearMap (lsmul)

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma eNorm_gradient_eq (F : E → ℝ) (x : E) : ‖gradient F x‖ₑ = ‖fderiv ℝ F x‖ₑ := by
  rw [← ofReal_norm, norm_gradient_eq_norm_fderiv, ofReal_norm]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_gradient_of_contDiff {F : E → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (gradient F) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hF.continuous_fderiv one_ne_zero)

/-- The change of variables `y = x + h` in the double integral with a radial weight. -/
private lemma interaction_radial_eq (p : ℝ) (g : ℝ → ℝ≥0∞) (f : E → ℝ) :
    interaction p (fun x y ↦ g (dist x y)) f =
      ∫⁻ x, ∫⁻ h : E, ‖f x - f (x + h)‖ₑ ^ p / ‖h‖ₑ ^ p * g ‖h‖ := by
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_add_left_eq_self (μ := volume) _ x]
  simp only [edist_dist, dist_self_add_right, ofReal_norm]

/-- The integral of a radial weight against the `p`-th power of a linear form of the direction. -/
private lemma lintegral_radial_mul_inner [Nontrivial E] {p : ℝ} (hp : 0 < p) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g)
    (v : E) :
    ∫⁻ h : E, g ‖h‖ * ‖⟪v, ‖h‖⁻¹ • h⟫_ℝ‖ₑ ^ p =
      (∫⁻ h : E, g ‖h‖) *
        (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * ‖v‖ₑ ^ p) := by
  rw [lintegral_comp_norm_mul_comp_direction hg (F := fun w : E ↦ ‖⟪v, w⟫_ℝ‖ₑ ^ p) (by fun_prop),
    lintegral_eNorm_inner_rpow (by linarith) v]

/-- The upper bound for a `C¹` function. -/
private lemma interaction_le_of_contDiff {F : E → ℝ} (hF : ContDiff ℝ 1 F) {p : ℝ} (hp : 1 ≤ p)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    interaction p (fun x y ↦ g (dist x y)) F ≤
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * (∫⁻ x : E, g ‖x‖) *
        ∫⁻ x, ‖fderiv ℝ F x‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases subsingleton_or_nontrivial E with _ | _
  · simp [interaction, Subsingleton.elim _ (0 : E), ENNReal.zero_rpow_of_pos hp0]
  simp only [← eNorm_gradient_eq]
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

/-- In dimension `0` the double integrals vanish. -/
private lemma interaction_of_subsingleton [Subsingleton E] {p : ℝ} (hp : 0 < p)
    (K : E → E → ℝ≥0∞) (f : E → ℝ) : interaction p K f = 0 := by
  have h (x y : E) : f x = f y := by rw [Subsingleton.elim x y]
  simp [interaction, h _ 0, ENNReal.zero_rpow_of_pos hp]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A sequence of smooth bumps with radii tending to zero. -/
private lemma exists_contDiffBump_seq :
    ∃ φ : ℕ → ContDiffBump (0 : E), Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := by
  refine ⟨fun n ↦ ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, ?_⟩,
    tendsto_one_div_add_atTop_nhds_zero_nat⟩
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])

/-- The upper bound for a function of infinite energy: a radial weight of mass zero gives the double
integral zero. -/
private lemma interaction_le_mul_top [Nontrivial E] (f : E → ℝ) {p : ℝ} (hp : 1 ≤ p) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    interaction p (fun x y ↦ g (dist x y)) f ≤
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * (∫⁻ x : E, g ‖x‖) * ⊤ := by
  rcases eq_or_ne (∫⁻ x : E, g ‖x‖) 0 with h0 | h0
  swap
  · have hK := bbmConst_pos (Module.finrank_pos (R := ℝ) (M := E)) (by linarith : -1 < p)
    rw [ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.2 hK).ne' h0)]
    exact le_top
  have h : ∀ᵐ x : E, g ‖x‖ = 0 := (lintegral_eq_zero_iff (hg.comp measurable_norm)).1 h0
  refine le_of_eq_of_le ?_ zero_le
  rw [interaction_radial_eq]
  refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun x ↦ lintegral_eq_zero_of_ae_eq_zero ?_)
  filter_upwards [h] with y hy
  simp [hy]

/-- The double integral of a function with a radial weight is at most
`K_{d,p} (∫ g ‖x‖ dx) ∫ ‖Df‖^p`. The energy is `∞` if `f` is not locally integrable. -/
theorem interaction_le_gradEnergy (f : E → ℝ) {p : ℝ} (hp : 1 ≤ p) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    interaction p (fun x y ↦ g (dist x y)) f ≤
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * (∫⁻ x : E, g ‖x‖) * gradEnergy p f := by
  rcases subsingleton_or_nontrivial E with _ | _
  · simp [interaction_of_subsingleton (zero_lt_one.trans_le hp)]
  by_cases hf : LocallyIntegrable f
  swap
  · have htop : gradEnergy p f = ⊤ := by
      refine iInf₂_eq_top.2 fun U hU ↦ (hf ?_).elim
      exact locallyIntegrableOn_univ.1 (by simpa using hU.locallyIntegrableOn)
    rw [htop]
    exact interaction_le_mul_top f hp hg
  obtain ⟨φ, hφ⟩ := exists_contDiffBump_seq (E := E)
  refine (interaction_le_liminf_normed_convolution hφ hf p hg).trans
    (liminf_le_of_frequently_le' (.of_forall fun n ↦ ?_))
  have hF : ContDiff ℝ 1 ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (φ n).contDiff_normed hf
  refine (interaction_le_of_contDiff hF hp hg).trans ?_
  gcongr
  exact lintegral_eNorm_fderiv_normed_convolution_rpow_le (φ n) hp

/-- The upper bound for a differentiable function, with its derivative in the place of the weak one:
`∬ |F(x)-F(y)|^p / |x-y|^p g(|x-y|) ≤ K_{d,p} (∫ g(|x|) dx) ∫ |∇F|^p`. -/
theorem interaction_le_of_differentiable {F : E → ℝ} (hF : Differentiable ℝ F) {p : ℝ}
    (hp : 1 ≤ p) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    interaction p (fun x y ↦ g (dist x y)) F ≤
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * (∫⁻ x : E, g ‖x‖) *
        ∫⁻ x, ‖fderiv ℝ F x‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases subsingleton_or_nontrivial E with _ | _
  · simp [interaction_of_subsingleton hp0]
  by_cases htop : ∫⁻ x, ‖fderiv ℝ F x‖ₑ ^ p = ⊤
  · rw [htop]
    exact interaction_le_mul_top F hp hg
  have hD : MemLp (fderiv ℝ F) (ENNReal.ofReal p) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by simpa using hp0),
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simpa using hp0) ENNReal.ofReal_ne_top
        (measurable_fderiv ℝ F).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    exact lt_top_iff_ne_top.2 htop
  have hw : HasWeakFDerivOn volume ⊤ F (fderiv ℝ F) := hasWeakFDerivOn_of_differentiableOn
    ((hD.locallyIntegrable (ENNReal.one_le_ofReal.2 hp)).locallyIntegrableOn _) fun x _ ↦ hF x
  rw [← hw.gradEnergy_eq]
  exact interaction_le_gradEnergy F hp hg

/-- The bound for `p = 1` with the total variation. -/
theorem interaction_le_totalVariationOn {f : E → ℝ} (hf : LocallyIntegrable f) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    interaction 1 (fun x y ↦ g (dist x y)) f ≤
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) 1) * (∫⁻ x : E, g ‖x‖) *
        totalVariationOn volume ⊤ f := by
  rcases subsingleton_or_nontrivial E with _ | _
  · simp [interaction_of_subsingleton one_pos]
  obtain ⟨φ, hφ⟩ := exists_contDiffBump_seq (E := E)
  refine (interaction_le_liminf_normed_convolution hφ hf 1 hg).trans
    (liminf_le_of_frequently_le' (.of_forall fun n ↦ ?_))
  have hF : ContDiff ℝ 1 ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (φ n).contDiff_normed hf
  refine (interaction_le_of_contDiff hF le_rfl hg).trans ?_
  gcongr
  simpa only [ENNReal.rpow_one] using
    lintegral_eNorm_fderiv_normed_convolution_le_totalVariationOn (φ n) hf

variable {ι : Type*} {l : Filter ι}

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

/-- The truncated means `∫ (|⟨v, ξ⟩| - η)₊^p dσ(ξ)` tend to `K_{d,p} |v|^p` as `η → 0`, `p ≥ 0`. -/
theorem tendsto_lintegral_ofReal_abs_inner_sub_rpow {p : ℝ} (hp : 0 ≤ p) (v : E) :
    Tendsto (fun η : ℝ ↦ ∫⁻ ξ : Metric.sphere (0 : E) 1,
        ENNReal.ofReal (|⟪v, (ξ : E)⟫_ℝ| - η) ^ p ∂uniformSphereMeasure E) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * ‖v‖ₑ ^ p)) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · have : IsEmpty (Metric.sphere (0 : E) 1) :=
      ⟨fun x ↦ by have := x.property; simp [Subsingleton.elim (x : E) 0] at this⟩
    simp [Module.finrank_zero_of_subsingleton]
  rw [← lintegral_eNorm_inner_rpow (by linarith) v]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ ‖v‖ₑ ^ p)
    (.of_forall fun η ↦ by fun_prop) ?_ ?_ (ae_of_all _ fun ξ ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    refine ae_of_all _ fun ξ ↦ ENNReal.rpow_le_rpow ?_ hp
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have := abs_real_inner_le_norm v (ξ : E)
    rw [norm_eq_of_mem_sphere ξ, mul_one] at this
    linarith
  · rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.rpow_ne_top_of_nonneg hp eNorm_ne_top
  · refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    simpa using (tendsto_const_nhds (x := |⟪v, (ξ : E)⟫_ℝ|)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))

/-- The lower bound at a point of differentiability, for one direction defect `η`. -/
private lemma ofReal_le_liminf_lintegral [Nontrivial E] {F : E → ℝ} {x v : E}
    (hv : HasGradientAt F v x)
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

/-- Radial mollifiers along a filter are radial mollifiers along a coarser filter that is countably
generated: the conditions are on the mass and on the masses outside the balls of radius
`1 / (n + 1)`. -/
private lemma exists_isCountablyGenerated {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsRadialMollifier E l ϱ) :
    ∃ l' : Filter ι, l ≤ l' ∧ l'.IsCountablyGenerated ∧ IsRadialMollifier E l' ϱ := by
  refine ⟨comap (fun i ↦ ∫⁻ x : E, ϱ i ‖x‖) (𝓝 1) ⊓ ⨅ n : ℕ,
      comap (fun i ↦ ∫⁻ x in (Metric.ball (0 : E) (1 / (n + 1)))ᶜ, ϱ i ‖x‖) (𝓝 0),
    le_inf hϱ.tendsto_lintegral.le_comap (le_iInf fun n ↦
      (hϱ.tendsto_compl_ball _ (by positivity)).le_comap), inferInstance, hϱ.measurable,
    tendsto_comap.mono_left inf_le_left, fun δ hδ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_comap.mono_left (inf_le_right.trans (iInf_le _ n))) (fun _ ↦ zero_le) fun i ↦ ?_
  exact lintegral_mono_set (compl_subset_compl.2 (Metric.ball_subset_ball hn.le))

/-- The lower bound for a measurable function and `0 < p`:
`K_{d,p} ∫ ‖DF‖^p ≤ liminf ∫∫ |F x - F y|^p / |x - y|^p ϱ i |x - y|`. Here `DF` is the pointwise
derivative, which is `0` where `F` is not differentiable. -/
theorem lintegral_eNorm_fderiv_rpow_le_liminf_interaction {F : E → ℝ}
    (hF : Measurable F) {p : ℝ} (hp : 0 < p) {ϱ : ι → ℝ → ℝ≥0∞}
    (hϱ : IsRadialMollifier E l ϱ) :
    ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * ∫⁻ x, ‖fderiv ℝ F x‖ₑ ^ p ≤
      liminf (fun i ↦ interaction p (fun x y ↦ ϱ i (dist x y)) F) l := by
  rcases subsingleton_or_nontrivial E with _ | _
  · simp [Module.finrank_zero_of_subsingleton]
  -- Fatou's lemma needs a countably generated filter
  obtain ⟨l', hl, _, hϱ'⟩ := exists_isCountablyGenerated hϱ
  refine le_trans ?_ (liminf_le_liminf_of_le hl)
  simp only [← eNorm_gradient_eq]
  have hgr : Measurable (gradient F) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ F)
  set I : ι → E → ℝ≥0∞ := fun i x ↦ ∫⁻ h : E, ‖F x - F (x + h)‖ₑ ^ p / ‖h‖ₑ ^ p * ϱ i ‖h‖
  have hIm (i : ι) : Measurable (I i) := by
    refine Measurable.lintegral_prod_right' (f := fun q : E × E ↦
      ‖F q.1 - F (q.1 + q.2)‖ₑ ^ p / ‖q.2‖ₑ ^ p * ϱ i ‖q.2‖) ?_
    exact ((((hF.comp measurable_fst).sub (hF.comp
      (measurable_fst.add measurable_snd))).eNorm.pow_const p).div
      (measurable_snd.eNorm.pow_const p)).mul ((hϱ.measurable i).comp measurable_snd.norm)
  have key (x : E) : ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * ‖gradient F x‖ₑ ^ p ≤
      liminf (fun i ↦ I i x) l' := by
    by_cases hx : DifferentiableAt ℝ F x
    swap
    · simp [gradient_eq_zero_of_not_differentiableAt hx, ENNReal.zero_rpow_of_pos hp]
    refine le_of_tendsto (tendsto_lintegral_ofReal_abs_inner_sub_rpow hp.le (gradient F x)) ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact ofReal_le_liminf_lintegral hx.hasGradientAt hp hϱ' hη
  simp only [interaction_radial_eq]
  rw [← lintegral_const_mul _ (hgr.eNorm.pow_const p)]
  exact (lintegral_mono key).trans (lintegral_liminf_le' fun i ↦ (hIm i).aemeasurable)

/-- The common part of the theorems of Bourgain, Brezis and Mironescu and of Dávila: an energy
`En` with an exact upper bound, a lower bound at the level of the regularizations and lower
semicontinuity along them is represented by the double integrals. -/
private lemma tendsto_interaction_of_approx [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ}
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
    (ENNReal.ofReal_pos.2 (bbmConst_pos Module.finrank_pos (by linarith))).ne'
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
theorem tendsto_interaction_of_isRadialMollifier {f : E → ℝ}
    (hf : LocallyIntegrable f) {p : ℝ} (hp : 1 < p) {ϱ : ι → ℝ → ℝ≥0∞}
    (hϱ : IsRadialMollifier E l ϱ) :
    Tendsto (fun i ↦ interaction p (fun x y ↦ ϱ i (dist x y)) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * gradEnergy p f)) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · simp only [interaction_of_subsingleton (zero_lt_one.trans hp),
      Module.finrank_zero_of_subsingleton, bbmConst_zero_left, ENNReal.ofReal_zero, zero_mul]
    exact tendsto_const_nhds
  obtain ⟨φ, hφ⟩ := exists_contDiffBump_seq (E := E)
  refine tendsto_interaction_of_approx hp.le hf hϱ
    (gradEnergy_le_liminf_normed_convolution hφ hf hp)
    (fun n ↦ lintegral_eNorm_fderiv_rpow_le_liminf_interaction ?_ (zero_lt_one.trans hp) hϱ)
    fun i ↦ interaction_le_gradEnergy f hp.le (hϱ.measurable i)
  exact ((φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (n := 1)
    (φ n).contDiff_normed hf).continuous.measurable

/-- **Theorem of Dávila** on a Euclidean space: for radial mollifiers and `p = 1` the double
integrals of a locally integrable `f` tend to `K_{d,1}` times the total variation of `f`, which may
be `∞`. -/
theorem tendsto_interaction_one_of_isRadialMollifier {f : E → ℝ}
    (hf : LocallyIntegrable f) {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsRadialMollifier E l ϱ) :
    Tendsto (fun i ↦ interaction 1 (fun x y ↦ ϱ i (dist x y)) f) l
      (𝓝 (ENNReal.ofReal (bbmConst (Module.finrank ℝ E) 1) * totalVariationOn volume ⊤ f)) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · simp only [interaction_of_subsingleton one_pos, totalVariationOn_of_subsingleton, mul_zero]
    exact tendsto_const_nhds
  obtain ⟨φ, hφ⟩ := exists_contDiffBump_seq (E := E)
  refine tendsto_interaction_of_approx (φ := φ) le_rfl hf hϱ
    (TauCeti.tendsto_lintegral_enorm_fderiv_normed_convolution hφ hf).liminf_eq.ge
    (fun n ↦ ?_) fun i ↦ interaction_le_totalVariationOn hf (hϱ.measurable i)
  simpa only [ENNReal.rpow_one] using lintegral_eNorm_fderiv_rpow_le_liminf_interaction
    (((φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (n := 1)
      (φ n).contDiff_normed hf).continuous.measurable) one_pos hϱ

end AnalysisToolkit
