/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.Spaces.Bergman
import AnalysisToolkit.Ball.Spaces.Pointwise
import AnalysisToolkit.Ball.Sphere.Slices

/-!
# The means on the spheres and the dilations in the unit ball of `ℂⁿ`

For scalar functions, `σ` the uniform probability measure of the unit sphere.

## Main results

* `Ball.monotoneOn_eLpNorm_sphere`, `Ball.tendsto_eLpNorm_sphere`: for `f` holomorphic in the ball
  `r ↦ ‖f(r ·)‖_{L^p(σ)}` increases on `[0, 1)` and tends to `‖f‖_{H^p}` as `r ↑ 1`;
* `Ball.hardyNorm_eq_eLpNorm`: for `f` continuous up to the boundary the Hardy norm is the norm of
  the boundary values;
* `Ball.hardyNorm_dilate`, `Ball.bergmanNorm_dilate_le`: the norms of the dilations.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

public section

open MeasureTheory Metric Set Filter TauCeti.Probability
open scoped ENNReal Topology

namespace AnalysisToolkit.Ball

variable {n : ℕ} {p : ℝ≥0∞} {α : ℝ} {f : EuclideanSpace ℂ (Fin n) → ℂ}

private theorem norm_smul_sphere_lt_one {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ‖r • (ζ : EuclideanSpace ℂ (Fin n))‖ < 1 := by
  rw [norm_smul, Real.norm_of_nonneg hr.1, norm_eq_of_mem_sphere, mul_one]
  exact hr.2

private theorem continuous_comp_smul_sphere (hf : ContinuousOn f (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : Continuous
      fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f (r • (ζ : EuclideanSpace ℂ (Fin n))) :=
  hf.comp_continuous (by fun_prop) fun ζ ↦ mem_ball_zero_iff.2 (norm_smul_sphere_lt_one hr ζ)

/-- A continuous function on the sphere is bounded at every point by its `L^∞(σ)` norm. -/
private theorem eNorm_le_eLpNorm_top_of_continuous
    {u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℂ} (hu : Continuous u)
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ‖u ζ‖ₑ ≤ eLpNorm u ∞ (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := ⟨⟨ζ, 0, ne_zero_of_mem_unit_sphere ζ⟩⟩
  rw [eLpNorm_exponent_top hu.aestronglyMeasurable]
  have h := Measure.dense_of_ae (ae_le_eLpNormEssSup (f := u)
    (μ := uniformSphereMeasure (EuclideanSpace ℂ (Fin n))))
  exact (isClosed_le hu.eNorm continuous_const).closure_subset (h ζ)

/-- The maximum principle on the complex lines. -/
private theorem eNorm_apply_smul_le_eLpNorm_top (hf : DiffContOnCl ℂ f (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ‖f (r • (ζ : EuclideanSpace ℂ (Fin n)))‖ₑ ≤
      eLpNorm (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f ζ) ∞
        (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  have hu : Continuous fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f ζ :=
    hf.continuousOn_ball.comp_continuous continuous_subtypeVal
      fun ζ ↦ sphere_subset_closedBall ζ.property
  set C := eLpNorm (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f ζ) ∞
    (uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))
  rcases eq_or_ne C ∞ with hC | hC
  · exact hC ▸ le_top
  have hd : DiffContOnCl ℂ (fun w : ℂ ↦ f (w • (ζ : EuclideanSpace ℂ (Fin n)))) (ball 0 1) :=
    hf.comp
      (by fun_prop : Differentiable ℂ fun w : ℂ ↦
        w • (ζ : EuclideanSpace ℂ (Fin n))).diffContOnCl fun w hw ↦ by
        rw [mem_ball_zero_iff] at hw ⊢
        rwa [norm_smul, norm_eq_of_mem_sphere, mul_one]
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le (C := C.toReal) isBounded_ball hd
    (fun w hw ↦ by
      rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hw
      have hwζ : w • (ζ : EuclideanSpace ℂ (Fin n)) ∈
          sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, hw, norm_eq_of_mem_sphere, one_mul]
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono hC (eNorm_le_eLpNorm_top_of_continuous hu ⟨_, hwζ⟩))
    (z := (r : ℂ)) (subset_closure (by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1]; exact hr.2))
  rw [Complex.coe_smul] at h
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_of_le_toReal h

/-- The integrals on the spheres of radius `s` tend to the integral of the boundary values. -/
private theorem tendsto_lintegral_sphere (hf : ContinuousOn f (closedBall 0 1)) {q : ℝ}
    (hq : 0 < q) :
    Tendsto (fun s : ℝ ↦ ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖f (s • (ζ : EuclideanSpace ℂ (Fin n)))‖ₑ ^ q
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) (𝓝[<] 1)
      (𝓝 (∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖f ζ‖ₑ ^ q ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) := by
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 1).exists_bound_of_continuousOn hf
  have hI : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hmem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      s • (ζ : EuclideanSpace ℂ (Fin n)) ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 :=
    mem_closedBall_zero_iff.2 (norm_smul_sphere_lt_one (Ioo_subset_Ico_self hs) ζ).le
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ ENNReal.ofReal M ^ q) ?_ ?_
    ?_ (.of_forall fun ζ ↦ ?_)
  · filter_upwards [hI] with s hs
    exact (ENNReal.continuous_rpow_const.comp
      (hf.comp_continuous (by fun_prop) (hmem hs)).eNorm).measurable
  · filter_upwards [hI] with s hs
    refine .of_forall fun ζ ↦ ENNReal.rpow_le_rpow ?_ hq.le
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM _ (hmem hs ζ))
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top).ne
      (measure_ne_top _ _)
  · have h : Tendsto (fun s : ℝ ↦ s • (ζ : EuclideanSpace ℂ (Fin n))) (𝓝[<] 1)
        (𝓝[closedBall (0 : EuclideanSpace ℂ (Fin n)) 1] (ζ : EuclideanSpace ℂ (Fin n))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ ↦ s • (ζ : EuclideanSpace ℂ (Fin n))) (𝓝 1)
            (𝓝 ((1 : ℝ) • (ζ : EuclideanSpace ℂ (Fin n)))) :=
          (continuous_id.smul continuous_const).tendsto 1
        rw [one_smul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [hI] with s hs using hmem hs ζ
    exact (ENNReal.continuous_rpow_const.tendsto _).comp
      ((hf _ (sphere_subset_closedBall ζ.property)).tendsto.comp h).eNorm

/-- The means on the spheres inside are at most the mean of the boundary values. -/
private theorem eLpNorm_sphere_le_boundary (hf : DiffContOnCl ℂ f (ball 0 1)) (p : ℝ≥0∞)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    eLpNorm (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        f (r • (ζ : EuclideanSpace ℂ (Fin n)))) p
        (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) ≤
      eLpNorm (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f ζ) p
        (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  have hm := continuous_comp_smul_sphere hf.differentiableOn.continuousOn hr
  have hm1 : Continuous fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f ζ :=
    hf.continuousOn_ball.comp_continuous continuous_subtypeVal
      fun ζ ↦ sphere_subset_closedBall ζ.property
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero hm.aestronglyMeasurable]
    exact zero_le
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound
      (.of_forall (eNorm_apply_smul_le_eLpNorm_top hf hr))
  have hq := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm1.aestronglyMeasurable]
  refine ENNReal.rpow_le_rpow (ge_of_tendsto (tendsto_lintegral_sphere hf.continuousOn_ball hq) ?_)
    (by positivity)
  filter_upwards [Ioo_mem_nhdsLT hr.2] with s hs
  exact monotoneOn_lintegral_eNorm_rpow_sphere hq hf.differentiableOn hr
    ⟨hr.1.trans hs.1.le, hs.2⟩ hs.1.le

/-- A dilation of a function holomorphic in the ball is continuous up to the boundary. -/
private theorem diffContOnCl_dilate (hf : DifferentiableOn ℂ f (ball 0 1)) {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) : DiffContOnCl ℂ (fun z ↦ f (ρ • z)) (ball 0 1) := by
  refine DifferentiableOn.diffContOnCl ?_
  rw [closure_ball (0 : EuclideanSpace ℂ (Fin n)) one_ne_zero]
  refine hf.comp (differentiable_id.const_smul ρ).differentiableOn fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff] at hz
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ.1]
  exact (mul_le_of_le_one_right hρ.1 hz).trans_lt hρ.2

/-- **The means on the spheres increase with the radius**: for `f` holomorphic in the ball of `ℂⁿ`
and every `p`, `r ↦ ‖f(r ·)‖_{L^p(σ)}` is nondecreasing on `[0, 1)`. -/
theorem monotoneOn_eLpNorm_sphere (hf : DifferentiableOn ℂ f (ball 0 1)) (p : ℝ≥0∞) :
    MonotoneOn (fun r : ℝ ↦ eLpNorm
      (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f (r • (ζ : EuclideanSpace ℂ (Fin n)))) p
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) (Ico 0 1) := by
  intro r hr s hs hrs
  obtain rfl | hlt := hrs.eq_or_lt
  · exact le_rfl
  have hs0 : 0 < s := hr.1.trans_lt hlt
  have hrs' : r / s ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hr.1 hs0.le, (div_lt_one hs0).2 hlt⟩
  have h := eLpNorm_sphere_le_boundary (diffContOnCl_dilate hf hs) p hrs'
  simpa only [smul_smul, mul_div_cancel₀ r hs0.ne'] using h

/-- **The Hardy norm is the limit of the means**: for `f` holomorphic in the ball of `ℂⁿ`,
`‖f(r ·)‖_{L^p(σ)} → ‖f‖_{H^p}` as `r ↑ 1`. -/
theorem tendsto_eLpNorm_sphere (hf : DifferentiableOn ℂ f (ball 0 1)) (p : ℝ≥0∞) :
    Tendsto (fun r : ℝ ↦ eLpNorm
      (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f (r • (ζ : EuclideanSpace ℂ (Fin n)))) p
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) (𝓝[<] 1) (𝓝 (hardyNorm p f)) := by
  have h := MonotoneOn.tendsto_nhdsWithin_Ioo_left (x := (1 : ℝ)) (y := 0)
    (nonempty_Ioo.2 one_pos) ((monotoneOn_eLpNorm_sphere hf p).mono Ioo_subset_Ico_self)
    (OrderTop.bddAbove _)
  rwa [sSup_image] at h

/-- **The norm by boundary values**: for `f` holomorphic in the ball of `ℂⁿ` and continuous on the
closed ball, `‖f‖_{H^p} = ‖f‖_{L^p(σ)}`. -/
theorem hardyNorm_eq_eLpNorm (hf : DiffContOnCl ℂ f (ball 0 1)) (p : ℝ≥0∞) :
    hardyNorm p f = eLpNorm (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f ζ) p
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  refine le_antisymm (iSup₂_le fun r hr ↦
    eLpNorm_sphere_le_boundary hf p (Ioo_subset_Ico_self hr)) ?_
  have hm1 : Continuous fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f ζ :=
    hf.continuousOn_ball.comp_continuous continuous_subtypeVal
      fun ζ ↦ sphere_subset_closedBall ζ.property
  have hI : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero hm1.aestronglyMeasurable]
    exact zero_le
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [eLpNorm_exponent_top hm1.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun ζ ↦ ?_)
    have h : Tendsto (fun r : ℝ ↦ r • (ζ : EuclideanSpace ℂ (Fin n))) (𝓝[<] 1)
        (𝓝[closedBall (0 : EuclideanSpace ℂ (Fin n)) 1] (ζ : EuclideanSpace ℂ (Fin n))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun r : ℝ ↦ r • (ζ : EuclideanSpace ℂ (Fin n))) (𝓝 1)
            (𝓝 ((1 : ℝ) • (ζ : EuclideanSpace ℂ (Fin n)))) :=
          (continuous_id.smul continuous_const).tendsto 1
        rw [one_smul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [hI] with r hr using mem_closedBall_zero_iff.2
          (norm_smul_sphere_lt_one (Ioo_subset_Ico_self hr) ζ).le
    refine le_of_tendsto ((hf.continuousOn_ball _
      (sphere_subset_closedBall ζ.property)).tendsto.comp h).eNorm ?_
    filter_upwards [hI] with r hr
    exact (eNorm_le_eLpNorm_top_of_continuous (continuous_comp_smul_sphere
      hf.differentiableOn.continuousOn (Ioo_subset_Ico_self hr)) ζ).trans
      (eLpNorm_sphere_le_hardyNorm ∞ f hr)
  have hq := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm1.aestronglyMeasurable,
    one_div, ENNReal.rpow_inv_le_iff hq]
  refine le_of_tendsto (tendsto_lintegral_sphere hf.continuousOn_ball hq) ?_
  filter_upwards [hI] with r hr
  have h := ENNReal.rpow_le_rpow (eLpNorm_sphere_le_hardyNorm p f hr) hq.le
  rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun ζ : sphere
      (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f (r • (ζ : EuclideanSpace ℂ (Fin n)))) hp0 hp
      (continuous_comp_smul_sphere hf.differentiableOn.continuousOn
        (Ioo_subset_Ico_self hr)).aestronglyMeasurable,
    ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at h

/-- The Hardy norm of a dilation `z ↦ f(ρz)`, `0 ≤ ρ < 1`, is the norm of `f` on the sphere of
radius `ρ`. -/
theorem hardyNorm_dilate (hf : DifferentiableOn ℂ f (ball 0 1)) (p : ℝ≥0∞) {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) : hardyNorm p (fun z ↦ f (ρ • z)) =
      eLpNorm (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        f (ρ • (ζ : EuclideanSpace ℂ (Fin n)))) p
        (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) :=
  hardyNorm_eq_eLpNorm (diffContOnCl_dilate hf hρ) p

/-- The dilations do not increase the integrals for `ν_α`, `n ≥ 1`. -/
private theorem lintegral_dilate_le (hn : 1 ≤ n) (hf : DifferentiableOn ℂ f (ball 0 1)) {q : ℝ}
    (hq : 0 < q) (α : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    ∫⁻ z, ‖f (ρ • z)‖ₑ ^ q ∂ballWeightedVolume n α ≤
      ∫⁻ z, ‖f z‖ₑ ^ q ∂ballWeightedVolume n α := by
  classical
  set g : EuclideanSpace ℂ (Fin n) → ℝ≥0∞ := (ball 0 1).piecewise (fun z ↦ ‖f z‖ₑ ^ q) 0
  have hg : Measurable g :=
    (ENNReal.continuous_rpow_const.comp_continuousOn
      (continuous_eNorm.comp_continuousOn hf.continuousOn)).measurable_piecewise
      continuousOn_const measurableSet_ball
  have hgf (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ < 1) : g z = ‖f z‖ₑ ^ q :=
    piecewise_eq_of_mem _ _ _ (mem_ball_zero_iff.2 hz)
  have hρz (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ < 1) : ‖ρ • z‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hρ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hρ.2).trans_lt hz
  have h1 : ∫⁻ z, ‖f (ρ • z)‖ₑ ^ q ∂ballWeightedVolume n α =
      ∫⁻ z, g (ρ • z) ∂ballWeightedVolume n α :=
    lintegral_congr_ae ((ae_mem_ball_ballWeightedVolume n α).mono fun z hz ↦
      (hgf _ (hρz z (mem_ball_zero_iff.1 hz))).symm)
  have h2 : ∫⁻ z, ‖f z‖ₑ ^ q ∂ballWeightedVolume n α = ∫⁻ z, g z ∂ballWeightedVolume n α :=
    lintegral_congr_ae ((ae_mem_ball_ballWeightedVolume n α).mono fun z hz ↦
      (hgf z (mem_ball_zero_iff.1 hz)).symm)
  rw [h1, h2, lintegral_ballWeightedVolume_polar hn α hg,
    lintegral_ballWeightedVolume_polar hn α (u := fun z ↦ g (ρ • z))
      (hg.comp (measurable_const_smul ρ))]
  refine lintegral_mono_ae ((ae_ballRadiusMeasure_mem n).mono fun r hr ↦ mul_le_mul_right ?_ _)
  have hr' : r ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hr
  have hρr : ρ * r ∈ Ico (0 : ℝ) 1 :=
    ⟨mul_nonneg hρ.1 hr'.1, (mul_le_of_le_one_left hr'.1 hρ.2).trans_lt hr'.2⟩
  have h := monotoneOn_lintegral_eNorm_rpow_sphere hq hf hρr hr'
    (mul_le_of_le_one_left hr'.1 hρ.2)
  refine le_of_eq_of_le (lintegral_congr fun ζ ↦ ?_)
    (h.trans_eq (lintegral_congr fun ζ ↦ (hgf _ (norm_smul_sphere_lt_one hr' ζ)).symm))
  rw [smul_smul]
  exact hgf _ (norm_smul_sphere_lt_one hρr ζ)

/-- **The dilations do not increase the Bergman norm**: `‖f(ρ ·)‖_{p,α} ≤ ‖f‖_{p,α}` for `f`
holomorphic in the ball and `0 ≤ ρ ≤ 1`. -/
theorem bergmanNorm_dilate_le (hf : DifferentiableOn ℂ f (ball 0 1)) (p : ℝ≥0∞) (α : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    bergmanNorm p α (fun z ↦ f (ρ • z)) ≤ bergmanNorm p α f := by
  rcases le_or_gt α (-1) with hα | hα
  · simp [bergmanNorm_of_le_neg_one hα]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (bergmanNorm_congr (g := f) (fun z _ ↦ congrArg f (Subsingleton.elim _ _)) p α).le
  have hmaps : MapsTo (fun z : EuclideanSpace ℂ (Fin n) ↦ ρ • z) (ball 0 1) (ball 0 1) :=
    fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_smul, Real.norm_of_nonneg hρ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hρ.2).trans_lt hz
  have hd : ContinuousOn (fun z ↦ f (ρ • z)) (ball 0 1) :=
    hf.continuousOn.comp (continuous_const_smul ρ).continuousOn hmaps
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [bergmanNorm_exponent_zero hd]
    exact zero_le
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [bergmanNorm_top hα hd, bergmanNorm_top hα hf.continuousOn]
    exact iSup₂_le fun z hz ↦ le_biSup (fun z ↦ ‖f z‖ₑ) (hmaps hz)
  have hq := ENNReal.toReal_pos hp0 hp
  rw [← ENNReal.rpow_le_rpow_iff hq,
    bergmanNorm_rpow_eq_lintegral hp0 hp (aestronglyMeasurable_ballWeightedVolume α hd),
    bergmanNorm_rpow_eq_lintegral hp0 hp
      (aestronglyMeasurable_ballWeightedVolume α hf.continuousOn)]
  exact lintegral_dilate_le hn hf hq α hρ

end AnalysisToolkit.Ball
