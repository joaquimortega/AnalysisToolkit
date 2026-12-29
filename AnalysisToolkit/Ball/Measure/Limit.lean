/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.Measure.Weighted

/-!
# The surface measure as a limit of the weighted volumes

## Main results

* `tendsto_integral_ballWeightedVolume`: as `α ↓ -1` the weighted probability measures `ν_α` of the
  ball of `ℂⁿ`, `n ≥ 1`, tend to the uniform probability measure `σ` of the sphere: `∫ f dν_α` tends
  to `∫ f dσ` for every `f` continuous on the closed ball.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

public section

open MeasureTheory Metric Set Filter TauCeti.Probability
open scoped ENNReal Topology

namespace AnalysisToolkit

variable {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The density of `ν_α` in polar coordinates has integral one. -/
private theorem integral_radius_weight (hn : 1 ≤ n) {α : ℝ} (hα : -1 < α) :
    ∫ r, ballWeightConst n α * (1 - r ^ 2) ^ α ∂ballRadiusMeasure n = 1 := by
  have := isProbabilityMeasure_ballWeightedVolume n hα
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h0 : ∀ᵐ r ∂ballRadiusMeasure n, 0 ≤ ballWeightConst n α * (1 - r ^ 2) ^ α :=
    (ae_ballRadiusMeasure_mem n).mono fun r hr ↦
      mul_nonneg (ballWeightConst_pos n hα).le
        (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _)
  have h : ∫⁻ r, ENNReal.ofReal (ballWeightConst n α * (1 - r ^ 2) ^ α) ∂ballRadiusMeasure n
      = 1 := by
    rw [← measure_univ (μ := ballWeightedVolume n α), ballWeightedVolume,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_ballRadiusMeasure, lintegral_ballVolume hn (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have h1 (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
        ‖r • (ζ : EuclideanSpace ℂ (Fin n))‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg hr.1.le]
    simp only [h1, lintegral_const, measure_univ, mul_one]
  rw [integral_eq_lintegral_of_nonneg_ae h0
    (by fun_prop : Measurable _).aestronglyMeasurable, h, ENNReal.toReal_one]

/-- A weighted mean against the densities of `ν_α` of a function on `[0, 1]` is close to its value
at `1`. -/
private theorem norm_integral_radius_weight_sub_le (hn : 1 ≤ n) {α : ℝ} (hα : -1 < α)
    (hα0 : α ≤ 0) {g : ℝ → G} [CompleteSpace G] (hg : ContinuousOn g (Icc 0 1)) {R η M : ℝ}
    (hR : R ∈ Ioo (0 : ℝ) 1) (hM : ∀ r ∈ Icc (0 : ℝ) 1, ‖g r‖ ≤ M)
    (hnear : ∀ r ∈ Ioo R 1, ‖g r - g 1‖ ≤ η) :
    ‖(∫ r, (ballWeightConst n α * (1 - r ^ 2) ^ α) • g r ∂ballRadiusMeasure n) - g 1‖ ≤
      η + 2 * M * (ballWeightConst n α * (1 - R ^ 2)⁻¹) := by
  have := isProbabilityMeasure_ballRadiusMeasure hn
  set w : ℝ → ℝ := fun r ↦ ballWeightConst n α * (1 - r ^ 2) ^ α
  have hwint : Integrable w (ballRadiusMeasure n) :=
    Integrable.of_integral_ne_zero (by rw [integral_radius_weight hn hα]; exact one_ne_zero)
  have hc := (ballWeightConst_pos n hα).le
  have hR2 : 0 < 1 - R ^ 2 := by nlinarith [hR.1, hR.2]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hη : 0 ≤ η := by
    obtain ⟨r, hr⟩ := exists_between hR.2
    exact (norm_nonneg _).trans (hnear r hr)
  set K : ℝ := 2 * M * (ballWeightConst n α * (1 - R ^ 2)⁻¹) with hK
  have hK0 : 0 ≤ K := by positivity
  have hmem := ae_ballRadiusMeasure_mem n
  have hgm : AEStronglyMeasurable g (ballRadiusMeasure n) :=
    ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hwg : Integrable (fun r ↦ w r • g r) (ballRadiusMeasure n) :=
    hwint.smul_bdd M hgm (hmem.mono fun r hr ↦ hM r (Ioo_subset_Icc_self hr))
  have h1 : (∫ r, w r • g r ∂ballRadiusMeasure n) - g 1 =
      ∫ r, w r • (g r - g 1) ∂ballRadiusMeasure n := by
    simp_rw [smul_sub]
    rw [integral_sub hwg (hwint.smul_const _), integral_smul_const,
      integral_radius_weight hn hα, one_smul]
  have h2 : ∀ᵐ r ∂ballRadiusMeasure n, ‖w r • (g r - g 1)‖ ≤ η * w r + K := by
    refine hmem.mono fun r hr ↦ ?_
    have hw0 : 0 ≤ w r := mul_nonneg hc (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _)
    rw [norm_smul, Real.norm_of_nonneg hw0]
    rcases lt_or_ge R r with h | h
    · have := mul_le_mul_of_nonneg_left (hnear r ⟨h, hr.2⟩) hw0
      linarith
    have h3 : (1 - r ^ 2) ^ α ≤ (1 - R ^ 2)⁻¹ := by
      refine (Real.rpow_le_rpow_of_nonpos hR2 (by nlinarith [hr.1]) hα0).trans ?_
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hR2 (by nlinarith [hR.1]) hα.le
    have h4 : ‖g r - g 1‖ ≤ 2 * M := (norm_sub_le _ _).trans (by
      linarith [hM r (Ioo_subset_Icc_self hr), hM 1 (by simp)])
    have h5 : w r * ‖g r - g 1‖ ≤ K := by
      rw [hK, mul_comm (2 * M)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h3 hc) h4 (norm_nonneg _)
        (mul_nonneg hc (inv_nonneg.2 hR2.le))
    linarith [mul_nonneg hη hw0]
  have h3 : Integrable (fun r ↦ η * w r + K) (ballRadiusMeasure n) :=
    (hwint.const_mul η).add (integrable_const K)
  rw [h1]
  refine (norm_integral_le_of_norm_le h3 h2).trans_eq ?_
  rw [integral_add (hwint.const_mul η) (integrable_const K), integral_const_mul,
    integral_radius_weight hn hα, mul_one, integral_const, probReal_univ, one_smul]

/-- **The surface measure as a limit.** For `f` continuous on the closed ball of `ℂⁿ`, `n ≥ 1`,
`∫ f dν_α → ∫ f dσ` as `α ↓ -1`. -/
theorem tendsto_integral_ballWeightedVolume (hn : 1 ≤ n)
    {f : EuclideanSpace ℂ (Fin n) → G} (hf : ContinuousOn f (closedBall 0 1)) :
    Tendsto (fun α ↦ ∫ z, f z ∂ballWeightedVolume n α) (𝓝[>] (-1))
      (𝓝 (∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, f ζ
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) := by
  by_cases hG : CompleteSpace G
  swap
  · simp only [integral_of_not_completeSpace hG]
    exact tendsto_const_nhds
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set σ := uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
  set g : ℝ → G := fun r ↦ ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
    f (r • (ζ : EuclideanSpace ℂ (Fin n))) ∂σ with hg
  have hg1 : g 1 = ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, f ζ ∂σ := by
    simp only [hg, one_smul]
  have hgc : ContinuousOn g (Icc 0 1) := by
    refine continuousOn_integral_of_compact_support isCompact_univ ?_
      fun _ ζ _ h ↦ absurd (mem_univ ζ) h
    refine hf.comp (by fun_prop : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      p.1 • (p.2 : EuclideanSpace ℂ (Fin n))).continuousOn fun p hp ↦ ?_
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hp.1.1,
      norm_eq_of_mem_sphere, mul_one]
    exact hp.1.2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  rw [← hg1]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1
    (hgc 1 (by simp)) (ε / 2) (half_pos hε)
  set R : ℝ := max (1 / 2) (1 - δ)
  have hR : R ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith)⟩
  have hlim : Tendsto (fun α ↦ 2 * M * (ballWeightConst n α * (1 - R ^ 2)⁻¹)) (𝓝[>] (-1))
      (𝓝 0) := by
    simpa using ((tendsto_ballWeightConst hn).mul_const (1 - R ^ 2)⁻¹).const_mul (2 * M)
  filter_upwards [hlim.eventually_lt_const (half_pos hε), Ioo_mem_nhdsGT (show (-1 : ℝ) < 0 by
    norm_num)] with α h1 hα
  have h2 := norm_integral_radius_weight_sub_le (n := n) hn hα.1 hα.2.le hgc (η := ε / 2) hR hM
    fun r hr ↦ by
      rw [← dist_eq_norm]
      have hr0 : r ∈ Icc (0 : ℝ) 1 := ⟨(hR.1.trans hr.1).le, hr.2.le⟩
      refine (hδ' hr0 ?_).le
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hr.2)]
      have := (le_max_right (1 / 2) (1 - δ)).trans_lt hr.1
      linarith
  have hfi : Integrable f (ballWeightedVolume n α) := by
    obtain ⟨M', hM'⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 1).exists_bound_of_continuousOn hf
    have h := (integrable_ballVolume_of_continuousOn hf).aestronglyMeasurable
    exact Integrable.of_bound (h.mono_ac (withDensity_absolutelyContinuous _ _)) M'
      ((ae_mem_ball_ballWeightedVolume n α).mono
        fun z hz ↦ hM' z (mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hz).le))
  rw [dist_eq_norm, integral_ballWeightedVolume_polar hn α hfi]
  linarith

end AnalysisToolkit
