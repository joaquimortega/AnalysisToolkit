/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.PoissonSzego.Kernel
public import AnalysisToolkit.Sphere.Complex.Measure
import AnalysisToolkit.Ball.Measure.Limit
import AnalysisToolkit.Ball.Expansion.Sphere

/-!
# The involutions on the sphere and the Poisson–Szegő formula

`σ` is Tau Ceti's uniform probability measure `uniformSphereMeasure` of the unit sphere of `ℂⁿ`.

## Main definitions

* `AnalysisToolkit.ballSphereInvolution a ha`: the involution `φ_a` as a map of the sphere.

## Main results

* `map_ballSphereInvolution`: the image of `σ` by `φ_a` is `P(a, ·) σ`.
* `lintegral_comp_ballSphereInvolution`, `integral_comp_ballSphereInvolution`: the change of
  variables.
* `integral_poissonSzegoKernel`: the kernel has total mass one.
* `integral_poissonSzegoKernel_smul_eq`: **the Poisson–Szegő formula**
  `h(a) = ∫ P(a, ζ) h(ζ) dσ(ζ)` for `h` continuous on the closed ball and holomorphic inside.

The change of variables is obtained from the one for the weighted volumes `ν_α` as `α ↓ -1`.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter TauCeti.Probability
open scoped ENNReal Topology

namespace AnalysisToolkit

variable {n : ℕ} {a : EuclideanSpace ℂ (Fin n)} {G : Type*} [NormedAddCommGroup G]

/-- The involution `φ_a`, `‖a‖ < 1`, as a map of the unit sphere. -/
def ballSphereInvolution (a : EuclideanSpace ℂ (Fin n)) (ha : ‖a‖ < 1)
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  ⟨ballInvolution a ζ, ballInvolution_mem_sphere ha ζ.property⟩

/-- The value of `ballSphereInvolution` in `ℂⁿ`. -/
@[simp]
theorem coe_ballSphereInvolution (ha : ‖a‖ < 1) (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (ballSphereInvolution a ha ζ : EuclideanSpace ℂ (Fin n)) = ballInvolution a ζ := rfl

/-- `φ_a` is an involution of the sphere. -/
theorem ballSphereInvolution_involutive (ha : ‖a‖ < 1) :
    Function.Involutive (ballSphereInvolution (n := n) a ha) := fun ζ ↦
  Subtype.ext (ballInvolution_ballInvolution ha (norm_eq_of_mem_sphere ζ).le)

/-- `φ_a` is continuous on the sphere. -/
theorem continuous_ballSphereInvolution (ha : ‖a‖ < 1) :
    Continuous (ballSphereInvolution (n := n) a ha) :=
  Continuous.subtype_mk ((continuousOn_ballInvolution ha).comp_continuous continuous_subtypeVal
    fun ζ ↦ sphere_subset_closedBall ζ.property) _

/-- `P(a, ·)` is continuous on the sphere. -/
theorem continuous_poissonSzegoKernel_sphere (ha : ‖a‖ < 1) :
    Continuous fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ poissonSzegoKernel a ζ :=
  (continuousOn_poissonSzegoKernel ha).comp_continuous continuous_subtypeVal
    fun ζ ↦ sphere_subset_closedBall ζ.property

/-- `(1 - ‖a‖²) / |1 - ⟨z, a⟩|²` is continuous and positive on the closed ball. -/
private theorem jacobianBase_facts (ha : ‖a‖ < 1) :
    ContinuousOn (fun z : EuclideanSpace ℂ (Fin n) ↦ (1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2)
        (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1,
        0 < (1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2 := by
  have h (z : EuclideanSpace ℂ (Fin n)) (hz : z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :
      0 < ‖1 - inner ℂ a z‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (one_sub_inner_ne_zero ha (mem_closedBall_zero_iff.1 hz))) 2
  have ht : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  exact ⟨continuousOn_const.div (by fun_prop) fun z hz ↦ (h z hz).ne',
    fun z hz ↦ div_pos ht (h z hz)⟩

/-- `∫ F g^β dν_α - ∫ F dν_α → 0` if `g` is between two positive constants and `β → 0`. -/
private theorem abs_integral_mul_rpow_sub_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {F g : X → ℝ} {B m M β : ℝ} (hm : 0 < m) (hβ : 0 ≤ β)
    (hF : AEStronglyMeasurable F μ) (hg : AEMeasurable g μ) (hFB : ∀ᵐ x ∂μ, ‖F x‖ ≤ B)
    (hgm : ∀ᵐ x ∂μ, g x ∈ Icc m M) :
    ‖(∫ x, F x * g x ^ β ∂μ) - ∫ x, F x ∂μ‖ ≤ B * (|m ^ β - 1| + |M ^ β - 1|) := by
  have hFi : Integrable F μ := Integrable.of_bound hF B hFB
  have hpow : ∀ᵐ x ∂μ, ‖g x ^ β - 1‖ ≤ |m ^ β - 1| + |M ^ β - 1| := hgm.mono fun x hx ↦ by
    have h1 := Real.rpow_le_rpow hm.le hx.1 hβ
    have h2 := Real.rpow_le_rpow (hm.le.trans hx.1) hx.2 hβ
    have h3 := neg_abs_le (m ^ β - 1)
    have h4 := le_abs_self (M ^ β - 1)
    have h5 := abs_nonneg (m ^ β - 1)
    have h6 := abs_nonneg (M ^ β - 1)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hFg : Integrable (fun x ↦ F x * (g x ^ β - 1)) μ :=
    hFi.mul_bdd ((hg.pow_const β).sub_const 1).aestronglyMeasurable hpow
  have h : (∫ x, F x * g x ^ β ∂μ) - ∫ x, F x ∂μ = ∫ x, F x * (g x ^ β - 1) ∂μ := by
    have hsum : Integrable (fun x ↦ F x * g x ^ β) μ :=
      (hFg.add hFi).congr (.of_forall fun x ↦ by
        simp only [Pi.add_apply]; ring)
    rw [← integral_sub hsum hFi]
    simp_rw [mul_sub, mul_one]
  rw [h]
  refine (norm_integral_le_of_norm_le_const (C := B * (|m ^ β - 1| + |M ^ β - 1|)) ?_).trans_eq
    (by rw [probReal_univ, mul_one])
  filter_upwards [hFB, hpow] with x h1 h2
  rw [norm_mul]
  exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

/-- The change of variables for `ν_α`, for integrals of real functions. -/
private theorem integral_comp_ballInvolution_weighted (ha : ‖a‖ < 1) {α : ℝ}
    {F : EuclideanSpace ℂ (Fin n) → ℝ} (hF : Continuous F) :
    ∫ z, F (ballInvolution a z) ∂ballWeightedVolume n α =
      ∫ z, F z * ((1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2) ^ ((n : ℝ) + 1 + α)
        ∂ballWeightedVolume n α := by
  have ht : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have : Measurable fun z : EuclideanSpace ℂ (Fin n) ↦ inner ℂ a z :=
    (innerSL ℂ a).continuous.measurable
  rw [← integral_map (measurable_ballInvolution a).aemeasurable hF.aestronglyMeasurable,
    map_ballInvolution_ballWeightedVolume ha,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only []
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (div_nonneg ht (sq_nonneg _)) _), smul_eq_mul,
    mul_comm]

/-- The mean of `F ∘ φ_a` over the sphere, for a real continuous function `F` on `ℂⁿ`. -/
private theorem integral_sphere_comp_ballInvolution (hn : 1 ≤ n) (ha : ‖a‖ < 1)
    {F : EuclideanSpace ℂ (Fin n) → ℝ} (hF : Continuous F) :
    ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, F (ballInvolution a ζ)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, F ζ * poissonSzegoKernel a ζ
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  set J : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ (1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2 with hJ
  obtain ⟨hJc, hJ0⟩ := jacobianBase_facts (n := n) ha
  have hK := isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 1
  have hne : (closedBall (0 : EuclideanSpace ℂ (Fin n)) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hJc
  obtain ⟨z₁, -, hmax⟩ := hK.exists_isMaxOn hne hJc
  set H : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ F z * J z ^ n with hH
  have hHc : ContinuousOn H (closedBall 0 1) := hF.continuousOn.mul (hJc.pow n)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hHc
  have h1 := tendsto_integral_ballWeightedVolume hn
    (hF.comp_continuousOn (continuousOn_ballInvolution ha))
  have h2 := tendsto_integral_ballWeightedVolume hn hHc
  have h3 : Tendsto (fun α : ℝ ↦ (∫ z, F (ballInvolution a z) ∂ballWeightedVolume n α) -
      ∫ z, H z ∂ballWeightedVolume n α) (𝓝[>] (-1)) (𝓝 0) := by
    have hlim : Tendsto (fun α : ℝ ↦ B * (|J z₀ ^ (α + 1) - 1| + |J z₁ ^ (α + 1) - 1|))
        (𝓝[>] (-1)) (𝓝 0) := by
      have hc (c : ℝ) (hc : 0 < c) :
          Tendsto (fun α : ℝ ↦ |c ^ (α + 1) - 1|) (𝓝[>] (-1)) (𝓝 0) := by
        have : Continuous fun α : ℝ ↦ |c ^ (α + 1) - 1| :=
          (((Real.continuous_const_rpow hc.ne').comp (continuous_add_const 1)).sub
            continuous_const).abs
        simpa using (this.tendsto (-1)).mono_left nhdsWithin_le_nhds
      have hJ1 : 0 < J z₁ := (hJ0 z₀ hz₀).trans_le (hmax hz₀)
      simpa using ((hc _ (hJ0 z₀ hz₀)).add (hc _ hJ1)).const_mul B
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with α (hα : -1 < α)
    have := isProbabilityMeasure_ballWeightedVolume n hα
    have hmem : ∀ᵐ z ∂ballWeightedVolume n α, z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      (ae_mem_ball_ballWeightedVolume n α).mono fun z hz ↦
        mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hz).le
    have hJm : AEMeasurable J (ballWeightedVolume n α) := by
      have : Measurable fun z : EuclideanSpace ℂ (Fin n) ↦ inner ℂ a z :=
        (innerSL ℂ a).continuous.measurable
      exact (by fun_prop : Measurable J).aemeasurable
    have hHm : AEStronglyMeasurable H (ballWeightedVolume n α) :=
      (hF.measurable.aemeasurable.mul (hJm.pow_const n)).aestronglyMeasurable
    have h4 := abs_integral_mul_rpow_sub_le (β := α + 1) (hJ0 z₀ hz₀) (by linarith) hHm hJm
      (hmem.mono hB) (hmem.mono fun z hz ↦ ⟨hmin hz, hmax hz⟩)
    rw [integral_comp_ballInvolution_weighted ha hF]
    refine le_of_eq_of_le (congrArg (fun t ↦ ‖t - _‖) (integral_congr_ae ?_)) h4
    refine hmem.mono fun z hz ↦ ?_
    simp only [hH]
    rw [mul_assoc, ← Real.rpow_natCast (J z), ← Real.rpow_add (hJ0 z hz)]
    congr 2
    ring
  have h5 := tendsto_nhds_unique (h1.sub h2) h3
  rw [sub_eq_zero] at h5
  refine h5.trans (integral_congr_ae (.of_forall fun ζ ↦ ?_))
  simp only [hH, hJ, poissonSzegoKernel, div_pow, ← pow_mul]

/-- **The change of variables on the sphere**: the image of `σ` by `φ_a` is `P(a, ·) σ`. -/
theorem map_ballSphereInvolution (ha : ‖a‖ < 1) :
    (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))).map (ballSphereInvolution a ha) =
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))).withDensity
        fun ζ ↦ ENNReal.ofReal (poissonSzegoKernel a ζ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (sphere (0 : EuclideanSpace ℂ (Fin 0)) 1) := by
      rw [isEmpty_coe_sort]
      exact sphere_eq_empty_of_subsingleton one_ne_zero
    exact (Measure.eq_zero_of_isEmpty _).trans (Measure.eq_zero_of_isEmpty _).symm
  set σ := uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : IsFiniteMeasure (σ.withDensity fun ζ ↦ ENNReal.ofReal (poissonSzegoKernel a ζ)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top
      (b := ENNReal.ofReal (((1 + ‖a‖) / (1 - ‖a‖)) ^ n)) ENNReal.ofReal_ne_top ?_)
    refine (lintegral_mono fun ζ ↦ ENNReal.ofReal_le_ofReal
      (poissonSzegoKernel_le ha (norm_eq_of_mem_sphere ζ).le)).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hP := continuous_poissonSzegoKernel_sphere (n := n) ha
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) isClosed_sphere f.toContinuousMap
  have hFf (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) : f ζ = F ζ :=
    (DFunLike.congr_fun hF ζ).symm
  rw [integral_map (continuous_ballSphereInvolution ha).aemeasurable
    f.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hP.measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [hFf, coe_ballSphereInvolution, smul_eq_mul,
    ENNReal.toReal_ofReal (poissonSzegoKernel_nonneg ha.le _)]
  rw [integral_sphere_comp_ballInvolution hn ha F.continuous]
  exact integral_congr_ae (.of_forall fun ζ ↦ mul_comm _ _)

/-- The image of `σ` by `φ_a` is absolutely continuous. -/
theorem map_ballSphereInvolution_absolutelyContinuous (ha : ‖a‖ < 1) :
    (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))).map (ballSphereInvolution a ha) ≪
      uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  rw [map_ballSphereInvolution ha]
  exact withDensity_absolutelyContinuous _ _

/-- `∫ f(φ_a ζ) dσ = ∫ P(a, ζ) f(ζ) dσ` for nonnegative `f`. -/
theorem lintegral_comp_ballSphereInvolution (ha : ‖a‖ < 1)
    {f : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ≥0∞}
    (hf : AEMeasurable f (uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) :
    ∫⁻ ζ, f (ballSphereInvolution a ha ζ) ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ENNReal.ofReal (poissonSzegoKernel a ζ) * f ζ
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  rw [← lintegral_map' (hf.mono_ac (map_ballSphereInvolution_absolutelyContinuous ha))
    (continuous_ballSphereInvolution ha).aemeasurable, map_ballSphereInvolution ha]
  exact lintegral_withDensity_eq_lintegral_mul₀
    (continuous_poissonSzegoKernel_sphere ha).measurable.ennreal_ofReal.aemeasurable hf

/-- `∫ f(φ_a ζ) dσ = ∫ P(a, ζ) f(ζ) dσ` for a vector valued function. -/
theorem integral_comp_ballSphereInvolution [NormedSpace ℝ G] (ha : ‖a‖ < 1)
    {f : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → G}
    (hf : AEStronglyMeasurable f (uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) :
    ∫ ζ, f (ballSphereInvolution a ha ζ) ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, poissonSzegoKernel a ζ • f ζ
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  rw [← integral_map (μ := uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))
      (continuous_ballSphereInvolution ha).aemeasurable
      (hf.mono_ac (map_ballSphereInvolution_absolutelyContinuous ha)),
    map_ballSphereInvolution ha,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_poissonSzegoKernel_sphere ha).measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (poissonSzegoKernel_nonneg ha.le _)]

/-- `∫ P(a, ζ) dσ(ζ) = 1`, `n ≥ 1`. -/
theorem integral_poissonSzegoKernel (hn : 1 ≤ n) (ha : ‖a‖ < 1) :
    ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, poissonSzegoKernel a ζ
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := integral_comp_ballSphereInvolution (G := ℝ) ha
    (f := fun _ ↦ 1) aestronglyMeasurable_const
  simpa using h.symm

/-- `P(a, ·) f` is integrable on the sphere if `f` is. -/
theorem integrable_poissonSzegoKernel_smul [NormedSpace ℝ G] (ha : ‖a‖ < 1)
    {f : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → G}
    (hf : Integrable f (uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) :
    Integrable (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ poissonSzegoKernel a ζ • f ζ)
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) :=
  hf.bdd_smul (((1 + ‖a‖) / (1 - ‖a‖)) ^ n)
    (continuous_poissonSzegoKernel_sphere ha).aestronglyMeasurable
    (.of_forall fun ζ ↦ by
      rw [Real.norm_of_nonneg (poissonSzegoKernel_nonneg ha.le _)]
      exact poissonSzegoKernel_le ha (norm_eq_of_mem_sphere ζ).le)

/-- **The Poisson–Szegő formula.** For `h` continuous on the closed ball of `ℂⁿ`, `n ≥ 1`, and
holomorphic inside, and `a` in the ball, `∫ P(a, ζ) h(ζ) dσ(ζ) = h(a)`. -/
theorem integral_poissonSzegoKernel_smul_eq [NormedSpace ℂ G] [CompleteSpace G] (hn : 1 ≤ n)
    {h : EuclideanSpace ℂ (Fin n) → G} (hh : DiffContOnCl ℂ h (ball 0 1)) (ha : ‖a‖ < 1) :
    ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, poissonSzegoKernel a ζ • h ζ
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = h a := by
  have hc := hh.continuousOn_ball
  have h1 := integral_sphere_eq_apply_zero hn (h := fun z ↦ h (ballInvolution a z))
    ⟨DifferentiableOn.comp_ballInvolution hh.differentiableOn ha,
      (hc.comp (continuousOn_ballInvolution ha)
        (mapsTo_ballInvolution_closedBall ha)).mono closure_ball_subset_closedBall⟩
  rw [ballInvolution_zero_right] at h1
  rw [← h1]
  exact (integral_comp_ballSphereInvolution ha (G := G)
    (f := fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ h ζ)
    (hc.comp_continuous continuous_subtypeVal
      fun ζ ↦ sphere_subset_closedBall ζ.property).aestronglyMeasurable).symm

end AnalysisToolkit
