/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Complex.JensenFormula
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.Circle.Average
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Local estimates for holomorphic functions

Unweighted estimates on circles and discs for a holomorphic function `g` with values in a complex
normed space.

## Main results

* `AnalysisToolkit.norm_rpow_le_circleAverage`,
  `AnalysisToolkit.ofReal_two_pi_mul_norm_rpow_le_lintegral_circle`: `‖g a‖ ^ p` is at most the
  mean of `‖g‖ ^ p` over a circle about `a`, for every `p ≥ 0`.
* `AnalysisToolkit.ofReal_mul_norm_rpow_le_lintegral_ball`,
  `AnalysisToolkit.enorm_mul_rpow_volume_le_eLpNorm_ball`: the same over a disc, with lower
  integrals and with `eLpNorm`.
* `AnalysisToolkit.norm_deriv_rpow_le`: `‖g' z‖ ^ p` on the half disc is controlled by the integral
  of `‖g‖ ^ p` over the disc.
* `AnalysisToolkit.setIntegral_ball_eq_of_diffContOnCl`,
  `AnalysisToolkit.setIntegral_ball_re_eq`: the mean value property over a disc.
* `AnalysisToolkit.norm_sub_le_of_norm_le_closedBall`: a Lipschitz estimate from a sup bound on a
  larger disc.

The sub-mean-value inequalities are those of `TauCeti.Analysis.Complex.JensenFormula` for
`f : ℂ → ℂ`, extended to vector values (by Hahn–Banach) and to the weakest regularity.

**Provenance.** `Foundations/LocalEstimates.lean` of MR1949832 and MR1682065, and private lemmas of
`BeurlingDensity/LocalEstimates.lean` (MR1655834) and `SamplingMeasures/LocalEstimates.lean`
(MR1676043); same author, Apache-2.0. Generalized from `ℂ`-valued functions and `p ∈ {1, 2}` to
normed space values and real exponents, with new proofs of the sub-mean-value inequalities.
-/

public section

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℂ → E} {a : ℂ} {p r s : ℝ}

/-! ### Sub-mean-value inequalities -/

/-- The sub-mean-value inequality on circles for scalar functions, assuming only holomorphy inside
the disc and continuity up to the boundary. -/
private theorem norm_rpow_le_circleAverage_scalar {G : ℂ → ℂ} (hG : DiffContOnCl ℂ G (ball a |s|))
    (hp : 0 ≤ p) : ‖G a‖ ^ p ≤ Real.circleAverage (fun z ↦ ‖G z‖ ^ p) a s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have hcont : ContinuousOn G (closedBall a |s|) :=
    closure_ball a (abs_ne_zero.2 hs) ▸ hG.continuousOn
  -- The circle averages of radius `t * s` depend continuously on `t ∈ [0, 1]`.
  obtain ⟨τ, hτ, hτ01, hτid⟩ : ∃ τ : ℝ → ℝ, Continuous τ ∧ (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, τ t = t :=
    ⟨fun t ↦ max 0 (min t 1), by fun_prop,
      fun t ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩,
      fun t ht ↦ by simp [ht.1, ht.2]⟩
  set φ : ℝ → ℝ := fun t ↦ Real.circleAverage (fun z ↦ ‖G z‖ ^ p) a (τ t * s)
  have hmem (q : ℝ × ℝ) : circleMap a (τ q.1 * s) q.2 ∈ closedBall a |s| := by
    rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_mul,
      abs_of_nonneg (hτ01 q.1).1]
    exact mul_le_of_le_one_left (abs_nonneg s) (hτ01 q.1).2
  have hφ : Continuous φ := by
    have hc : Continuous fun q : ℝ × ℝ ↦ circleMap a (τ q.1 * s) q.2 := by
      unfold circleMap
      fun_prop
    have h : Continuous fun q : ℝ × ℝ ↦ ‖G (circleMap a (τ q.1 * s) q.2)‖ ^ p :=
      (hcont.comp_continuous hc hmem).norm.rpow_const fun _ ↦ Or.inr hp
    have hI : Continuous fun t ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, ‖G (circleMap a (τ t * s) θ)‖ ^ p :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun t θ ↦ ‖G (circleMap a (τ t * s) θ)‖ ^ p) h 0 (2 * Real.pi)
    exact (continuous_const (y := (2 * Real.pi)⁻¹)).mul hI
  have hle : ∀ t ∈ Ioo (0 : ℝ) 1, ‖G a‖ ^ p ≤ φ t := by
    intro t ht
    set h : ℂ → ℂ := fun z ↦ G (a + t * (z - a))
    have hh : AnalyticOnNhd ℂ h (closedBall a |s|) := by
      intro z hz
      have hz' : a + t * (z - a) ∈ ball a |s| := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
          Real.norm_of_nonneg ht.1.le]
        rw [mem_closedBall, dist_eq_norm] at hz
        nlinarith [ht.1, ht.2, abs_pos.2 hs]
      exact (hG.differentiableOn.analyticOnNhd isOpen_ball _ hz').comp
        (f := fun w ↦ a + t * (w - a)) (by fun_prop)
    have hcirc : Real.circleAverage (fun z ↦ ‖h z‖ ^ p) a s = φ t := by
      have e (θ : ℝ) : a + t * (circleMap a s θ - a) = circleMap a (t * s) θ := by
        simp only [circleMap, ofReal_mul]; ring
      simp only [φ, hτid t (Ioo_subset_Icc_self ht), Real.circleAverage_def, h, e]
    simpa [h, hcirc] using hh.norm_rpow_le_circleAverage hp
  have h1 : φ 1 = Real.circleAverage (fun z ↦ ‖G z‖ ^ p) a s := by
    simp [φ, hτid 1 (right_mem_Icc.2 zero_le_one)]
  rw [← h1]
  refine ge_of_tendsto (hφ.continuousWithinAt (s := Iio 1) (x := 1)) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht using hle t ht

/-- **Sub-mean-value inequality on circles.** For `g` holomorphic in a disc and continuous up to its
boundary, and `0 ≤ p`, the value `‖g a‖ ^ p` is at most the average of `‖g‖ ^ p` over the circle. -/
theorem norm_rpow_le_circleAverage (hg : DiffContOnCl ℂ g (ball a |s|)) (hp : 0 ≤ p) :
    ‖g a‖ ^ p ≤ Real.circleAverage (fun z ↦ ‖g z‖ ^ p) a s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have hsub : sphere a |s| ⊆ closure (ball a |s|) :=
    closure_ball a (abs_ne_zero.2 hs) ▸ sphere_subset_closedBall
  obtain ⟨ℓ, hℓ, hℓa⟩ := exists_dual_vector'' ℂ (g a)
  have hG : DiffContOnCl ℂ (ℓ ∘ g) (ball a |s|) := ℓ.differentiable.comp_diffContOnCl hg
  have h := norm_rpow_le_circleAverage_scalar hG hp
  simp only [Function.comp_apply, hℓa, RCLike.norm_ofReal, abs_norm] at h
  refine h.trans (Real.circleAverage_mono ?_ ?_ fun z _ ↦ ?_)
  · exact ((hG.continuousOn.mono hsub).norm.rpow_const fun _ _ ↦ Or.inr hp).circleIntegrable'
  · exact ((hg.continuousOn.mono hsub).norm.rpow_const fun _ _ ↦ Or.inr hp).circleIntegrable'
  · exact Real.rpow_le_rpow (norm_nonneg _)
      ((ℓ.le_of_opNorm_le hℓ (g z)).trans_eq (one_mul _)) hp

/-- The sub-mean-value inequality on circles for `‖g‖ ^ p`, with a lower integral in the angle. -/
theorem ofReal_two_pi_mul_norm_rpow_le_lintegral_circle (hg : DiffContOnCl ℂ g (ball a |s|))
    (hp : 0 ≤ p) :
    ENNReal.ofReal (2 * Real.pi * ‖g a‖ ^ p) ≤
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖g (circleMap a s θ)‖ ^ p) := by
  have hcont : Continuous fun θ ↦ ‖g (circleMap a s θ)‖ ^ p := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp only [circleMap_zero_radius, Function.const_apply]
      exact continuous_const
    refine (hg.continuousOn.comp_continuous (continuous_circleMap a s) fun θ ↦ ?_).norm.rpow_const
      fun _ ↦ Or.inr hp
    rw [closure_ball a (abs_ne_zero.2 hs)]
    exact sphere_subset_closedBall (circleMap_mem_sphere' a s θ)
  have hint : IntegrableOn (fun θ ↦ ‖g (circleMap a s θ)‖ ^ p) (Ioc 0 (2 * Real.pi)) :=
    hcont.integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun θ ↦ by positivity),
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := mul_le_mul_of_nonneg_left (norm_rpow_le_circleAverage hg hp) Real.two_pi_pos.le
  rwa [Real.circleAverage_def, smul_eq_mul, mul_inv_cancel_left₀ Real.two_pi_pos.ne'] at h

/-- The sub-mean-value inequality on circles for `‖g‖ ^ 2`, with a lower integral in the angle. -/
theorem ofReal_two_pi_mul_norm_sq_le_lintegral_circle (hg : DiffContOnCl ℂ g (ball a |s|)) :
    ENNReal.ofReal (2 * Real.pi * ‖g a‖ ^ 2) ≤
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖g (circleMap a s θ)‖ ^ 2) := by
  simpa only [Real.rpow_two] using
    ofReal_two_pi_mul_norm_rpow_le_lintegral_circle hg zero_le_two

/-- The sub-mean-value inequality on a disc whose closure lies in the domain of holomorphy. -/
private theorem pi_mul_sq_mul_norm_rpow_le_setIntegral (hg : DifferentiableOn ℂ g (ball a r))
    (hs : 0 < s) (hsr : s < r) (hp : 0 ≤ p) :
    Real.pi * s ^ 2 * ‖g a‖ ^ p ≤ ∫ z in ball a s, ‖g z‖ ^ p := by
  obtain ⟨ℓ, hℓ, hℓa⟩ := exists_dual_vector'' ℂ (g a)
  have hsub : closedBall a s ⊆ ball a r := closedBall_subset_ball hsr
  have hG : DifferentiableOn ℂ (ℓ ∘ g) (ball a r) := ℓ.differentiable.comp_differentiableOn hg
  have h := ((hG.analyticOnNhd isOpen_ball).mono hsub).norm_rpow_le_setAverage_ball hs hp
  have hvol : volume.real (ball a s) = Real.pi * s ^ 2 := by
    simp [measureReal_def, Complex.volume_ball, hs.le, mul_comm]
  simp only [Function.comp_apply, hℓa, RCLike.norm_ofReal, abs_norm] at h
  rw [setAverage_eq, smul_eq_mul, hvol, le_inv_mul_iff₀ (by positivity)] at h
  have hcont : ContinuousOn g (closedBall a s) := hg.continuousOn.mono hsub
  have hcontℓ : ContinuousOn (ℓ ∘ g) (closedBall a s) := hG.continuousOn.mono hsub
  have hintℓ : IntegrableOn (fun z ↦ ‖ℓ (g z)‖ ^ p) (ball a s) :=
    ((hcontℓ.norm.rpow_const fun _ _ ↦ Or.inr hp).integrableOn_compact
      (isCompact_closedBall a s)).mono_set ball_subset_closedBall
  have hint : IntegrableOn (fun z ↦ ‖g z‖ ^ p) (ball a s) :=
    ((hcont.norm.rpow_const fun _ _ ↦ Or.inr hp).integrableOn_compact
      (isCompact_closedBall a s)).mono_set ball_subset_closedBall
  refine h.trans (setIntegral_mono hintℓ hint fun z ↦ ?_)
  exact Real.rpow_le_rpow (norm_nonneg _)
    ((ℓ.le_of_opNorm_le hℓ (g z)).trans_eq (one_mul _)) hp

/-- **Sub-mean-value inequality on discs.** For `g` holomorphic in `ball a r` and `0 ≤ p`,
`π r² ‖g a‖ ^ p ≤ ∫_{ball a r} ‖g‖ ^ p`, as a lower integral. -/
theorem ofReal_mul_norm_rpow_le_lintegral_ball (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball a r)) (hp : 0 ≤ p) :
    ENNReal.ofReal (Real.pi * r ^ 2 * ‖g a‖ ^ p) ≤
      ∫⁻ z in ball a r, ENNReal.ofReal (‖g z‖ ^ p) := by
  have hlim : Tendsto (fun s ↦ ENNReal.ofReal (Real.pi * s ^ 2 * ‖g a‖ ^ p)) (𝓝[<] r)
      (𝓝 (ENNReal.ofReal (Real.pi * r ^ 2 * ‖g a‖ ^ p))) := by
    refine (Continuous.tendsto ?_ r).mono_left nhdsWithin_le_nhds
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with s hs
  have hint : IntegrableOn (fun z ↦ ‖g z‖ ^ p) (ball a s) :=
    (((hg.continuousOn.mono (closedBall_subset_ball hs.2)).norm.rpow_const
      fun _ _ ↦ Or.inr hp).integrableOn_compact (isCompact_closedBall a s)).mono_set
      ball_subset_closedBall
  refine (ENNReal.ofReal_le_ofReal
    (pi_mul_sq_mul_norm_rpow_le_setIntegral hg hs.1 hs.2 hp)).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun z ↦ by positivity)]
  exact lintegral_mono_set (ball_subset_ball hs.2.le)

/-- `π r² ‖g a‖² ≤ ∫_{ball a r} ‖g‖²` for `g` holomorphic in `ball a r`, as a lower integral. -/
theorem ofReal_mul_norm_sq_le_lintegral_ball (hr : 0 < r) (hg : DifferentiableOn ℂ g (ball a r)) :
    ENNReal.ofReal (Real.pi * r ^ 2 * ‖g a‖ ^ 2) ≤
      ∫⁻ z in ball a r, ENNReal.ofReal (‖g z‖ ^ 2) := by
  simpa only [Real.rpow_two] using ofReal_mul_norm_rpow_le_lintegral_ball hr hg zero_le_two

/-- The sub-mean-value inequality on discs in terms of `eLpNorm`, for a finite exponent `q ≠ 0`
(including `q < 1`): `‖g a‖ |ball a r| ^ (1 / q) ≤ ‖g‖_{L^q(ball a r)}`. -/
theorem enorm_mul_rpow_volume_le_eLpNorm_ball {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞) (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball a r)) :
    ‖g a‖ₑ * volume (ball a r) ^ (1 / q.toReal) ≤ eLpNorm g q (volume.restrict (ball a r)) := by
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hmeas : AEStronglyMeasurable g (volume.restrict (ball a r)) :=
    hg.continuousOn.aestronglyMeasurable measurableSet_ball
  have hvol : volume (ball a r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr.le, mul_comm,
      ENNReal.ofReal_mul Real.pi_pos.le, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have he (x : E) : ‖x‖ₑ ^ q.toReal = ENNReal.ofReal (‖x‖ ^ q.toReal) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq'.le]
  have h : ‖g a‖ₑ ^ q.toReal * volume (ball a r) ≤ ∫⁻ z in ball a r, ‖g z‖ₑ ^ q.toReal := by
    simp only [he, hvol]
    rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    exact ofReal_mul_norm_rpow_le_lintegral_ball hr hg hq'.le
  rw [eLpNorm_eq_eLpNorm' hq0 hq hmeas, eLpNorm'_eq_lintegral_eNorm]
  have h' := ENNReal.rpow_le_rpow h (one_div_nonneg.2 hq'.le)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq'.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq'.ne', ENNReal.rpow_one] at h'

/-- A form of the sub-mean-value inequality with a constant that does not depend on the exponent
`q ∈ [1, ∞)`. -/
theorem enorm_le_max_mul_eLpNorm_ball {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : q ≠ ∞) (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball a r)) :
    ‖g a‖ₑ ≤
      ENNReal.ofReal (max 1 (Real.pi * r ^ 2)⁻¹) * eLpNorm g q (volume.restrict (ball a r)) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  set A := Real.pi * r ^ 2
  have hA : 0 < A := by positivity
  have hq' : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq hq1
  have hvol : volume (ball a r) = ENNReal.ofReal A := by
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr.le, mul_comm,
      ENNReal.ofReal_mul Real.pi_pos.le, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have h := enorm_mul_rpow_volume_le_eLpNorm_ball hq0 hq hr hg
  rw [hvol, ENNReal.ofReal_rpow_of_pos hA] at h
  have hC : 1 ≤ max 1 A⁻¹ * A ^ (1 / q.toReal) := by
    rcases le_or_gt 1 A with h1 | h1
    · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _)
        (Real.one_le_rpow h1 (by positivity))
    · have : A ≤ A ^ (1 / q.toReal) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hA h1.le
          (div_le_one_of_le₀ hq' (by positivity))
      calc (1 : ℝ) = A⁻¹ * A := (inv_mul_cancel₀ hA.ne').symm
        _ ≤ max 1 A⁻¹ * A ^ (1 / q.toReal) :=
          mul_le_mul (le_max_right _ _) this hA.le (by positivity)
  calc ‖g a‖ₑ ≤ ‖g a‖ₑ * ENNReal.ofReal (max 1 A⁻¹ * A ^ (1 / q.toReal)) :=
        le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 hC)
    _ = ENNReal.ofReal (max 1 A⁻¹) * (‖g a‖ₑ * ENNReal.ofReal (A ^ (1 / q.toReal))) := by
        rw [ENNReal.ofReal_mul (by positivity), mul_left_comm]
    _ ≤ _ := by gcongr

/-! ### Estimates for the derivative -/

/-- **Estimate of the derivative by an `L^p` norm**, `p > 0`: on the half disc, `‖g' z‖ ^ p` is at
most `(4 / R) ^ p * 16 / (π R²)` times `∫_{ball a R} ‖g‖ ^ p`. -/
theorem norm_deriv_rpow_le {z : ℂ} {R : ℝ} (hR : 0 < R) (hg : DifferentiableOn ℂ g (ball a R))
    (hp : 0 < p) (hz : z ∈ ball a (R / 2)) :
    ENNReal.ofReal (‖deriv g z‖ ^ p) ≤
      ENNReal.ofReal ((4 / R) ^ p * (16 / (Real.pi * R ^ 2))) *
        ∫⁻ w in ball a R, ENNReal.ofReal (‖g w‖ ^ p) := by
  set I := ∫⁻ w in ball a R, ENNReal.ofReal (‖g w‖ ^ p)
  by_cases hI : I = ∞
  · rw [hI, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; exact le_top
  rw [mem_ball] at hz
  have hball : ∀ w ∈ sphere z (R / 4), ball w (R / 4) ⊆ ball a R := by
    intro w hw u hu
    rw [mem_sphere] at hw; rw [mem_ball] at hu ⊢
    linarith [dist_triangle u w a, dist_triangle w z a]
  have hcl : closedBall z (R / 4) ⊆ ball a R := by
    intro u hu
    rw [mem_closedBall] at hu; rw [mem_ball]
    linarith [dist_triangle u z a]
  set M := 16 * I.toReal / (Real.pi * R ^ 2)
  have hpt : ∀ w ∈ sphere z (R / 4), ‖g w‖ ≤ M ^ p⁻¹ := by
    intro w hw
    have h1 := ofReal_mul_norm_rpow_le_lintegral_ball (r := R / 4) (by positivity)
      (hg.mono (hball w hw)) hp.le
    have h2 : Real.pi * (R / 4) ^ 2 * ‖g w‖ ^ p ≤ I.toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hI).1 (h1.trans (lintegral_mono_set (hball w hw)))
    rw [Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity) hp,
      le_div_iff₀ (by positivity)]
    linarith
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    (hg.diffContOnCl_ball hcl) hpt
  have hpow : ‖deriv g z‖ ^ p ≤ (4 / R) ^ p * (16 / (Real.pi * R ^ 2)) * I.toReal := by
    refine (Real.rpow_le_rpow (norm_nonneg _) hC hp.le).trans_eq ?_
    rw [show M ^ p⁻¹ / (R / 4) = 4 / R * M ^ p⁻¹ by field_simp,
      Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow (by positivity) hp.ne']
    ring
  calc ENNReal.ofReal (‖deriv g z‖ ^ p)
      ≤ ENNReal.ofReal ((4 / R) ^ p * (16 / (Real.pi * R ^ 2)) * I.toReal) :=
        ENNReal.ofReal_le_ofReal hpow
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hI]

/-- **Estimate of the derivative by the `L²` norm** on the half disc. -/
theorem norm_deriv_sq_le {z : ℂ} {R : ℝ} (hR : 0 < R) (hg : DifferentiableOn ℂ g (ball a R))
    (hz : z ∈ ball a (R / 2)) :
    ENNReal.ofReal (‖deriv g z‖ ^ 2) ≤
      ENNReal.ofReal (256 / (Real.pi * R ^ 4)) *
        ∫⁻ w in ball a R, ENNReal.ofReal (‖g w‖ ^ 2) := by
  have h := norm_deriv_rpow_le hR hg zero_lt_two hz
  simp only [Real.rpow_two] at h
  rwa [show (4 / R) ^ 2 * (16 / (Real.pi * R ^ 2)) = 256 / (Real.pi * R ^ 4) by
    field_simp; ring] at h

/-! ### The mean value property over a disc -/

/-- **Mean value property over a disc** for a holomorphic function with values in a complex Banach
space: `∫_{ball a r} g = π r² • g a`. -/
theorem setIntegral_ball_eq_of_diffContOnCl [CompleteSpace E] (hr : 0 ≤ r)
    (hg : DiffContOnCl ℂ g (ball a r)) :
    ∫ z in ball a r, g z = (Real.pi * r ^ 2) • g a := by
  rcases hr.eq_or_lt with rfl | hr'
  · simp
  have hcont : ContinuousOn g (closedBall a r) := closure_ball a hr'.ne' ▸ hg.continuousOn
  have hset : closedBall a r = {z : ℂ | 0 ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ r} := by
    ext z
    simp [dist_eq_norm]
  have hint := hcont.integrableOn_compact (μ := volume) (isCompact_closedBall a r)
  rw [← setIntegral_congr_set (volume.addHaar_closedBall_ae_eq_ball a r), hset]
  rw [hset] at hint
  rw [TauCeti.integral_annulus_eq_integral_circleMap le_rfl hr hint]
  have hmv : ∀ t ∈ uIcc 0 r, t • ∫ θ in -Real.pi..Real.pi, g (circleMap a t θ) =
      (2 * Real.pi * t) • g a := by
    intro t ht
    rw [uIcc_of_le hr] at ht
    have hsub : ball a |t| ⊆ ball a r := by
      rw [abs_of_nonneg ht.1]; exact ball_subset_ball ht.2
    have h := (hg.mono hsub).circleAverage
    rw [TauCeti.circleAverage_eq_integral_neg_pi_pi,
      inv_smul_eq_iff₀ Real.two_pi_pos.ne'] at h
    rw [h, smul_smul, mul_comm t]
  rw [intervalIntegral.integral_congr hmv, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_const_mul, integral_id]
  congr 1
  ring

/-- **Mean value property over a disc** for the real part of a holomorphic function. -/
theorem setIntegral_ball_re_eq {G : ℂ → ℂ} (hr : 0 ≤ r) (hG : DiffContOnCl ℂ G (ball a r)) :
    ∫ z in ball a r, (G z).re = Real.pi * r ^ 2 * (G a).re := by
  rcases hr.eq_or_lt with rfl | hr'
  · simp
  have hint : IntegrableOn G (ball a r) :=
    ((closure_ball a hr'.ne' ▸ hG.continuousOn).integrableOn_compact
      (isCompact_closedBall a r)).mono_set ball_subset_closedBall
  have h := reCLM.integral_comp_comm hint
  simp only [reCLM_apply] at h
  rw [h, setIntegral_ball_eq_of_diffContOnCl hr hG, smul_re, smul_eq_mul]

/-! ### Lipschitz estimate -/

/-- **Lipschitz estimate from a sup bound on a larger disc**: a function holomorphic in
`ball a R₂` (continuous up to the boundary) and bounded by `B` on the closed disc is
`B / (R₂ - R₁)`-Lipschitz on `closedBall a R₁`, `R₁ < R₂`. -/
theorem norm_sub_le_of_norm_le_closedBall {R₁ R₂ B : ℝ} (hR : R₁ < R₂)
    (hg : DiffContOnCl ℂ g (ball a R₂)) (hB : ∀ ζ ∈ closedBall a R₂, ‖g ζ‖ ≤ B)
    {w z : ℂ} (hw : w ∈ closedBall a R₁) (hz : z ∈ closedBall a R₁) :
    ‖g w - g z‖ ≤ B / (R₂ - R₁) * dist w z := by
  have hderiv : ∀ u ∈ closedBall a R₁, ‖deriv g u‖ ≤ B / (R₂ - R₁) := fun u hu ↦ by
    rw [mem_closedBall] at hu
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (sub_pos.2 hR)
      (hg.mono (ball_subset_ball' (by linarith))) fun ζ hζ ↦ hB ζ ?_
    rw [mem_sphere] at hζ
    rw [mem_closedBall]
    linarith [dist_triangle ζ u a]
  rw [dist_eq_norm]
  exact (convex_closedBall a R₁).norm_image_sub_le_of_norm_deriv_le
    (fun u hu ↦ hg.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (closedBall_subset_ball hR hu))) hderiv hz hw

end AnalysisToolkit
