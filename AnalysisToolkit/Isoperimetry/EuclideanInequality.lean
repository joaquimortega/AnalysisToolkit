/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Isoperimetry.OfThickening
import AnalysisToolkit.Isoperimetry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace

/-!
# The isoperimetric inequality of the Euclidean space

`n² ω^(2/n) |A|^(2 - 2/n) ≤ |∂A|²` for the bounded open sets `A` with smooth boundary of a
Euclidean space of dimension `n ≥ 1`, where `ω` is the volume of the unit ball and `|∂A|` is the
`(n - 1)`-dimensional Hausdorff measure of the boundary. For `n = 1` the profile is the constant
`4` (a boundary has at least two points), and in the plane the inequality is `4π |A| ≤ |∂A|²`. Balls
have the smallest neighbourhoods (`volume_ball_add_le_volume_thickening`, from the Brunn–Minkowski
inequality), and the inequality follows from the growth of the volume of a ball.

## Main results

* `isoperimetricInequality_euclidean`: the inequality in every dimension.
* `isoperimetricInequality_complex`: the inequality of the plane.
* `isRegularProfile_euclidean`, `isRegularProfile_complex`: the profiles are regular on `(0, ∞)`,
  the total volume being infinite.
* `isContinuousRiemannianBundle_vectorSpace`: the standard metric is continuous.

## Relation with Tau Ceti

Tau Ceti proves stronger statements, independently of this file:

* `TauCeti.finrank_pow_mul_volume_ball_mul_volume_pow_le_euclideanHausdorffMeasure_frontier_pow`
  (module `TauCeti.Analysis.BoundedVariation.Isoperimetric.Frontier`): in dimension `n ≥ 2`,
  `nⁿ ω |s|ⁿ⁻¹ ≤ μHE[n - 1] (∂s)ⁿ` for every set `s` of finite volume, with no assumption of
  openness or of regularity of the boundary. It does not cover `n = 1`.
* `TauCeti.IsJordanCurve.ofReal_four_pi_mul_volume_filledHull_sdiff_le` (module
  `TauCeti.Analysis.Complex.PlaneSeparation.Isoperimetric`): `4π` times the area inside a Jordan
  curve of the plane is at most the square of its length, with the equality case.

Here the inequality has the form `AnalysisToolkit.RiemannianManifold.IsoperimetricInequality`, which
the comparison theorems for superlevel sets take as a hypothesis.

**Provenance.** `Monotonicity/Isoperimetric/Plane.lean` of MR4929479. Changes: the Brunn–Minkowski
inequality instead of polarization; every dimension; the area is the Lebesgue measure; the
regularity of the profile is a separate statement.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace AnalysisToolkit.Isoperimetry

open RiemannianManifold

/-- The standard metric of a real inner product space is continuous. -/
theorem isContinuousRiemannianBundle_vectorSpace (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] :
    IsContinuousRiemannianBundle F (fun z : F ↦ TangentSpace 𝓘(ℝ, F) z) :=
  instIsContinuousRiemannianBundle (riemannianMetricVectorSpace F).toContinuousRiemannianMetric

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

attribute [local instance] isContinuousRiemannianBundle_vectorSpace

section

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

/-- `n² ω^(2/n) x^(2 - 2/n)` is a regular profile on `(0, ∞)`, where `n` is the dimension of the
space and `ω` the volume of its unit ball. The total volume of the space is infinite. -/
theorem isRegularProfile_euclidean :
    IsRegularProfile ⊤ fun x ↦ (finrank ℝ F : ℝ) ^ 2 *
      (volume (Metric.ball (0 : F) 1)).toReal ^ (2 / (finrank ℝ F : ℝ)) *
        x ^ (2 - 2 / (finrank ℝ F : ℝ)) := by
  have hn : (0 : ℝ) < finrank ℝ F := by exact_mod_cast finrank_pos
  have hω : 0 < (volume (Metric.ball (0 : F) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨?_, fun x hx ↦ ?_, fun h ↦ absurd rfl h⟩
  · fun_prop (disch := intro x hx; exact ne_of_gt hx.1)
  · have := hx.1
    positivity

/-- **The isoperimetric inequality of the Euclidean space** of dimension `n ≥ 1`:
`|∂A|² ≥ n² ω^(2/n) |A|^(2 - 2/n)`, where `ω` is the volume of the unit ball. -/
theorem isoperimetricInequality_euclidean :
    IsoperimetricInequality 𝓘(ℝ, F) (volume : Measure F) fun x ↦ (finrank ℝ F : ℝ) ^ 2 *
      (volume (Metric.ball (0 : F) 1)).toReal ^ (2 / (finrank ℝ F : ℝ)) *
        x ^ (2 - 2 / (finrank ℝ F : ℝ)) := by
  have hn0 : finrank ℝ F ≠ 0 := finrank_pos.ne'
  have hn : (finrank ℝ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  set n := finrank ℝ F
  set w : ℝ := (volume (Metric.ball (0 : F) 1)).toReal with hw
  have hw0 : 0 < w :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hvol : riemannianVolume 𝓘(ℝ, F) F = volume := riemannianVolume_eq_volume
  have hball : ∀ t : ℝ, 0 ≤ t → volume (Metric.ball (0 : F) t) = ENNReal.ofReal (w * t ^ n) := by
    intro t ht
    rw [Measure.addHaar_ball _ _ ht, mul_comm w, ENNReal.ofReal_mul (pow_nonneg ht _), hw,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  rw [← hvol]
  refine IsoperimetricInequality.of_thickening (v := fun r ↦ w * r ^ n)
    (v' := fun r ↦ w * (n * r ^ (n - 1))) (R := ⊤)
    (fun x hx ↦ ?_) (fun r _ ↦ (hasDerivAt_pow n r).const_mul w) (fun r hr ↦ ?_) ?_
  · have hx0 : 0 < x := hx.1
    refine ⟨(x / w) ^ ((n : ℝ)⁻¹), ⟨by positivity, ENNReal.ofReal_lt_top⟩, ?_⟩
    rw [Real.rpow_inv_natCast_pow (by positivity) hn0, mul_div_cancel₀ _ hw0.ne']
  · have hr0 : 0 < r := hr.1
    refine ⟨by positivity, ?_⟩
    have h1 : (w * r ^ n) ^ (2 - 2 / (n : ℝ)) * w ^ (2 / (n : ℝ)) = (w * r ^ (n - 1)) ^ 2 := by
      have h2 : (r ^ n) ^ (2 - 2 / (n : ℝ)) = (r ^ (n - 1)) ^ 2 := by
        rw [← pow_mul, ← Real.rpow_natCast_mul hr0.le, ← Real.rpow_natCast r ((n - 1) * 2),
          Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hn0)]
        congr 1
        push_cast
        field_simp
      rw [Real.mul_rpow hw0.le (pow_nonneg hr0.le _), h2, mul_right_comm, ← Real.rpow_add hw0,
        sub_add_cancel, Real.rpow_two, mul_pow]
    linear_combination -(n : ℝ) ^ 2 * h1
  · intro A _ r hr hAr
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [thickening_ofRiemannianMetric, hvol]
    rw [hvol, ← hball r hr.1.le] at hAr
    rw [← hball _ (add_pos hr.1 hε).le]
    exact volume_ball_add_le_volume_thickening hr.1 hε 0 hAr.ge

end

/-- `4πx` is a regular profile on `(0, ∞)`. The total area of the plane is infinite. -/
theorem isRegularProfile_complex : IsRegularProfile ⊤ fun x ↦ 4 * Real.pi * x := by
  refine ⟨by fun_prop, fun x hx ↦ ?_, fun h ↦ absurd rfl h⟩
  have := hx.1
  positivity

/-- **The isoperimetric inequality of the plane**: `|∂A|² ≥ 4π |A|`. -/
theorem isoperimetricInequality_complex :
    IsoperimetricInequality 𝓘(ℝ, ℂ) (volume : Measure ℂ) fun x ↦ 4 * Real.pi * x := by
  have hπ : (volume (Metric.ball (0 : ℂ) 1)).toReal = Real.pi := by
    simp [Complex.volume_ball]
  have h := isoperimetricInequality_euclidean ℂ
  simp only [Complex.finrank_real_complex, hπ, Nat.cast_ofNat] at h
  norm_num at h
  exact h

end AnalysisToolkit.Isoperimetry
