/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Isoperimetry.OfThickening
import AnalysisToolkit.Isoperimetry.Euclidean
import AnalysisToolkit.Isoperimetry.Thickening
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace

/-!
# The isoperimetric inequality of the Euclidean plane

`4π |A| ≤ |∂A|²` for the bounded open sets `A ⊆ ℂ` with smooth boundary, where `|∂A|` is the length
of the boundary. Discs have the smallest neighbourhoods (`volume_ball_add_le_volume_thickening`,
from the Brunn–Minkowski inequality), and the inequality follows from the growth of the area of a
disc.

## Main results

* `isoperimetricInequality_complex`: the inequality.
* `isRegularProfile_complex`: the profile `4πx` is regular on `(0, ∞)`.

**Provenance.** `Isoperimetric/Plane.lean` of MR4929479. Changes: the Brunn–Minkowski inequality
instead of polarization; the area is the Lebesgue measure; the regularity of the profile is a
separate statement.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace AnalysisToolkit.Isoperimetry

open RiemannianManifold

/-- The standard metric of the plane is continuous. -/
theorem isContinuousRiemannianBundle_complex :
    IsContinuousRiemannianBundle ℂ (fun z : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
  instIsContinuousRiemannianBundle (riemannianMetricVectorSpace ℂ).toContinuousRiemannianMetric

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

attribute [local instance] isContinuousRiemannianBundle_complex

/-- `4πx` is a regular profile on `(0, ∞)`. -/
theorem isRegularProfile_complex : IsRegularProfile ⊤ fun x ↦ 4 * Real.pi * x := by
  refine ⟨by fun_prop, fun x hx ↦ ?_, fun h ↦ absurd rfl h⟩
  have := hx.1
  positivity

/-- **The isoperimetric inequality of the plane**: `|∂A|² ≥ 4π |A|`. -/
theorem isoperimetricInequality_complex :
    IsoperimetricInequality 𝓘(ℝ, ℂ) (volume : Measure ℂ) fun x ↦ 4 * Real.pi * x := by
  have hvol : riemannianVolume 𝓘(ℝ, ℂ) ℂ = volume := riemannianVolume_eq_volume
  have hball : ∀ t : ℝ, 0 ≤ t →
      volume (Metric.ball (0 : ℂ) t) = ENNReal.ofReal (Real.pi * t ^ 2) := by
    intro t ht
    rw [Complex.volume_ball, mul_comm Real.pi, ENNReal.ofReal_mul (sq_nonneg t),
      ENNReal.ofReal_pow ht, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [← hvol]
  refine IsoperimetricInequality.of_thickening (v := fun r ↦ Real.pi * r ^ 2)
    (v' := fun r ↦ 2 * Real.pi * r) (R := ⊤)
    (fun x hx ↦ ?_) (fun r _ ↦ ?_) (fun r hr ↦ ?_) ?_
  · have hx0 : 0 < x := hx.1
    refine ⟨Real.sqrt (x / Real.pi), ⟨by positivity, ENNReal.ofReal_lt_top⟩, ?_⟩
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ Real.pi_ne_zero]
  · exact ((hasDerivAt_pow 2 r).const_mul Real.pi).congr_deriv (by push_cast; ring)
  · have := hr.1
    exact ⟨by positivity, by ring⟩
  · intro A _ r hr hAr
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [thickening_ofRiemannianMetric, hvol]
    rw [hvol, ← hball r hr.1.le] at hAr
    rw [← hball _ (add_pos hr.1 hε).le]
    exact volume_ball_add_le_volume_thickening (by simp) hr.1 hε 0 hAr.ge

end AnalysisToolkit.Isoperimetry
