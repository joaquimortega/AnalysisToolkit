/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Superlevel.ODE
public import AnalysisToolkit.Manifold.Minkowski.Content

/-!
# Isoperimetric inequalities from the comparison of neighbourhoods with balls

Suppose that, on a Riemannian manifold, a compact set of volume `v r` has `ε`-neighbourhoods of
volume at least `v (r + ε)` for small `ε > 0` (as is the case if balls have the smallest
neighbourhoods and `v r` is the volume of a ball of radius `r`), that `v` takes all the values
between `0` and the total volume, and that `(v')² = h ∘ v` with `v' ≥ 0`. Then `h |A| ≤ |∂A|²`.
The proof compares the growth of `v` with the Minkowski content of the smooth boundary.

## Main results

* `AnalysisToolkit.RiemannianManifold.IsoperimetricInequality.of_thickening`.
* `thickening_ofRiemannianMetric`: if the distance of a manifold is already the distance of its
  Riemannian metric, the neighbourhoods for the distance `EMetricSpace.ofRiemannianMetric`, which
  the statements about `AnalysisToolkit.RiemannianManifold.hypersurfaceMeasure` use, are the usual
  ones.

**Provenance.** MR4929479, `Monotonicity/Isoperimetric/{Model, Thickening}.lean`. Changes: the
conclusion is the inequality for the Riemannian volume alone, without the hypotheses of regularity
of `h`; docstrings.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace AnalysisToolkit.Isoperimetry

open RiemannianManifold

section Thickening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- In a manifold whose distance is the Riemannian distance, the neighbourhoods for the distance
`EMetricSpace.ofRiemannianMetric` of the Riemannian metric are the usual neighbourhoods. -/
theorem thickening_ofRiemannianMetric (ε : ℝ) (A : Set M) :
    @Metric.thickening M (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace ε A =
      Metric.thickening ε A := by
  have h : (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace =
      (inferInstance : PseudoEMetricSpace M) :=
    PseudoEMetricSpace.ext <| by
      ext x y
      exact (IsRiemannianManifold.out x y).symm
  rw [h]

end Thickening

end AnalysisToolkit.Isoperimetry

namespace AnalysisToolkit.RiemannianManifold

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

omit [I.Boundaryless] in
/-- If the `ε`-neighbourhoods of the closure of `A` have volume at most `|A| + ε q`, then the
closure of `A` has the volume of `A`. -/
private theorem riemannianVolume_closure_eq_of_thickening {A : Set M} {q : NNReal}
    (h : letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
      ∀ᶠ ε : ℝ in 𝓝[>] 0, riemannianVolume I M (Metric.thickening ε (closure A)) ≤
        riemannianVolume I M A + ENNReal.ofReal ε * q) :
    riemannianVolume I M (closure A) = riemannianVolume I M A := by
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  refine le_antisymm ?_ (measure_mono subset_closure)
  have hlim : Tendsto (fun ε : ℝ ↦ riemannianVolume I M A + ENNReal.ofReal ε * q)
      (𝓝[>] 0) (𝓝 (riemannianVolume I M A + ENNReal.ofReal 0 * q)) :=
    (tendsto_const_nhds.add (ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal tendsto_id) (Or.inr ENNReal.coe_ne_top))).mono_left
      nhdsWithin_le_nhds
  rw [ENNReal.ofReal_zero, zero_mul, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ε hε hε0
  exact (measure_mono (Metric.self_subset_thickening hε0 _)).trans hε

/-- **An isoperimetric inequality from the comparison of neighbourhoods**: `h |A| ≤ |∂A|²` for the
Riemannian volume, if the values `x ∈ (0, |M|)` of the volume are of the form `v r` with
`r ∈ (0, R)`, `v` has on `(0, R)` a derivative `v' ≥ 0` with `v'² = h ∘ v`, and every compact set of
volume `v r`, `r ∈ (0, R)`, has for small `ε > 0` an `ε`-neighbourhood of volume at least
`v (r + ε)`. The neighbourhoods are those of the Riemannian distance. -/
theorem IsoperimetricInequality.of_thickening {h v v' : ℝ → ℝ} {R : ℝ≥0∞}
    (hsurj : ∀ x ∈ massInterval (riemannianVolume I M univ), ∃ r ∈ massInterval R, v r = x)
    (hderiv : ∀ r ∈ massInterval R, HasDerivAt v (v' r) r)
    (hsq : ∀ r ∈ massInterval R, 0 ≤ v' r ∧ v' r ^ 2 = h (v r))
    (hthick : letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
      ∀ A : Set M, IsCompact A → ∀ r ∈ massInterval R,
        riemannianVolume I M A = ENNReal.ofReal (v r) →
        ∀ᶠ ε : ℝ in 𝓝[>] 0,
          ENNReal.ofReal (v (r + ε)) ≤ riemannianVolume I M (Metric.thickening ε A)) :
    IsoperimetricInequality I (riemannianVolume I M) h := by
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  intro A hA hAc hsm hA0 hA1
  have hmem : (riemannianVolume I M A).toReal ∈ massInterval (riemannianVolume I M univ) :=
    ⟨ENNReal.toReal_pos hA0.ne' hA1.ne_top, by rwa [ENNReal.ofReal_toReal hA1.ne_top]⟩
  rcases eq_or_ne (hypersurfaceMeasure I M (frontier A)) ⊤ with htop | htop
  · simp [htop]
  set x := (riemannianVolume I M A).toReal with hx
  have hx0 : 0 < x := hmem.1
  have hAfin : riemannianVolume I M A ≠ ⊤ := fun h' ↦ by simp [hx, h'] at hx0
  obtain ⟨r, hr, hvr⟩ := hsurj x hmem
  have key : ∀ q : NNReal, (hypersurfaceMeasure I M (frontier A)).toReal < q → v' r ≤ q := by
    intro q hq
    have hq' : hypersurfaceMeasure I M (frontier A) < (q : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hq, ENNReal.toReal_nonneg.trans_lt hq⟩
    have hev := HasSmoothBoundary.eventually_riemannianVolume_thickening_le hA hAc hsm hq'
    have hcl : riemannianVolume I M (closure A) = riemannianVolume I M A :=
      riemannianVolume_closure_eq_of_thickening hev
    have hth := hthick (closure A) hAc r hr
      (by rw [hcl, hvr, hx, ENNReal.ofReal_toReal hAfin])
    have hslope := (hderiv r hr).tendsto_slope_zero_right
    refine le_of_tendsto hslope ?_
    filter_upwards [hev, hth, self_mem_nhdsWithin] with ε h1 h2 (hε0 : 0 < ε)
    have h3 : ENNReal.ofReal (v (r + ε)) ≤ ENNReal.ofReal (x + ε * q) := by
      rw [ENNReal.ofReal_add hx0.le (mul_nonneg hε0.le q.coe_nonneg), ENNReal.ofReal_mul hε0.le,
        ENNReal.ofReal_coe_nnreal, hx, ENNReal.ofReal_toReal hAfin]
      exact h2.trans h1
    have h4 : v (r + ε) ≤ x + ε * q :=
      (ENNReal.ofReal_le_ofReal_iff (add_nonneg hx0.le (mul_nonneg hε0.le q.coe_nonneg))).1 h3
    rw [smul_eq_mul, inv_mul_le_iff₀ hε0, hvr]
    linarith
  have hle : v' r ≤ (hypersurfaceMeasure I M (frontier A)).toReal := by
    refine le_of_forall_gt_imp_ge_of_dense fun q hq ↦ ?_
    have hq0 : 0 ≤ q := ENNReal.toReal_nonneg.trans hq.le
    exact key ⟨q, hq0⟩ hq
  obtain ⟨h0, h2⟩ := hsq r hr
  rw [hvr] at h2
  calc ENNReal.ofReal (h x) = ENNReal.ofReal (v' r) ^ 2 := by rw [← h2, ENNReal.ofReal_pow h0]
    _ ≤ hypersurfaceMeasure I M (frontier A) ^ 2 := by
      gcongr
      exact ENNReal.ofReal_le_of_le_toReal hle

end AnalysisToolkit.RiemannianManifold
