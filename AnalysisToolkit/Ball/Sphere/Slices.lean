/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.Sphere.Circle
public import AnalysisToolkit.Disc.Hardy.Basic

/-!
# Integration by slices on the unit sphere of a complex space

`σ` is Tau Ceti's uniform probability measure `uniformSphereMeasure` of the unit sphere.

## Main results

* `lintegral_uniformSphereMeasure_slices`, `integral_uniformSphereMeasure_slices`: integration by
  slices, `∫ u dσ = ∫ ∫ u(e^{2πit} ζ) dt dσ(ζ)`.
* `monotoneOn_lintegral_eNorm_rpow_sphere`: for `f` holomorphic in the ball of `ℂⁿ` the integrals
  `∫ |f(r ζ)|^q dσ(ζ)`, `q > 0`, increase with `r ∈ [0, 1)`.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

public section

open MeasureTheory Metric Set TauCeti.Probability AddCircle
open scoped ENNReal

namespace AnalysisToolkit

section Slices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Integration by slices** for nonnegative Borel functions:
`∫⁻ ∫⁻ u(e^{2πit} ζ) dt dσ(ζ) = ∫⁻ u dσ`. -/
theorem lintegral_uniformSphereMeasure_slices {u : E → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ ζ : sphere (0 : E) 1, ∫⁻ t : UnitAddCircle, u ((toCircle t : ℂ) • (ζ : E))
        ∂haarAddCircle ∂uniformSphereMeasure E =
      ∫⁻ ζ : sphere (0 : E) 1, u ζ ∂uniformSphereMeasure E := by
  have hm : Measurable (Function.uncurry fun (ζ : sphere (0 : E) 1) (t : UnitAddCircle) ↦
      u ((toCircle t : ℂ) • (ζ : E))) :=
    hu.comp ((continuous_subtypeVal.comp (continuous_toCircle.comp continuous_snd)).smul
      (continuous_subtypeVal.comp continuous_fst)).measurable
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [lintegral_uniformSphereMeasure_comp_smul (Circle.norm_coe _) u]
  rw [lintegral_const, measure_univ, mul_one]

/-- **Integration by slices** for functions integrable on the sphere:
`∫ ∫ u(e^{2πit} ζ) dt dσ(ζ) = ∫ u dσ`. -/
theorem integral_uniformSphereMeasure_slices {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {u : E → G}
    (hu : Integrable (fun ζ : sphere (0 : E) 1 ↦ u ζ) (uniformSphereMeasure E)) :
    ∫ ζ : sphere (0 : E) 1, ∫ t : UnitAddCircle, u ((toCircle t : ℂ) • (ζ : E))
        ∂haarAddCircle ∂uniformSphereMeasure E =
      ∫ ζ : sphere (0 : E) 1, u ζ ∂uniformSphereMeasure E := by
  classical
  let Φ : sphere (0 : E) 1 × UnitAddCircle → sphere (0 : E) 1 := fun q ↦
    ⟨(toCircle q.2 : ℂ) • (q.1 : E), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Circle.norm_coe, norm_eq_of_mem_sphere, one_mul]⟩
  have hΦ : Continuous Φ := Continuous.subtype_mk ((continuous_subtypeVal.comp
    (continuous_toCircle.comp continuous_snd)).smul
      (continuous_subtypeVal.comp continuous_fst)) _
  have hmp : MeasurePreserving Φ ((uniformSphereMeasure E).prod haarAddCircle)
      (uniformSphereMeasure E) := by
    refine ⟨hΦ.measurable, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
    rw [lintegral_map hf hΦ.measurable,
      lintegral_prod (fun q ↦ f (Φ q)) (hf.comp hΦ.measurable).aemeasurable]
    have hs : MeasurableEmbedding (Subtype.val : sphere (0 : E) 1 → E) :=
      .subtypeVal isClosed_sphere.measurableSet
    obtain ⟨g, hg, hgf⟩ := hs.exists_measurable_extend hf fun _ ↦ inferInstance
    have h := lintegral_uniformSphereMeasure_slices (E := E) hg
    have h1 (ζ : sphere (0 : E) 1) : g ζ = f ζ := congrFun hgf ζ
    simp only [h1] at h
    rw [← h]
    exact lintegral_congr fun ζ ↦ lintegral_congr fun t ↦ (h1 (Φ (ζ, t))).symm
  have h2 : Integrable (fun q ↦ u (Φ q)) ((uniformSphereMeasure E).prod haarAddCircle) :=
    hmp.integrable_comp_of_integrable hu
  have h3 := integral_map (μ := (uniformSphereMeasure E).prod haarAddCircle)
    hΦ.measurable.aemeasurable (f := fun ζ : sphere (0 : E) 1 ↦ u ζ)
    (by rw [hmp.map_eq]; exact hu.aestronglyMeasurable)
  rw [hmp.map_eq] at h3
  rw [h3]
  exact (integral_prod _ h2).symm

end Slices

variable {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ} {q r : ℝ}

/-- The integral of `|f(r ·)|^q` over the sphere as an integral over the circles. -/
private theorem lintegral_eNorm_rpow_sphere_eq (hf : DifferentiableOn ℂ f (ball 0 1))
    (hr : r ∈ Ico (0 : ℝ) 1) :
    ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖f (r • (ζ : EuclideanSpace ℂ (Fin n)))‖ₑ ^ q
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ∫⁻ t : UnitAddCircle,
        ‖f ((r * toCircle t : ℂ) • (ζ : EuclideanSpace ℂ (Fin n)))‖ₑ ^ q ∂haarAddCircle
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  classical
  -- a Borel function with the values of `f` in the ball
  set g : EuclideanSpace ℂ (Fin n) → ℝ≥0∞ := (ball 0 1).piecewise (fun z ↦ ‖f z‖ₑ ^ q) 0
  have hg : Measurable g :=
    (ENNReal.continuous_rpow_const.comp_continuousOn
      (continuous_eNorm.comp_continuousOn hf.continuousOn)).measurable_piecewise
      continuousOn_const measurableSet_ball
  have hgf (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ < 1) : g z = ‖f z‖ₑ ^ q :=
    piecewise_eq_of_mem _ _ _ (mem_ball_zero_iff.2 hz)
  have hnorm (c : Circle) (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      ‖r • ((c : ℂ) • (ζ : EuclideanSpace ℂ (Fin n)))‖ < 1 := by
    rw [norm_smul, norm_smul, Circle.norm_coe, norm_eq_of_mem_sphere, one_mul, mul_one,
      Real.norm_of_nonneg hr.1]
    exact hr.2
  have h := lintegral_uniformSphereMeasure_slices (E := EuclideanSpace ℂ (Fin n))
    (u := fun z ↦ g (r • z)) (hg.comp (measurable_const_smul r))
  have h1 (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      g (r • (ζ : EuclideanSpace ℂ (Fin n))) = ‖f (r • (ζ : EuclideanSpace ℂ (Fin n)))‖ₑ ^ q :=
    hgf _ (by simpa using hnorm 1 ζ)
  simp only [h1] at h
  rw [← h]
  refine lintegral_congr fun ζ ↦ lintegral_congr fun t ↦ ?_
  rw [hgf _ (hnorm _ ζ), mul_smul, Complex.coe_smul]

/-- **The means over the spheres increase with the radius**: for `f` holomorphic in the unit ball
of `ℂⁿ` and `0 < q`, `r ↦ ∫⁻ |f(r ζ)|^q dσ(ζ)` is nondecreasing on `[0, 1)`. -/
theorem monotoneOn_lintegral_eNorm_rpow_sphere (hq : 0 < q)
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    MonotoneOn (fun r : ℝ ↦ ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖f (r • (ζ : EuclideanSpace ℂ (Fin n)))‖ₑ ^ q
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) (Ico 0 1) := by
  intro r hr s hs hrs
  dsimp only
  rw [lintegral_eNorm_rpow_sphere_eq hf hr, lintegral_eNorm_rpow_sphere_eq hf hs]
  refine lintegral_mono fun ζ ↦ ?_
  have hd : DifferentiableOn ℂ (fun w : ℂ ↦ f (w • (ζ : EuclideanSpace ℂ (Fin n))))
      (ball 0 1) :=
    hf.comp (by fun_prop : Differentiable ℂ fun w : ℂ ↦
      w • (ζ : EuclideanSpace ℂ (Fin n))).differentiableOn fun w hw ↦ by
        rw [mem_ball_zero_iff] at hw ⊢
        rwa [norm_smul, norm_eq_of_mem_sphere, mul_one]
  exact monotoneOn_lintegral_eNorm_rpow_circle hq hd hr hs hrs

end AnalysisToolkit
