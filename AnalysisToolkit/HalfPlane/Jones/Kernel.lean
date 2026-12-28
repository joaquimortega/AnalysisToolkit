/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# P. Jones's kernel for `∂̄` in the upper half-plane

For a measure `ρ` in the upper half-plane, P. Jones's kernel is
`K(z, ζ) = (2i/π) · Im ζ / ((z - ζ)(z - ζ̄)) · exp (∫_{Im w ≤ Im ζ} (i/(ζ - w̄) - i/(z - w̄)) dρ w)`
and the function `u z = ∫ K(z, ζ) θ ζ dρ ζ` solves `∂̄u = θρ`.  This file has the definitions, the
measurability of the kernel and the holomorphy of the exponent in `z`.

This is the formula of Jones with a measure as datum.  His formula for the interpolation problem
(values at the points of a sequence as data) uses a similar exponential weight and is a different
statement; neither is deduced here from the other.

## Main definitions

* `jonesDbarExponent`, `jonesDbarKernel`, `jonesDbarSol`.

## Main results

* `measurable_jonesDbarKernel`: joint measurability of the kernel.
* `differentiableOn_jonesDbarExponent`: the exponent is holomorphic in `z` in the upper half-plane.

**Provenance.** `OrtegaCerdaSeip/Jones/Basic.lean` of MR2500512 (same author, Apache-2.0).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Complex
open scoped ComplexConjugate

namespace AnalysisToolkit

/-- The exponent of Jones's kernel:
`∫_{Im w ≤ Im ζ} (i/(ζ - w̄) - i/(z - w̄)) dρ w`. -/
def jonesDbarExponent (ρ : Measure ℂ) (z ζ : ℂ) : ℂ :=
  ∫ w in {w : ℂ | w.im ≤ ζ.im}, (I / (ζ - conj w) - I / (z - conj w)) ∂ρ

/-- P. Jones's kernel for `∂̄` in the upper half-plane:
`(2i/π) · Im ζ / ((z - ζ)(z - ζ̄)) · exp (jonesDbarExponent ρ z ζ)`. -/
def jonesDbarKernel (ρ : Measure ℂ) (z ζ : ℂ) : ℂ :=
  2 * I / (Real.pi : ℂ) * ((ζ.im : ℂ) / ((z - ζ) * (z - conj ζ))) *
    Complex.exp (jonesDbarExponent ρ z ζ)

/-- P. Jones's solution of `∂̄u = θρ` in the upper half-plane:
`u z = ∫ jonesDbarKernel ρ z ζ * θ ζ dρ ζ`. -/
def jonesDbarSol (ρ : Measure ℂ) (θ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ ζ, jonesDbarKernel ρ z ζ * θ ζ ∂ρ

/-- The exponent of Jones's kernel is jointly measurable. -/
theorem measurable_jonesDbarExponent (ρ : Measure ℂ) [SFinite ρ] :
    Measurable fun p : ℂ × ℂ ↦ jonesDbarExponent ρ p.1 p.2 := by
  set g : (ℂ × ℂ) × ℂ → ℂ := {q | q.2.im ≤ q.1.2.im}.indicator
    fun q ↦ I / (q.1.2 - conj q.2) - I / (q.1.1 - conj q.2)
  have hgm : StronglyMeasurable g :=
    ((by fun_prop : Measurable fun q : (ℂ × ℂ) × ℂ ↦
      I / (q.1.2 - conj q.2) - I / (q.1.1 - conj q.2)).indicator
      (measurableSet_le (by fun_prop) (by fun_prop))).stronglyMeasurable
  have hE : (fun p : ℂ × ℂ ↦ jonesDbarExponent ρ p.1 p.2) = fun p ↦ ∫ w, g (p, w) ∂ρ := by
    ext p
    rw [jonesDbarExponent,
      ← integral_indicator (measurableSet_le Complex.measurable_im measurable_const)]
    rfl
  rw [hE]
  exact (hgm.integral_prod_right' (ν := ρ)).measurable

/-- Jones's kernel is jointly measurable. -/
theorem measurable_jonesDbarKernel (ρ : Measure ℂ) [SFinite ρ] :
    Measurable (Function.uncurry (jonesDbarKernel ρ)) := by
  have hEm := measurable_jonesDbarExponent ρ
  unfold Function.uncurry jonesDbarKernel
  fun_prop

/-- For a finite measure `ρ` carried by `{0 ≤ Im w}` and `0 < Im ζ`, the exponent
`z ↦ jonesDbarExponent ρ z ζ` is holomorphic in the upper half-plane. -/
theorem differentiableOn_jonesDbarExponent {ρ : Measure ℂ} [IsFiniteMeasure ρ]
    (h0 : ∀ᵐ w ∂ρ, 0 ≤ w.im) {ζ : ℂ} (hζ : 0 < ζ.im) :
    DifferentiableOn ℂ (fun z ↦ jonesDbarExponent ρ z ζ) {z | 0 < z.im} := by
  intro z₀ hz₀
  replace hz₀ : 0 < z₀.im := hz₀
  set S := {w : ℂ | w.im ≤ ζ.im}
  have h0S : ∀ᵐ w ∂ρ.restrict S, 0 ≤ w.im := ae_restrict_of_ae h0
  have hc : 0 < z₀.im / 2 := by linarith
  have hnorm (z w : ℂ) : z.im + w.im ≤ ‖z - conj w‖ := by
    simpa using Complex.im_le_norm (z - conj w)
  have hint {z : ℂ} (hz : 0 < z.im) :
      Integrable (fun w ↦ I / (z - conj w)) (ρ.restrict S) := by
    refine Integrable.of_bound (by fun_prop : Measurable fun w : ℂ ↦
      I / (z - conj w)).aestronglyMeasurable (1 / z.im) (h0S.mono fun w hw ↦ ?_)
    rw [norm_div, Complex.norm_I]
    exact one_div_le_one_div_of_le hz ((le_add_of_nonneg_right hw).trans (hnorm z w))
  have hball : ∀ z ∈ ball z₀ (z₀.im / 2), ∀ w : ℂ, 0 ≤ w.im → z₀.im / 2 ≤ ‖z - conj w‖ := by
    intro z hz w hw
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := (Complex.abs_im_le_norm (z - z₀)).trans_lt hz
    rw [Complex.sub_im, abs_lt] at h1
    linarith [hnorm z w]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ρ.restrict S) (F := fun z w ↦ I / (ζ - conj w) - I / (z - conj w))
    (F' := fun z w ↦ I / (z - conj w) ^ 2) (x₀ := z₀) (bound := fun _ ↦ 1 / (z₀.im / 2) ^ 2)
    (ball_mem_nhds z₀ hc)
    (Filter.Eventually.of_forall fun z ↦ (by fun_prop :
      Measurable fun w : ℂ ↦ I / (ζ - conj w) - I / (z - conj w)).aestronglyMeasurable)
    ((hint hζ).sub (hint hz₀))
    ((by fun_prop : Measurable fun w : ℂ ↦ I / (z₀ - conj w) ^ 2).aestronglyMeasurable)
    (h0S.mono fun w hw z hz ↦ ?_) (integrable_const _) (h0S.mono fun w hw z hz ↦ ?_)
  · exact key.2.differentiableAt.differentiableWithinAt
  · rw [norm_div, Complex.norm_I, norm_pow]
    exact one_div_le_one_div_of_le (pow_pos hc 2) (pow_le_pow_left₀ hc.le (hball z hz w hw) 2)
  · have hne : z - conj w ≠ 0 := norm_pos_iff.1 (hc.trans_le (hball z hz w hw))
    have h1 := ((hasDerivAt_id z).sub_const (conj w)).inv hne
    have h2 := (h1.const_mul I).const_sub (I / (ζ - conj w))
    convert h2 using 1
    · ext y; simp [div_eq_mul_inv]
    · simp only [id_eq]; field_simp

end AnalysisToolkit
