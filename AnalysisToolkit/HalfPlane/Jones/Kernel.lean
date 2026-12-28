/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.HalfPlane.PseudoHyperbolic

/-!
# Jones's kernel for `∂̄` in the upper half-plane

For a measure `ρ` in the upper half-plane, Jones's kernel is
`K(z, ζ) = (2i/π) · Im ζ / ((z - ζ)(z - ζ̄)) · exp (∫_{Im w ≤ Im ζ} (i/(ζ - w̄) - i/(z - w̄)) dρ w)`
and, for a finite measure `ρ` carried by `{h ≤ Im w}`, `h > 0`, and `‖θ‖ ≤ 1`, the function
`u z = ∫ K(z, ζ) θ ζ dρ ζ` solves `∂̄u = θρ`.  This file has the definitions, the
measurability of the kernel and the holomorphy of the exponent in `z`.

This is the formula of Jones with a measure as datum.  His formula for the interpolation problem
(values at the points of a sequence as data) uses a similar exponential weight and is a different
statement; neither is deduced here from the other.

## Main definitions

* `jonesDbarExponent`, `jonesDbarKernel`, `jonesDbarSol`.

## Main results

* `measurable_jonesDbarKernel`: joint measurability of the kernel.
* `differentiableOn_jonesDbarExponent`: if `ρ` is carried by `{c ≤ Im w}`, the exponent is
  holomorphic in `z` in `{-c < Im z}`.

**Provenance.** `OrtegaCerdaSeip/Jones/Basic.lean` of MR2500512 (same author, Apache-2.0).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Complex
open UpperHalfPlane (upperHalfPlaneSet)
open scoped ComplexConjugate

namespace AnalysisToolkit

/-- The exponent of Jones's kernel:
`∫_{Im w ≤ Im ζ} (i/(ζ - w̄) - i/(z - w̄)) dρ w`. -/
def jonesDbarExponent (ρ : Measure ℂ) (z ζ : ℂ) : ℂ :=
  ∫ w in {w : ℂ | w.im ≤ ζ.im}, (I / (ζ - conj w) - I / (z - conj w)) ∂ρ

/-- Jones's kernel for `∂̄` in the upper half-plane:
`(2i/π) · Im ζ / ((z - ζ)(z - ζ̄)) · exp (jonesDbarExponent ρ z ζ)`. -/
def jonesDbarKernel (ρ : Measure ℂ) (z ζ : ℂ) : ℂ :=
  2 * I / (Real.pi : ℂ) * ((ζ.im : ℂ) / ((z - ζ) * (z - conj ζ))) *
    Complex.exp (jonesDbarExponent ρ z ζ)

/-- Jones's solution of `∂̄u = θρ` in the upper half-plane:
`u z = ∫ jonesDbarKernel ρ z ζ * θ ζ dρ ζ`. The integrals here and in the exponent are Bochner
integrals, so they are `0` when they do not converge. It is not homogeneous in `ρ`: for a linear
bound apply it to a multiple `c • ρ` with Carleson constant `1/4`, and divide by `c`. -/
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

/-- For a finite measure `ρ` carried by `{c ≤ Im w}` and `-c < Im ζ`, the exponent
`z ↦ jonesDbarExponent ρ z ζ` is holomorphic in `{-c < Im z}`. For `c ≥ 0` this contains the upper
half-plane. -/
theorem differentiableOn_jonesDbarExponent {ρ : Measure ℂ} [IsFiniteMeasure ρ] {c : ℝ}
    (h0 : ∀ᵐ w ∂ρ, c ≤ w.im) {ζ : ℂ} (hζ : -c < ζ.im) :
    DifferentiableOn ℂ (fun z ↦ jonesDbarExponent ρ z ζ) {z | -c < z.im} := by
  intro z₀ hz₀
  replace hz₀ : -c < z₀.im := hz₀
  set S := {w : ℂ | w.im ≤ ζ.im}
  have h0S : ∀ᵐ w ∂ρ.restrict S, c ≤ w.im := ae_restrict_of_ae h0
  set d := (z₀.im + c) / 2 with hd
  have hc : 0 < d := by rw [hd]; linarith
  have hint {z : ℂ} (hz : -c < z.im) :
      Integrable (fun w ↦ I / (z - conj w)) (ρ.restrict S) := by
    refine Integrable.of_bound (by fun_prop : Measurable fun w : ℂ ↦
      I / (z - conj w)).aestronglyMeasurable (1 / (z.im + c)) (h0S.mono fun w hw ↦ ?_)
    rw [norm_div, Complex.norm_I]
    exact one_div_le_one_div_of_le (by linarith) ((by linarith : z.im + c ≤ z.im + w.im).trans
      (add_im_le_norm_sub_conj z w))
  have hball : ∀ z ∈ ball z₀ d, ∀ w : ℂ, c ≤ w.im → d ≤ ‖z - conj w‖ := by
    intro z hz w hw
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := (Complex.abs_im_le_norm (z - z₀)).trans_lt hz
    rw [Complex.sub_im, abs_lt] at h1
    have : d + d = z₀.im + c := by rw [hd]; ring
    linarith [add_im_le_norm_sub_conj z w]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ρ.restrict S) (F := fun z w ↦ I / (ζ - conj w) - I / (z - conj w))
    (F' := fun z w ↦ I / (z - conj w) ^ 2) (x₀ := z₀) (bound := fun _ ↦ 1 / d ^ 2)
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
