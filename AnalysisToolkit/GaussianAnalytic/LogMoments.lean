/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# The logarithm and the Laplace transforms of a standard complex Gaussian

For a standard proper complex Gaussian `ζ`: `log ‖ζ‖` is in every `Lᵖ`, `p < ∞`, and
`E log ‖ζ‖ = -γ / 2`; and the Laplace transforms of `‖w + s ζ‖²` and of the pair
`(‖ζ₁‖², ‖conj θ ζ₁ + (1 - ‖θ‖²)^{1/2} ζ₂‖²)` in closed form.

## Implementation notes

`‖ζ‖²` has the exponential law of rate `1`
(`TauCeti.Probability.map_norm_sq_properComplexGaussianScalar`), so the moments of the logarithm are
those of Tau Ceti for the exponential law.

**Provenance.** MR3254523, `RandomZeros/LogCovariance.lean` (same author, Apache-2.0); the proofs
of the statements on the logarithm are new.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate

public section

namespace AnalysisToolkit

/-- `log ‖z‖` belongs to every `Lᵖ`, `p < ∞`, of the standard complex Gaussian. -/
theorem memLp_log_norm_properComplexGaussianScalar (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ℂ ↦ Real.log ‖z‖) p properComplexGaussianScalar := by
  have h : MemLp Real.log p (properComplexGaussianScalar.map fun z : ℂ ↦ ‖z‖ ^ 2) := by
    rw [map_norm_sq_properComplexGaussianScalar, ← ENNReal.coe_toNNReal hp]
    exact memLp_log_expMeasure one_pos _
  refine ((h.comp_of_map (by fun_prop)).const_mul 2⁻¹).ae_eq (.of_forall fun z ↦ ?_)
  change 2⁻¹ * Real.log (‖z‖ ^ 2) = Real.log ‖z‖
  rw [Real.log_pow, Nat.cast_ofNat]
  ring

/-- `E log ‖z‖ = -γ / 2` for a standard complex Gaussian `z`. -/
theorem integral_log_norm_properComplexGaussianScalar :
    ∫ z, Real.log ‖z‖ ∂properComplexGaussianScalar = -Real.eulerMascheroniConstant / 2 := by
  have h := integral_map (μ := properComplexGaussianScalar) (φ := fun z : ℂ ↦ ‖z‖ ^ 2)
    (f := Real.log) (by fun_prop) Real.measurable_log.aestronglyMeasurable
  rw [map_norm_sq_properComplexGaussianScalar, integral_log_expMeasure one_pos, Real.log_one,
    sub_zero] at h
  simp only [Real.log_pow, Nat.cast_ofNat, integral_const_mul] at h
  linarith

/-- `E exp(-v ‖w + s ζ‖²)` for a standard complex Gaussian `ζ` and real `v` with `1 + v s² > 0`.
In particular `v` may be negative: these are the exponential moments of `‖w + s ζ‖²`. -/
theorem integral_exp_neg_mul_norm_add_sq_properComplexGaussianScalar (w : ℂ)
    (s : ℝ) {v : ℝ} (hv : 0 < 1 + v * s ^ 2) :
    ∫ z, Real.exp (-(v * ‖w + (s : ℂ) * z‖ ^ 2)) ∂properComplexGaussianScalar =
      (1 + v * s ^ 2)⁻¹ * Real.exp (-(v * ‖w‖ ^ 2 / (1 + v * s ^ 2))) := by
  set b : ℝ := 1 + v * s ^ 2 with hb
  have hb0 : 0 < b := hv
  have hpt (z : ℂ) : Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) *
      Real.exp (-(v * ‖w + (s : ℂ) * z‖ ^ 2)) =
      Real.pi⁻¹ * Real.exp (-(v * ‖w‖ ^ 2)) *
        Real.exp (-b * ‖z‖ ^ 2 + -(2 * v * s) * inner ℝ w z) := by
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Complex.real_smul,
      norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right, hb]
    ring_nf
  have hG : ∫ z : ℂ, Real.exp (-b * ‖z‖ ^ 2 + -(2 * v * s) * inner ℝ w z) =
      Real.pi / b * Real.exp ((2 * v * s) ^ 2 * ‖w‖ ^ 2 / (4 * b)) := by
    have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (b : ℂ))
      (by simpa using hb0) (-(2 * v * s) : ℂ) w
    rw [Complex.finrank_real_complex] at h
    norm_num only [Nat.cast_ofNat, div_self, Complex.cpow_one] at h
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    push_cast
    rw [h, neg_sq]
  rw [properComplexGaussianScalar_eq_withDensity]
  simp_rw [div_eq_inv_mul (Real.exp _) Real.pi]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have h0 (z : ℂ) : (ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))).toReal =
      Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) := ENNReal.toReal_ofReal (by positivity)
  simp only [h0, smul_eq_mul, hpt]
  rw [integral_const_mul, hG]
  have he : Real.exp (-(v * ‖w‖ ^ 2 / b)) =
      Real.exp (-(v * ‖w‖ ^ 2)) * Real.exp ((2 * v * s) ^ 2 * ‖w‖ ^ 2 / (4 * b)) := by
    rw [← Real.exp_add]
    congr 1
    rw [hb]
    have hb1 : 1 + v * s ^ 2 ≠ 0 := hb ▸ hb0.ne'
    field_simp
    ring
  rw [he]
  field_simp

/-- The joint Laplace transform of `‖X‖²` and `‖Y‖²`, where `X = ζ₁` and
`Y = conj θ ζ₁ + (1 - ‖θ‖²)^{1/2} ζ₂` with `ζ₁, ζ₂` independent standard complex Gaussians, so
that `E X conj Y = θ`. -/
theorem integral_exp_neg_pair_properComplexGaussianScalar {θ : ℂ}
    (hθ : ‖θ‖ ≤ 1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∫ p : ℂ × ℂ, Real.exp (-(u * ‖p.1‖ ^ 2)) *
        Real.exp (-(v * ‖conj θ * p.1 + (√(1 - ‖θ‖ ^ 2) : ℂ) * p.2‖ ^ 2))
        ∂properComplexGaussianScalar.prod properComplexGaussianScalar =
      ((1 + u) * (1 + v) - u * v * ‖θ‖ ^ 2)⁻¹ := by
  have ht : ‖θ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg θ) hθ
  have hs : √(1 - ‖θ‖ ^ 2) ^ 2 = 1 - ‖θ‖ ^ 2 := Real.sq_sqrt (by linarith)
  set b : ℝ := 1 + v * (1 - ‖θ‖ ^ 2) with hb
  have hb0 : 0 < b := by
    have := mul_nonneg hv (sub_nonneg.2 ht)
    positivity
  set c : ℝ := u + v * ‖θ‖ ^ 2 / b with hc
  have hc0 : 0 ≤ c := by positivity
  rw [integral_prod]
  swap
  · refine Integrable.of_bound (by fun_prop) 1 (.of_forall fun p ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [← Real.exp_add, Real.exp_le_one_iff]
    exact add_nonpos (neg_nonpos.2 (by positivity)) (neg_nonpos.2 (by positivity))
  have hin (x : ℂ) : ∫ z, Real.exp (-(u * ‖x‖ ^ 2)) *
      Real.exp (-(v * ‖conj θ * x + (√(1 - ‖θ‖ ^ 2) : ℂ) * z‖ ^ 2)) ∂properComplexGaussianScalar
      = b⁻¹ * Real.exp (-(c * ‖(0 : ℂ) + ((1 : ℝ) : ℂ) * x‖ ^ 2)) := by
    rw [integral_const_mul,
      integral_exp_neg_mul_norm_add_sq_properComplexGaussianScalar _ _ (by positivity), hs, ← hb,
      mul_left_comm, ← Real.exp_add, norm_mul, RCLike.norm_conj, Complex.ofReal_one, one_mul,
      zero_add, hc]
    ring_nf
  simp only [hin]
  rw [integral_const_mul,
    integral_exp_neg_mul_norm_add_sq_properComplexGaussianScalar _ _ (by positivity)]
  simp only [norm_zero, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_div, neg_zero, Real.exp_zero]
  rw [← mul_inv]
  congr 1
  rw [hc, hb]
  rw [hb] at hb0
  field_simp
  ring

end AnalysisToolkit
