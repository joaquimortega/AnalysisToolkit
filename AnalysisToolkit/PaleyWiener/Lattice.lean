/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.PaleyWiener.Theorem
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Paley–Wiener space on a lattice

Sampling and interpolation on the lattices `a + hℤ` for `PW_t²` (the type is counted in radians,
the Nyquist spacing is `π / t`).

* `hasSum_norm_sq_lattice_of_mem_paleyWienerLp_two`,
  `ofReal_mul_tsum_enorm_sq_lattice_of_mem_paleyWienerLp_two`: for `f ∈ PW_t²` and `h > 0` with
  `h t ≤ π`, `h ∑_k |f(a + kh)|² = ∫_ℝ |f|²`.
* `exists_hilbertBasis_paleyWienerFunction`: a Hilbert basis of `L²(-t, t)` in which the coordinates
  are the normalized values of the Paley–Wiener transform on the lattice `a + (π/t)ℤ`.
* `existsUnique_mem_paleyWienerLp_two_lattice`: every `v ∈ ℓ²(ℤ)` is the sequence
  `(f(a + kπ/t))_k` of a unique `f ∈ PW_t²`.

**Provenance.** `DensitiesHarmonicMeasure/PaleyWiener.lean` of MR2277823 (`exists_latticeBasis`,
`MemPW.tsum_lattice`; same author, Apache-2.0), with type `t` and spacing `h` in place of `πτ` and
`1 / d`, with a shift `a` (as in `FourierFrames/Cited/PaleyWiener/Part1.lean` of MR1923965) and
with Tau Ceti's `paleyWienerFunction`. The interpolation statement is new.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TauCeti
open scoped ENNReal Real ComplexConjugate InnerProductSpace

namespace AnalysisToolkit

variable {f : ℂ → ℂ} {t h : ℝ}

/-- Parseval's identity on the lattice `a + (π/t)ℤ` for the Paley–Wiener transform of a density
`φ ∈ L²(-t, t)`. -/
theorem hasSum_norm_sq_paleyWienerFunction_lattice (ht : 0 < t) (a : ℝ) {φ : ℝ → ℂ}
    (hφ : MemLp φ 2 (volume.restrict (Ioc (-t) t))) :
    HasSum (fun k : ℤ ↦ ‖paleyWienerFunction t φ ((a + k * (π / t) : ℝ) : ℂ)‖ ^ 2)
      (2 * t * ∫ s in -t..t, ‖φ s‖ ^ 2) := by
  have hab : -t < t := neg_lt_self ht
  set g : ℝ → ℂ := fun s ↦ φ s * exp (I * s * a) with hg
  have hng (s : ℝ) : ‖g s‖ = ‖φ s‖ := by simp [hg, norm_exp]
  have hgL : MemLp g 2 (volume.restrict (Ioc (-t) t)) :=
    hφ.congr_norm (hφ.aestronglyMeasurable.mul (by fun_prop)) (.of_forall fun s ↦ (hng s).symm)
  have hcoef (k : ℤ) : paleyWienerFunction t φ ((a + k * (π / t) : ℝ) : ℂ)
      = (2 * t : ℝ) * AddCircle.fourierCoeffOn hab g (-k) := by
    have hint : (∫ s in -t..t, AddCircle.fourier (- -k) (s : AddCircle (t - -t)) • g s)
        = paleyWienerFunction t φ ((a + k * (π / t) : ℝ) : ℂ) := by
      rw [paleyWienerFunction_def]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [neg_neg, AddCircle.fourier_coe_apply, smul_eq_mul, hg]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      have : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
      push_cast
      field_simp
      ring
    rw [AddCircle.fourierCoeffOn_eq_integral, hint, Complex.real_smul, ← mul_assoc, ← ofReal_mul,
      show 2 * t * (1 / (t - -t)) = 1 by field_simp; ring, ofReal_one, one_mul]
  have hsum := ((Equiv.neg ℤ).hasSum_iff.2 (AddCircle.hasSum_sq_fourierCoeffOn hab hgL)).mul_left
    ((2 * t) ^ 2)
  simp only [Function.comp_def, Equiv.neg_apply, hng, smul_eq_mul] at hsum
  have hval : (2 * t) ^ 2 * ((t - -t)⁻¹ * ∫ s in -t..t, ‖φ s‖ ^ 2)
      = 2 * t * ∫ s in -t..t, ‖φ s‖ ^ 2 := by
    rw [sub_neg_eq_add, ← two_mul]
    field_simp
  rw [hval] at hsum
  have hnorm (k : ℤ) : ‖paleyWienerFunction t φ ((a + k * (π / t) : ℝ) : ℂ)‖ ^ 2
      = (2 * t) ^ 2 * ‖AddCircle.fourierCoeffOn hab g (-k)‖ ^ 2 := by
    rw [hcoef, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  simpa only [hnorm] using hsum

/-- **Sampling identity** on a lattice: for `f ∈ PW_t²`, a spacing `h > 0` with `h t ≤ π` and
a shift `a`, `∑_k |f(a + kh)|² = h⁻¹ ∫_ℝ |f|²`. -/
theorem hasSum_norm_sq_lattice_of_mem_paleyWienerLp_two (hf : f ∈ paleyWienerLp t 2) (h0 : 0 < h)
    (hh : h * t ≤ π) (a : ℝ) :
    HasSum (fun k : ℤ ↦ ‖f ((a + k * h : ℝ) : ℂ)‖ ^ 2) (h⁻¹ * ∫ x : ℝ, ‖f x‖ ^ 2) := by
  obtain ⟨T, hT, rfl⟩ : ∃ T : ℝ, 0 < T ∧ h = π / T :=
    ⟨π / h, by positivity, (div_div_cancel₀ Real.pi_ne_zero).symm⟩
  have htT : t ≤ T := by
    rwa [div_mul_eq_mul_div, div_le_iff₀ hT, mul_le_mul_iff_right₀ Real.pi_pos] at hh
  obtain ⟨φ, hφ, rfl⟩ := (mem_paleyWienerLp_two_iff hT.le).1 (paleyWienerLp_mono_type htT hf)
  have hval : (π / T)⁻¹ * ∫ x : ℝ, ‖paleyWienerFunction T φ x‖ ^ 2
      = 2 * T * ∫ s in -T..T, ‖φ s‖ ^ 2 := by
    rw [integral_norm_paleyWienerFunction_sq hT.le hφ]
    field_simp
  rw [hval]
  exact hasSum_norm_sq_paleyWienerFunction_lattice hT a hφ

/-- **Sampling identity** on a lattice, with Lebesgue integrals: for `f ∈ PW_t²`, a spacing
`h > 0` with `h t ≤ π` and a shift `a`, `h ∑_k |f(a + kh)|² = ∫_ℝ |f|²`. -/
theorem ofReal_mul_tsum_enorm_sq_lattice_of_mem_paleyWienerLp_two (hf : f ∈ paleyWienerLp t 2)
    (h0 : 0 < h) (hh : h * t ≤ π) (a : ℝ) :
    ENNReal.ofReal h * ∑' k : ℤ, ‖f ((a + k * h : ℝ) : ℂ)‖ₑ ^ 2 = ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 := by
  have hsum := hasSum_norm_sq_lattice_of_mem_paleyWienerLp_two hf h0 hh a
  have hint : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hf.2.2.aestronglyMeasurable).1 hf.2.2
  have he (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable, hsum.tsum_eq,
    ← ENNReal.ofReal_mul h0.le, mul_inv_cancel_left₀ h0.ne',
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]

/-- The inner product with a normalized exponential is a value of the Paley–Wiener transform. -/
private theorem inner_toLp_const_mul_cexp (ht : 0 ≤ t) {c : ℂ} (hc : conj c = c) {x : ℝ}
    (hmem : MemLp (fun s : ℝ ↦ c * exp (I * s * (-x : ℝ))) 2 (volume.restrict (Ioc (-t) t)))
    (φ : Lp ℂ 2 (volume.restrict (Ioc (-t) t))) :
    ⟪hmem.toLp _, φ⟫_ℂ = c * paleyWienerFunction t φ (x : ℂ) := by
  rw [L2.inner_def, paleyWienerFunction_def, intervalIntegral.integral_of_le (neg_le_self ht),
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hmem.coeFn_toLp] with s hs
  have hconj : conj (I * s * (-x : ℝ)) = I * s * (x : ℂ) := by
    simp only [map_mul, map_neg, conj_I, conj_ofReal, ofReal_neg]
    ring
  rw [hs, RCLike.inner_apply, map_mul, hc, ← exp_conj, hconj]
  ring

/-- The normalized exponentials of the lattice `a + (π/t)ℤ` are orthonormal in `L²(-t, t)`. -/
private theorem orthonormal_toLp_lattice (ht : 0 < t) (a : ℝ)
    (hmem : ∀ k : ℤ, MemLp (fun s : ℝ ↦
      (√(2 * t) : ℂ)⁻¹ * exp (I * s * (-(a + k * (π / t)) : ℝ))) 2
      (volume.restrict (Ioc (-t) t)))
    (hinner : ∀ (k : ℤ) (φ : Lp ℂ 2 (volume.restrict (Ioc (-t) t))), ⟪(hmem k).toLp _, φ⟫_ℂ =
      (√(2 * t) : ℂ)⁻¹ * paleyWienerFunction t φ ((a + k * (π / t) : ℝ) : ℂ)) :
    Orthonormal ℂ fun k ↦ (hmem k).toLp _ := by
  set c : ℂ := (√(2 * t) : ℂ)⁻¹ with hc
  set x : ℤ → ℝ := fun k ↦ a + k * (π / t) with hx
  set v : ℤ → Lp ℂ 2 (volume.restrict (Ioc (-t) t)) := fun k ↦ (hmem k).toLp _
  have hc2 : c * c * (2 * t : ℝ) = 1 := by
    rw [hc, ← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (by positivity)]
    exact inv_mul_cancel₀ (ofReal_ne_zero.2 (by positivity))
  have hpw (j k : ℤ) : paleyWienerFunction t (v k) (x j : ℂ)
      = c * paleyWienerFunction t (fun s : ℝ ↦ exp (I * s * (-x k : ℝ))) (x j : ℂ) := by
    rw [show paleyWienerFunction t (v k)
        = paleyWienerFunction t (c • fun s : ℝ ↦ exp (I * s * (-x k : ℝ))) from
      paleyWienerFunction_congr_ae_restrict ht.le (hmem k).coeFn_toLp,
      paleyWienerFunction_smul, Pi.smul_apply, smul_eq_mul]
  rw [orthonormal_iff_ite]
  intro j k
  rw [hinner, hpw, ← mul_assoc]
  split_ifs with hjk
  · subst hjk
    have h1 : paleyWienerFunction t (fun s : ℝ ↦ exp (I * s * (-x j : ℝ))) (x j : ℂ)
        = (2 * t : ℝ) := by
      have h2 (s : ℝ) : exp (I * s * (-x j : ℝ)) * exp (I * s * (x j : ℂ)) = 1 := by
        rw [← Complex.exp_add, ofReal_neg, mul_neg, neg_add_cancel, Complex.exp_zero]
      rw [paleyWienerFunction_def]
      simp only [h2, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul]
      rw [Complex.real_smul, mul_one]
    rw [h1, hc2]
  · have hjk' : ((j - k : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hjk
    have h1 : (x j : ℂ) + (-x k : ℝ) = (((j - k : ℤ) : ℝ) * (π / t) : ℝ) := by
      rw [← ofReal_add]
      congr 1
      simp only [hx]
      push_cast
      ring
    have h2 : (x j : ℂ) + (-x k : ℝ) ≠ 0 := by
      rw [h1, ofReal_ne_zero]
      exact mul_ne_zero hjk' (by positivity)
    have h3 : t * (((j - k : ℤ) : ℝ) * (π / t)) = ((j - k : ℤ) : ℝ) * π := by
      field_simp
    rw [paleyWienerFunction_cexp_mul _ h2, h1, ← ofReal_mul, h3, ← ofReal_sin,
      Real.sin_int_mul_pi, ofReal_zero, mul_zero, zero_div, mul_zero]

/-- A density of `L²(-t, t)` whose Paley–Wiener transform vanishes on the lattice is zero. -/
private theorem eq_zero_of_forall_paleyWienerFunction_lattice (ht : 0 < t) (a : ℝ)
    (φ : Lp ℂ 2 (volume.restrict (Ioc (-t) t)))
    (h0 : ∀ k : ℤ, paleyWienerFunction t φ ((a + k * (π / t) : ℝ) : ℂ) = 0) : φ = 0 := by
  have hsum := hasSum_norm_sq_paleyWienerFunction_lattice ht a (Lp.memLp φ)
  simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsum
  have h2 := hsum.unique hasSum_zero
  rw [intervalIntegral.integral_of_le (neg_le_self ht.le), Lp.integral_norm_sq_eq_norm_sq] at h2
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 h2).resolve_left (by positivity)))

/-- There is a Hilbert basis of `L²(-t, t)` in which the coordinates of a density are the normalized
values of its Paley–Wiener transform on the lattice `a + (π/t)ℤ`. Its vectors are the exponentials
`s ↦ (2t)^{-1/2} e^{-is(a + kπ/t)}`, `k ∈ ℤ`; the statement gives only the coordinates, which
determine them. -/
theorem exists_hilbertBasis_paleyWienerFunction (ht : 0 < t) (a : ℝ) :
    ∃ e : HilbertBasis ℤ ℂ (Lp ℂ 2 (volume.restrict (Ioc (-t) t))),
      ∀ (φ : Lp ℂ 2 (volume.restrict (Ioc (-t) t))) (k : ℤ),
        e.repr φ k = (√(2 * t) : ℂ)⁻¹ * paleyWienerFunction t φ ((a + k * (π / t) : ℝ) : ℂ) := by
  set c : ℂ := (√(2 * t) : ℂ)⁻¹ with hc
  set x : ℤ → ℝ := fun k ↦ a + k * (π / t)
  have hcc : conj c = c := by rw [hc, map_inv₀, conj_ofReal]
  have hmem (k : ℤ) : MemLp (fun s : ℝ ↦ c * exp (I * s * (-x k : ℝ))) 2
      (volume.restrict (Ioc (-t) t)) :=
    MemLp.of_bound (by fun_prop) ‖c‖ (.of_forall fun s ↦ by simp [norm_exp])
  set v : ℤ → Lp ℂ 2 (volume.restrict (Ioc (-t) t)) := fun k ↦ (hmem k).toLp _
  have hinner (k : ℤ) (φ : Lp ℂ 2 (volume.restrict (Ioc (-t) t))) :
      ⟪v k, φ⟫_ℂ = c * paleyWienerFunction t φ (x k : ℂ) :=
    inner_toLp_const_mul_cexp ht.le hcc (hmem k) φ
  have hon : Orthonormal ℂ v := orthonormal_toLp_lattice ht a hmem hinner
  have hc0 : c ≠ 0 := inv_ne_zero (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity)))
  have hbot : (Submodule.span ℂ (range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    refine eq_zero_of_forall_paleyWienerFunction_lattice ht a φ fun k ↦ ?_
    have h1 : ⟪v k, φ⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self k)) hφ
    rw [hinner] at h1
    exact (mul_eq_zero.1 h1).resolve_left hc0
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hon hbot, fun φ k ↦ ?_⟩
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.coe_mkOfOrthogonalEqBot, hinner]

/-- **Interpolation** on the lattice of spacing `π / t`: for `v ∈ ℓ²(ℤ)` there is exactly one
`f ∈ PW_t²` with `f(a + kπ/t) = v k` for all `k`. -/
theorem existsUnique_mem_paleyWienerLp_two_lattice (ht : 0 < t) (a : ℝ) {v : ℤ → ℂ}
    (hv : Memℓp v 2) :
    ∃! f : ℂ → ℂ, f ∈ paleyWienerLp t 2 ∧ ∀ k : ℤ, f ((a + k * (π / t) : ℝ) : ℂ) = v k := by
  obtain ⟨e, he⟩ := exists_hilbertBasis_paleyWienerFunction ht a
  set c : ℂ := (√(2 * t) : ℂ)⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity)))
  set w : lp (fun _ : ℤ ↦ ℂ) 2 := c • ⟨v, hv⟩ with hw
  refine ⟨paleyWienerFunction t (e.repr.symm w),
    ⟨paleyWienerFunction_mem_paleyWienerLp ht.le (Lp.memLp _), fun k ↦ ?_⟩, ?_⟩
  · have h1 := he (e.repr.symm w) k
    rw [e.repr.apply_symm_apply, hw, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
    exact (mul_left_cancel₀ hc0 h1).symm
  · rintro g ⟨hg, hgv⟩
    obtain ⟨φ, hφ, rfl⟩ := (mem_paleyWienerLp_two_iff ht.le).1 hg
    have hrep : paleyWienerFunction t (hφ.toLp φ) = paleyWienerFunction t φ :=
      paleyWienerFunction_congr_ae_restrict ht.le hφ.coeFn_toLp
    have h1 : e.repr (hφ.toLp φ) = w := by
      refine lp.ext (funext fun k ↦ ?_)
      rw [he, hrep, hgv, hw, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [← hrep, ← h1, e.repr.symm_apply_apply]

end AnalysisToolkit
