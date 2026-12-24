/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Rotations
import TauCeti.Analysis.SpecialFunctions.Beta.Complex

/-!
# Polynomials of degree at most `n` with the spherical weight, and their reproducing kernel

The norm of a polynomial `p` of degree at most `n` is `∫ |p(z)|² / (1 + |z|²)ⁿ dμ(z)`, with
`μ = chordalMeasure`. It is the norm in `L²(μ)` of the weighted function
`F(z) = p(z) / (1 + |z|²)^(n/2)`, and the statements are given for these functions.

## Main definitions

* `IsWeightedPolynomial n F`: `F(z) = p(z) / (1 + |z|²)^(n/2)` with `p.natDegree ≤ n`.
* `sphereCoherentVector n z`: the vector of `ℂ^(n+1)` whose coordinates are the conjugates of the
  orthonormal functions `√((n + 1) (n choose k)) zᵏ / (1 + |z|²)^(n/2)`.
* `rotatePolynomial a b n p = ∑ₖ pₖ (a X + b)ᵏ (-b̄ X + ā)ⁿ⁻ᵏ`.

## Main results

* `inner_sphereCoherentVector`: `⟨Φ(z), Φ(w)⟩ = (n + 1) chordalCoh z w ^ n`.
* `integral_inner_sphereCoherentVector`: `∫ ⟨u, Φ x⟩ ⟨Φ x, v⟩ dμ = ⟨u, v⟩` (a coherent system).
* `isWeightedPolynomial_iff_exists_inner`.
* `IsWeightedPolynomial.reproducing`: `F ζ = (n + 1) ∫ chordalCoh ζ z ^ n F z dμ(z)`.
* `IsWeightedPolynomial.norm_sq_le`: `|F z|² ≤ (n + 1) ∫ |F|² dμ`.
* `integral_reproducing_polynomial`, `norm_eval_sq_div_le`: the same for polynomials.
* `integral_rotatePolynomial`: rotations act isometrically.

## Other normalizations

With the scalar product `⟨p, q⟩ = (n + 1) ∫ p q̄ / (1 + |z|²)ⁿ dμ`, for which `‖1‖ = 1`, the kernel
is `(1 + z w̄)ⁿ`, the orthonormal basis is `√(n choose k) zᵏ`, and
`|p(z)|² / (1 + |z|²)ⁿ ≤ ‖p‖²`. Here the factor `n + 1` is in the kernel
`(n + 1) (1 + z w̄)ⁿ` and not in the measure.

**Provenance.** `SamplingPolynomials/{Sections,Defs}.lean` of MR3887776 (same author, Apache-2.0);
names changed (`IsSection`, `coherentVector` there); the pointwise bound and the rotations of
polynomials are new.
-/

public section

open MeasureTheory Set Polynomial
open scoped ComplexConjugate

namespace AnalysisToolkit

/-- `√(1 + |z|²)` is positive. -/
private lemma sqrt_one_add_pos (z : ℂ) : 0 < √(1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (by positivity)

/-- The denominator of a weighted polynomial is not zero. -/
private lemma sqrt_pow_ne (n : ℕ) (z : ℂ) : ((√(1 + ‖z‖ ^ 2) ^ n : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (pow_ne_zero _ (sqrt_one_add_pos z).ne')

/-- The square of the denominator. -/
private lemma sqrt_pow_sq (n : ℕ) (z : ℂ) : (√(1 + ‖z‖ ^ 2) ^ n) ^ 2 = (1 + ‖z‖ ^ 2) ^ n := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by positivity)]

/-- The `n`-th power of `chordalCoh`, with the two denominators separated. -/
private lemma chordalCoh_pow_eq (n : ℕ) (z w : ℂ) :
    chordalCoh z w ^ n = (1 + z * conj w) ^ n /
      (((√(1 + ‖z‖ ^ 2) ^ n : ℝ) : ℂ) * ((√(1 + ‖w‖ ^ 2) ^ n : ℝ) : ℂ)) := by
  rw [chordalCoh, div_pow]
  push_cast
  rw [mul_pow]

/-- The square of the modulus of `x / (1 + |z|²)^(n/2)`. -/
theorem norm_sq_div_sqrt_one_add_pow (n : ℕ) (x z : ℂ) :
    ‖x / (√(1 + ‖z‖ ^ 2) ^ n : ℝ)‖ ^ 2 = ‖x‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (sqrt_one_add_pos z).le n),
    div_pow, sqrt_pow_sq]

/-- `F(z) = p(z) / (1 + |z|²)^(n/2)` for a polynomial `p` of degree at most `n`. -/
@[expose] def IsWeightedPolynomial (n : ℕ) (F : ℂ → ℂ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, F z = p.eval z / (√(1 + ‖z‖ ^ 2) ^ n : ℝ)

variable {n : ℕ} {F G : ℂ → ℂ}

/-- A polynomial of degree at most `n`, divided by the weight. -/
theorem isWeightedPolynomial_eval {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    IsWeightedPolynomial n fun z ↦ p.eval z / (√(1 + ‖z‖ ^ 2) ^ n : ℝ) :=
  ⟨p, hp, fun _ ↦ rfl⟩

/-- Weighted polynomials are continuous. -/
theorem IsWeightedPolynomial.continuous (hF : IsWeightedPolynomial n F) : Continuous F := by
  obtain ⟨p, -, h⟩ := hF
  rw [funext h]
  exact p.continuous.div (by fun_prop) fun z ↦ sqrt_pow_ne n z

/-- Linear combinations of weighted polynomials are weighted polynomials. -/
theorem isWeightedPolynomial_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} (a : ι → ℂ)
    (h : ∀ i ∈ s, IsWeightedPolynomial n (F i)) :
    IsWeightedPolynomial n fun z ↦ ∑ i ∈ s, a i * F i z := by
  choose! p hp hF using h
  refine ⟨∑ i ∈ s, Polynomial.C (a i) * p i,
    natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (natDegree_C_mul_le _ _).trans (hp i hi),
    fun z ↦ ?_⟩
  rw [eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hF i hi, eval_mul, eval_C, mul_div_assoc]

/-- The product of weighted polynomials of degrees `n` and `m` has degree `n + m`. -/
theorem IsWeightedPolynomial.mul {m : ℕ} (hF : IsWeightedPolynomial n F)
    (hG : IsWeightedPolynomial m G) : IsWeightedPolynomial (n + m) fun z ↦ F z * G z := by
  obtain ⟨p, hp, hF⟩ := hF
  obtain ⟨q, hq, hG⟩ := hG
  refine ⟨p * q, natDegree_mul_le.trans (Nat.add_le_add hp hq), fun z ↦ ?_⟩
  change F z * G z = _
  rw [hF, hG, eval_mul, pow_add, Complex.ofReal_mul, div_mul_div_comm]

/-- The kernels are weighted polynomials. -/
theorem isWeightedPolynomial_chordalCoh_pow (n : ℕ) (w : ℂ) :
    IsWeightedPolynomial n fun z ↦ chordalCoh z w ^ n := by
  refine ⟨Polynomial.C (((√(1 + ‖w‖ ^ 2) ^ n : ℝ) : ℂ))⁻¹ *
    (Polynomial.C (conj w) * X + Polynomial.C 1) ^ n, ?_, fun z ↦ ?_⟩
  · refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
    exact (Nat.mul_le_mul_left n natDegree_linear_le).trans_eq (mul_one n)
  · change chordalCoh z w ^ n = _
    rw [chordalCoh_pow_eq, eval_mul, eval_C, eval_pow, eval_add, eval_mul, eval_C, eval_C, eval_X,
      add_comm (conj w * z), mul_comm (conj w)]
    ring

/-- The vectors `Φ z` with `⟨Φ z, Φ w⟩ = (n + 1) chordalCoh z w ^ n`: the coordinates are the
conjugates of the functions `√((n + 1) (n choose k)) zᵏ / (1 + |z|²)^(n/2)`, orthonormal in
`L²(chordalMeasure)`. -/
@[expose] noncomputable def sphereCoherentVector (n : ℕ) (z : ℂ) :
    EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 fun k ↦
    (√((n + 1) * n.choose k) : ℝ) * conj z ^ (k : ℕ) / (√(1 + ‖z‖ ^ 2) ^ n : ℝ)

/-- The scalar products of the vectors `Φ z` are the values of the kernel. -/
theorem inner_sphereCoherentVector (n : ℕ) (z w : ℂ) :
    inner ℂ (sphereCoherentVector n z) (sphereCoherentVector n w) =
      (n + 1) * chordalCoh z w ^ n := by
  have h : ∀ k : Fin (n + 1),
      inner ℂ (sphereCoherentVector n z k) (sphereCoherentVector n w k) =
        (n + 1) * ((z * conj w) ^ (k : ℕ) * n.choose k) /
          (((√(1 + ‖z‖ ^ 2) ^ n : ℝ) : ℂ) * ((√(1 + ‖w‖ ^ 2) ^ n : ℝ) : ℂ)) := fun k ↦ by
    have hs : ((√((n + 1) * n.choose k) : ℝ) : ℂ) ^ 2 = (n + 1) * n.choose k := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      push_cast
      ring
    simp only [sphereCoherentVector, RCLike.inner_apply, map_div₀, map_mul, map_pow,
      Complex.conj_ofReal, Complex.conj_conj]
    rw [div_mul_div_comm, mul_comm (((√(1 + ‖w‖ ^ 2) ^ n : ℝ) : ℂ))]
    congr 1
    rw [mul_pow]
    linear_combination z ^ (k : ℕ) * conj w ^ (k : ℕ) * hs
  rw [PiLp.inner_apply]
  simp only [h]
  rw [← Finset.sum_div, ← Finset.mul_sum, chordalCoh_pow_eq, mul_div_assoc, add_comm (1 : ℂ),
    add_pow, Fin.sum_univ_eq_sum_range (fun k ↦ (z * conj w) ^ k * (n.choose k : ℂ))]
  simp only [one_pow, mul_one]

/-- `‖Φ z‖² = n + 1`. -/
theorem norm_sphereCoherentVector_sq (n : ℕ) (z : ℂ) :
    ‖sphereCoherentVector n z‖ ^ 2 = n + 1 := by
  have h := inner_sphereCoherentVector n z z
  rw [inner_self_eq_norm_sq_to_K, chordalCoh_self, one_pow, mul_one] at h
  have h' : ((‖sphereCoherentVector n z‖ ^ 2 : ℝ) : ℂ) = ((n + 1 : ℝ) : ℂ) := by simpa using h
  exact Complex.ofReal_injective h'

/-- The vectors `Φ z` depend continuously on `z`. -/
theorem continuous_sphereCoherentVector (n : ℕ) : Continuous (sphereCoherentVector n) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun _ ↦
    .div (by fun_prop) (by fun_prop) fun z ↦ sqrt_pow_ne n z

/-- The normalized monomials are continuous. -/
private lemma continuous_monomial (n j k : ℕ) :
    Continuous fun z : ℂ ↦ z ^ j * conj z ^ k / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ n :=
  .div (by fun_prop) (by fun_prop) fun z ↦
    pow_ne_zero _ (Complex.ofReal_ne_zero.2 (by positivity))

/-- **Orthogonality of the monomials**: `∫ zʲ z̄ᵏ (1 + |z|²)⁻ⁿ dμ = 0` for `j ≠ k`, where `μ` is
`chordalMeasure`. The integrand is integrable only if `j + k < 2 n + 2`; otherwise the integral is
`0` because Lean gives this value to the integral of a function that is not integrable. -/
theorem integral_pow_mul_conj_pow_of_ne (n : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    ∫ z, z ^ j * conj z ^ k / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ n ∂chordalMeasure = 0 := by
  set α : ℝ := Real.pi / ((j : ℝ) - k) with hα
  set a : ℂ := Complex.exp ((α / 2 : ℝ) * Complex.I) with ha
  have ha1 : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hab : ‖a‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by simp [ha1]
  have hrot : ∀ z, chordalRotation a 0 z = a ^ 2 * z := fun z ↦ by
    have h1 : conj a = a⁻¹ := (Complex.inv_eq_conj ha1).symm
    simp only [chordalRotation, map_zero, neg_zero, zero_mul, zero_add, add_zero, h1,
      div_inv_eq_mul]
    ring
  have hω : (a ^ 2) ^ j * conj (a ^ 2) ^ k = -1 := by
    have h0 : ((j : ℂ) - k) ≠ 0 := sub_ne_zero.2 (mod_cast hjk)
    rw [ha, ← Complex.exp_natCast_mul, ← Complex.exp_conj, ← Complex.exp_natCast_mul,
      ← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
    congr 1
    rw [map_mul, map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I, hα]
    push_cast
    field_simp
    ring
  set f : ℂ → ℂ := fun z ↦ z ^ j * conj z ^ k / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ n with hf
  have hf' : ∀ z, f (chordalRotation a 0 z) = -f z := fun z ↦ by
    have hn : ‖a ^ 2 * z‖ = ‖z‖ := by rw [norm_mul, norm_pow, ha1, one_pow, one_mul]
    simp only [hf, hrot, hn, mul_pow, map_mul]
    linear_combination (z ^ j * conj z ^ k / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ n) * hω
  have hmp := measurePreserving_chordalRotation hab
  have h := integral_map (μ := chordalMeasure) (f := f) hmp.measurable.aemeasurable
    (continuous_monomial n j k).aestronglyMeasurable
  rw [hmp.map_eq] at h
  simp only [hf', integral_neg] at h
  exact CharZero.eq_neg_self_iff.1 h

/-- **Norms of the monomials**: `∫ |z|^(2k) (1 + |z|²)⁻ⁿ dμ = 1 / ((n + 1) (n choose k))`. -/
theorem integral_norm_pow_div_one_add_pow {n k : ℕ} (hk : k ≤ n) :
    ∫ z, ‖z‖ ^ (2 * k) / (1 + ‖z‖ ^ 2) ^ n ∂chordalMeasure =
      1 / (((n : ℝ) + 1) * n.choose k) := by
  set φ : ℝ → ℝ := fun t ↦ t ^ k * (1 - t) ^ (n - k) with hφ
  have hφc : Continuous φ := by fun_prop
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ t := fun t ht ↦
    mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (by linarith [ht.2]) _)
  have hz : ∀ z : ℂ, ‖z‖ ^ (2 * k) / (1 + ‖z‖ ^ 2) ^ n = φ (chordalDist z 0 ^ 2) := fun z ↦ by
    have h2 : chordalDist z 0 ^ 2 = ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) := by
      rw [chordalDist_sq_eq, sub_zero, norm_zero, zero_pow two_ne_zero, add_zero, mul_one]
    have h3 : 1 - ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) = 1 / (1 + ‖z‖ ^ 2) := by
      field_simp
      ring
    simp only [hφ, h2, h3]
    rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add,
      Nat.add_sub_cancel' hk, pow_mul]
  have hi : ∫ z, φ (chordalDist z 0 ^ 2) ∂chordalMeasure = ∫ t in (0 : ℝ)..1, φ t :=
    integral_comp_chordalDist_sq hφc h0 0
  have hb : ∫ t in (0 : ℝ)..1, φ t =
      (k.factorial * (n - k).factorial : ℝ) / (n + 1).factorial := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    simp only [hφ]
    push_cast
    rw [Complex.integral_pow_mul_one_sub_pow, Nat.add_sub_cancel' hk]
  have hfac : ((n + 1).factorial : ℝ) =
      (n + 1) * n.choose k * (k.factorial * (n - k).factorial) := by
    rw [Nat.factorial_succ, ← Nat.choose_mul_factorial_mul_factorial hk]
    push_cast
    ring
  simp only [hz]
  rw [hi, hb, hfac, div_mul_cancel_right₀ (by positivity), one_div]

/-- The coordinates of `Φ` are orthonormal in `L²(chordalMeasure)`. -/
private lemma integral_sphereCoherentVector_mul_conj (n : ℕ) (j k : Fin (n + 1)) :
    ∫ z, sphereCoherentVector n z j * conj (sphereCoherentVector n z k) ∂chordalMeasure =
      if j = k then 1 else 0 := by
  set c : Fin (n + 1) → ℝ := fun i ↦ √((n + 1) * n.choose i) with hc
  have h : ∀ z, sphereCoherentVector n z j * conj (sphereCoherentVector n z k) =
      (c j * c k : ℂ) * (z ^ (k : ℕ) * conj z ^ (j : ℕ) / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ n) := by
    intro z
    have hs : ((√(1 + ‖z‖ ^ 2) ^ n : ℝ) : ℂ) * ((√(1 + ‖z‖ ^ 2) ^ n : ℝ) : ℂ) =
        ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ n := by
      rw [← Complex.ofReal_mul, ← sq, sqrt_pow_sq, Complex.ofReal_pow]
    simp only [sphereCoherentVector, map_div₀, map_mul, map_pow, Complex.conj_ofReal,
      Complex.conj_conj, hc]
    rw [div_mul_div_comm, hs]
    ring
  simp only [h]
  rw [integral_const_mul]
  split_ifs with hjk
  · subst hjk
    have h1 : ∀ z : ℂ, z ^ (j : ℕ) * conj z ^ (j : ℕ) / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ n =
        ((‖z‖ ^ (2 * (j : ℕ)) / (1 + ‖z‖ ^ 2) ^ n : ℝ) : ℂ) := fun z ↦ by
      rw [← mul_pow, Complex.mul_conj']
      push_cast
      rw [pow_mul]
    have h2 : c j * c j = (n + 1) * n.choose j := Real.mul_self_sqrt (by positivity)
    have h3 : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ j.isLt)
    simp only [h1]
    rw [integral_complex_ofReal, integral_norm_pow_div_one_add_pow (Nat.le_of_lt_succ j.isLt),
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, h2, mul_one_div_cancel (by positivity),
      Complex.ofReal_one]
  · rw [integral_pow_mul_conj_pow_of_ne n (fun e ↦ hjk (Fin.ext e.symm)), mul_zero]

/-- The functions `x ↦ ⟨Φ x, u⟩` are in `L²(chordalMeasure)`. -/
theorem memLp_inner_sphereCoherentVector (n : ℕ) (u : EuclideanSpace ℂ (Fin (n + 1))) :
    MemLp (fun x ↦ inner ℂ (sphereCoherentVector n x) u) 2 chordalMeasure := by
  refine MemLp.of_bound ((continuous_sphereCoherentVector n).inner
    continuous_const).aestronglyMeasurable (√(n + 1) * ‖u‖)
    (ae_of_all _ fun z ↦ (norm_inner_le_norm _ _).trans_eq ?_)
  rw [← norm_sphereCoherentVector_sq n z, Real.sqrt_sq (norm_nonneg _)]

/-- **The coherent system**: `∫ ⟨u, Φ x⟩ ⟨Φ x, v⟩ dμ(x) = ⟨u, v⟩`. -/
theorem integral_inner_sphereCoherentVector (n : ℕ) (u v : EuclideanSpace ℂ (Fin (n + 1))) :
    ∫ x, inner ℂ u (sphereCoherentVector n x) * inner ℂ (sphereCoherentVector n x) v
      ∂chordalMeasure = inner ℂ u v := by
  have hΦ := continuous_sphereCoherentVector n
  have hint : ∀ j k : Fin (n + 1), Integrable (fun z ↦ conj (u j) * v k *
      (sphereCoherentVector n z j * conj (sphereCoherentVector n z k))) chordalMeasure :=
      fun j k ↦ by
    have hc : ∀ i, Continuous fun z ↦ sphereCoherentVector n z i := fun i ↦
      (PiLp.continuous_apply 2 _ i).comp hΦ
    refine .of_bound (continuous_const.mul ((hc j).mul
      (Complex.continuous_conj.comp (hc k)))).aestronglyMeasurable
      (‖conj (u j) * v k‖ * (√(n + 1) * √(n + 1))) (ae_of_all _ fun z ↦ ?_)
    have hb : ∀ i, ‖sphereCoherentVector n z i‖ ≤ √(n + 1) := fun i ↦
      (PiLp.norm_apply_le _ i).trans_eq <| by
        rw [← norm_sphereCoherentVector_sq n z, Real.sqrt_sq (norm_nonneg _)]
    rw [norm_mul, norm_mul (sphereCoherentVector n z j),
      RCLike.norm_conj (sphereCoherentVector n z k)]
    gcongr
    exacts [hb j, hb k]
  have h : ∀ z, inner ℂ u (sphereCoherentVector n z) * inner ℂ (sphereCoherentVector n z) v =
      ∑ j, ∑ k, conj (u j) * v k *
        (sphereCoherentVector n z j * conj (sphereCoherentVector n z k)) := fun z ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [h]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint j k]
  simp only [integral_const_mul, integral_sphereCoherentVector_mul_conj, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, RCLike.inner_apply]
  ring

/-- `∫ |⟨Φ x, u⟩|² dμ(x) = ‖u‖²`. -/
theorem integral_norm_inner_sphereCoherentVector_sq (n : ℕ) (u : EuclideanSpace ℂ (Fin (n + 1))) :
    ∫ x, ‖inner ℂ (sphereCoherentVector n x) u‖ ^ 2 ∂chordalMeasure = ‖u‖ ^ 2 := by
  have h1 := integral_inner_sphereCoherentVector n u u
  have h2 : ∀ x, inner ℂ u (sphereCoherentVector n x) * inner ℂ (sphereCoherentVector n x) u =
      ((‖inner ℂ (sphereCoherentVector n x) u‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    rw [← inner_conj_symm u, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h2] at h1
  rw [integral_complex_ofReal, inner_self_eq_norm_sq_to_K] at h1
  exact Complex.ofReal_injective (h1.trans (Complex.ofReal_pow _ _).symm)

/-- The weighted polynomials of degree at most `n` are the functions `z ↦ ⟨Φ z, u⟩`. -/
theorem isWeightedPolynomial_iff_exists_inner :
    IsWeightedPolynomial n F ↔ ∃ u, ∀ z, F z = inner ℂ (sphereCoherentVector n z) u := by
  have hs : ∀ k : Fin (n + 1), ((√((n + 1) * n.choose k) : ℝ) : ℂ) ≠ 0 := fun k ↦ by
    have : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have h : ∀ (u : EuclideanSpace ℂ (Fin (n + 1))) z, inner ℂ (sphereCoherentVector n z) u =
      (∑ k : Fin (n + 1), u k * (√((n + 1) * n.choose k) : ℝ) * z ^ (k : ℕ)) /
        (√(1 + ‖z‖ ^ 2) ^ n : ℝ) := fun u z ↦ by
    rw [PiLp.inner_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [sphereCoherentVector, RCLike.inner_apply, map_div₀, map_mul, map_pow,
      Complex.conj_ofReal, Complex.conj_conj]
    ring
  constructor
  · rintro ⟨p, hp, hF⟩
    refine ⟨WithLp.toLp 2 fun k ↦ p.coeff k / (√((n + 1) * n.choose k) : ℝ), fun z ↦ ?_⟩
    rw [hF, h, eval_eq_sum_range' (Nat.lt_succ_of_le hp),
      ← Fin.sum_univ_eq_sum_range (fun k ↦ p.coeff k * z ^ k)]
    simp only [div_mul_cancel₀ _ (hs _)]
  · rintro ⟨u, hF⟩
    refine ⟨∑ k : Fin (n + 1),
      Polynomial.C (u k * (√((n + 1) * n.choose k) : ℝ)) * X ^ (k : ℕ),
      natDegree_sum_le_of_forall_le _ _ fun k _ ↦
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.isLt), fun z ↦ ?_⟩
    rw [hF, h, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]

/-- Weighted polynomials are in `L²(chordalMeasure)`. -/
theorem IsWeightedPolynomial.memLp (hF : IsWeightedPolynomial n F) : MemLp F 2 chordalMeasure := by
  obtain ⟨u, hu⟩ := isWeightedPolynomial_iff_exists_inner.1 hF
  rw [funext hu]
  exact memLp_inner_sphereCoherentVector n u

/-- **The reproducing formula**: `(n + 1) ∫ chordalCoh ζ z ^ n F z dμ(z) = F ζ`. -/
theorem IsWeightedPolynomial.reproducing (hF : IsWeightedPolynomial n F) (ζ : ℂ) :
    (n + 1) * ∫ z, chordalCoh ζ z ^ n * F z ∂chordalMeasure = F ζ := by
  obtain ⟨u, hu⟩ := isWeightedPolynomial_iff_exists_inner.1 hF
  rw [← integral_const_mul, hu ζ,
    ← integral_inner_sphereCoherentVector n (sphereCoherentVector n ζ) u]
  simp only [inner_sphereCoherentVector, hu, mul_assoc]

/-- **The pointwise bound**: `|F z|² ≤ (n + 1) ∫ |F|² dμ`. Equality holds for
`F = chordalCoh · z ^ n` (`integral_norm_chordalCoh_pow`). -/
theorem IsWeightedPolynomial.norm_sq_le (hF : IsWeightedPolynomial n F) (z : ℂ) :
    ‖F z‖ ^ 2 ≤ (n + 1) * ∫ w, ‖F w‖ ^ 2 ∂chordalMeasure := by
  obtain ⟨u, hu⟩ := isWeightedPolynomial_iff_exists_inner.1 hF
  simp only [hu]
  rw [integral_norm_inner_sphereCoherentVector_sq, ← norm_sphereCoherentVector_sq n z, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- The reproducing formula for polynomials of degree at most `n`, with the kernel
`(n + 1) (1 + w z̄)ⁿ`. -/
theorem integral_reproducing_polynomial {p : ℂ[X]} (hp : p.natDegree ≤ n) (w : ℂ) :
    (n + 1) * ∫ z, p.eval z * (1 + w * conj z) ^ n / ((1 + ‖z‖ ^ 2) ^ n : ℝ)
      ∂chordalMeasure = p.eval w := by
  have h : ∀ z, p.eval z * (1 + w * conj z) ^ n / ((1 + ‖z‖ ^ 2) ^ n : ℝ) =
      (√(1 + ‖w‖ ^ 2) ^ n : ℝ) *
        (chordalCoh w z ^ n * (p.eval z / (√(1 + ‖z‖ ^ 2) ^ n : ℝ))) := fun z ↦ by
    have hz := sqrt_pow_ne n z
    have hw := sqrt_pow_ne n w
    rw [chordalCoh_pow_eq, ← sqrt_pow_sq, Complex.ofReal_pow]
    field_simp
  simp only [h]
  rw [integral_const_mul, mul_left_comm, (isWeightedPolynomial_eval hp).reproducing w,
    mul_div_cancel₀ _ (sqrt_pow_ne n w)]

/-- The pointwise bound for polynomials of degree at most `n`. -/
theorem norm_eval_sq_div_le {p : ℂ[X]} (hp : p.natDegree ≤ n) (z : ℂ) :
    ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ≤
      (n + 1) * ∫ w, ‖p.eval w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ n ∂chordalMeasure := by
  simpa only [norm_sq_div_sqrt_one_add_pow] using (isWeightedPolynomial_eval hp).norm_sq_le z

/-! ## Rotations -/

/-- The polynomial `∑ₖ pₖ (a X + b)ᵏ (-b̄ X + ā)ⁿ⁻ᵏ`, that is,
`(-b̄ z + ā)ⁿ p (chordalRotation a b z)`. For `a = i / √(1 + |c|²)`, `b = -i c / √(1 + |c|²)`
(`chordalRotation_exchange`), `iⁿ` times it is
`((1 + c̄ z) / √(1 + |c|²))ⁿ p ((c - z) / (1 + c̄ z))`
away from the pole. -/
@[expose] noncomputable def rotatePolynomial (a b : ℂ) (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (p.coeff k) *
    (Polynomial.C a * X + Polynomial.C b) ^ k *
    (Polynomial.C (-conj b) * X + Polynomial.C (conj a)) ^ (n - k)

/-- The rotated polynomial has degree at most `n`. -/
theorem natDegree_rotatePolynomial_le (a b : ℂ) (n : ℕ) (p : ℂ[X]) :
    (rotatePolynomial a b n p).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have h : ∀ (c d : ℂ) (m : ℕ), ((Polynomial.C c * X + Polynomial.C d) ^ m).natDegree ≤ m :=
    fun c d m ↦ natDegree_pow_le.trans
      ((Nat.mul_le_mul_left m natDegree_linear_le).trans_eq (mul_one m))
  refine natDegree_mul_le.trans ?_
  refine (Nat.add_le_add ((natDegree_C_mul_le _ _).trans (h a b k))
    (h (-conj b) (conj a) (n - k))).trans ?_
  have := Finset.mem_range_succ_iff.1 hk
  omega

/-- The values of the rotated polynomial, away from the pole. -/
theorem eval_rotatePolynomial (a b : ℂ) {p : ℂ[X]} (hp : p.natDegree ≤ n) {z : ℂ}
    (hz : -conj b * z + conj a ≠ 0) :
    (rotatePolynomial a b n p).eval z =
      (-conj b * z + conj a) ^ n * p.eval (chordalRotation a b z) := by
  rw [rotatePolynomial, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hp),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X]
  have h := pow_sub_mul_pow (-conj b * z + conj a) (Finset.mem_range_succ_iff.1 hk)
  rw [chordalRotation, div_pow, ← h, mul_assoc ((-conj b * z + conj a) ^ (n - k)),
    mul_left_comm ((-conj b * z + conj a) ^ k), mul_div_cancel₀ _ (pow_ne_zero k hz)]
  ring

/-- The weighted modulus of the rotated polynomial, away from the pole. -/
theorem norm_eval_rotatePolynomial_sq_div {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) {z : ℂ} (hz : -conj b * z + conj a ≠ 0) :
    ‖(rotatePolynomial a b n p).eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n =
      ‖p.eval (chordalRotation a b z)‖ ^ 2 / (1 + ‖chordalRotation a b z‖ ^ 2) ^ n := by
  have : ‖-conj b * z + conj a‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have : (1 + ‖z‖ ^ 2) ≠ 0 := by positivity
  rw [eval_rotatePolynomial a b hp hz, one_add_norm_chordalRotation_sq h hz, norm_mul, norm_pow,
    mul_pow, ← pow_mul, mul_comm n, pow_mul, div_pow]
  field_simp

/-- **Rotations act isometrically** on the polynomials of degree at most `n`. -/
theorem integral_rotatePolynomial {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) :
    ∫ z, ‖(rotatePolynomial a b n p).eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ∂chordalMeasure =
      ∫ z, ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n ∂chordalMeasure := by
  have hmp := measurePreserving_chordalRotation h
  have hm : AEStronglyMeasurable (fun z ↦ ‖p.eval z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ n)
      (chordalMeasure.map (chordalRotation a b)) := by
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  conv_rhs => rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm]
  exact integral_congr_ae ((ae_ne_pole_chordalRotation h).mono fun z hz ↦
    norm_eval_rotatePolynomial_sq_div h hp hz)

end AnalysisToolkit
