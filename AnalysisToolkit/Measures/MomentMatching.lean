/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.RingTheory.Polynomial.SymmetricPower
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Points with prescribed power sums, and moment matching

A measure of mass `N = m k` carried by a disc of radius `r` has the same moments of low order as
`N` points (repeated if needed) in the concentric disc of radius `2 m r`, or in an annulus
around it.

## Main results

* `AnalysisToolkit.norm_le_two_mul_of_norm_esymm_le`: if `‖e_k(Z)‖ ≤ B^k` for all `k`, then
  `‖z‖ ≤ 2 B` for `z ∈ Z`.
* `AnalysisToolkit.exists_multiset_sum_pow_eq`: `m` points with prescribed power sums of orders
  `1, …, m`, with a bound on their size.
* `AnalysisToolkit.exists_multiset_integral_eval_eq_sum`: `m k` points in the disc of radius `2 m r`
  with the moments of the measure of orders `≤ m`.
* `AnalysisToolkit.exists_multiset_annulus_integral_eval_eq_sum`: for `m ≤ k`, `m k` points in the
  annulus `τ - 2 m r ≤ ‖w - c‖ ≤ τ + 2 m r` with the moments of orders `< m`.

**Provenance.** `OrtegaCerdaMultipliers/Quadrature.lean` of MR1949832 (same author, Apache-2.0).
The root bound is now Mathlib's Cauchy bound, Vieta's formulas are Tau Ceti's
`Sym.exists_esymm_eq` and Newton's identities for a multiset are its
`Multiset.mul_esymm_eq_sum`. The two point sets of the source are two theorems, the first one
with one more moment.
-/

public section

open Finset Polynomial MeasureTheory Metric
open scoped ENNReal

namespace AnalysisToolkit

/-- Newton's identities for a multiset (`Multiset.mul_esymm_eq_sum` of Tau Ceti), with the sum over
`range k` instead of the antidiagonal. -/
private lemma mul_esymm_eq_sum_range {R : Type*} [CommRing R] (Z : Multiset R) (k : ℕ) :
    (k : R) * Z.esymm k =
      (-1) ^ (k + 1) * ∑ i ∈ range k, (-1) ^ i * Z.esymm i * (Z.map (· ^ (k - i))).sum := by
  rw [Z.mul_esymm_eq_sum, sum_filter,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      if i < k then (-1) ^ i * Z.esymm i * (Z.map (· ^ j)).sum else 0),
    sum_range_succ, ite_eq_right (lt_irrefl k), add_zero]
  exact congrArg _ (sum_congr rfl fun i hi ↦ ite_eq_left (mem_range.1 hi))

/-- A root bound in terms of the elementary symmetric functions: if `‖e_k(Z)‖ ≤ B ^ k` for
`1 ≤ k ≤ card Z`, then every element of `Z` has norm at most `2 B`. -/
theorem norm_le_two_mul_of_norm_esymm_le {Z : Multiset ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k ∈ Finset.Icc 1 (Multiset.card Z), ‖Z.esymm k‖ ≤ B ^ k) {z : ℂ} (hz : z ∈ Z) :
    ‖z‖ ≤ 2 * B := by
  set p : ℂ[X] := (Z.map fun a ↦ X - C a).prod with hp
  have hmon : p.Monic := monic_multiset_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
  have hdeg : p.natDegree = Multiset.card Z := natDegree_multiset_prod_X_sub_C_eq_card Z
  have hroot : p.IsRoot z := by
    rw [IsRoot.def, hp, eval_multiset_prod, Multiset.map_map]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨z, hz, by simp⟩)
  have hcoeff : ∀ i < p.natDegree, ‖p.coeff i‖ ≤ B ^ (p.natDegree - i) := fun i hi ↦ by
    rw [hdeg] at hi ⊢
    rw [hp, Multiset.prod_X_sub_C_coeff Z hi.le, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
    exact h _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  rcases hB.eq_or_lt with rfl | hBpos
  · -- all coefficients but the leading one vanish
    have hpX : p = X ^ p.natDegree := by
      conv_lhs => rw [hmon.as_sum]
      rw [add_eq_left]
      refine sum_eq_zero fun i hi ↦ ?_
      have hi' := mem_range.1 hi
      have : p.coeff i = 0 := norm_le_zero_iff.1 <|
        (hcoeff i hi').trans_eq (zero_pow (by omega))
      rw [this, C_0, zero_mul]
    rw [IsRoot.def, hpX, eval_pow, eval_X] at hroot
    simp [eq_zero_of_pow_eq_zero hroot]
  -- Cauchy's bound for the polynomial with the roots divided by `B`
  set s : ℂ := ((B⁻¹ : ℝ) : ℂ) with hs
  have hq : (p.scaleRoots s).IsRoot (s * z) := by
    have := scaleRoots_eval_mul p z s
    rwa [hroot.eq_zero, mul_zero] at this
  have hbound : cauchyBound (p.scaleRoots s) ≤ 2 := by
    rw [cauchyBound, ← one_add_one_eq_two]
    refine add_le_add_left ?_ 1
    rw [(monic_scaleRoots_iff s).2 hmon, nnNorm_one, div_one, natDegree_scaleRoots]
    refine Finset.sup_le fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, coeff_scaleRoots, norm_mul, norm_pow, hs,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hB), inv_pow,
      ← div_eq_mul_inv, div_le_one (pow_pos hBpos _)]
    exact hcoeff i hi'
  have hlt := (hq.norm_lt_cauchyBound (scaleRoots_ne_zero hmon.ne_zero s)).trans_le hbound
  rw [← NNReal.coe_lt_coe, coe_nnNorm, norm_mul, hs, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 hB), inv_mul_eq_div, div_lt_iff₀ hBpos] at hlt
  exact hlt.le

/-- The elementary symmetric functions that the power sums `q` impose, by Newton's recursion. -/
private noncomputable def newtonE (q : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => (-1) ^ n / (n + 1) * ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) * newtonE q i * q (n + 1 - i)

private lemma newtonE_zero (q : ℕ → ℂ) : newtonE q 0 = 1 := by rw [newtonE]

private lemma newtonE_rec (q : ℕ → ℂ) (n : ℕ) :
    (n : ℂ) * newtonE q n =
      (-1) ^ (n + 1) * ∑ i ∈ range n, (-1) ^ i * newtonE q i * q (n - i) := by
  rcases n with _ | k
  · simp
  · rw [newtonE, ← Fin.sum_univ_eq_sum_range (fun i ↦ (-1) ^ i * newtonE q i * q (k + 1 - i))]
    have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    push_cast at hk ⊢
    field_simp
    ring

/-- If the elementary symmetric functions of `Z` agree with `newtonE q` up to order `m`, then the
power sums of `Z` are `q j` for `1 ≤ j ≤ m`. -/
private lemma sum_pow_eq_of_esymm_eq (Z : Multiset ℂ) (q : ℕ → ℂ) (m : ℕ)
    (he : ∀ n ≤ m, Z.esymm n = newtonE q n) :
    ∀ j, 1 ≤ j → j ≤ m → (Z.map (· ^ j)).sum = q j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro h1 hjm
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hZ := mul_esymm_eq_sum_range Z (j' + 1)
    have hE := newtonE_rec q (j' + 1)
    rw [he _ hjm] at hZ
    rw [sum_congr rfl fun i hi ↦ by rw [he i (by have := mem_range.1 hi; omega)]] at hZ
    have hsum := mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) (hZ.symm.trans hE)
    rw [sum_range_succ', sum_range_succ'] at hsum
    have hrest : ∑ i ∈ range j',
          (-1) ^ (i + 1) * newtonE q (i + 1) * (Z.map (· ^ (j' + 1 - (i + 1)))).sum
        = ∑ i ∈ range j', (-1) ^ (i + 1) * newtonE q (i + 1) * q (j' + 1 - (i + 1)) := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hi' := mem_range.1 hi
      rw [ih (j' + 1 - (i + 1)) (by omega) (by omega) (by omega)]
    rw [hrest, add_left_cancel_iff] at hsum
    simpa [newtonE_zero] using hsum

private lemma norm_newtonE_le (q : ℕ → ℂ) (m : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hq : ∀ j ∈ Finset.Icc 1 m, ‖q j‖ ≤ B ^ j) : ∀ n ≤ m, ‖newtonE q n‖ ≤ B ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | k
    · simp [newtonE_zero]
    have hterm : ∀ i : Fin (k + 1),
        ‖(-1 : ℂ) ^ (i : ℕ) * newtonE q i * q (k + 1 - i)‖ ≤ B ^ (k + 1) := by
      intro i
      have hi := i.isLt
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      calc ‖newtonE q i‖ * ‖q (k + 1 - i)‖
          ≤ B ^ (i : ℕ) * B ^ (k + 1 - i) :=
            mul_le_mul (ih i hi (by omega)) (hq _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
              (norm_nonneg _) (pow_nonneg hB _)
        _ = B ^ (k + 1) := by rw [← pow_add, Nat.add_sub_cancel' hi.le]
    have hk : ‖(-1 : ℂ) ^ k / ((k : ℂ) + 1)‖ = 1 / ((k : ℝ) + 1) := by
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow]
      congr 1
      exact_mod_cast Complex.norm_natCast (k + 1)
    rw [newtonE, norm_mul, hk]
    calc 1 / ((k : ℝ) + 1) * ‖∑ i : Fin (k + 1), (-1 : ℂ) ^ (i : ℕ) * newtonE q i * q (k + 1 - i)‖
        ≤ 1 / ((k : ℝ) + 1) * ∑ _i : Fin (k + 1), B ^ (k + 1) := by
          gcongr
          exact (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ hterm i)
      _ = B ^ (k + 1) := by
          rw [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          field_simp

/-- **Points with prescribed power sums.** If `‖q j‖ ≤ B ^ j` for `1 ≤ j ≤ m`, there are `m`
points (repeated if needed), of norm at most `2 B`, whose `j`-th powers add up to `q j` for
`1 ≤ j ≤ m`. -/
theorem exists_multiset_sum_pow_eq (m : ℕ) (q : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hq : ∀ j ∈ Finset.Icc 1 m, ‖q j‖ ≤ B ^ j) :
    ∃ Z : Multiset ℂ, Multiset.card Z = m ∧ (∀ j ∈ Finset.Icc 1 m, (Z.map (· ^ j)).sum = q j) ∧
      ∀ z ∈ Z, ‖z‖ ≤ 2 * B := by
  obtain ⟨s, hs⟩ := Sym.exists_esymm_eq (n := m) (newtonE q)
  set Z : Multiset ℂ := (s : Multiset ℂ)
  have hcard : Multiset.card Z = m := s.property
  have he : ∀ n ≤ m, Z.esymm n = newtonE q n := fun n hn ↦ by
    rcases n.eq_zero_or_pos with rfl | hn0
    · simp [newtonE_zero, Multiset.esymm]
    · exact hs n (Finset.mem_Icc.2 ⟨hn0, hn⟩)
  refine ⟨Z, hcard, fun j hj ↦ ?_, fun z hz ↦ ?_⟩
  · exact sum_pow_eq_of_esymm_eq Z q m he j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
  · refine norm_le_two_mul_of_norm_esymm_le hB (fun k hk ↦ ?_) hz
    rw [hcard] at hk
    have hkm := (Finset.mem_Icc.1 hk).2
    rw [he k hkm]
    exact norm_newtonE_le q m B hB hq k hkm

/-! ### Moments of measures -/

variable {μ : Measure ℂ} {c : ℂ} {r : ℝ}

private lemma integrable_pow_sub [IsFiniteMeasure μ] (hsupp : ∀ᵐ z ∂μ, z ∈ closedBall c r)
    (t : ℕ) : Integrable (fun z ↦ (z - c) ^ t) μ := by
  refine Integrable.of_bound ((continuous_id.sub continuous_const).pow t).aestronglyMeasurable
    (r ^ t) ?_
  filter_upwards [hsupp] with z hz
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.1 hz) t

/-- Matching the centred moments matches the integrals of polynomials. -/
private lemma integral_eval_eq_of_moments [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ z ∂μ, z ∈ closedBall c r) (Λ : Multiset ℂ) (p : ℂ[X])
    (h : ∀ t ≤ p.natDegree, ∫ z, (z - c) ^ t ∂μ = (Λ.map fun w ↦ (w - c) ^ t).sum) :
    ∫ z, p.eval z ∂μ = (Λ.map fun w ↦ p.eval w).sum := by
  set p' := p.comp (X + C c) with hp'def
  have hp' : p'.natDegree < p.natDegree + 1 := by
    rw [hp'def, natDegree_comp, natDegree_X_add_C, mul_one]; omega
  have hev : ∀ z, p.eval z = ∑ i ∈ range (p.natDegree + 1), p'.coeff i * (z - c) ^ i := fun z ↦ by
    rw [← eval_eq_sum_range' hp' (z - c)]; simp [hp'def, eval_comp]
  simp_rw [hev]
  rw [integral_finsetSum _ fun i _ ↦ (integrable_pow_sub hsupp i).const_mul _]
  simp_rw [integral_const_mul]
  rw [sum_congr rfl fun i hi ↦ by rw [h i (by have := mem_range.1 hi; omega)]]
  simp_rw [← Multiset.sum_map_mul_left]
  exact (Multiset.sum_map_sum (m := Λ) (s := range (p.natDegree + 1))).symm

/-- The points `Z` such that `k` copies of `c + Z` have the moments of `μ` of orders `≤ m`. -/
private lemma exists_centred_points (m k : ℕ) (hr : 0 ≤ r)
    (hsupp : ∀ᵐ z ∂μ, z ∈ closedBall c r) (hmass : μ Set.univ = (m * k : ℕ)) :
    ∃ Z : Multiset ℂ, Multiset.card Z = m ∧ (∀ z ∈ Z, ‖z‖ ≤ 2 * m * r) ∧
      ∀ t ≤ m, ∫ z, (z - c) ^ t ∂μ = k * (Z.map (· ^ t)).sum := by
  have hreal : μ.real Set.univ = (m : ℝ) * k := by simp [Measure.real, hmass]
  -- the normalised moments
  set q : ℕ → ℂ := fun t ↦ (k : ℂ)⁻¹ * ∫ z, (z - c) ^ t ∂μ with hqdef
  have hq : ∀ j ∈ Finset.Icc 1 m, ‖q j‖ ≤ (m * r) ^ j := by
    intro j hj
    have hj1 := (Finset.mem_Icc.1 hj).1
    have h1 : ‖∫ z, (z - c) ^ j ∂μ‖ ≤ r ^ j * ((m : ℝ) * k) := by
      rw [← hreal]
      have : IsFiniteMeasure μ := ⟨by rw [hmass]; exact ENNReal.natCast_lt_top _⟩
      refine norm_integral_le_of_norm_le_const ?_
      filter_upwards [hsupp] with z hz
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.1 hz) j
    rw [hqdef]
    simp only [norm_mul, norm_inv, Complex.norm_natCast]
    calc (k : ℝ)⁻¹ * ‖∫ z, (z - c) ^ j ∂μ‖
        ≤ (k : ℝ)⁻¹ * (r ^ j * ((m : ℝ) * k)) := by gcongr
      _ = (m : ℝ) * r ^ j * ((k : ℝ)⁻¹ * k) := by ring
      _ ≤ (m : ℝ) * r ^ j := mul_le_of_le_one_right (by positivity) inv_mul_le_one
      _ ≤ (m : ℝ) ^ j * r ^ j := by
          gcongr
          exact_mod_cast Nat.le_self_pow (by omega) m
      _ = (m * r) ^ j := (mul_pow _ _ _).symm
  obtain ⟨Z, hcard, hpsum, hnorm⟩ :=
    exists_multiset_sum_pow_eq m q (B := m * r) (by positivity) hq
  refine ⟨Z, hcard, fun z hz ↦ by rw [mul_assoc]; exact hnorm z hz, fun t ht ↦ ?_⟩
  rcases t.eq_zero_or_pos with rfl | htpos
  · simp [hcard, hreal, mul_comm]
  rw [hpsum t (Finset.mem_Icc.2 ⟨htpos, ht⟩), hqdef]
  rcases eq_or_ne k 0 with rfl | hk
  · have : μ = 0 := Measure.measure_univ_eq_zero.1 (by simp [hmass])
    simp [this]
  · rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hk)]

/-- A measure carried by a disc of negative radius vanishes. -/
private lemma eq_zero_of_radius_neg {N : ℕ} (hr : r < 0) (hsupp : ∀ᵐ z ∂μ, z ∈ closedBall c r)
    (hmass : μ Set.univ = N) : μ = 0 ∧ N = 0 := by
  have h : μ = 0 := by
    rw [← Measure.measure_univ_eq_zero]
    simpa [closedBall_eq_empty.2 hr, ae_iff] using hsupp
  refine ⟨h, ?_⟩
  have h0 : (0 : ℝ≥0∞) = N := by simpa [h] using hmass
  exact_mod_cast h0.symm

/-- **Moment matching.** A measure `μ` of mass `m k` carried by `closedBall c r` has the same
moments of orders `≤ m` as `m k` points (repeated if needed) of `closedBall c (2 m r)`: the
integral of every polynomial of degree `≤ m` is the sum of its values at these points. -/
theorem exists_multiset_integral_eval_eq_sum (m k : ℕ) (hsupp : ∀ᵐ z ∂μ, z ∈ closedBall c r)
    (hmass : μ Set.univ = (m * k : ℕ)) :
    ∃ Λ : Multiset ℂ, Multiset.card Λ = m * k ∧ (∀ w ∈ Λ, w ∈ closedBall c (2 * m * r)) ∧
      ∀ p : ℂ[X], p.natDegree ≤ m → ∫ z, p.eval z ∂μ = (Λ.map fun w ↦ p.eval w).sum := by
  rcases lt_or_ge r 0 with hr | hr
  · obtain ⟨rfl, hmk⟩ := eq_zero_of_radius_neg hr hsupp hmass
    exact ⟨0, by simp [hmk], by simp, fun p _ ↦ by simp⟩
  have : IsFiniteMeasure μ := ⟨by rw [hmass]; exact ENNReal.natCast_lt_top _⟩
  obtain ⟨Z, hcard, hnorm, hmom⟩ := exists_centred_points m k hr hsupp hmass
  refine ⟨k • Z.map (· + c), ?_, fun w hw ↦ ?_, fun p hp ↦ ?_⟩
  · rw [Multiset.card_nsmul, Multiset.card_map, hcard, mul_comm]
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_nsmul hw)
    simpa [dist_eq_norm] using hnorm z hz
  · refine integral_eval_eq_of_moments hsupp _ p fun t ht ↦ ?_
    rw [hmom t (ht.trans hp), Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_map,
      nsmul_eq_mul]
    simp

/-- `∑_{l<k} (z + τ ζ^l)^t = k z^t` for `t < k`, `ζ` a primitive `k`-th root of unity. -/
private lemma sum_add_primitiveRoot_pow {k : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k) (z τ : ℂ)
    {t : ℕ} (ht : t < k) : ∑ l ∈ range k, (z + τ * ζ ^ l) ^ t = k * z ^ t := by
  have hgeom : ∀ s < t, ∑ l ∈ range k, (ζ ^ (t - s)) ^ l = 0 := by
    intro s hs
    have hne : ζ ^ (t - s) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]
  simp_rw [add_pow]
  rw [sum_comm, sum_range_succ, sum_eq_zero, zero_add]
  · simp
  · intro s hs
    have hs' := mem_range.1 hs
    calc ∑ l ∈ range k, z ^ s * (τ * ζ ^ l) ^ (t - s) * (t.choose s : ℂ)
        = z ^ s * τ ^ (t - s) * (t.choose s : ℂ) * ∑ l ∈ range k, (ζ ^ (t - s)) ^ l := by
          rw [mul_sum]
          refine sum_congr rfl fun l _ ↦ ?_
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm l]
          ring
      _ = 0 := by rw [hgeom s hs', mul_zero]

/-- **Moment matching away from the support.** For `m ≤ k`, a measure `μ` of mass `m k` carried by
`closedBall c r` has the same moments of orders `< m` as `m k` points of the annulus
`τ - 2 m r ≤ ‖w - c‖ ≤ τ + 2 m r`, for every `τ ≥ 0`. -/
theorem exists_multiset_annulus_integral_eval_eq_sum {m k : ℕ} (hk : m ≤ k)
    (hsupp : ∀ᵐ z ∂μ, z ∈ closedBall c r) (hmass : μ Set.univ = (m * k : ℕ)) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    ∃ Λ : Multiset ℂ, Multiset.card Λ = m * k ∧
      (∀ w ∈ Λ, τ - 2 * m * r ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ τ + 2 * m * r) ∧
      ∀ p : ℂ[X], p.natDegree < m → ∫ z, p.eval z ∂μ = (Λ.map fun w ↦ p.eval w).sum := by
  rcases lt_or_ge r 0 with hr | hr
  · obtain ⟨rfl, hmk⟩ := eq_zero_of_radius_neg hr hsupp hmass
    exact ⟨0, by simp [hmk], by simp, fun p _ ↦ by simp⟩
  have : IsFiniteMeasure μ := ⟨by rw [hmass]; exact ENNReal.natCast_lt_top _⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · obtain rfl : m = 0 := by omega
    exact ⟨0, by simp, by simp, fun p hp ↦ by omega⟩
  obtain ⟨Z, hcard, hnorm, hmom⟩ := exists_centred_points m k hr hsupp hmass
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk0
  refine ⟨Z.bind fun z ↦ (range k).val.map fun l ↦ z + c + τ * ζ ^ l, ?_, fun w hw ↦ ?_,
    fun p hp ↦ ?_⟩
  · simp [hcard, Multiset.map_const']
  · obtain ⟨z, hz, hw⟩ := Multiset.mem_bind.1 hw
    obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 hw
    have hτζ : ‖(τ : ℂ) * ζ ^ l‖ = τ := by
      rw [norm_mul, norm_pow, hζ.norm'_eq_one hk0, one_pow, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hτ]
    have hz' := hnorm z hz
    rw [show z + c + τ * ζ ^ l - c = τ * ζ ^ l + z by ring]
    constructor
    · have := norm_sub_le_norm_add ((τ : ℂ) * ζ ^ l) z
      rw [hτζ] at this
      linarith
    · have := norm_add_le ((τ : ℂ) * ζ ^ l) z
      rw [hτζ] at this
      linarith
  · refine integral_eval_eq_of_moments hsupp _ p fun t ht ↦ ?_
    have htm : t < m := ht.trans_lt hp
    have hsum : ∀ z : ℂ, ((range k).val.map fun l ↦ (z + c + τ * ζ ^ l - c) ^ t).sum
        = k * z ^ t := fun z ↦ by
      rw [← sum_add_primitiveRoot_pow hζ z τ (htm.trans_le hk), sum_eq_multiset_sum]
      exact congrArg _ (Multiset.map_congr rfl fun l _ ↦ by ring)
    rw [hmom t htm.le, Multiset.map_bind, Multiset.sum_bind]
    simp only [Multiset.map_map, Function.comp_def, hsum, Multiset.sum_map_mul_left]

end AnalysisToolkit
