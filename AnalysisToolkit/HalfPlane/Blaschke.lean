/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.HalfPlane.PseudoHyperbolic

/-!
# Blaschke products of the upper half-plane

The Blaschke product `B(z) = ∏_j c_j (z - z_j) / (z - z̄_j)` of a family `Z : ι → ℂ` of points of
the upper half-plane, with unimodular constants `c_j`. The family may be finite or infinite and
need not be injective, so that zeros have multiplicities; for a set `Λ` take `Z = ((↑) : Λ → ℂ)`.

The constants are those of the classical normalization `b_w(i) ≥ 0`. With them the product
converges at every point of the open half-plane **for every family** `Z`: either the Blaschke
condition `∑ Im z_j / (1 + |z_j|²) < ∞` holds, and the convergence is absolute and locally uniform,
or the product is `0` identically. So `|B(z)|` is always the product of the pseudohyperbolic
distances from `z` to the points `z_j`, and `B` is always holomorphic.

## Main definitions

* `halfPlaneBlaschkeFactor w z = c (z - w) / (z - w̄)`, with `|c| = 1` and `b_w(i) ≥ 0`.
* `halfPlaneBlaschkeProd Z z = ∏' j, halfPlaneBlaschkeFactor (Z j) z`.

## Main results

* `norm_halfPlaneBlaschkeFactor`: `|b_w(z)|` is the pseudohyperbolic distance.
* `hasProd_halfPlaneBlaschkeFactor`, `norm_halfPlaneBlaschkeProd`,
  `differentiableOn_halfPlaneBlaschkeProd`, `norm_halfPlaneBlaschkeProd_le_one`: convergence,
  modulus and holomorphy, without the Blaschke condition.
* `norm_halfPlaneBlaschkeProd_ofReal`: the product has modulus `1` at the points of the real line
  where it converges.
* `halfPlaneBlaschkeProd_eq_zero_iff`: under the Blaschke condition the zeros are the points `z_j`;
  `halfPlaneBlaschkeProd_eq_zero_of_not_summable`: otherwise `B = 0`.
* `halfPlaneBlaschkeProd_eq_mul`: splitting off one factor;
  `two_mul_im_mul_norm_deriv_halfPlaneBlaschkeProd`: the derivative at a zero.

**Provenance.** `OrtegaCerdaSeip/Products/Blaschke.lean` of MR2500512 and
`InterpolationConstant/Blaschke.lean` of MR2036925 (same author, Apache-2.0). The first has the
product over a set, with the normalization `b_w(0) = 1`, which needs `∑ Im w / |w|² < ∞`; the second
only the product of the moduli, for a family. Changes: one product, for a family; the normalization
at `i`, which makes the modulus equal to the product of the distances without a hypothesis.
-/

@[expose] public noncomputable section

open Complex Filter Set
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate Topology

namespace AnalysisToolkit

variable {ι : Type*} {Z : ι → ℂ} {w z : ℂ}

/-! ## Blaschke factors -/

/-- The Blaschke factor `b_w(z) = c (z - w) / (z - w̄)` of the upper half-plane. The unimodular
constant `c`, which is `|w² + 1| / (w² + 1)`, and `1` for `w = i`, is the one with `b_w(i) ≥ 0`.
It serves also for the lower half-plane. -/
def halfPlaneBlaschkeFactor (w z : ℂ) : ℂ :=
  cexp (-(arg (w ^ 2 + 1) * I)) * ((z - w) / (z - conj w))

/-- The modulus of the Blaschke factor `b_w(z)` is the pseudohyperbolic distance of `z` and `w`. -/
@[simp]
theorem norm_halfPlaneBlaschkeFactor (w z : ℂ) :
    ‖halfPlaneBlaschkeFactor w z‖ = pseudoHyperbolicHalfPlane z w := by
  rw [halfPlaneBlaschkeFactor, norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul,
    pseudoHyperbolicHalfPlane]

/-- `b_w(w) = 0`. -/
@[simp]
theorem halfPlaneBlaschkeFactor_self (w : ℂ) : halfPlaneBlaschkeFactor w w = 0 := by
  simp [halfPlaneBlaschkeFactor]

/-- The formula `b_w(z) = |w² + 1| / (w² + 1) · (z - w) / (z - w̄)`, for `w² ≠ -1`. -/
theorem halfPlaneBlaschkeFactor_eq_norm_div (hw : w ^ 2 + 1 ≠ 0) (z : ℂ) :
    halfPlaneBlaschkeFactor w z = ‖w ^ 2 + 1‖ / (w ^ 2 + 1) * ((z - w) / (z - conj w)) := by
  rw [halfPlaneBlaschkeFactor, exp_neg]
  congr 1
  rw [eq_div_iff hw, inv_mul_eq_iff_eq_mul₀ (exp_ne_zero _), mul_comm, norm_mul_exp_arg_mul_I]

/-- The normalization of the Blaschke factor: `b_w(i) = |(i - w) / (i - w̄)|`. -/
theorem halfPlaneBlaschkeFactor_I (w : ℂ) :
    halfPlaneBlaschkeFactor w I = pseudoHyperbolicHalfPlane I w := by
  rcases eq_or_ne (I - conj w) 0 with h | h
  · simp [halfPlaneBlaschkeFactor, pseudoHyperbolicHalfPlane, h]
  have h1 : (I - w) / (I - conj w) = (w ^ 2 + 1) / (‖I - conj w‖ ^ 2 : ℝ) := by
    have h2 : ((‖I - conj w‖ ^ 2 : ℝ) : ℂ) = (I - conj w) * (-I - w) := by
      rw [ofReal_pow, ← mul_conj', map_sub, conj_conj, conj_I]
    have h3 : -I - w ≠ 0 := fun h3 ↦ h (by simpa using congrArg conj h3)
    rw [h2, div_eq_div_iff h (mul_ne_zero h h3)]
    linear_combination (I - conj w) * (-I_sq)
  have h4 := norm_mul_exp_arg_mul_I (w ^ 2 + 1)
  rw [pseudoHyperbolicHalfPlane, halfPlaneBlaschkeFactor, h1, norm_div, norm_real, norm_pow,
    norm_norm, ofReal_div, mul_div_assoc', exp_neg]
  congr 1
  rw [inv_mul_eq_iff_eq_mul₀ (exp_ne_zero _), mul_comm, h4]

/-- `b_w` vanishes only at `w`: `b_w(z) = 0` if and only if `z = w`, for `z ≠ w̄`. -/
theorem halfPlaneBlaschkeFactor_eq_zero_iff (h : z - conj w ≠ 0) :
    halfPlaneBlaschkeFactor w z = 0 ↔ z = w := by
  rw [← norm_eq_zero, norm_halfPlaneBlaschkeFactor, pseudoHyperbolicHalfPlane_eq_zero_iff h]

/-- `b_w` is holomorphic away from `w̄`. -/
theorem differentiableAt_halfPlaneBlaschkeFactor (h : z - conj w ≠ 0) :
    DifferentiableAt ℂ (halfPlaneBlaschkeFactor w) z := by
  unfold halfPlaneBlaschkeFactor
  fun_prop (disch := exact h)

/-- Reflection in the real line: `b_{w̄}(z)` is the conjugate of `b_w(z̄)`. -/
theorem halfPlaneBlaschkeFactor_conj (w z : ℂ) :
    halfPlaneBlaschkeFactor (conj w) z = conj (halfPlaneBlaschkeFactor w (conj z)) := by
  have h : cexp (-(arg (conj (w ^ 2 + 1)) * I)) = conj (cexp (-(arg (w ^ 2 + 1) * I))) := by
    rw [← exp_conj, map_neg, map_mul, conj_ofReal, conj_I, arg_conj]
    split_ifs with h
    · rw [h, exp_neg, mul_neg, neg_neg, exp_pi_mul_I, inv_neg, inv_one]
    · rw [ofReal_neg]
      ring_nf
  rw [halfPlaneBlaschkeFactor, halfPlaneBlaschkeFactor, map_mul, ← h]
  simp

/-- The estimate at the point `i` of normalization: `|b_w(i) - 1| ≤ 4 Im w / (1 + |w|²)`. -/
private theorem norm_halfPlaneBlaschkeFactor_I_sub_one_le (hw : 0 < w.im) (hI : I - conj w ≠ 0)
    (hP2 : 1 + ‖w‖ ^ 2 ≤ ‖I - conj w‖ ^ 2) :
    ‖halfPlaneBlaschkeFactor w I - 1‖ ≤ 4 * (w.im / (1 + ‖w‖ ^ 2)) := by
  have h3 := one_sub_pseudoHyperbolicHalfPlane_sq hI
  have h4 := pseudoHyperbolicHalfPlane_nonneg I w
  have h5 := pseudoHyperbolicHalfPlane_le_one (z := I) (w := w) (by simp) hw.le
  rw [halfPlaneBlaschkeFactor_I, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
    abs_sub_comm, abs_of_nonneg (by linarith)]
  calc 1 - pseudoHyperbolicHalfPlane I w ≤ 1 - pseudoHyperbolicHalfPlane I w ^ 2 := by nlinarith
    _ = 4 * w.im / ‖I - conj w‖ ^ 2 := by rw [h3, I_im, mul_one]
    _ ≤ 4 * w.im / (1 + ‖w‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- The estimate for the convergence of Blaschke products: for `Im w > 0`, `Im z ≥ η > 0` and
`|z - i| ≤ R`, `|b_w(z) - 1| ≤ (4 + 2R(R/η + 1)) Im w / (1 + |w|²)`. -/
theorem norm_halfPlaneBlaschkeFactor_sub_one_le (hw : 0 < w.im) {η R : ℝ} (hη : 0 < η)
    (hz : η ≤ z.im) (hR : ‖z - I‖ ≤ R) :
    ‖halfPlaneBlaschkeFactor w z - 1‖ ≤ (4 + 2 * R * (R / η + 1)) * (w.im / (1 + ‖w‖ ^ 2)) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have hI : I - conj w ≠ 0 := sub_conj_ne_zero_of_im_add_pos (by simpa using add_pos one_pos hw)
  have hzw : z - conj w ≠ 0 := sub_conj_ne_zero_of_im_add_pos (by linarith)
  have hP : 0 < ‖I - conj w‖ := norm_pos_iff.2 hI
  have hQ : 0 < ‖z - conj w‖ := norm_pos_iff.2 hzw
  have hP2 : 1 + ‖w‖ ^ 2 ≤ ‖I - conj w‖ ^ 2 := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, conj_re, sub_im, conj_im, I_re, I_im]
    nlinarith
  have hPQ : ‖I - conj w‖ ≤ (R / η + 1) * ‖z - conj w‖ := by
    have h1 : η ≤ ‖z - conj w‖ := by
      refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm (z - conj w)))
      simp only [sub_im, conj_im]
      linarith
    have h2 := norm_sub_le_norm_sub_add_norm_sub I z (conj w)
    rw [norm_sub_rev I z] at h2
    have h3 : R ≤ R / η * ‖z - conj w‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      gcongr
    linarith
  -- the difference of the values at `z` and at `i`
  have e : halfPlaneBlaschkeFactor w z - halfPlaneBlaschkeFactor w I =
      cexp (-(arg (w ^ 2 + 1) * I)) * ((z - I) * (w - conj w) /
        ((I - conj w) * (z - conj w))) := by
    rw [halfPlaneBlaschkeFactor, halfPlaneBlaschkeFactor, ← mul_sub]
    congr 1
    rw [div_sub_div _ _ hzw hI]
    congr 1 <;> ring
  have h1 : ‖halfPlaneBlaschkeFactor w z - halfPlaneBlaschkeFactor w I‖ ≤
      2 * R * (R / η + 1) * (w.im / (1 + ‖w‖ ^ 2)) := by
    rw [e, norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul, norm_div, norm_mul,
      norm_mul, norm_sub_conj_self, abs_of_pos hw, div_le_iff₀ (mul_pos hP hQ)]
    have h2 : 1 + ‖w‖ ^ 2 ≤ (R / η + 1) * (‖I - conj w‖ * ‖z - conj w‖) := by
      nlinarith [mul_le_mul_of_nonneg_left hPQ hP.le]
    calc ‖z - I‖ * (2 * w.im) ≤ R * (2 * w.im) := by gcongr
      _ = 2 * R * (w.im / (1 + ‖w‖ ^ 2)) * (1 + ‖w‖ ^ 2) := by field_simp
      _ ≤ 2 * R * (w.im / (1 + ‖w‖ ^ 2)) *
          ((R / η + 1) * (‖I - conj w‖ * ‖z - conj w‖)) := by gcongr
      _ = _ := by ring
  have h2 := norm_halfPlaneBlaschkeFactor_I_sub_one_le hw hI hP2
  calc ‖halfPlaneBlaschkeFactor w z - 1‖
      ≤ ‖halfPlaneBlaschkeFactor w z - halfPlaneBlaschkeFactor w I‖ +
          ‖halfPlaneBlaschkeFactor w I - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

/-! ## Convergence -/

/-- The finite products of pseudohyperbolic distances decrease with the set of factors. -/
theorem antitone_prod_pseudoHyperbolicHalfPlane (hZ : ∀ j, 0 ≤ (Z j).im) (hz : 0 ≤ z.im) :
    Antitone fun S : Finset ι ↦ ∏ j ∈ S, pseudoHyperbolicHalfPlane z (Z j) :=
  fun _ _ h ↦ Finset.prod_le_prod_of_subset_of_le_one₀ h
    (fun _ _ ↦ pseudoHyperbolicHalfPlane_nonneg _ _)
    fun j _ _ ↦ pseudoHyperbolicHalfPlane_le_one hz (hZ j)

/-- The product `∏ |(z - z_j) / (z - z̄_j)|` of pseudohyperbolic distances converges, for every
family of points of the closed upper half-plane; the limit may be `0`. -/
theorem multipliable_pseudoHyperbolicHalfPlane (hZ : ∀ j, 0 ≤ (Z j).im) (hz : 0 ≤ z.im) :
    Multipliable fun j ↦ pseudoHyperbolicHalfPlane z (Z j) :=
  ⟨_, tendsto_atTop_ciInf (antitone_prod_pseudoHyperbolicHalfPlane hZ hz)
    ⟨0, forall_mem_range.2 fun _ ↦ Finset.prod_nonneg fun _ _ ↦
      pseudoHyperbolicHalfPlane_nonneg _ _⟩⟩

/-- `∏_j |(z - z_j) / (z - z̄_j)|` is at most each of its finite partial products. -/
theorem tprod_pseudoHyperbolicHalfPlane_le_prod (hZ : ∀ j, 0 ≤ (Z j).im) (hz : 0 ≤ z.im)
    (S : Finset ι) :
    ∏' j, pseudoHyperbolicHalfPlane z (Z j) ≤ ∏ j ∈ S, pseudoHyperbolicHalfPlane z (Z j) :=
  (antitone_prod_pseudoHyperbolicHalfPlane hZ hz).le_of_tendsto
    (multipliable_pseudoHyperbolicHalfPlane hZ hz).hasProd S

/-- If the product of the pseudohyperbolic distances from one point `z` of the upper half-plane to
the points `z_j` is not `0`, then the Blaschke condition `∑ Im z_j / (1 + |z_j|²) < ∞` holds. -/
theorem summable_im_div_of_tprod_ne_zero (hZ : ∀ j, 0 < (Z j).im) (hz : 0 < z.im)
    (h : ∏' j, pseudoHyperbolicHalfPlane z (Z j) ≠ 0) :
    Summable fun j ↦ (Z j).im / (1 + ‖Z j‖ ^ 2) := by
  set P := ∏' j, pseudoHyperbolicHalfPlane z (Z j)
  have hle : ∀ S : Finset ι, P ≤ ∏ j ∈ S, pseudoHyperbolicHalfPlane z (Z j) :=
    tprod_pseudoHyperbolicHalfPlane_le_prod (fun j ↦ (hZ j).le) hz.le
  have hP : 0 < P := lt_of_le_of_ne (ge_of_tendsto'
    (multipliable_pseudoHyperbolicHalfPlane (fun j ↦ (hZ j).le) hz.le).hasProd
    fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pseudoHyperbolicHalfPlane_nonneg _ _) h.symm
  have hpos : ∀ j, 0 < pseudoHyperbolicHalfPlane z (Z j) := fun j ↦ by
    simpa using hP.trans_le (hle {j})
  have h1 : Summable fun j ↦ 1 - pseudoHyperbolicHalfPlane z (Z j) ^ 2 := by
    refine summable_of_sum_le (c := -2 * Real.log P) (fun j ↦ ?_) fun S ↦ ?_
    · have h2 := pseudoHyperbolicHalfPlane_le_one hz.le (hZ j).le
      simp only [Pi.zero_apply]
      nlinarith [hpos j]
    · have h3 : ∀ j ∈ S, 1 - pseudoHyperbolicHalfPlane z (Z j) ^ 2 ≤
          -2 * Real.log (pseudoHyperbolicHalfPlane z (Z j)) := fun j _ ↦ by
        have h4 := Real.log_le_sub_one_of_pos (pow_pos (hpos j) 2)
        rw [Real.log_pow] at h4
        push_cast at h4
        linarith
      refine (Finset.sum_le_sum h3).trans ?_
      rw [← Finset.mul_sum, ← Real.log_prod fun j _ ↦ (hpos j).ne']
      have := Real.log_le_log hP (hle S)
      linarith
  refine Summable.of_nonneg_of_le (fun j ↦ div_nonneg (hZ j).le (by positivity)) (fun j ↦ ?_)
    (h1.mul_left ((1 + ‖z‖ ^ 2) / (2 * z.im)))
  have hne := sub_conj_ne_zero_of_im_add_pos (add_pos hz (hZ j))
  have h5 : ‖z - conj (Z j)‖ ^ 2 ≤ 2 * ((1 + ‖z‖ ^ 2) * (1 + ‖Z j‖ ^ 2)) := by
    have h6 := norm_sub_le z (conj (Z j))
    rw [RCLike.norm_conj] at h6
    have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
    nlinarith [sq_nonneg (‖z‖ - ‖Z j‖), mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖Z j‖)]
  have : 0 < ‖z - conj (Z j)‖ ^ 2 := pow_pos (norm_pos_iff.2 hne) 2
  have hj := hZ j
  rw [one_sub_pseudoHyperbolicHalfPlane_sq hne, div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h5 (mul_pos (mul_pos two_pos hz) hj).le]

/-- Under the Blaschke condition `∑ Im z_j / (1 + |z_j|²) < ∞`, the sum `∑ |b_j(z) - 1|` converges
at every point of the upper half-plane. -/
theorem summable_norm_halfPlaneBlaschkeFactor_sub_one (hZ : ∀ j, 0 < (Z j).im)
    (hs : Summable fun j ↦ (Z j).im / (1 + ‖Z j‖ ^ 2)) (hz : 0 < z.im) :
    Summable fun j ↦ ‖halfPlaneBlaschkeFactor (Z j) z - 1‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun j ↦ norm_halfPlaneBlaschkeFactor_sub_one_le (hZ j) hz le_rfl le_rfl) (hs.mul_left _)

/-! ## Blaschke products -/

/-- The Blaschke product `B(z) = ∏_j b_{z_j}(z)` of a family `Z` of points of the upper half-plane,
finite or infinite, with multiplicities. -/
def halfPlaneBlaschkeProd (Z : ι → ℂ) (z : ℂ) : ℂ := ∏' j, halfPlaneBlaschkeFactor (Z j) z

/-- The Blaschke product converges at every point `z` of the upper half-plane, for every family of
points of the upper half-plane. -/
theorem hasProd_halfPlaneBlaschkeFactor (hZ : ∀ j, 0 < (Z j).im) (hz : 0 < z.im) :
    HasProd (fun j ↦ halfPlaneBlaschkeFactor (Z j) z) (halfPlaneBlaschkeProd Z z) := by
  refine Multipliable.hasProd ?_
  by_cases hs : Summable fun j ↦ (Z j).im / (1 + ‖Z j‖ ^ 2)
  · simpa using multipliable_one_add_of_summable
      (summable_norm_halfPlaneBlaschkeFactor_sub_one hZ hs hz)
  · have h0 : ∏' j, pseudoHyperbolicHalfPlane z (Z j) = 0 := by
      by_contra h
      exact hs (summable_im_div_of_tprod_ne_zero hZ hz h)
    have h1 := (multipliable_pseudoHyperbolicHalfPlane (fun j ↦ (hZ j).le) hz.le).hasProd
    refine ⟨0, tendsto_zero_iff_norm_tendsto_zero.2 ?_⟩
    simpa only [h0, HasProd, norm_prod, norm_halfPlaneBlaschkeFactor] using h1

/-- `|B(z)| = ∏_j |(z - z_j) / (z - z̄_j)|` in the upper half-plane, as a convergent product. -/
theorem hasProd_pseudoHyperbolicHalfPlane (hZ : ∀ j, 0 < (Z j).im) (hz : 0 < z.im) :
    HasProd (fun j ↦ pseudoHyperbolicHalfPlane z (Z j)) ‖halfPlaneBlaschkeProd Z z‖ := by
  simpa only [norm_halfPlaneBlaschkeFactor] using (hasProd_halfPlaneBlaschkeFactor hZ hz).norm

/-- The modulus of the Blaschke product is the product of the pseudohyperbolic distances:
`|B(z)| = ∏_j |(z - z_j) / (z - z̄_j)|` in the upper half-plane. -/
theorem norm_halfPlaneBlaschkeProd (hZ : ∀ j, 0 < (Z j).im) (hz : 0 < z.im) :
    ‖halfPlaneBlaschkeProd Z z‖ = ∏' j, pseudoHyperbolicHalfPlane z (Z j) :=
  (hasProd_pseudoHyperbolicHalfPlane hZ hz).tprod_eq.symm

/-- `|B(z)|` is at most each of the finite products `∏_{j ∈ S} |(z - z_j) / (z - z̄_j)|`. -/
theorem norm_halfPlaneBlaschkeProd_le_prod (hZ : ∀ j, 0 < (Z j).im) (hz : 0 < z.im)
    (S : Finset ι) :
    ‖halfPlaneBlaschkeProd Z z‖ ≤ ∏ j ∈ S, pseudoHyperbolicHalfPlane z (Z j) := by
  rw [norm_halfPlaneBlaschkeProd hZ hz]
  exact tprod_pseudoHyperbolicHalfPlane_le_prod (fun j ↦ (hZ j).le) hz.le S

/-- `|B| ≤ 1` in the upper half-plane. -/
theorem norm_halfPlaneBlaschkeProd_le_one (hZ : ∀ j, 0 < (Z j).im) (hz : 0 < z.im) :
    ‖halfPlaneBlaschkeProd Z z‖ ≤ 1 := by
  simpa using norm_halfPlaneBlaschkeProd_le_prod hZ hz ∅

/-- `|B(z)| ≤ |(z - z_j) / (z - z̄_j)|` for each zero `z_j`. -/
theorem norm_halfPlaneBlaschkeProd_le (hZ : ∀ j, 0 < (Z j).im) (hz : 0 < z.im) (j : ι) :
    ‖halfPlaneBlaschkeProd Z z‖ ≤ pseudoHyperbolicHalfPlane z (Z j) := by
  simpa using norm_halfPlaneBlaschkeProd_le_prod hZ hz {j}

/-- The product `∏_j b_{z_j}(x)` at a point `x` of the real line has modulus `1`, or does not
converge and is `1` by convention, for points `z_j` that are not real. This is not a
statement on the boundary values of `B`: where the zeros accumulate `B` may have none. -/
theorem norm_halfPlaneBlaschkeProd_ofReal (hZ : ∀ j, (Z j).im ≠ 0) (x : ℝ) :
    ‖halfPlaneBlaschkeProd Z x‖ = 1 := by
  unfold halfPlaneBlaschkeProd
  by_cases hm : Multipliable fun j ↦ halfPlaneBlaschkeFactor (Z j) (x : ℂ)
  · rw [hm.norm_tprod]
    simp [pseudoHyperbolicHalfPlane_ofReal_left x (hZ _)]
  · rw [tprod_eq_one_of_not_multipliable hm, norm_one]

/-- If the Blaschke condition fails, the Blaschke product is `0` in the upper half-plane. -/
theorem halfPlaneBlaschkeProd_eq_zero_of_not_summable (hZ : ∀ j, 0 < (Z j).im)
    (hs : ¬ Summable fun j ↦ (Z j).im / (1 + ‖Z j‖ ^ 2)) (hz : 0 < z.im) :
    halfPlaneBlaschkeProd Z z = 0 := by
  by_contra h
  refine hs (summable_im_div_of_tprod_ne_zero hZ hz ?_)
  rwa [← norm_halfPlaneBlaschkeProd hZ hz, norm_ne_zero_iff]

/-- The Blaschke product vanishes at the points `z_j`. -/
@[simp]
theorem halfPlaneBlaschkeProd_apply_self (Z : ι → ℂ) (j : ι) :
    halfPlaneBlaschkeProd Z (Z j) = 0 :=
  tprod_of_exists_eq_zero ⟨j, halfPlaneBlaschkeFactor_self _⟩

/-- Under the Blaschke condition `∑ Im z_j / (1 + |z_j|²) < ∞`, the zeros of the Blaschke product in
the upper half-plane are the points `z_j`. -/
theorem halfPlaneBlaschkeProd_eq_zero_iff (hZ : ∀ j, 0 < (Z j).im)
    (hs : Summable fun j ↦ (Z j).im / (1 + ‖Z j‖ ^ 2)) (hz : 0 < z.im) :
    halfPlaneBlaschkeProd Z z = 0 ↔ z ∈ range Z := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hzZ
    have hne : ∀ j, 1 + (halfPlaneBlaschkeFactor (Z j) z - 1) ≠ 0 := fun j ↦ by
      rw [add_sub_cancel, Ne, halfPlaneBlaschkeFactor_eq_zero_iff
        (sub_conj_ne_zero_of_im_add_pos (add_pos hz (hZ j)))]
      exact fun e ↦ hzZ ⟨j, e.symm⟩
    have := tprod_one_add_ne_zero_of_summable hne
      (summable_norm_halfPlaneBlaschkeFactor_sub_one hZ hs hz)
    simp only [add_sub_cancel] at this
    exact this h
  · rintro ⟨j, rfl⟩
    exact halfPlaneBlaschkeProd_apply_self Z j

/-- Under the Blaschke condition, `log |B(z)| = ∑_j log |(z - z_j) / (z - z̄_j)|` if `z` is none of
the points `z_j`. -/
theorem hasSum_log_pseudoHyperbolicHalfPlane (hZ : ∀ j, 0 < (Z j).im)
    (hs : Summable fun j ↦ (Z j).im / (1 + ‖Z j‖ ^ 2)) (hz : 0 < z.im) (hzZ : z ∉ range Z) :
    HasSum (fun j ↦ Real.log (pseudoHyperbolicHalfPlane z (Z j)))
      (Real.log ‖halfPlaneBlaschkeProd Z z‖) := by
  have hlog := (summable_norm_halfPlaneBlaschkeFactor_sub_one hZ hs hz).summable_log_norm_one_add
  simp only [add_sub_cancel, norm_halfPlaneBlaschkeFactor] at hlog
  have hpos : ∀ j, 0 < pseudoHyperbolicHalfPlane z (Z j) := fun j ↦
    pseudoHyperbolicHalfPlane_pos hz (hZ j) fun e ↦ hzZ ⟨j, e.symm⟩
  rw [← (Real.hasProd_of_hasSum_log hpos hlog.hasSum).unique
    (hasProd_pseudoHyperbolicHalfPlane hZ hz), Real.log_exp]
  exact hlog.hasSum

/-- Under the Blaschke condition the product converges locally uniformly in the upper half-plane. -/
theorem hasProdLocallyUniformlyOn_halfPlaneBlaschkeFactor (hZ : ∀ j, 0 < (Z j).im)
    (hs : Summable fun j ↦ (Z j).im / (1 + ‖Z j‖ ^ 2)) :
    HasProdLocallyUniformlyOn (fun j z ↦ halfPlaneBlaschkeFactor (Z j) z)
      (halfPlaneBlaschkeProd Z) upperHalfPlaneSet := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_upperHalfPlaneSet fun K hK hKc ↦ ?_
  obtain ⟨η, hη, hηK⟩ : ∃ η > 0, ∀ z ∈ K, η ≤ z.im := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn hne Complex.continuous_im.continuousOn
    exact ⟨z₀.im, hK hz₀, fun z hz ↦ hmin hz⟩
  obtain ⟨R, hR⟩ := (hKc.image (continuous_sub_right I)).isBounded.exists_norm_le
  have h := (hs.mul_left (4 + 2 * R * (R / η + 1))).hasProdUniformlyOn_one_add
    (f := fun j z ↦ halfPlaneBlaschkeFactor (Z j) z - 1) hKc
    (.of_forall fun j z hz ↦ norm_halfPlaneBlaschkeFactor_sub_one_le (hZ j) hη (hηK z hz)
      (hR _ (mem_image_of_mem _ hz)))
    fun j ↦ ContinuousOn.sub (fun z hz ↦ (differentiableAt_halfPlaneBlaschkeFactor
      (sub_conj_ne_zero_of_im_add_pos (add_pos (hK hz) (hZ j)))).continuousAt.continuousWithinAt)
      continuousOn_const
  simp only [add_sub_cancel] at h
  exact h

/-- The Blaschke product is holomorphic in the upper half-plane, for every family of points of the
upper half-plane. -/
theorem differentiableOn_halfPlaneBlaschkeProd (hZ : ∀ j, 0 < (Z j).im) :
    DifferentiableOn ℂ (halfPlaneBlaschkeProd Z) upperHalfPlaneSet := by
  by_cases hs : Summable fun j ↦ (Z j).im / (1 + ‖Z j‖ ^ 2)
  · refine (hasProdLocallyUniformlyOn_halfPlaneBlaschkeFactor hZ hs).differentiableOn
      (.of_forall fun S z hz ↦ ?_) isOpen_upperHalfPlaneSet
    exact (DifferentiableAt.fun_finsetProd fun j _ ↦ differentiableAt_halfPlaneBlaschkeFactor
      (sub_conj_ne_zero_of_im_add_pos (add_pos hz (hZ j)))).differentiableWithinAt
  · exact (differentiableOn_const 0).congr fun z hz ↦
      halfPlaneBlaschkeProd_eq_zero_of_not_summable hZ hs hz

/-- Reflection in the real line: the product of the family `z̄_j` at `z` is the conjugate of the
product of `Z` at `z̄`. This transfers the results to the lower half-plane. -/
theorem halfPlaneBlaschkeProd_conj (Z : ι → ℂ) (z : ℂ) :
    halfPlaneBlaschkeProd (fun j ↦ conj (Z j)) z = conj (halfPlaneBlaschkeProd Z (conj z)) := by
  simp only [halfPlaneBlaschkeProd, halfPlaneBlaschkeFactor_conj]
  exact (Function.LeftInverse.map_tprod (g := starRingEnd ℂ) (g' := starRingEnd ℂ) _
    Complex.continuous_conj Complex.continuous_conj conj_conj).symm

/-- Splitting off one factor: `B(z) = b_j(z) B_j(z)`, where `B_j` is the Blaschke product of the
points `z_k`, `k ≠ j`. -/
theorem halfPlaneBlaschkeProd_eq_mul (hZ : ∀ j, 0 < (Z j).im) (hz : 0 < z.im) (j : ι) :
    halfPlaneBlaschkeProd Z z =
      halfPlaneBlaschkeFactor (Z j) z * halfPlaneBlaschkeProd (fun k : {k // k ≠ j} ↦ Z k) z := by
  have h1 : HasProd ((fun k ↦ halfPlaneBlaschkeFactor (Z k) z) ∘ ((↑) : ({j} : Set ι) → ι))
      (halfPlaneBlaschkeFactor (Z j) z) :=
    hasProd_singleton j fun k ↦ halfPlaneBlaschkeFactor (Z k) z
  exact (h1.mul_compl (s := {j}) (hasProd_halfPlaneBlaschkeFactor
    (Z := fun k : ({j} : Set ι).compl ↦ Z k) (fun k ↦ hZ k) hz)).tprod_eq

/-! ## The derivative at a zero -/

/-- The derivative of the Blaschke product at `z_j` is `b_j'(z_j) B_j(z_j)`, where `B_j` is the
product of the points `z_k`, `k ≠ j`. -/
theorem hasDerivAt_halfPlaneBlaschkeProd (hZ : ∀ j, 0 < (Z j).im) (j : ι) :
    HasDerivAt (halfPlaneBlaschkeProd Z)
      (cexp (-(arg (Z j ^ 2 + 1) * I)) / (Z j - conj (Z j)) *
        halfPlaneBlaschkeProd (fun k : {k // k ≠ j} ↦ Z k) (Z j)) (Z j) := by
  have hU := isOpen_upperHalfPlaneSet.mem_nhds (show Z j ∈ upperHalfPlaneSet from hZ j)
  have hne : Z j - conj (Z j) ≠ 0 := sub_conj_ne_zero_of_im_add_pos (add_pos (hZ j) (hZ j))
  have h1 : HasDerivAt (halfPlaneBlaschkeFactor (Z j))
      (cexp (-(arg (Z j ^ 2 + 1) * I)) / (Z j - conj (Z j))) (Z j) := by
    refine ((((hasDerivAt_id (Z j)).sub_const (Z j)).fun_div
      ((hasDerivAt_id (Z j)).sub_const (conj (Z j))) hne).const_mul _).congr_deriv ?_
    simp only [id_eq, sub_self]
    field_simp
    ring
  have h2 := (differentiableOn_halfPlaneBlaschkeProd (Z := fun k : {k // k ≠ j} ↦ Z k)
    fun k ↦ hZ k).differentiableAt hU
  have h3 := h1.fun_mul h2.hasDerivAt
  rw [halfPlaneBlaschkeFactor_self, zero_mul, add_zero] at h3
  exact h3.congr_of_eventuallyEq
    (eventually_of_mem hU fun z hz ↦ halfPlaneBlaschkeProd_eq_mul hZ hz j)

/-- `2 Im z_j |B'(z_j)| = |B_j(z_j)|`, where `B_j` is the Blaschke product of the points `z_k`,
`k ≠ j`. -/
theorem two_mul_im_mul_norm_deriv_halfPlaneBlaschkeProd (hZ : ∀ j, 0 < (Z j).im) (j : ι) :
    2 * (Z j).im * ‖deriv (halfPlaneBlaschkeProd Z) (Z j)‖ =
      ‖halfPlaneBlaschkeProd (fun k : {k // k ≠ j} ↦ Z k) (Z j)‖ := by
  have hj := hZ j
  rw [(hasDerivAt_halfPlaneBlaschkeProd hZ j).deriv, norm_mul, norm_div, norm_sub_conj_self,
    abs_of_pos hj, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]
  field_simp

end AnalysisToolkit
