/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.EulerTransformation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussSummation

/-!
# Bounds of the hypergeometric function `₂F₁(b, b; γ; x)` and growth of the binomial coefficients

Here `multichoose b k = b (b+1) ⋯ (b+k-1) / k!` is the coefficient of `x^k` in `(1-x)^(-b)`, and
`₂F₁` is Mathlib's `ordinaryHypergeometric`. Put `b = (γ+t)/2`, so that `t = 2b - γ`; for
`γ > 0` and `0 ≤ x < 1` the size of `₂F₁(b, b; γ; x)` depends on the sign of `t`. These are the
values of the Forelli–Rudin integrals at `|z|² = x`, with `γ = 1` for the circle, `α + 2` for the
disc, `n` for the sphere of `ℂⁿ` and `n + α + 1` for its ball.

## Main results

* `hasSum_multichoose_mul_multichoose_div_mul_pow`: the series of `₂F₁(a, b; c; x)`, `|x| < 1`,
  in binomial coefficients.
* `tendsto_multichoose_div_rpow`: `multichoose b k / (k+1)^(b-1) → 1 / Γ(b)`. This is the real
  form of `TauCeti.tendsto_ringChoose_add_sub_one_div_cpow` of
  `TauCeti.Analysis.Complex.SingularityAnalysis.RingChoose`.
* `exists_abs_multichoose_le`, `exists_le_abs_multichoose`: `|multichoose b k|` is comparable with
  `(k+1)^(b-1)`; the lower bound if `b` is not `0, -1, -2, …`.
* `ordinaryHypergeometric_bounds_of_neg`: for `t < 0`,
  `1 ≤ ₂F₁(b, b; γ; x) ≤ Γ(γ) Γ(-t) / Γ((γ-t)/2)²`.
* `ordinaryHypergeometric_bounds_of_pos`: for `t > 0`, `₂F₁(b, b; γ; x)` lies between
  `(1-x)^(-t)` and `Γ(γ) Γ(t) / Γ((γ+t)/2)² (1-x)^(-t)`.
* `exists_ordinaryHypergeometric_bounds_zero`: for `t = 0` it is comparable with
  `1 + log (1/(1-x))`.

The constants of the two cases `t ≠ 0` are sharp (`x = 0` and `x → 1`). They come from Euler's
transformation and Gauss's summation theorem, both of Tau Ceti.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

public section

open Filter Set
open scoped Topology

namespace AnalysisToolkit

variable {b γ t x y : ℝ} {k : ℕ}

private theorem factorial_mul_multichoose (b : ℝ) (k : ℕ) :
    (k.factorial : ℝ) * Ring.multichoose b k = ∏ i ∈ Finset.range k, (b + i) := by
  rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- `multichoose b k > 0` for `b > 0`. -/
theorem multichoose_pos (hb : 0 < b) (k : ℕ) : 0 < Ring.multichoose b k := by
  have h : 0 < (k.factorial : ℝ) * Ring.multichoose b k := by
    rw [factorial_mul_multichoose]
    exact Finset.prod_pos fun i _ ↦ by positivity
  exact pos_of_mul_pos_right h (Nat.cast_nonneg _)

private theorem multichoose_ne_zero (hb : ∀ m : ℕ, b ≠ -m) (k : ℕ) :
    Ring.multichoose b k ≠ 0 := by
  have h : (k.factorial : ℝ) * Ring.multichoose b k ≠ 0 := by
    rw [factorial_mul_multichoose]
    exact Finset.prod_ne_zero_iff.2 fun i _ h ↦ hb i (eq_neg_of_add_eq_zero_left h)
  exact right_ne_zero_of_mul h

private theorem multichoose_neg_natCast_eq_zero {m k : ℕ} (h : m < k) :
    Ring.multichoose (-m : ℝ) k = 0 := by
  have h0 : (k.factorial : ℝ) * Ring.multichoose (-m : ℝ) k = 0 := by
    rw [factorial_mul_multichoose]
    exact Finset.prod_eq_zero (Finset.mem_range.2 h) (neg_add_cancel _)
  exact (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 k.factorial_ne_zero)

private theorem multichoose_div_rpow_eq (hb : ∀ m : ℕ, b ≠ -m) (hk : k ≠ 0) :
    Ring.multichoose b k / ((k : ℝ) + 1) ^ (b - 1) =
      ((k : ℝ) / (k + 1)) ^ b * ((1 + (k : ℝ)⁻¹) / (1 + b * (k : ℝ)⁻¹)) /
        Real.GammaSeq b k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hbk : b + k ≠ 0 := fun h ↦ hb k (eq_neg_of_add_eq_zero_left h)
  have hbk' : (k : ℝ) + b ≠ 0 := by rwa [add_comm]
  have hm := multichoose_ne_zero hb k
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [Real.GammaSeq, Finset.prod_range_succ, ← factorial_mul_multichoose,
    Real.div_rpow hk'.le (by positivity), Real.rpow_sub_one (by positivity)]
  have h1 : (k : ℝ) ^ b ≠ 0 := (Real.rpow_pos_of_pos hk' _).ne'
  have h2 : ((k : ℝ) + 1) ^ b ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  field_simp
  rw [add_comm (k : ℝ) b]

/-- **Gauss's formula** for the binomial coefficients: `multichoose b k / (k+1)^(b-1)` tends to
`1 / Γ(b)`. For `b = 0, -1, -2, …` both sides are `0`. -/
theorem tendsto_multichoose_div_rpow (b : ℝ) :
    Tendsto (fun k : ℕ ↦ Ring.multichoose b k / ((k : ℝ) + 1) ^ (b - 1)) atTop
      (𝓝 (Real.Gamma b)⁻¹) := by
  by_cases hb : ∀ m : ℕ, b ≠ -m
  · have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) / (k + 1)) ^ b) atTop (𝓝 1) := by
      simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).rpow_const (p := b)
        (.inl one_ne_zero)
    have h0 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have h2 : Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)⁻¹) / (1 + b * (k : ℝ)⁻¹)) atTop (𝓝 1) := by
      have := (h0.const_add 1).div ((h0.const_mul b).const_add 1) (by simp)
      rwa [mul_zero, add_zero, div_one] at this
    have h := (h1.mul h2).div (Real.GammaSeq_tendsto_Gamma b) (Real.Gamma_ne_zero hb)
    rw [one_mul, one_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with k hk
    exact (multichoose_div_rpow_eq hb hk).symm
  · push Not at hb
    obtain ⟨m, rfl⟩ := hb
    rw [Real.Gamma_neg_nat_eq_zero, inv_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop m] with k hk
    rw [multichoose_neg_natCast_eq_zero hk, zero_div]

/-- `|multichoose b k| ≤ C (k+1)^(b-1)` for all `k`. -/
theorem exists_abs_multichoose_le (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, |Ring.multichoose b k| ≤ C * ((k : ℝ) + 1) ^ (b - 1) := by
  obtain ⟨C, hC⟩ := (tendsto_multichoose_div_rpow b).abs.bddAbove_range
  refine ⟨max C 1, by positivity, fun k ↦ ?_⟩
  have hp : (0 : ℝ) < ((k : ℝ) + 1) ^ (b - 1) := Real.rpow_pos_of_pos (by positivity) _
  have h := hC (mem_range_self k)
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp] at h
  exact h.trans (by gcongr; exact le_max_left _ _)

/-- `c (k+1)^(b-1) ≤ |multichoose b k|` for all `k`, if `b` is not `0, -1, -2, …`. -/
theorem exists_le_abs_multichoose (hb : ∀ m : ℕ, b ≠ -m) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * ((k : ℝ) + 1) ^ (b - 1) ≤ |Ring.multichoose b k| := by
  have hp (k : ℕ) : (0 : ℝ) < ((k : ℝ) + 1) ^ (b - 1) := Real.rpow_pos_of_pos (by positivity) _
  have h := (tendsto_multichoose_div_rpow b).abs.inv₀
    (abs_ne_zero.2 (inv_ne_zero (Real.Gamma_ne_zero hb)))
  obtain ⟨C, hC⟩ := h.bddAbove_range
  refine ⟨(max C 1)⁻¹, by positivity, fun k ↦ ?_⟩
  have h0 : 0 < |Ring.multichoose b k / ((k : ℝ) + 1) ^ (b - 1)| :=
    abs_pos.2 (div_ne_zero (multichoose_ne_zero hb k) (hp k).ne')
  have h1 := inv_le_of_inv_le₀ h0 ((hC (mem_range_self k)).trans (le_max_left C 1))
  rwa [abs_div, abs_of_pos (hp k), le_div_iff₀ (hp k)] at h1

/-! ## The series of `₂F₁` in binomial coefficients -/

private theorem coefficient_eq_multichoose {𝕂 : Type*} [RCLike 𝕂] (a b c : 𝕂) (k : ℕ) :
    ordinaryHypergeometricCoefficient a b c k =
      Ring.multichoose a k * Ring.multichoose b k / Ring.multichoose c k := by
  rw [ordinaryHypergeometricCoefficient,
    TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
    TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
    TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer]
  have : (k.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  field_simp

/-- **The series of `₂F₁` in binomial coefficients**: for all real `a`, `b`, `c` and `|x| < 1`,
`₂F₁(a, b; c; x) = ∑ multichoose a k · multichoose b k / multichoose c k · x^k`. -/
theorem hasSum_multichoose_mul_multichoose_div_mul_pow (a b c : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦
        Ring.multichoose a k * Ring.multichoose b k / Ring.multichoose c k * x ^ k)
      (₂F₁ a b c x) :=
  (TauCeti.hasSum_ordinaryHypergeometric a b c (by rwa [Real.norm_eq_abs])).congr_fun fun k ↦ by
    rw [coefficient_eq_multichoose, smul_eq_mul]

private theorem hasSum_sq (γ b : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ Ring.multichoose b k ^ 2 / Ring.multichoose γ k * x ^ k)
      (₂F₁ b b γ x) := by
  simpa only [sq] using hasSum_multichoose_mul_multichoose_div_mul_pow b b γ
    (by rw [abs_of_nonneg hx.1]; exact hx.2 : |x| < 1)

private theorem coeff_nonneg (hγ : 0 < γ) (b : ℝ) (k : ℕ) :
    0 ≤ Ring.multichoose b k ^ 2 / Ring.multichoose γ k :=
  div_nonneg (sq_nonneg _) (multichoose_pos hγ k).le

/-- `1 ≤ ₂F₁(b, b; γ; x)` for `γ > 0`, every real `b` and `0 ≤ x < 1`. -/
theorem one_le_ordinaryHypergeometric_self (hγ : 0 < γ) (b : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
    1 ≤ ₂F₁ b b γ x := by
  simpa using le_hasSum (hasSum_sq γ b hx) 0 fun k _ ↦
    mul_nonneg (coeff_nonneg hγ b k) (pow_nonneg hx.1 _)

/-! ## Euler's transformation and Gauss's theorem for real arguments -/

private theorem ofReal_ordinaryHypergeometric (a b c x : ℝ) :
    ((₂F₁ a b c x : ℝ) : ℂ) = ₂F₁ (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  have h (a : ℝ) : Ring.multichoose (a : ℂ) k = ((Ring.multichoose a k : ℝ) : ℂ) :=
    (Ring.map_multichoose (algebraMap ℝ ℂ) a k).symm
  -- the terms of the two series, in terms of the coefficients
  change ((ordinaryHypergeometricCoefficient a b c k • x ^ k : ℝ) : ℂ) =
    ordinaryHypergeometricCoefficient (a : ℂ) b c k • (x : ℂ) ^ k
  rw [coefficient_eq_multichoose, coefficient_eq_multichoose, h, h, h, smul_eq_mul, smul_eq_mul]
  push_cast
  rfl

private theorem ofReal_ne_neg_natCast (hγ : 0 < γ) (k : ℕ) : (γ : ℂ) ≠ -k := fun h ↦ by
  have h1 : γ = -k := by exact_mod_cast h
  linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

/-- Euler's transformation: `₂F₁(b, b; γ; x) = (1-x)^(-t) ₂F₁(b', b'; γ; x)` with
`b = (γ+t)/2`, `b' = (γ-t)/2`. -/
private theorem eq_rpow_mul (hγ : 0 < γ) (t : ℝ) (hx : x < 1) (hx' : |x| < 1) :
    ₂F₁ ((γ + t) / 2) ((γ + t) / 2) γ x =
      (1 - x) ^ (-t) * ₂F₁ ((γ - t) / 2) ((γ - t) / 2) γ x := by
  have hz : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have e : γ - (γ + t) / 2 = (γ - t) / 2 := by ring
  have e' : (γ - t) / 2 - (γ + t) / 2 = -t := by ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ofReal_ordinaryHypergeometric, ofReal_ordinaryHypergeometric,
    Complex.ordinaryHypergeometric_euler _ _ (ofReal_ne_neg_natCast hγ) hz,
    Complex.ofReal_cpow (by linarith)]
  simp only [← Complex.ofReal_sub, ← Complex.ofReal_one, e]
  rw [e']

private theorem monotone_bound (hγ : 0 < γ) (b : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    ₂F₁ b b γ x ≤ ₂F₁ b b γ y := by
  refine hasSum_le (fun k ↦ ?_) (hasSum_sq γ b ⟨hx, hxy.trans_lt hy⟩)
    (hasSum_sq γ b ⟨hx.trans hxy, hy⟩)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy k) (coeff_nonneg hγ b k)

private theorem tendsto_nhdsLT_one (hγ : 0 < γ) (ht : t < 0) :
    Tendsto (fun x : ℝ ↦ ₂F₁ ((γ + t) / 2) ((γ + t) / 2) γ x) (𝓝[<] 1)
      (𝓝 (Real.Gamma γ * Real.Gamma (-t) / Real.Gamma ((γ - t) / 2) ^ 2)) := by
  have hball : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[<] 1) (𝓝[Metric.ball 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      simpa [abs_of_pos hx.1] using hx.2
  set b := (γ + t) / 2 with hb
  have e1 : (γ : ℂ) - (b : ℂ) = (((γ - t) / 2 : ℝ) : ℂ) := by rw [hb]; push_cast; ring
  have e0 : (γ : ℂ) - (b : ℂ) - (b : ℂ) = ((-t : ℝ) : ℂ) := by rw [hb]; push_cast; ring
  have h := (Complex.tendsto_ordinaryHypergeometric_nhdsWithin_ball_one (a := (b : ℂ))
    (b := (b : ℂ)) (ofReal_ne_neg_natCast hγ) (by rw [e0, Complex.ofReal_re]; linarith)).comp hball
  rw [e0, e1] at h
  simp only [Complex.Gamma_ofReal, ← sq] at h
  refine tendsto_ofReal_iff.1 (by
    simpa only [Function.comp_def, ← ofReal_ordinaryHypergeometric, ← Complex.ofReal_mul,
      ← Complex.ofReal_pow, ← Complex.ofReal_div] using h)

/-! ## The explicit bounds, `t ≠ 0` -/

/-- **The bounds of `₂F₁(b, b; γ; x)`, `t = 2b - γ < 0`**: for `γ > 0` and `0 ≤ x < 1`,
`1 ≤ ₂F₁((γ+t)/2, (γ+t)/2; γ; x) ≤ Γ(γ) Γ(-t) / Γ((γ-t)/2)²`. Both constants are sharp. -/
theorem ordinaryHypergeometric_bounds_of_neg (hγ : 0 < γ) (ht : t < 0)
    (hx : x ∈ Ico (0 : ℝ) 1) :
    1 ≤ ₂F₁ ((γ + t) / 2) ((γ + t) / 2) γ x ∧ ₂F₁ ((γ + t) / 2) ((γ + t) / 2) γ x ≤
      Real.Gamma γ * Real.Gamma (-t) / Real.Gamma ((γ - t) / 2) ^ 2 := by
  refine ⟨one_le_ordinaryHypergeometric_self hγ _ hx, ge_of_tendsto (tendsto_nhdsLT_one hγ ht) ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
  exact monotone_bound hγ _ hx.1 hy.1.le hy.2

/-- **The bounds of `₂F₁(b, b; γ; x)`, `t = 2b - γ > 0`**: for `γ > 0` and `0 ≤ x < 1`,
`(1-x)^(-t) ≤ ₂F₁((γ+t)/2, (γ+t)/2; γ; x) ≤ Γ(γ) Γ(t) / Γ((γ+t)/2)² (1-x)^(-t)`. Both constants
are sharp. -/
theorem ordinaryHypergeometric_bounds_of_pos (hγ : 0 < γ) (ht : 0 < t)
    (hx : x ∈ Ico (0 : ℝ) 1) :
    (1 - x) ^ (-t) ≤ ₂F₁ ((γ + t) / 2) ((γ + t) / 2) γ x ∧
      ₂F₁ ((γ + t) / 2) ((γ + t) / 2) γ x ≤
        Real.Gamma γ * Real.Gamma t / Real.Gamma ((γ + t) / 2) ^ 2 * (1 - x) ^ (-t) := by
  have h := ordinaryHypergeometric_bounds_of_neg hγ (neg_lt_zero.2 ht) hx
  rw [neg_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h
  have hp : 0 ≤ (1 - x) ^ (-t) := Real.rpow_nonneg (by linarith [hx.2]) _
  rw [eq_rpow_mul hγ t hx.2 (by rw [abs_of_nonneg hx.1]; exact hx.2)]
  exact ⟨le_mul_of_one_le_right hp h.1, by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right h.2 hp⟩

/-! ## The case `t = 0` -/

private theorem exists_coeff_bounds (hγ : 0 < γ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ,
    c * ((k : ℝ) + 1)⁻¹ ≤ Ring.multichoose (γ / 2) k ^ 2 / Ring.multichoose γ k ∧
      Ring.multichoose (γ / 2) k ^ 2 / Ring.multichoose γ k ≤ C * ((k : ℝ) + 1)⁻¹ := by
  have hb : 0 < γ / 2 := by positivity
  have hne (s : ℝ) (hs : 0 < s) (m : ℕ) : s ≠ -m := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact (by linarith : -(m : ℝ) < s).ne'
  obtain ⟨c, hc, hl⟩ := exists_le_abs_multichoose (hne _ hb)
  obtain ⟨C, hC, hu⟩ := exists_abs_multichoose_le (γ / 2)
  obtain ⟨d, hd, hl'⟩ := exists_le_abs_multichoose (hne _ hγ)
  obtain ⟨D, hD, hu'⟩ := exists_abs_multichoose_le γ
  refine ⟨c ^ 2 / D, C ^ 2 / d, by positivity, by positivity, fun k ↦ ?_⟩
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h1 : ((k : ℝ) + 1)⁻¹ * ((k : ℝ) + 1) ^ (γ - 1) =
      (((k : ℝ) + 1) ^ (γ / 2 - 1)) ^ 2 := by
    rw [sq, ← Real.rpow_neg_one, ← Real.rpow_add hk, ← Real.rpow_add hk]
    ring_nf
  have h2 := hl k
  have h3 := hu k
  have h4 := hl' k
  have h5 := hu' k
  rw [abs_of_pos (multichoose_pos hb k)] at h2 h3
  rw [abs_of_pos (multichoose_pos hγ k)] at h4 h5
  rw [le_div_iff₀ (multichoose_pos hγ k), div_le_iff₀ (multichoose_pos hγ k)]
  constructor
  · calc c ^ 2 / D * ((k : ℝ) + 1)⁻¹ * Ring.multichoose γ k
        ≤ c ^ 2 / D * ((k : ℝ) + 1)⁻¹ * (D * ((k : ℝ) + 1) ^ (γ - 1)) := by gcongr
      _ = (c * ((k : ℝ) + 1) ^ (γ / 2 - 1)) ^ 2 := by rw [mul_pow, ← h1]; field_simp
      _ ≤ _ := by gcongr
  · calc Ring.multichoose (γ / 2) k ^ 2
        ≤ (C * ((k : ℝ) + 1) ^ (γ / 2 - 1)) ^ 2 := by
          have := (multichoose_pos hb k).le
          gcongr
      _ = C ^ 2 / d * ((k : ℝ) + 1)⁻¹ * (d * ((k : ℝ) + 1) ^ (γ - 1)) := by
          rw [mul_pow, ← h1]; field_simp
      _ ≤ _ := by gcongr

/-- `∑ x^k / (k+1)` is comparable with `1 + log (1/(1-x))`. -/
private theorem tsum_pow_div_bounds (hx : x ∈ Ico (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ x ^ k / (k + 1)) ∧
      (1 + Real.log (1 - x)⁻¹) / 2 ≤ ∑' k : ℕ, x ^ k / ((k : ℝ) + 1) ∧
        ∑' k : ℕ, x ^ k / ((k : ℝ) + 1) ≤ 1 + Real.log (1 - x)⁻¹ := by
  have hx' : |x| < 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hL := Real.hasSum_pow_div_log_of_abs_lt_one hx'
  have h0 (k : ℕ) : 0 ≤ x ^ k / ((k : ℝ) + 1) := div_nonneg (pow_nonneg hx.1 _) (by positivity)
  have hs : Summable fun k : ℕ ↦ x ^ k / ((k : ℝ) + 1) :=
    Summable.of_nonneg_of_le h0 (fun k ↦ div_le_self (pow_nonneg hx.1 _) (by simp))
      (summable_geometric_of_lt_one hx.1 hx.2)
  rw [Real.log_inv]
  refine ⟨hs, ?_, ?_⟩
  · have h1 : 1 ≤ ∑' k : ℕ, x ^ k / ((k : ℝ) + 1) := by
      simpa using hs.le_tsum 0 fun k _ ↦ h0 k
    have h2 : -Real.log (1 - x) ≤ ∑' k : ℕ, x ^ k / ((k : ℝ) + 1) := by
      refine hasSum_le (fun k ↦ ?_) hL hs.hasSum
      exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one hx.1 hx.2.le (Nat.le_succ k))
        (by positivity)
    linarith
  · rw [hs.tsum_eq_zero_add]
    have h1 : ∑' k : ℕ, x ^ (k + 1) / (((k + 1 : ℕ) : ℝ) + 1) ≤ -Real.log (1 - x) := by
      refine hasSum_le (fun k ↦ ?_) ((summable_nat_add_iff 1).2 hs).hasSum hL
      push_cast
      exact div_le_div_of_nonneg_left (pow_nonneg hx.1 _) (by positivity) (by linarith)
    have h2 : x ^ 0 / (((0 : ℕ) : ℝ) + 1) = 1 := by simp
    linarith only [h1, h2]

/-- **The bounds of `₂F₁(γ/2, γ/2; γ; x)`** (the case `t = 0`): for `γ > 0` it is comparable with
`1 + log (1/(1-x))` on `[0, 1)`, with constants that depend on `γ` only. -/
theorem exists_ordinaryHypergeometric_bounds_zero (hγ : 0 < γ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ Ico (0 : ℝ) 1,
      c * (1 + Real.log (1 - x)⁻¹) ≤ ₂F₁ (γ / 2) (γ / 2) γ x ∧
        ₂F₁ (γ / 2) (γ / 2) γ x ≤ C * (1 + Real.log (1 - x)⁻¹) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_coeff_bounds hγ
  refine ⟨c / 2, C, by positivity, hC, fun x hx ↦ ?_⟩
  obtain ⟨hs, h1, h2⟩ := tsum_pow_div_bounds hx
  have hS := hasSum_sq γ (γ / 2) hx
  have hle : c * (∑' k : ℕ, x ^ k / ((k : ℝ) + 1)) ≤ ₂F₁ (γ / 2) (γ / 2) γ x := by
    refine hasSum_le (fun k ↦ ?_) (hs.hasSum.mul_left c) hS
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (h k).1 (pow_nonneg hx.1 _))
    ring
  have hge : ₂F₁ (γ / 2) (γ / 2) γ x ≤ C * ∑' k : ℕ, x ^ k / ((k : ℝ) + 1) := by
    refine hasSum_le (fun k ↦ ?_) hS (hs.hasSum.mul_left C)
    refine (mul_le_mul_of_nonneg_right (h k).2 (pow_nonneg hx.1 _)).trans_eq ?_
    ring
  refine ⟨le_trans ?_ hle, hge.trans (by gcongr)⟩
  rw [div_mul_eq_mul_div, ← mul_div_assoc']
  gcongr

end AnalysisToolkit
