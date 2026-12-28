/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.HalfPlane.CarlesonDelta
public import AnalysisToolkit.Sequences.CarlesonLine

/-!
# Blaschke products of Carleson sequences

Let `Z : ι → ℂ` be a family of points of the upper half-plane such that `∑_j Im z_j δ_{z_j}` is a
Carleson measure with constant `K`, that is, `∑_{|z_j - x| < r} Im z_j ≤ K r` for `x` real and
`r > 0`. Then the Blaschke product of `Z` is bounded below away from its zeros, and `Z` is uniformly
separated if it is separated for the pseudohyperbolic distance. The constant `K` is for discs
`D(x, r)`; with squares of side `ℓ` on the real line, as in Garnett's book, the constants differ by
a factor (at most `2` in one direction and `√5/2` in the other).

The measure is written `Measure.sum fun j ↦ ENNReal.ofReal (Z j).im • Measure.dirac (Z j)`, with
multiplicities; for an injective family it is `(Measure.count.restrict (range Z)).withDensity c`,
`c w = Im w`, the form of `AnalysisToolkit.Sequences.CarlesonLine` (`sum_smul_dirac_eq_withDensity`,
`sum_ofReal_im_smul_dirac_eq`).

## Main results

* `IsCarlesonWith.tsum_im_mul_im_div_le`: `∑_j Im z Im z_j / |z - z̄_j|² ≤ 2K`.
* `IsCarlesonWith.summable_im_div`: the Blaschke condition.
* `IsCarlesonWith.exp_neg_le_norm_halfPlaneBlaschkeProd`: `|B(z)| ≥ exp(-4K(1 + 2 log⁺(1/δ)))`
  if the pseudohyperbolic distance from `z` to each `z_j` is at least `δ`.
* `IsCarlesonWith.ofReal_exp_neg_le_carlesonDelta`: `δ(Z) ≥ exp(-4K(1 + 2 log⁺(1/δ)))` if
  the points are `δ`-separated for the pseudohyperbolic distance.
* `IsCarlesonWith.exp_neg_mul_iInf_le_norm_halfPlaneBlaschkeProd`: then also
  `|B(z)| ≥ exp(-4K(1 + 2 log⁺(2/δ))) inf_j |(z - z_j) / (z - z̄_j)|` in the whole half-plane.

**Provenance.** `OrtegaCerdaSeip/Products/{BlaschkeAux, BlaschkeCarleson}.lean` of MR2500512 (same
author, Apache-2.0). Changes: for families, with multiplicities; the library's `IsCarlesonWith`; the
constants `4` and `16` instead of `10` and `90`; the Blaschke condition is not a hypothesis and
follows without separation; the exponents are logarithmic in `δ`, those of the source are `1/δ²`.
-/

public section

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

namespace AnalysisToolkit

variable {ι : Type*} {Z : ι → ℂ} {z : ℂ} {K : ℝ≥0} {δ : ℝ}

/-! ## The measure of a family of points -/

/-- For an injective family `Z`, the measure `∑_j c(z_j) δ_{z_j}` is the counting measure of the set
of the points, with density `c`. -/
theorem sum_smul_dirac_eq_withDensity {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {Z : ι → X} (hinj : Function.Injective Z) (c : X → ℝ≥0∞) :
    (Measure.sum fun j ↦ c (Z j) • Measure.dirac (Z j)) =
      (Measure.count.restrict (range Z)).withDensity c := by
  ext s hs
  rw [count_restrict_withDensity_apply _ _ hs, Measure.sum_apply _ hs, inter_comm,
    tsum_subtype (s ∩ range Z) c, inter_comm, ← indicator_indicator, ← tsum_subtype (range Z),
    tsum_range (s.indicator c) hinj]
  refine tsum_congr fun j ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases h : Z j ∈ s <;> simp [h]

/-- For an injective family of points of the closed upper half-plane, `∑_j Im z_j δ_{z_j}` is the
measure `∑_{w} |Im w| δ_w` of the set of the points. -/
theorem sum_ofReal_im_smul_dirac_eq (hinj : Function.Injective Z) (hZ : ∀ j, 0 ≤ (Z j).im) :
    (Measure.sum fun j ↦ ENNReal.ofReal (Z j).im • Measure.dirac (Z j)) =
      (Measure.count.restrict (range Z)).withDensity fun w ↦ ENNReal.ofReal |w.im| := by
  rw [← sum_smul_dirac_eq_withDensity hinj]
  simp only [abs_of_nonneg (hZ _)]

/-! ## The Poisson bound -/

/-- The Poisson bound for a Carleson sequence: if `∑_{|z_j - x| < r} Im z_j ≤ K r` for all discs
centred on the real line, then `∑_j Im z Im z_j / |z - z̄_j|² ≤ 2K` in the upper half-plane. -/
theorem IsCarlesonWith.tsum_im_mul_im_div_le
    (h : IsCarlesonWith (range ofReal) 0
      (Measure.sum fun j ↦ ENNReal.ofReal (Z j).im • Measure.dirac (Z j)) K)
    (hZ : ∀ j, 0 < (Z j).im) (hz : 0 < z.im) :
    ∑' j, ENNReal.ofReal (z.im * (Z j).im / ‖z - conj (Z j)‖ ^ 2) ≤ 2 * K := by
  have h1 := h.lintegral_poisson_le_two_mul z.re hz
  simp only [lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul] at h1
  refine (tsum_le_tsum fun j ↦ ?_).trans h1
  have hj := hZ j
  rw [← ENNReal.ofReal_mul hj.le, mul_div_assoc', mul_comm z.im]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, conj_re, conj_im, ofReal_re, ofReal_im]
  nlinarith [mul_pos hz hj]

/-- The Poisson bound for finite sums: `∑_{j ∈ S} Im z Im z_j / |z - z̄_j|² ≤ 2K`. -/
theorem IsCarlesonWith.sum_im_mul_im_div_le
    (h : IsCarlesonWith (range ofReal) 0
      (Measure.sum fun j ↦ ENNReal.ofReal (Z j).im • Measure.dirac (Z j)) K)
    (hZ : ∀ j, 0 < (Z j).im) (hz : 0 < z.im) (S : Finset ι) :
    ∑ j ∈ S, z.im * (Z j).im / ‖z - conj (Z j)‖ ^ 2 ≤ 2 * K := by
  have h1 := (sum_le_tsum S).trans (h.tsum_im_mul_im_div_le hZ hz)
  have h2 : (2 * K : ℝ≥0∞) = ENNReal.ofReal (2 * K) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (mul_pos hz (hZ j)).le (sq_nonneg _), h2,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact h1

/-- A Carleson sequence satisfies the Blaschke condition `∑ Im z_j / (1 + |z_j|²) < ∞`. -/
theorem IsCarlesonWith.summable_im_div
    (h : IsCarlesonWith (range ofReal) 0
      (Measure.sum fun j ↦ ENNReal.ofReal (Z j).im • Measure.dirac (Z j)) K)
    (hZ : ∀ j, 0 < (Z j).im) : Summable fun j ↦ (Z j).im / (1 + ‖Z j‖ ^ 2) := by
  have h1 : ∀ j, 0 ≤ (Z j).im / ‖I - conj (Z j)‖ ^ 2 := fun j ↦
    div_nonneg (hZ j).le (sq_nonneg _)
  have h2 : Summable fun j ↦ (Z j).im / ‖I - conj (Z j)‖ ^ 2 :=
    summable_of_sum_le h1 fun S ↦ by
      simpa using h.sum_im_mul_im_div_le hZ (z := I) (by simp) S
  refine Summable.of_nonneg_of_le (fun j ↦ div_nonneg (hZ j).le (by positivity)) (fun j ↦ ?_)
    (h2.mul_left 2)
  have hj := hZ j
  have h3 : 0 < ‖I - conj (Z j)‖ ^ 2 := pow_pos (norm_pos_iff.2
    (sub_conj_ne_zero_of_im_add_pos (by simpa using add_pos one_pos hj))) 2
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) h3]
  have h4 : ‖I - conj (Z j)‖ ^ 2 ≤ 2 * (1 + ‖Z j‖ ^ 2) := by
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le I (conj (Z j))) 2
    rw [norm_I, RCLike.norm_conj] at h5
    nlinarith [sq_nonneg (1 - ‖Z j‖)]
  nlinarith

/-! ## Lower bounds of the Blaschke product -/

/-- `exp(-(1 - ρ²)(1 + 2 log⁺(1/δ)) / 2) ≤ ρ` for `δ ≤ ρ ≤ 1`. -/
private lemma exp_neg_one_sub_sq_mul_le {δ ρ : ℝ} (hδ : 0 < δ) (h : δ ≤ ρ) (h1 : ρ ≤ 1) :
    Real.exp (-((1 - ρ ^ 2) * (1 + 2 * log⁺ δ⁻¹) / 2)) ≤ ρ := by
  have hρ : 0 < ρ := hδ.trans_le h
  rw [← Real.le_log_iff_exp_le hρ]
  have h2 := Real.one_sub_inv_le_log_of_pos (pow_pos hρ 2)
  rw [Real.log_pow] at h2
  push_cast at h2
  have h3 : -Real.log ρ ≤ log⁺ δ⁻¹ := by
    refine le_trans ?_ (le_max_right _ _)
    rw [Real.log_inv, neg_le_neg_iff]
    exact Real.log_le_log hδ h
  have h4 : ρ ^ 2 - 1 ≤ ρ ^ 2 * (2 * Real.log ρ) := by
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg ρ)
    rwa [mul_sub, mul_one, mul_inv_cancel₀ (by positivity)] at this
  have h5 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le h1
  nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h5)]

/-- Lower bound for finite products of a Carleson sequence: if `|(z - z_j) / (z - z̄_j)| ≥ δ` for
`j ∈ S`, then `∏_{j ∈ S} |(z - z_j) / (z - z̄_j)| ≥ exp(-4K(1 + 2 log⁺(1/δ)))`. -/
theorem IsCarlesonWith.exp_neg_le_prod_pseudoHyperbolicHalfPlane
    (h : IsCarlesonWith (range ofReal) 0
      (Measure.sum fun j ↦ ENNReal.ofReal (Z j).im • Measure.dirac (Z j)) K)
    (hZ : ∀ j, 0 < (Z j).im) (hδ : 0 < δ) (hz : 0 < z.im) {S : Finset ι}
    (hS : ∀ j ∈ S, δ ≤ pseudoHyperbolicHalfPlane z (Z j)) :
    Real.exp (-(4 * K * (1 + 2 * log⁺ δ⁻¹))) ≤ ∏ j ∈ S, pseudoHyperbolicHalfPlane z (Z j) := by
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j hj ↦
    exp_neg_one_sub_sq_mul_le hδ (hS j hj) (pseudoHyperbolicHalfPlane_le_one hz.le (hZ j).le))
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_neg_distrib, neg_le_neg_iff]
  have h1 := h.sum_im_mul_im_div_le hZ hz S
  have hlog : (0 : ℝ) ≤ log⁺ δ⁻¹ := Real.posLog_nonneg
  have h2 : ∀ j ∈ S, (1 - pseudoHyperbolicHalfPlane z (Z j) ^ 2) * (1 + 2 * log⁺ δ⁻¹) / 2 =
      2 * (1 + 2 * log⁺ δ⁻¹) * (z.im * (Z j).im / ‖z - conj (Z j)‖ ^ 2) := fun j _ ↦ by
    rw [one_sub_pseudoHyperbolicHalfPlane_sq
      (sub_conj_ne_zero_of_im_add_pos (add_pos hz (hZ j)))]
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  calc _ ≤ 2 * (1 + 2 * log⁺ δ⁻¹) * (2 * K) := by gcongr
    _ = _ := by ring

/-- The Blaschke product of a Carleson sequence is bounded below away from its zeros: if
`|(z - z_j) / (z - z̄_j)| ≥ δ` for all `j`, then `|B(z)| ≥ exp(-4K(1 + 2 log⁺(1/δ)))`. -/
theorem IsCarlesonWith.exp_neg_le_norm_halfPlaneBlaschkeProd
    (h : IsCarlesonWith (range ofReal) 0
      (Measure.sum fun j ↦ ENNReal.ofReal (Z j).im • Measure.dirac (Z j)) K)
    (hZ : ∀ j, 0 < (Z j).im) (hδ : 0 < δ) (hz : 0 < z.im)
    (hzZ : ∀ j, δ ≤ pseudoHyperbolicHalfPlane z (Z j)) :
    Real.exp (-(4 * K * (1 + 2 * log⁺ δ⁻¹))) ≤ ‖halfPlaneBlaschkeProd Z z‖ :=
  ge_of_tendsto' (hasProd_pseudoHyperbolicHalfPlane hZ hz) fun _ ↦
    h.exp_neg_le_prod_pseudoHyperbolicHalfPlane hZ hδ hz fun j _ ↦ hzZ j

/-- A Carleson sequence that is separated for the pseudohyperbolic distance is uniformly separated:
if `|(z_j - z_k) / (z_j - z̄_k)| ≥ δ` for `j ≠ k`, then `δ(Z) ≥ exp(-4K(1 + 2 log⁺(1/δ)))`. -/
theorem IsCarlesonWith.ofReal_exp_neg_le_carlesonDelta
    (h : IsCarlesonWith (range ofReal) 0
      (Measure.sum fun j ↦ ENNReal.ofReal (Z j).im • Measure.dirac (Z j)) K)
    (hZ : ∀ j, 0 < (Z j).im) (hδ : 0 < δ)
    (hsep : ∀ j k, j ≠ k → δ ≤ pseudoHyperbolicHalfPlane (Z j) (Z k)) :
    ENNReal.ofReal (Real.exp (-(4 * K * (1 + 2 * log⁺ δ⁻¹)))) ≤ carlesonDelta Z :=
  (ofReal_le_carlesonDelta_iff hZ).2 fun j _ hj ↦
    h.exp_neg_le_prod_pseudoHyperbolicHalfPlane hZ hδ (hZ j) fun k hk ↦
      hsep j k fun e ↦ hj (e ▸ hk)

/-- For a Carleson sequence that is `δ`-separated for the pseudohyperbolic distance,
`|B(z)| ≥ exp(-4K(1 + 2 log⁺(2/δ))) inf_j |(z - z_j) / (z - z̄_j)|` in the whole upper half-plane.
For the empty family the infimum is `0`. -/
theorem IsCarlesonWith.exp_neg_mul_iInf_le_norm_halfPlaneBlaschkeProd
    (h : IsCarlesonWith (range ofReal) 0
      (Measure.sum fun j ↦ ENNReal.ofReal (Z j).im • Measure.dirac (Z j)) K)
    (hZ : ∀ j, 0 < (Z j).im) (hδ : 0 < δ)
    (hsep : ∀ j k, j ≠ k → δ ≤ pseudoHyperbolicHalfPlane (Z j) (Z k)) (hz : 0 < z.im) :
    Real.exp (-(4 * K * (1 + 2 * log⁺ (2 / δ)))) * (⨅ j, pseudoHyperbolicHalfPlane z (Z j)) ≤
      ‖halfPlaneBlaschkeProd Z z‖ := by
  classical
  have hδ2 : 0 < δ / 2 := by positivity
  have e : 2 / δ = (δ / 2)⁻¹ := (inv_div _ _).symm
  have hbdd : BddBelow (range fun j ↦ pseudoHyperbolicHalfPlane z (Z j)) :=
    ⟨0, forall_mem_range.2 fun _ ↦ pseudoHyperbolicHalfPlane_nonneg _ _⟩
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · rw [Real.iInf_of_isEmpty, mul_zero]
    exact norm_nonneg _
  rw [e]
  by_cases hall : ∀ j, δ / 2 ≤ pseudoHyperbolicHalfPlane z (Z j)
  · exact (mul_le_of_le_one_right (Real.exp_pos _).le ((ciInf_le hbdd i).trans
      (pseudoHyperbolicHalfPlane_le_one hz.le (hZ i).le))).trans
      (h.exp_neg_le_norm_halfPlaneBlaschkeProd hZ hδ2 hz hall)
  push Not at hall
  obtain ⟨j, hj⟩ := hall
  have hrest : ∀ k, k ≠ j → δ / 2 ≤ pseudoHyperbolicHalfPlane z (Z k) := fun k hk ↦ by
    have h1 := hsep j k hk.symm
    have h2 := pseudoHyperbolicHalfPlane_triangle (hZ j) hz (hZ k)
    rw [pseudoHyperbolicHalfPlane_comm (Z j) z] at h2
    linarith
  rw [halfPlaneBlaschkeProd_eq_mul hZ hz j, norm_mul, norm_halfPlaneBlaschkeFactor, mul_comm]
  refine mul_le_mul (ciInf_le hbdd j) ?_ (Real.exp_pos _).le
    (pseudoHyperbolicHalfPlane_nonneg _ _)
  refine ge_of_tendsto' (hasProd_pseudoHyperbolicHalfPlane (Z := fun k : {k // k ≠ j} ↦ Z k)
    (fun k ↦ hZ k) hz) fun S ↦ ?_
  have := h.exp_neg_le_prod_pseudoHyperbolicHalfPlane hZ hδ2 hz
    (S := S.map (Function.Embedding.subtype _)) fun k hk ↦ hrest k (by
      obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 hk
      exact l.property)
  simpa using this

end AnalysisToolkit
