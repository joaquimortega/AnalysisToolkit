/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.HalfPlane.BlaschkeCarleson
public import AnalysisToolkit.HalfPlane.InterpolationTheorem

/-!
# Interpolating sequences, separation and Carleson measures in the upper half-plane

Carleson's theorem in its complete form: for a family `Z` of points `z_j` of the upper half-plane
the following are equivalent.

1. `Z` is interpolating for the bounded holomorphic functions.
2. `Z` is uniformly separated: `δ(Z) = inf_j ∏_{k ≠ j} |(z_j - z_k) / (z_j - z̄_k)| > 0`.
3. `Z` is separated for the pseudohyperbolic distance, and `∑_j Im z_j δ_{z_j}` is a Carleson
   measure.

## Main results

* `isCarlesonWith_of_sum_im_mul_im_div_le`: if `∑_j 4 y_k y_j / |z_k - z̄_j|² ≤ M` for each `k`,
  with `y_j = Im z_j`, then `∑_j y_j δ_{z_j}` is a Carleson measure with constant `5M` (a stopping
  time argument).
* `isCarlesonWith_of_carlesonDelta_pos`: a uniformly separated family gives a Carleson measure with
  constant `5 (1 + 2 log (1 / δ(Z)))`.
* `isHInftyInterpolating_tfae`: the theorem, for a family.
* `isHInftyInterpolating_coe_iff`: the equivalence of 1 and 3 for a set of points.

**Provenance.** `OrtegaCerdaSeip/Necessity/SepCarleson.lean` of MR2500512 (the same file in
MR1682065 and MR3223467; same author, Apache-2.0), section on uniform separation. Changes: for
families, from the bound of the sums in the first statement; the equivalence, which the sources do
not state, joins it to the results of `BlaschkeCarleson` and `InterpolationTheorem`.
-/

public section

open Complex MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal

namespace AnalysisToolkit

variable {ι : Type*} {Z : ι → ℂ} {M : ℝ}

/-- A square `[t, t + ℓ) × (0, ℓ]` whose upper half contains one of the points `z_j`, `j ∈ S`:
`∑_{j ∈ S} Im z_j ≤ (5/2) M ℓ`. -/
private lemma sum_im_le_of_mem_top (hZ : ∀ j, 0 < (Z j).im)
    (hM : ∀ (k : ι) (S : Finset ι),
      ∑ j ∈ S, 4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2 ≤ M)
    {t ℓ : ℝ} (hℓ : 0 < ℓ) {S : Finset ι}
    (hS : ∀ j ∈ S, t ≤ (Z j).re ∧ (Z j).re < t + ℓ ∧ (Z j).im ≤ ℓ) {k : ι} (hk : k ∈ S)
    (hkℓ : ℓ / 2 < (Z k).im) : ∑ j ∈ S, (Z j).im ≤ 5 / 2 * M * ℓ := by
  have hpt : ∀ j ∈ S, (Z j).im ≤
      5 / 2 * ℓ * (4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2) := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hS j hj
    obtain ⟨h1', h2', h3'⟩ := hS k hk
    have hjim := hZ j
    have hN : ‖Z k - conj (Z j)‖ ^ 2 =
        ((Z k).re - (Z j).re) ^ 2 + ((Z k).im + (Z j).im) ^ 2 := by
      simp only [Complex.sq_norm, normSq_apply, sub_re, conj_re, sub_im, conj_im]
      ring
    have hN0 : 0 < ((Z k).re - (Z j).re) ^ 2 + ((Z k).im + (Z j).im) ^ 2 := by
      have := hZ k
      positivity
    rw [hN, mul_div_assoc', le_div_iff₀ hN0]
    have hre : ((Z k).re - (Z j).re) ^ 2 ≤ ℓ ^ 2 := by nlinarith
    have him : ((Z k).im + (Z j).im) ^ 2 ≤ 4 * ℓ ^ 2 := by nlinarith [hZ k]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hre him) hjim.le,
      mul_lt_mul_of_pos_left hkℓ (mul_pos hℓ hjim)]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left (hM k S) hℓ.le]

/-- The stopping time argument, by induction on `n`: `∑_{j ∈ S} Im z_j ≤ (5/2) M ℓ` for points `z_j`
in the square `[t, t + ℓ) × (0, ℓ]` with `Im z_j > ℓ / 2ⁿ`. -/
private lemma sum_im_le_of_div_pow_lt (hZ : ∀ j, 0 < (Z j).im) (hM0 : 0 ≤ M)
    (hM : ∀ (k : ι) (S : Finset ι),
      ∑ j ∈ S, 4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2 ≤ M)
    (n : ℕ) {t ℓ : ℝ} (hℓ : 0 < ℓ) (S : Finset ι)
    (hS : ∀ j ∈ S, t ≤ (Z j).re ∧ (Z j).re < t + ℓ ∧ (Z j).im ≤ ℓ)
    (hn : ∀ j ∈ S, ℓ / 2 ^ n < (Z j).im) : ∑ j ∈ S, (Z j).im ≤ 5 / 2 * M * ℓ := by
  classical
  induction n generalizing t ℓ S with
  | zero =>
    have h0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦ by
      have := hn j hj
      rw [pow_zero, div_one] at this
      exact this.not_ge (hS j hj).2.2
    rw [h0, Finset.sum_empty]
    positivity
  | succ n ih =>
    by_cases hex : ∃ k ∈ S, ℓ / 2 < (Z k).im
    · obtain ⟨k, hk, hkℓ⟩ := hex
      exact sum_im_le_of_mem_top hZ hM hℓ hS hk hkℓ
    · push Not at hex
      have hℓ2 : 0 < ℓ / 2 := by positivity
      have hpow : ℓ / 2 ^ (n + 1) = ℓ / 2 / 2 ^ n := by rw [pow_succ', div_div]
      rw [hpow] at hn
      rw [← Finset.sum_filter_add_sum_filter_not S (fun j ↦ (Z j).re < t + ℓ / 2)]
      have hL := ih (t := t) hℓ2 (S.filter fun j ↦ (Z j).re < t + ℓ / 2)
        (fun j hj ↦ by
          rw [Finset.mem_filter] at hj
          exact ⟨(hS j hj.1).1, hj.2, hex j hj.1⟩)
        fun j hj ↦ hn j (Finset.mem_filter.1 hj).1
      have hR := ih (t := t + ℓ / 2) hℓ2 (S.filter fun j ↦ ¬(Z j).re < t + ℓ / 2)
        (fun j hj ↦ by
          rw [Finset.mem_filter] at hj
          exact ⟨not_lt.1 hj.2, by linarith [(hS j hj.1).2.1], hex j hj.1⟩)
        fun j hj ↦ hn j (Finset.mem_filter.1 hj).1
      linarith

/-- A criterion for Carleson measures: if the points `z_j = x_j + i y_j` of the upper half-plane
satisfy `∑_{j ∈ S} 4 y_k y_j / |z_k - z̄_j|² ≤ M` for each index `k` and each finite set `S`, then
`∑_j y_j δ_{z_j}` is a Carleson measure on the real line with constant `5M`. -/
theorem isCarlesonWith_of_sum_im_mul_im_div_le (hZ : ∀ j, 0 < (Z j).im)
    (hM : ∀ (k : ι) (S : Finset ι),
      ∑ j ∈ S, 4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2 ≤ M) :
    IsCarlesonWith (range ofReal) 0
      (Measure.sum fun j ↦ ENNReal.ofReal (Z j).im • Measure.dirac (Z j)) (5 * M).toNNReal := by
  classical
  rintro _ ⟨x, rfl⟩ r hr -
  rw [Measure.sum_apply _ measurableSet_ball, tsum_eq_iSup_sum]
  refine iSup_le fun S ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, -⟩
  · simp
  have hM0 : 0 ≤ M := by simpa using hM i ∅
  set F := S.filter fun j ↦ Z j ∈ ball (x : ℂ) r with hF
  have e : ∑ j ∈ S, (ENNReal.ofReal (Z j).im • Measure.dirac (Z j)) (ball (x : ℂ) r) =
      ENNReal.ofReal (∑ j ∈ F, (Z j).im) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (hZ j).le, hF, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ measurableSet_ball, smul_eq_mul]
    by_cases h : Z j ∈ ball (x : ℂ) r <;> simp only [h, indicator_of_mem, indicator_of_notMem,
      not_false_eq_true, Pi.one_apply, mul_one, mul_zero, ite_true, ite_false]
  have hFS : ∀ j ∈ F, x - r ≤ (Z j).re ∧ (Z j).re < x - r + 2 * r ∧ (Z j).im ≤ 2 * r := by
    intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    rw [mem_ball, dist_eq_norm] at hj'
    have h1 := (Complex.abs_re_le_norm (Z j - x)).trans_lt hj'
    have h2 := (Complex.abs_im_le_norm (Z j - x)).trans_lt hj'
    rw [sub_re, ofReal_re, abs_lt] at h1
    rw [sub_im, ofReal_im, sub_zero, abs_lt] at h2
    exact ⟨by linarith, by linarith, by linarith⟩
  have h2r : 0 < 2 * r := by positivity
  have key : ∑ j ∈ F, (Z j).im ≤ 5 / 2 * M * (2 * r) := by
    rcases F.eq_empty_or_nonempty with h0 | hne
    · rw [h0, Finset.sum_empty]
      positivity
    obtain ⟨m, -, hmin⟩ := F.exists_min_image (fun j ↦ (Z j).im) hne
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (hZ m) h2r)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine sum_im_le_of_div_pow_lt hZ hM0 hM n h2r F hFS fun j hj ↦ ?_
    refine lt_of_lt_of_le ?_ (hmin j hj)
    rw [one_div_pow, lt_div_iff₀ h2r, one_div_mul_eq_div] at hn
    exact hn
  rw [e, ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (key.trans_eq (by ring))

/-- A uniformly separated family of points `z_j` of the upper half-plane gives a Carleson measure
`∑_j Im z_j δ_{z_j}` on the real line, with constant `5 (1 + 2 log (1 / δ(Z)))`. -/
theorem isCarlesonWith_of_carlesonDelta_pos (hZ : ∀ j, 0 < (Z j).im) (hδ : 0 < carlesonDelta Z) :
    IsCarlesonWith (range ofReal) 0
      (Measure.sum fun j ↦ ENNReal.ofReal (Z j).im • Measure.dirac (Z j))
      (5 * (1 + 2 * Real.log (1 / (carlesonDelta Z).toReal))).toNNReal :=
  isCarlesonWith_of_sum_im_mul_im_div_le hZ fun k S ↦ sum_four_mul_im_mul_im_div_le hZ hδ k S

/-- **Carleson's interpolation theorem.** For a family of points `z_j` of the upper half-plane the
following are equivalent: it is interpolating for the bounded holomorphic functions; it is uniformly
separated, `inf_j ∏_{k ≠ j} |(z_j - z_k) / (z_j - z̄_k)| > 0`; it is separated for the
pseudohyperbolic distance `|(z - w) / (z - w̄)|` and `∑_j Im z_j δ_{z_j}` is a Carleson measure on
the real line. -/
theorem isHInftyInterpolating_tfae (hZ : ∀ j, 0 < (Z j).im) :
    List.TFAE [IsHInftyInterpolating Z,
      0 < carlesonDelta Z,
      (∃ δ : ℝ, 0 < δ ∧ ∀ j k, j ≠ k → δ ≤ pseudoHyperbolicHalfPlane (Z j) (Z k)) ∧
        IsCarleson (range ofReal)
          (Measure.sum fun j ↦ ENNReal.ofReal (Z j).im • Measure.dirac (Z j))] := by
  tfae_have 1 ↔ 2 := isHInftyInterpolating_iff_carlesonDelta_pos hZ
  tfae_have 2 → 3 := fun h ↦ by
    refine ⟨?_, _, isCarlesonWith_of_carlesonDelta_pos hZ h⟩
    obtain ⟨δ, -, hδ0, hδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
    exact ⟨δ, ENNReal.ofReal_pos.1 hδ0, fun j k hjk ↦
      (ENNReal.ofReal_le_ofReal_iff (pseudoHyperbolicHalfPlane_nonneg _ _)).1
        (hδ.le.trans (carlesonDelta_le_pseudoHyperbolicHalfPlane hZ hjk.symm))⟩
  tfae_have 3 → 2 := fun ⟨⟨_, hδ, hsep⟩, _, hK⟩ ↦
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le
      (hK.ofReal_exp_neg_le_carlesonDelta hZ hδ hsep)
  tfae_finish

/-- Carleson's interpolation theorem for a set `Λ` of points of the upper half-plane: `Λ` is
interpolating for the bounded holomorphic functions if and only if it is separated for the
pseudohyperbolic distance and `∑_{w ∈ Λ} Im w δ_w` is a Carleson measure on the real line. -/
theorem isHInftyInterpolating_coe_iff {Λ : Set ℂ} (hΛ : ∀ w ∈ Λ, 0 < w.im) :
    IsHInftyInterpolating ((↑) : Λ → ℂ) ↔
      IsSeparatedFor pseudoHyperbolicHalfPlane Λ ∧ IsCarleson (range ofReal)
        ((Measure.count.restrict Λ).withDensity fun w ↦ ENNReal.ofReal |w.im|) := by
  have hZ : ∀ w : Λ, 0 < ((w : ℂ)).im := fun w ↦ hΛ w w.property
  have h : IsHInftyInterpolating ((↑) : Λ → ℂ) ↔
      (∃ δ : ℝ, 0 < δ ∧ ∀ j k : Λ, j ≠ k → δ ≤ pseudoHyperbolicHalfPlane j k) ∧
        IsCarleson (range ofReal)
          (Measure.sum fun j : Λ ↦ ENNReal.ofReal (j : ℂ).im • Measure.dirac (j : ℂ)) :=
    (isHInftyInterpolating_tfae hZ).out 1 3
  rw [h, sum_ofReal_im_smul_dirac_eq Subtype.val_injective fun w ↦ (hZ w).le, Subtype.range_coe]
  refine and_congr_left' (exists_congr fun δ ↦ and_congr_right' ?_)
  exact ⟨fun h a ha b hb hab ↦ h ⟨a, ha⟩ ⟨b, hb⟩ fun e ↦ hab (congrArg Subtype.val e),
    fun h j k hjk ↦ h j j.property k k.property fun e ↦ hjk (Subtype.ext e)⟩

end AnalysisToolkit
