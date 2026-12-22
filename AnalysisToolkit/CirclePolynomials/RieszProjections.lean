/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.MeasureTheory.Group.Circle
public import AnalysisToolkit.CirclePolynomials.Riesz

/-!
# The Riesz projection and the other projections onto intervals of frequencies

Forms of the theorem of M. Riesz, `1 < p < ∞`, derived from the bound for the analytic partial sums
in `AnalysisToolkit.CirclePolynomials.Riesz`.

## Main results

* `exists_circleAverage_norm_sum_Icc_fourierCoeff_rpow_le`: partial sums over an interval of
  frequencies of a continuous function.
* `exists_circleAverage_norm_sum_filter_Icc_zpow_rpow_le`: the projection onto the frequencies of an
  interval, for trigonometric polynomials.
* `exists_circleAverage_norm_sum_filter_le_zpow_rpow_le`: the analytic (Riesz) projection.
* `exists_circleAverage_norm_eval_divByMonic_rpow_le`: the analytic part, for polynomials.
* `exists_eLpNorm_sum_filter_fourier_le`: symmetric partial sums on `AddCircle`.

**Provenance.** New statements, consequences of the theorem ported from MR2312468 (same author,
Apache-2.0).
-/

public section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal NNReal Real Topology

namespace AnalysisToolkit

variable {p : ℝ}

private theorem continuousOn_sum_zpow (s : Finset ℤ) (c : ℤ → ℂ) :
    ContinuousOn (fun z : ℂ ↦ ∑ n ∈ s, c n * z ^ n) (sphere 0 1) := by
  refine continuousOn_finsetSum _ fun n _ ↦ continuousOn_const.mul ?_
  exact continuousOn_id.zpow₀ n fun z hz ↦ Or.inl (by rintro rfl; simp at hz)

/-- The Fourier coefficients of a trigonometric polynomial. -/
private theorem fourierCoeff_sum_zpow (s : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    AddCircle.fourierCoeff (fun t : UnitAddCircle ↦
        ∑ n ∈ s, c n * (AddCircle.toCircle t : ℂ) ^ n) k = if k ∈ s then c k else 0 := by
  have hzpow (m : ℤ) : ∫ t : UnitAddCircle, (AddCircle.toCircle t : ℂ) ^ m
      ∂AddCircle.haarAddCircle = if m = 0 then 1 else 0 := by
    have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (fun z ↦ z ^ m) 0 1
    simp only [Complex.ofReal_one, one_mul, add_zero] at h
    rw [h]
    simpa using TauCeti.circleAverage_sub_zpow (c := 0) (R := 1) m
  have hi (n : ℤ) : Integrable (fun t : UnitAddCircle ↦
      c n * (AddCircle.toCircle t : ℂ) ^ (n - k)) AddCircle.haarAddCircle :=
    (continuous_const.mul ((continuous_subtypeVal.comp AddCircle.continuous_toCircle).zpow₀ _
      fun t ↦ Or.inl (Circle.coe_ne_zero _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e (t : UnitAddCircle) :
      AddCircle.fourier (-k) t • ∑ n ∈ s, c n * (AddCircle.toCircle t : ℂ) ^ n =
      ∑ n ∈ s, c n * (AddCircle.toCircle t : ℂ) ^ (n - k) := by
    rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_left_comm, ← zpow_add₀ (Circle.coe_ne_zero _), neg_add_eq_sub]
  unfold AddCircle.fourierCoeff
  simp only [e]
  rw [integral_finsetSum _ fun n _ ↦ hi n]
  simp only [integral_const_mul, hzpow, sub_eq_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']

/-- **Theorem of Marcel Riesz.** For a continuous function `g` on the circle, the partial sums of
its Fourier series over an interval `[a, b]` of frequencies satisfy
`‖∑ ĝ(k) z^k‖_p^p ≤ C ‖g‖_p^p`,
`1 < p < ∞`, with `C` depending only on `p`. With `a = -N`, `b = N` these are the symmetric partial
sums. The Fourier coefficients are Mathlib's, on `UnitAddCircle`. -/
theorem exists_circleAverage_norm_sum_Icc_fourierCoeff_rpow_le (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℤ) (g : ℂ → ℂ), ContinuousOn g (sphere 0 1) →
      Real.circleAverage (fun z ↦ ‖∑ k ∈ Finset.Icc a b,
          AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ g (AddCircle.toCircle t)) k *
            z ^ k‖ ^ p) 0 1 ≤
        C * Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 1 := by
  obtain ⟨C, hC, h⟩ := exists_circleAverage_norm_sum_fourierCoeff_rpow_le hp
  refine ⟨C, hC, fun a b g hg ↦ ?_⟩
  have hI : 0 ≤ Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 1 :=
    Real.circleAverage_nonneg_of_nonneg fun z _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rcases lt_or_ge b a with hab | hab
  · simp only [Finset.Icc_eq_empty_of_lt hab, Finset.sum_empty, norm_zero,
      Real.zero_rpow (by linarith : p ≠ 0), Real.circleAverage_const]
    positivity
  obtain ⟨n, rfl⟩ := Int.le.dest hab
  have hne : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 0 := fun z hz ↦ by rintro rfl; simp at hz
  have h1 := h n (fun z ↦ z ^ (-a) * g z)
    ((continuousOn_id.zpow₀ _ fun z hz ↦ Or.inl (hne z hz)).mul hg)
  have hcoef (k : ℕ) : AddCircle.fourierCoeff
      (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ) ^ (-a) * g (AddCircle.toCircle t)) k =
      AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ g (AddCircle.toCircle t)) (a + k) := by
    unfold AddCircle.fourierCoeff
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [AddCircle.fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow, smul_eq_mul]
    rw [← mul_assoc, ← zpow_add₀ (Circle.coe_ne_zero _)]
    congr 2
    ring
  have hsum (z : ℂ) (hz : z ≠ 0) : ∑ k ∈ Finset.Icc a (a + n),
      AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ g (AddCircle.toCircle t)) k * z ^ k =
      z ^ a * ∑ k ∈ Finset.range (n + 1),
        AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ g (AddCircle.toCircle t)) (a + k) *
          z ^ k := by
    have himg : Finset.Icc a (a + n) =
        (Finset.range (n + 1)).image fun k : ℕ ↦ a + (k : ℤ) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hk
        exact ⟨(k - a).toNat, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [himg, Finset.sum_image fun i _ j _ hij ↦ by simpa using hij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zpow_add₀ hz, zpow_natCast]
    ring
  simp only [hcoef] at h1
  refine (le_of_eq (Real.circleAverage_congr_sphere fun z hz ↦ ?_)).trans
    (h1.trans_eq (congrArg (C * ·) (Real.circleAverage_congr_sphere fun z hz ↦ ?_)))
  · have hz' : z ∈ sphere (0 : ℂ) 1 := by simpa using hz
    have : ‖z‖ = 1 := by simpa using hz
    simp only [hsum z (hne z hz'), norm_mul, norm_zpow, this, one_zpow, one_mul]
  · have : ‖z‖ = 1 := by simpa using hz
    simp [this]

/-- **Theorem of Marcel Riesz.** For trigonometric polynomials, the projection onto the frequencies
of an interval `[a, b]` is bounded in `L^p` of the circle, `1 < p < ∞`, uniformly in the interval.
With `a = -N`, `b = N` these are the symmetric partial sums, and with `a = 0` and `b` large the
analytic (Riesz) projection. -/
theorem exists_circleAverage_norm_sum_filter_Icc_zpow_rpow_le (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℤ) (c : ℤ → ℂ) (a b : ℤ),
      Real.circleAverage (fun z ↦ ‖∑ n ∈ s with a ≤ n ∧ n ≤ b, c n * z ^ n‖ ^ p) 0 1 ≤
        C * Real.circleAverage (fun z ↦ ‖∑ n ∈ s, c n * z ^ n‖ ^ p) 0 1 := by
  obtain ⟨C, hC, h⟩ := exists_circleAverage_norm_sum_Icc_fourierCoeff_rpow_le hp
  refine ⟨C, hC, fun s c a b ↦ ?_⟩
  have h1 := h a b _ (continuousOn_sum_zpow s c)
  simp only [fourierCoeff_sum_zpow, ite_mul, zero_mul, Finset.sum_ite_mem] at h1
  have e : Finset.Icc a b ∩ s = s.filter fun n ↦ a ≤ n ∧ n ≤ b := by
    ext n
    simp [and_comm]
  rwa [e] at h1

/-- **Theorem of Marcel Riesz.** The analytic projection `∑ c_n z^n ↦ ∑_{n ≥ a} c_n z^n` of the
trigonometric polynomials is bounded in `L^p` of the circle, `1 < p < ∞`, uniformly in `a`. -/
theorem exists_circleAverage_norm_sum_filter_le_zpow_rpow_le (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℤ) (c : ℤ → ℂ) (a : ℤ),
      Real.circleAverage (fun z ↦ ‖∑ n ∈ s with a ≤ n, c n * z ^ n‖ ^ p) 0 1 ≤
        C * Real.circleAverage (fun z ↦ ‖∑ n ∈ s, c n * z ^ n‖ ^ p) 0 1 := by
  obtain ⟨C, hC, h⟩ := exists_circleAverage_norm_sum_filter_Icc_zpow_rpow_le hp
  refine ⟨C, hC, fun s c a ↦ ?_⟩
  obtain ⟨b, hb⟩ := s.bddAbove
  have : s.filter (fun n ↦ a ≤ n) = s.filter fun n ↦ a ≤ n ∧ n ≤ b :=
    Finset.filter_congr fun n hn ↦ ⟨fun h ↦ ⟨h, hb hn⟩, fun h ↦ h.1⟩
  rw [this]
  exact h s c a b

/-- The analytic part `Q /ₘ X ^ m` of `z ^ (-m) Q(z)` is bounded in `L^p` of the circle,
`1 < p < ∞`, uniformly in `m` and `Q`. -/
theorem exists_circleAverage_norm_eval_divByMonic_rpow_le (hp : 1 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : ℂ[X]) (m : ℕ),
      Real.circleAverage (fun z ↦ ‖(Q /ₘ X ^ m).eval z‖ ^ p) 0 1 ≤
        K * Real.circleAverage (fun z ↦ ‖Q.eval z‖ ^ p) 0 1 := by
  obtain ⟨C, hC, h⟩ := exists_circleAverage_norm_sum_filter_le_zpow_rpow_le hp
  refine ⟨C, hC, fun Q m ↦ ?_⟩
  set s : Finset ℤ := (Finset.range (Q.natDegree + 1)).map Nat.castEmbedding
  have h1 := h s (fun n ↦ Q.coeff n.toNat) m
  have e1 (z : ℂ) : ∑ n ∈ s, Q.coeff n.toNat * z ^ n = Q.eval z := by
    simp [s, eval_eq_sum_range]
  have e2 (z : ℂ) : ∑ n ∈ s with (m : ℤ) ≤ n, Q.coeff n.toNat * z ^ n =
      z ^ m * (Q /ₘ X ^ m).eval z := by
    have hdiv : X ^ m * (Q /ₘ X ^ m) = Q - Q %ₘ X ^ m := by
      rw [eq_sub_iff_add_eq, add_comm, modByMonic_add_div]
    have hr : ∀ k, (X ^ m * (Q /ₘ X ^ m)).coeff k = if m ≤ k then Q.coeff k else 0 := by
      intro k
      split_ifs with hk
      · rw [hdiv, coeff_sub, coeff_eq_zero_of_degree_lt (p := Q %ₘ X ^ m), sub_zero]
        refine (degree_modByMonic_lt _ (monic_X_pow m)).trans_le ?_
        rw [degree_X_pow]
        exact_mod_cast hk
      · rw [coeff_X_pow_mul', ite_eq_right hk]
    have hd : (X ^ m * (Q /ₘ X ^ m)).natDegree < Q.natDegree + 1 := by
      refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_)
      rw [hr, coeff_eq_zero_of_natDegree_lt hk, ite_self]
    have := eval_eq_sum_range' hd z
    rw [eval_mul, eval_pow, eval_X] at this
    rw [this]
    simp only [hr, ite_mul, zero_mul, ← Finset.sum_filter, s, Finset.filter_map, Finset.sum_map]
    simp
  simp only [e1, e2] at h1
  refine le_of_eq_of_le (Real.circleAverage_congr_sphere fun z hz ↦ ?_) h1
  have : ‖z‖ = 1 := by simpa using hz
  simp [this]

/-- **Theorem of Marcel Riesz.** The symmetric partial sums of the trigonometric polynomials on
`AddCircle T` are uniformly bounded in `L^p`, `1 < p < ∞`. This is the hypothesis of
`TauCeti.norm_fourierPartialSumCLM_le_iff_eLpNorm` (`E = ℂ`), with a constant that does not depend
on `N`. -/
theorem exists_eLpNorm_sum_filter_fourier_le {T : ℝ} [Fact (0 < T)] {p : ℝ≥0∞} (hp1 : 1 < p)
    (hp : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (N : ℕ) (s : Finset ℤ) (c : ℤ → ℂ),
      eLpNorm (fun t : AddCircle T ↦
          ∑ n ∈ s.filter (fun n ↦ -(N : ℤ) ≤ n ∧ n ≤ N), AddCircle.fourier n t • c n)
            p AddCircle.haarAddCircle ≤
          C * eLpNorm (fun t : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n t • c n)
            p AddCircle.haarAddCircle := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp1' : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  obtain ⟨C, hC, h⟩ := exists_circleAverage_norm_sum_filter_Icc_zpow_rpow_le hp1'
  refine ⟨Real.toNNReal (C ^ p.toReal⁻¹), fun N s c ↦ ?_⟩
  have key (s : Finset ℤ) : eLpNorm (fun t : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n t • c n)
      p AddCircle.haarAddCircle = ENNReal.ofReal
        (Real.circleAverage (fun z ↦ ‖∑ n ∈ s, c n * z ^ n‖ ^ p.toReal) 0 1 ^ p.toReal⁻¹) := by
    rw [← eLpNorm_comp_toCircle_eq_circleAverage (T := T) hp0 hp (continuousOn_sum_zpow s c)]
    congr 1
    funext t
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow, smul_eq_mul, mul_comm]
  have hnn (s : Finset ℤ) :
      0 ≤ Real.circleAverage (fun z ↦ ‖∑ n ∈ s, c n * z ^ n‖ ^ p.toReal) 0 1 :=
    Real.circleAverage_nonneg_of_nonneg fun z _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [key, key, ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul (by positivity),
    ← Real.mul_rpow hC.le (hnn s)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hnn _) (h s c _ _) (by positivity))

end AnalysisToolkit
