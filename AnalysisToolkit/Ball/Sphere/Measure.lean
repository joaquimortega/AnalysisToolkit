/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.Sphere.Distance
public import AnalysisToolkit.Ball.Sphere.Circle
public import TauCeti.MeasureTheory.Measure.Doubling
import AnalysisToolkit.Sphere.Complex.CoordinateLaw

/-!
# The measure of the non-isotropic balls of the sphere

`σ` is Tau Ceti's uniform probability measure `uniformSphereMeasure` of the unit sphere of a complex
space of dimension `n`.

## Main definitions

* `AnalysisToolkit.nonisotropicMeasure E`: `σ`, as a measure of `NonisotropicSphere E`.

## Main results

* `uniformSphereMeasure_real_setOf_norm_one_sub_inner_lt_le`: `σ {|1 - ⟨ζ, η⟩| < s} ≤ (2s)^n`.
* `le_uniformSphereMeasure_real_setOf_norm_one_sub_inner_lt`: it is at least `(s/2)^n / 4`,
  `0 < s ≤ 1`.
* `isDoubling_nonisotropicMeasure`: `σ` is doubling for the non-isotropic distance, with constant
  `4 · 16^n`.

The proof compares the set with its images by the rotations `ζ ↦ e^{iθ} ζ` and uses the measure of
the caps `{|⟨ζ, η⟩|² > r}`.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set TauCeti.Probability
open scoped ENNReal NNReal

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The rotation of the set `{|1 - ⟨η, ζ⟩| < s}` by a unimodular number has the same measure. -/
private theorem measureReal_rotate (η : E) (s : ℝ) {c : ℂ} (hc : ‖c‖ = 1) :
    (uniformSphereMeasure E).real {ζ : sphere (0 : E) 1 | ‖1 - c * inner ℂ η (ζ : E)‖ < s} =
      (uniformSphereMeasure E).real {ζ : sphere (0 : E) 1 | ‖1 - inner ℂ η (ζ : E)‖ < s} := by
  have hm : MeasurableSet {z : E | ‖1 - inner ℂ η z‖ < s} :=
    measurableSet_lt (by fun_prop : Continuous fun z : E ↦ ‖1 - inner ℂ η z‖).measurable
      measurable_const
  have h := uniformSphereMeasure_preimage_smul (E := E) hc hm
  simp only [inner_smul_right] at h
  rw [measureReal_def, measureReal_def, h]

/-- The `N` roots of unity are separated by `4 / N`. -/
private theorem four_div_le_norm_sub_rootsOfUnity {N j k : ℕ} (hk : k < N) (h : j < k) :
    4 / (N : ℝ) ≤ ‖Complex.exp ((2 * Real.pi * j / N : ℝ) * Complex.I) -
        Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I)‖ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  set x : ℝ := Real.pi * ((k : ℝ) - j) / N with hx
  have h1 : ‖Complex.exp ((2 * Real.pi * j / N : ℝ) * Complex.I) -
      Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I)‖ = 2 * |Real.sin x| := by
    have h2 : Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * j / N : ℝ) * Complex.I) *
          Complex.exp (Complex.I * (2 * x : ℝ)) := by
      rw [← Complex.exp_add, hx]
      congr 1
      push_cast
      ring
    rw [h2, ← mul_one_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_sub_rev,
      Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ two_ne_zero, norm_mul,
      Real.norm_of_nonneg zero_le_two, Real.norm_eq_abs]
  have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
  have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  -- Jordan's inequality, on the side of `π / 2` where `x` or `π - x` lies
  have h3 : 2 / (N : ℝ) ≤ Real.sin x := by
    have hπ := Real.pi_pos
    have key : ∀ y : ℝ, Real.pi / N ≤ y → y ≤ Real.pi / 2 → 2 / (N : ℝ) ≤ Real.sin y :=
      fun y hy1 hy2 ↦ by
        refine le_trans (le_of_eq ?_) ((Real.mul_le_sin ((div_pos hπ hN).le.trans hy1) hy2).trans'
          (mul_le_mul_of_nonneg_left hy1 (by positivity)))
        field_simp
    have h4 : Real.pi / N ≤ x := by
      rw [hx]; gcongr; exact le_mul_of_one_le_right hπ.le (by linarith)
    have h5 : Real.pi / N ≤ Real.pi - x := by
      rw [hx, le_sub_iff_add_le, ← add_div, div_le_iff₀ hN]
      nlinarith
    rcases le_total x (Real.pi / 2) with h6 | h6
    · exact key x h4 h6
    · rw [← Real.sin_pi_sub]
      exact key _ h5 (by linarith)
  rw [h1]
  calc 4 / (N : ℝ) = 2 * (2 / N) := by ring
    _ ≤ 2 * |Real.sin x| := by
      exact mul_le_mul_of_nonneg_left (h3.trans (le_abs_self _)) zero_le_two

private theorem one_sub_two_mul_lt_sq {s : ℝ} (hs : 0 ≤ s) {c w : ℂ} (hc : ‖c‖ = 1)
    (h : ‖1 - c * w‖ < s) : 1 - 2 * s < ‖w‖ ^ 2 := by
  have h3 := norm_sub_norm_le (1 : ℂ) (c * w)
  rw [norm_one, norm_mul, hc, one_mul] at h3
  have : 1 - s < ‖w‖ := by linarith
  rcases le_or_gt 1 s with h1 | h1
  · nlinarith [sq_nonneg ‖w‖]
  · nlinarith

/-- A point cannot be within `s` of `1` after two rotations that differ by `4 s`, `s < 1/2`. -/
private theorem not_two_norm_one_sub_mul_lt {s : ℝ} (hs : s < 1 / 2) {c d w : ℂ} (hc : ‖c‖ = 1)
    (hcd : 4 * s ≤ ‖c - d‖) (h1 : ‖1 - c * w‖ < s) (h2 : ‖1 - d * w‖ < s) :
    False := by
  have h5 : ‖(c - d) * w‖ < 2 * s := by
    have := norm_sub_le_norm_sub_add_norm_sub (c * w) 1 (d * w)
    rw [norm_sub_rev (c * w) 1, ← sub_mul] at this
    linarith
  have h6 : 1 - s < ‖w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (c * w)
    rw [norm_one, norm_mul, hc, one_mul] at this
    linarith
  have hs0 : 0 < s := (norm_nonneg _).trans_lt h1
  rw [norm_mul] at h5
  have := mul_le_mul hcd h6.le (by linarith) (norm_nonneg _)
  nlinarith

/-- There is an integer between `1 / (2s)` and `1 / s`, `0 < s < 1/2`. -/
private theorem exists_nat_mem_Icc_div {s : ℝ} (hs : 0 < s) (h : s < 1 / 2) :
    ∃ N : ℕ, (N : ℝ) ≤ 1 / s ∧ 1 / (2 * s) ≤ N := by
  refine ⟨⌊1 / s⌋₊, Nat.floor_le (by positivity), ?_⟩
  have h3 := Nat.lt_floor_add_one (1 / s)
  have h4 : (2 : ℝ) < 1 / s := by rw [lt_div_iff₀ hs]; linarith
  have h5 : 1 / (2 * s) = 1 / s / 2 := by ring
  rw [h5]; linarith

/-- **Upper bound**: `σ {ζ | |1 - ⟨η, ζ⟩| < s} ≤ (2s)^n` for a unit vector `η`, `n` the complex
dimension. -/
theorem uniformSphereMeasure_real_setOf_norm_one_sub_inner_lt_le (η : sphere (0 : E) 1) {s : ℝ}
    (hs : 0 ≤ s) :
    (uniformSphereMeasure E).real {ζ : sphere (0 : E) 1 | ‖1 - inner ℂ (η : E) ζ‖ < s} ≤
      (2 * s) ^ Module.finrank ℂ E := by
  have : FiniteDimensional ℂ E := FiniteDimensional.right ℝ ℂ E
  have : Nontrivial E := ⟨⟨η, 0, ne_zero_of_mem_unit_sphere η⟩⟩
  have : Nonempty (sphere (0 : E) 1) := ⟨η⟩
  set σ := uniformSphereMeasure E
  set A := {ζ : sphere (0 : E) 1 | ‖1 - inner ℂ (η : E) ζ‖ < s}
  have hn : Module.finrank ℂ E - 1 + 1 = Module.finrank ℂ E :=
    Nat.sub_add_cancel Module.finrank_pos
  rcases eq_or_lt_of_le hs with rfl | hs0
  · have h0 : A = ∅ := eq_empty_of_forall_notMem fun ζ h ↦ (norm_nonneg _).not_gt h
    rw [h0, measureReal_empty, mul_zero]
    exact pow_nonneg le_rfl _
  rcases le_or_gt (1 / 2) s with h2 | h2
  · exact measureReal_le_one.trans (one_le_pow₀ (by linarith))
  obtain ⟨N, hN1, hN2⟩ := exists_nat_mem_Icc_div hs0 h2
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN2
  set c : ℕ → ℂ := fun k ↦ Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I)
  have hc1 (k : ℕ) : ‖c k‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  set B : ℕ → Set (sphere (0 : E) 1) := fun k ↦ {ζ | ‖1 - c k * inner ℂ (η : E) ζ‖ < s}
  have hsub : ⋃ k ∈ Finset.range N, B k ⊆
      {ζ : sphere (0 : E) 1 | 1 - 2 * s < ‖inner ℂ (η : E) (ζ : E)‖ ^ 2} :=
    iUnion₂_subset fun k _ ζ hζ ↦ one_sub_two_mul_lt_sq hs (hc1 k) hζ
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint B := by
    intro j hj k hk hjk
    wlog h : j < k generalizing j k
    · exact (this hk hj hjk.symm (lt_of_le_of_ne (not_lt.1 h) hjk.symm)).symm
    refine disjoint_left.2 fun ζ (h1 : _ < s) (h3 : _ < s) ↦ ?_
    have hsN : 4 * s ≤ 4 / N := by
      rw [le_div_iff₀ hNpos]
      rw [le_div_iff₀ hs0] at hN1
      linarith
    exact not_two_norm_one_sub_mul_lt h2 (hc1 j)
      (hsN.trans (four_div_le_norm_sub_rootsOfUnity (Finset.mem_range.1 hk) h)) h1 h3
  have hmeas (k : ℕ) : MeasurableSet (B k) :=
    measurableSet_lt (by fun_prop : Continuous fun ζ : sphere (0 : E) 1 ↦
      ‖1 - c k * inner ℂ (η : E) ζ‖).measurable measurable_const
  have hsum : σ.real (⋃ k ∈ Finset.range N, B k) = N * σ.real A := by
    rw [measureReal_biUnion_finset hdisj fun k _ ↦ hmeas k,
      Finset.sum_congr rfl fun k _ ↦ measureReal_rotate (η : E) s (hc1 k), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have hcap := uniformSphereMeasure_real_setOf_lt_norm_inner_sq η (r := 1 - 2 * s)
    (by linarith) (by linarith)
  rw [sub_sub_cancel] at hcap
  have h8 := hsum.symm.trans_le ((measureReal_mono hsub).trans_eq hcap)
  rw [div_le_iff₀ (by positivity)] at hN2
  calc σ.real A ≤ (N * (2 * s)) * σ.real A := le_mul_of_one_le_left measureReal_nonneg hN2
    _ = (2 * s) * (N * σ.real A) := by ring
    _ ≤ (2 * s) * (2 * s) ^ (Module.finrank ℂ E - 1) :=
      mul_le_mul_of_nonneg_left h8 (by linarith)
    _ = (2 * s) ^ Module.finrank ℂ E := by rw [← pow_succ', hn]

/-- Every complex number is within `π / N` of a rotation by an `N`-th root of unity of the positive
number of the same modulus. -/
private theorem exists_norm_exp_mul_sub_norm_le (w : ℂ) {N : ℕ} (hN : 0 < N) :
    ∃ k < N, ‖Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I) * w - ‖w‖‖ ≤
      ‖w‖ * (Real.pi / N) := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  have := Real.pi_pos
  set t : ℝ := -w.arg * N / (2 * Real.pi) with ht
  set m : ℤ := round t
  set k : ℤ := m % N with hk
  have hk0 : 0 ≤ k := Int.emod_nonneg _ (by exact_mod_cast hN.ne')
  have hkN : k < N := Int.emod_lt_of_pos _ (by exact_mod_cast hN)
  refine ⟨k.toNat, by omega, ?_⟩
  set θ : ℝ := 2 * Real.pi * m / N + w.arg with hθ
  have h1 : Complex.exp ((2 * Real.pi * k.toNat / N : ℝ) * Complex.I) * w =
      ‖w‖ * Complex.exp (Complex.I * θ) := by
    have h2 : ((k.toNat : ℕ) : ℝ) = (m : ℝ) - N * ((m / N : ℤ) : ℝ) := by
      have h3 : ((k.toNat : ℕ) : ℤ) = m - N * (m / N) := by
        rw [Int.toNat_of_nonneg hk0, hk, Int.emod_def]
      exact_mod_cast h3
    conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 1
    have h4 : (2 * Real.pi * k.toNat / N : ℝ) * Complex.I + w.arg * Complex.I =
        Complex.I * θ + ((-(m / N) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have h5 : (2 * Real.pi * k.toNat / N : ℝ) =
          2 * Real.pi * m / N - 2 * Real.pi * (m / N : ℤ) := by
        rw [h2]; field_simp
      rw [h5, hθ]; push_cast; ring
    rw [h4, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h6 : |θ| ≤ Real.pi / N := by
    have h7 := abs_sub_round t
    have h8 : θ = -(2 * Real.pi / N) * (t - m) := by rw [hθ, ht]; field_simp; ring
    rw [h8, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi / N)]
    refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq (by ring)
  rw [h1, ← mul_sub_one, norm_mul, Complex.norm_real, norm_norm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h6) (norm_nonneg _)
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs θ)

/-- If `|w| > 1 - s/2` then a rotation of `w` by an `N`-th root of unity is within `s` of `1`, for
`N ≥ 2π / s`. -/
private theorem exists_norm_one_sub_exp_mul_lt {s : ℝ} (hs : 0 < s) {N : ℕ} (hN0 : 0 < N)
    (hN : 2 * Real.pi / s ≤ N) {w : ℂ} (hw1 : ‖w‖ ≤ 1) (hw2 : 1 - s / 2 < ‖w‖) :
    ∃ k < N, ‖1 - Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I) * w‖ < s := by
  obtain ⟨k, hk, h⟩ := exists_norm_exp_mul_sub_norm_le w hN0
  refine ⟨k, hk, ?_⟩
  set c := Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I)
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have h1 : Real.pi / N ≤ s / 2 := by
    rw [div_le_iff₀ hN0']
    rw [div_le_iff₀ hs] at hN
    linarith
  have h2 : ‖w‖ * (Real.pi / N) ≤ Real.pi / N := mul_le_of_le_one_left (by positivity) hw1
  have h3 : ‖(1 : ℂ) - ‖w‖‖ = 1 - ‖w‖ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have h4 := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) ‖w‖ (c * w)
  rw [norm_sub_rev (‖w‖ : ℂ)] at h4
  linarith

/-- **Lower bound**: `(s / 2)^n / 4 ≤ σ {ζ | |1 - ⟨η, ζ⟩| < s}` for a unit vector `η` and
`0 < s ≤ 1`, `n` the complex dimension. -/
theorem le_uniformSphereMeasure_real_setOf_norm_one_sub_inner_lt (η : sphere (0 : E) 1) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) : (s / 2) ^ Module.finrank ℂ E / 4 ≤
      (uniformSphereMeasure E).real {ζ : sphere (0 : E) 1 | ‖1 - inner ℂ (η : E) ζ‖ < s} := by
  have : FiniteDimensional ℂ E := FiniteDimensional.right ℝ ℂ E
  have : Nontrivial E := ⟨⟨η, 0, ne_zero_of_mem_unit_sphere η⟩⟩
  have : Nonempty (sphere (0 : E) 1) := ⟨η⟩
  set σ := uniformSphereMeasure E
  set A := {ζ : sphere (0 : E) 1 | ‖1 - inner ℂ (η : E) ζ‖ < s}
  have hn : Module.finrank ℂ E - 1 + 1 = Module.finrank ℂ E :=
    Nat.sub_add_cancel Module.finrank_pos
  have := Real.pi_pos
  set N := ⌈2 * Real.pi / s⌉₊
  have hN0 : 0 < N := Nat.ceil_pos.2 (by positivity)
  have hN1 : 2 * Real.pi / s ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) * s ≤ 8 := by
    have h2 : (N : ℝ) < 2 * Real.pi / s + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 := mul_lt_mul_of_pos_right h2 hs
    rw [add_mul, div_mul_cancel₀ _ hs.ne'] at h3
    linarith [Real.pi_lt_d2]
  set c : ℕ → ℂ := fun k ↦ Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I)
  have hc1 (k : ℕ) : ‖c k‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  set B : ℕ → Set (sphere (0 : E) 1) := fun k ↦ {ζ | ‖1 - c k * inner ℂ (η : E) ζ‖ < s}
  have hsub : {ζ : sphere (0 : E) 1 | (1 - s / 2) ^ 2 < ‖inner ℂ (η : E) (ζ : E)‖ ^ 2} ⊆
      ⋃ k ∈ Finset.range N, B k := by
    intro ζ (hζ : _ < _)
    have hw1 : ‖inner ℂ (η : E) (ζ : E)‖ ≤ 1 := (norm_inner_le_norm _ _).trans_eq (by simp)
    obtain ⟨k, hk, h⟩ := exists_norm_one_sub_exp_mul_lt hs hN0 hN1 hw1
      ((sq_lt_sq₀ (by linarith) (norm_nonneg _)).1 hζ)
    exact mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, h⟩
  have hsum : σ.real (⋃ k ∈ Finset.range N, B k) ≤ N * σ.real A := by
    refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
    rw [Finset.sum_congr rfl fun k _ ↦ measureReal_rotate (η : E) s (hc1 k), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have hcap := uniformSphereMeasure_real_setOf_lt_norm_inner_sq η (r := (1 - s / 2) ^ 2)
    (sq_nonneg _) (by nlinarith)
  have h5 := hcap.symm.trans_le ((measureReal_mono hsub (measure_ne_top _ _)).trans hsum)
  have h6 : (s / 2) ^ (Module.finrank ℂ E - 1) ≤ N * σ.real A :=
    (pow_le_pow_left₀ (by linarith) (by nlinarith) _).trans h5
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc (s / 2) ^ Module.finrank ℂ E = s / 2 * (s / 2) ^ (Module.finrank ℂ E - 1) := by
        rw [← pow_succ', hn]
    _ ≤ s / 2 * (N * σ.real A) := mul_le_mul_of_nonneg_left h6 (by linarith)
    _ = (N * s) * σ.real A / 2 := by ring
    _ ≤ 8 * σ.real A / 2 := by gcongr
    _ = σ.real A * 4 := by ring

/-- The uniform probability measure `σ`, as a measure of the sphere with the non-isotropic
distance. -/
def nonisotropicMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure (NonisotropicSphere E) := uniformSphereMeasure E

/-- `σ` is a finite measure of `NonisotropicSphere E`. -/
instance isFiniteMeasure_nonisotropicMeasure : IsFiniteMeasure (nonisotropicMeasure E) :=
  inferInstanceAs (IsFiniteMeasure (uniformSphereMeasure E))

/-- `σ` is a probability measure of `NonisotropicSphere E` if `E ≠ 0`; for `E = 0` the sphere is
empty. -/
instance isProbabilityMeasure_nonisotropicMeasure [Nontrivial E] :
    IsProbabilityMeasure (nonisotropicMeasure E) :=
  inferInstanceAs (IsProbabilityMeasure (uniformSphereMeasure E))

/-- `σ` gives positive measure to the nonempty open sets of `NonisotropicSphere E`. -/
instance isOpenPosMeasure_nonisotropicMeasure : (nonisotropicMeasure E).IsOpenPosMeasure :=
  inferInstanceAs ((uniformSphereMeasure E).IsOpenPosMeasure)

/-- **The measure `σ` is doubling** for the non-isotropic distance, with constant `4 · 16^n`, `n`
the complex dimension. -/
theorem isDoubling_nonisotropicMeasure :
    TauCeti.IsDoubling (nonisotropicMeasure E) (4 * 16 ^ Module.finrank ℂ E) := by
  refine TauCeti.isDoubling_iff.2 fun x r ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.2 (show 2 * r ≤ 0 by linarith)]
  set n := Module.finrank ℂ E with hn
  set η : sphere (0 : E) 1 := x
  have : FiniteDimensional ℂ E := FiniteDimensional.right ℝ ℂ E
  have : Nontrivial E := ⟨⟨η, 0, ne_zero_of_mem_unit_sphere η⟩⟩
  have : Nonempty (sphere (0 : E) 1) := ⟨η⟩
  set s : ℝ := min (r ^ 2) 1 with hs
  have hs0 : 0 < s := lt_min (pow_pos hr 2) one_pos
  rw [NonisotropicSphere.ball_eq x (by positivity : (0 : ℝ) < 2 * r),
    NonisotropicSphere.ball_eq x hr]
  set σ := uniformSphereMeasure E
  set A : ℝ → Set (sphere (0 : E) 1) := fun t ↦ {ζ | ‖1 - inner ℂ (η : E) ζ‖ < t}
  have h1 : σ.real (A ((2 * r) ^ 2)) ≤ (4 * 16 ^ n) * ((s / 2) ^ n / 4) := by
    have h2 : σ.real (A ((2 * r) ^ 2)) ≤ (8 * s) ^ n := by
      rcases le_or_gt (r ^ 2) 1 with h | h
      · rw [hs, min_eq_left h]
        refine (uniformSphereMeasure_real_setOf_norm_one_sub_inner_lt_le η (sq_nonneg _)).trans_eq
          ?_
        rw [← hn]; ring
      · rw [hs, min_eq_right h.le, mul_one]
        exact measureReal_le_one.trans (one_le_pow₀ (by norm_num))
    refine h2.trans_eq ?_
    rw [show (4 : ℝ) * 16 ^ n * ((s / 2) ^ n / 4) = 16 ^ n * (s / 2) ^ n by ring, ← mul_pow]
    ring
  have h3 : (s / 2) ^ n / 4 ≤ σ.real (A (r ^ 2)) :=
    (le_uniformSphereMeasure_real_setOf_norm_one_sub_inner_lt η hs0 (min_le_right _ _)).trans
      (measureReal_mono (s₁ := A s) (s₂ := A (r ^ 2))
        (fun ζ (h : _ < s) ↦ lt_of_lt_of_le h (min_le_left _ _)) (measure_ne_top _ _))
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h5 := ENNReal.ofReal_le_ofReal h4
  rw [ENNReal.ofReal_mul (by positivity), ofReal_measureReal, ofReal_measureReal] at h5
  have h6 : ENNReal.ofReal (4 * 16 ^ n) = ((4 * 16 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
  rw [h6] at h5
  exact h5

end AnalysisToolkit
