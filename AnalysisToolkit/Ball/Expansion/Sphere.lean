/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.Expansion.Basic
public import AnalysisToolkit.Sphere.Complex.Measure
import AnalysisToolkit.Ball.Sphere.Circle

/-!
# Means of holomorphic maps over spheres of `ℂⁿ`

`σ` is Tau Ceti's uniform probability measure `uniformSphereMeasure` of the unit sphere.

## Main results

* `integral_sphere_apply_smul`, `integral_sphere_eq_apply_zero`: the mean value property
  `∫ h(r ζ) dσ(ζ) = h(0)`, `n ≥ 1`.
* `integral_inner_homogeneousPart_of_ne`: homogeneous parts of different degrees are orthogonal on
  the sphere.
* `hasSum_integral_norm_sq_sphere`: `∫ ‖h(r ζ)‖² dσ = ∑ r^(2j) ∫ ‖h_j‖² dσ`.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

public section

open MeasureTheory Metric Set Filter TauCeti.Probability
open scoped Topology ComplexConjugate

namespace AnalysisToolkit

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F]

/-- There is a unimodular `c` with `c^k = -1 * c^j` if `j ≠ k`. -/
private theorem exists_conj_pow_mul_pow_eq_neg_one {j k : ℕ} (h : j ≠ k) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ conj (c ^ j) * c ^ k = -1 := by
  set t : ℝ := Real.pi / ((k : ℝ) - j) with ht
  refine ⟨Complex.exp (t * Complex.I), Complex.norm_exp_ofReal_mul_I t, ?_⟩
  have hne : ((k : ℝ) - j) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h.symm)
  have htc : (t : ℂ) * ((k : ℂ) - j) = Real.pi := by
    have : t * ((k : ℝ) - j) = Real.pi := by rw [ht, div_mul_cancel₀ _ hne]
    exact_mod_cast this
  rw [map_pow, ← Complex.exp_conj, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
    ← Complex.exp_add, ← Complex.exp_pi_mul_I, ← htc]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- **Orthogonality**: homogeneous parts of different degrees are orthogonal on the sphere. -/
theorem integral_inner_homogeneousPart_of_ne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (f g : EuclideanSpace ℂ (Fin n) → H) {j k : ℕ} (h : j ≠ k) :
    ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      inner ℂ (homogeneousPart f j (ζ : EuclideanSpace ℂ (Fin n)))
        (homogeneousPart g k (ζ : EuclideanSpace ℂ (Fin n)))
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 0 := by
  obtain ⟨c, hc, hcjk⟩ := exists_conj_pow_mul_pow_eq_neg_one h
  have h1 := integral_uniformSphereMeasure_comp_smul (E := EuclideanSpace ℂ (Fin n)) hc
    fun z ↦ inner ℂ (homogeneousPart f j z) (homogeneousPart g k z)
  have h2 (z : EuclideanSpace ℂ (Fin n)) :
      inner ℂ (homogeneousPart f j (c • z)) (homogeneousPart g k (c • z)) =
        -inner ℂ (homogeneousPart f j z) (homogeneousPart g k z) := by
    rw [homogeneousPart_smul, homogeneousPart_smul, inner_smul_left, inner_smul_right,
      ← mul_assoc, hcjk, neg_one_mul]
  simp only [h2, integral_neg] at h1
  exact neg_eq_self.1 h1

/-- The homogeneous parts of positive degree have mean zero on the sphere. -/
theorem integral_homogeneousPart_sphere [NormedSpace ℂ F] (h : EuclideanSpace ℂ (Fin n) → F)
    {j : ℕ} (hj : j ≠ 0) :
    ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      homogeneousPart h j (ζ : EuclideanSpace ℂ (Fin n))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 0 := by
  obtain ⟨c, hc, hcj⟩ := exists_conj_pow_mul_pow_eq_neg_one (Ne.symm hj)
  rw [pow_zero, map_one, one_mul] at hcj
  have h1 := integral_uniformSphereMeasure_comp_smul (E := EuclideanSpace ℂ (Fin n)) hc
    (homogeneousPart h j)
  simp only [homogeneousPart_smul, hcj, neg_one_smul, integral_neg] at h1
  have h2 := eq_neg_iff_add_eq_zero.1 h1.symm
  rw [← two_smul ℂ] at h2
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The terms of the homogeneous expansion on the sphere of radius `r < 1` are dominated by a
summable sequence. -/
private theorem exists_summable_bound [NormedSpace ℂ F] [CompleteSpace F]
    {h : EuclideanSpace ℂ (Fin n) → F} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) : ∃ b : ℕ → ℝ, Summable b ∧
      ∀ (j : ℕ) (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1),
        ‖(r : ℂ) ^ j • homogeneousPart h j (ζ : EuclideanSpace ℂ (Fin n))‖ ≤ b j := by
  obtain ⟨s, hrs, hs1⟩ := exists_between hr1
  have hs : 0 < s := hr.trans_lt hrs
  obtain ⟨M, -, hM⟩ := exists_norm_homogeneousPart_le hh hs hs1
  refine ⟨fun j ↦ M * (r / s) ^ j, (summable_geometric_of_lt_one (div_nonneg hr hs.le)
    ((div_lt_one hs).2 hrs)).mul_left M, fun j ζ ↦ ?_⟩
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]
  refine (mul_le_mul_of_nonneg_left (hM j ζ (norm_eq_of_mem_sphere ζ).le)
    (pow_nonneg hr _)).trans_eq ?_
  simp only [div_pow]
  ring

/-- The expansion at the points `r ζ`. -/
private theorem hasSum_apply_smul [NormedSpace ℂ F] [CompleteSpace F]
    {h : EuclideanSpace ℂ (Fin n) → F} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    HasSum (fun j ↦ (r : ℂ) ^ j • homogeneousPart h j (ζ : EuclideanSpace ℂ (Fin n)))
      (h (r • (ζ : EuclideanSpace ℂ (Fin n)))) := by
  rw [← Complex.coe_smul r (ζ : EuclideanSpace ℂ (Fin n))]
  refine hasSum_homogeneousPart_smul hh ?_
  rwa [Complex.norm_real, Real.norm_of_nonneg hr, norm_eq_of_mem_sphere, mul_one]

/-- **The mean value property**: the mean of a holomorphic map of the ball of `ℂⁿ`, `n ≥ 1`, over a
sphere of centre `0` and radius `r < 1` is its value at `0`. -/
theorem integral_sphere_apply_smul [NormedSpace ℂ F] [CompleteSpace F] (hn : 1 ≤ n)
    {h : EuclideanSpace ℂ (Fin n) → F} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) :
    ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, h (r • (ζ : EuclideanSpace ℂ (Fin n)))
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = h 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set σ := uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
  obtain ⟨b, hb, hbd⟩ := exists_summable_bound hh hr hr1
  have h1 := hasSum_integral_of_dominated_convergence (μ := σ)
    (F := fun (j : ℕ) (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) ↦
      (r : ℂ) ^ j • homogeneousPart h j (ζ : EuclideanSpace ℂ (Fin n)))
    (fun j _ ↦ b j)
    (fun j ↦ (((continuous_homogeneousPart h j).comp continuous_subtypeVal).const_smul
      _).aestronglyMeasurable)
    (fun j ↦ .of_forall (hbd j)) (.of_forall fun _ ↦ hb) (integrable_const _)
    (.of_forall (hasSum_apply_smul hh hr hr1))
  have h2 : HasSum (fun j : ℕ ↦ ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      (r : ℂ) ^ j • homogeneousPart h j (ζ : EuclideanSpace ℂ (Fin n)) ∂σ) (h 0) := by
    refine (hasSum_single 0 fun j hj ↦ ?_).trans_eq ?_
    · rw [integral_smul, integral_homogeneousPart_sphere h hj, smul_zero]
    · simp
  exact h1.unique h2

/-- **The mean value property up to the boundary**: for `h` continuous on the closed ball of `ℂⁿ`,
`n ≥ 1`, and holomorphic inside, `∫ h dσ = h(0)`. -/
theorem integral_sphere_eq_apply_zero [NormedSpace ℂ F] [CompleteSpace F] (hn : 1 ≤ n)
    {h : EuclideanSpace ℂ (Fin n) → F} (hh : DiffContOnCl ℂ h (ball 0 1)) :
    ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, h ζ
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = h 0 := by
  have hc := hh.continuousOn_ball
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 1).exists_bound_of_continuousOn hc
  have hm : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      r • (ζ : EuclideanSpace ℂ (Fin n)) ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 :=
    fun r hr ζ ↦ by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le,
        norm_eq_of_mem_sphere, mul_one]
      exact hr.2.le
  have hI : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have h1 : Tendsto (fun r : ℝ ↦ ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        h (r • (ζ : EuclideanSpace ℂ (Fin n)))
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) (𝓝[<] 1)
      (𝓝 (∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, h ζ
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
      (integrable_const _) (.of_forall fun ζ ↦ ?_)
    · filter_upwards [hI] with r hr
      exact (hc.comp_continuous (f := fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        r • (ζ : EuclideanSpace ℂ (Fin n))) (by fun_prop) (hm r hr)).aestronglyMeasurable
    · filter_upwards [hI] with r hr
      exact .of_forall fun ζ ↦ hM _ (hm r hr ζ)
    · have h2 : Tendsto (fun r : ℝ ↦ r • (ζ : EuclideanSpace ℂ (Fin n))) (𝓝[<] 1)
          (𝓝[closedBall (0 : EuclideanSpace ℂ (Fin n)) 1] (ζ : EuclideanSpace ℂ (Fin n))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun r : ℝ ↦ r • (ζ : EuclideanSpace ℂ (Fin n))) (𝓝 1)
              (𝓝 ((1 : ℝ) • (ζ : EuclideanSpace ℂ (Fin n)))) :=
            (continuous_id.smul continuous_const).tendsto 1
          rw [one_smul] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [hI] with r hr
          exact hm r hr ζ
      exact (hc _ (sphere_subset_closedBall ζ.property)).tendsto.comp h2
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [hI] with r hr
  exact (integral_sphere_apply_smul hn hh.differentiableOn hr.1.le hr.2).symm

/-- `‖∑_{j<N} r^j h_j‖²` integrates to `∑_{j<N} r^(2j) ∫ ‖h_j‖²`. -/
private theorem integral_norm_partialSum_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (h : EuclideanSpace ℂ (Fin n) → H) {r : ℝ} (N : ℕ) :
    ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖∑ j ∈ Finset.range N, (r : ℂ) ^ j •
          homogeneousPart h j (ζ : EuclideanSpace ℂ (Fin n))‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∑ j ∈ Finset.range N, r ^ (2 * j) *
        ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          ‖homogeneousPart h j (ζ : EuclideanSpace ℂ (Fin n))‖ ^ 2
            ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  set σ := uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
  set P : ℕ → sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → H :=
    fun j ζ ↦ (r : ℂ) ^ j • homogeneousPart h j (ζ : EuclideanSpace ℂ (Fin n)) with hP
  have hPc (j : ℕ) : Continuous (P j) :=
    ((continuous_homogeneousPart h j).comp continuous_subtypeVal).const_smul _
  have hint (j k : ℕ) : Integrable (fun ζ ↦ inner ℂ (P j ζ) (P k ζ)) σ :=
    Continuous.integrable_of_hasCompactSupport ((hPc j).inner (hPc k))
      (HasCompactSupport.of_compactSpace _)
  have hsq (v : H) : ((‖v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v v := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  refine Complex.ofReal_injective ?_
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  -- the integrand in terms of `P`
  change ∫ ζ, ((‖∑ j ∈ Finset.range N, P j ζ‖ ^ 2 : ℝ) : ℂ) ∂σ = _
  simp_rw [hsq, sum_inner, inner_sum]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint j k, Finset.sum_eq_single_of_mem j hj]
  · rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    simp only [hP, inner_smul_left, inner_smul_right, map_pow, Complex.conj_ofReal, hsq]
    push_cast
    ring
  · intro k _ hk
    simp only [hP, inner_smul_left, inner_smul_right, integral_const_mul]
    rw [integral_inner_homogeneousPart_of_ne h h hk.symm, mul_zero, mul_zero]

/-- **The mean of `‖h‖²` over the sphere of radius `r`** for `h` holomorphic in the ball of `ℂⁿ`
with values in a Hilbert space: `∫ ‖h(r ζ)‖² dσ = ∑ r^(2j) ∫ ‖h_j‖² dσ`, `0 ≤ r < 1`. -/
theorem hasSum_integral_norm_sq_sphere {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {h : EuclideanSpace ℂ (Fin n) → H}
    (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun j ↦ r ^ (2 * j) * ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖homogeneousPart h j (ζ : EuclideanSpace ℂ (Fin n))‖ ^ 2
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))
      (∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖h (r • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ 2
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  set σ := uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
  obtain ⟨b, hb, hbd⟩ := exists_summable_bound hh hr hr1
  have hb0 (j : ℕ) (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) : 0 ≤ b j :=
    (norm_nonneg _).trans (hbd j ζ)
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ mul_nonneg
    (by rw [pow_mul]; positivity) (integral_nonneg fun _ ↦ sq_nonneg _)) _).2 ?_
  refine Tendsto.congr (integral_norm_partialSum_sq h (r := r)) ?_
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (∑' j, b j) ^ 2)
    (fun N ↦ ?_) (integrable_const _) (fun N ↦ .of_forall fun ζ ↦ ?_)
    (.of_forall fun ζ ↦ (hasSum_apply_smul hh hr hr1 ζ).tendsto_sum_nat.norm.pow 2)
  · exact ((continuous_finsetSum _ fun j _ ↦
      ((continuous_homogeneousPart h j).comp continuous_subtypeVal).const_smul
        _).norm.pow 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
    exact (Finset.sum_le_sum fun j _ ↦ hbd j ζ).trans (hb.sum_le_tsum _ fun j _ ↦ hb0 j ζ)

end AnalysisToolkit
