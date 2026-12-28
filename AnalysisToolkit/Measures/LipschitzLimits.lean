/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# One-sided weak limits of measures, tested with Lipschitz functions

Inequalities `∫ f ∂σ₀ ≤ liminf ∫ f ∂σ_i` and `limsup ∫ f ∂σ_i ≤ ∫ f ∂σ₀` for measures which need
not be probability measures, along any filter: it is enough to test them with Lipschitz functions.
Then the same inequalities on open and closed sets, and the estimate of a transport plan against a
Lipschitz function.

## Main results

* `AnalysisToolkit.lintegral_le_liminf_of_lipschitz`: in a proper space, Lipschitz functions with
  compact support are enough for the lower inequality.
* `AnalysisToolkit.limsup_lintegral_le_of_lipschitz`: bounded Lipschitz functions are enough for
  the upper inequality against a finite measure.
* `AnalysisToolkit.measure_le_liminf_of_isOpen`, `AnalysisToolkit.limsup_measure_le_of_isClosed`.
* `AnalysisToolkit.tendsto_probabilityMeasure_of_lipschitz_le_liminf`: for probability measures on a
  proper space the lower inequality on Lipschitz functions with compact support gives weak
  convergence.
* `AnalysisToolkit.norm_sum_sub_integral_le`: the transport plan `∑ δ_{p a} × v_a g_a ν`.

Two-sided limits of probability measures are in Mathlib
(`MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto`), as are sets with null boundary
(`MeasureTheory.measure_interior_of_null_frontier`, `measure_closure_of_null_frontier`).

**Provenance.** `Hilbert/Transport.lean` of MR4348905 (copied there from MR3805019; same author,
Apache-2.0). The definitions `LiminfGE`, `LimsupLE` of the paper are replaced by their statements;
sequences are replaced by filters and the hypotheses on the limit measure are weakened; the
transport estimate is stated for `RCLike 𝕜`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

public section

namespace AnalysisToolkit

/-! ### Transport plans -/

section Plan

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}

/-- The Cauchy–Schwarz inequality for a finite family of pairs of functions of `L²`. -/
private theorem norm_sum_integral_mul_le (s : Finset ι) {u g : ι → X → 𝕜}
    (hu : ∀ a ∈ s, MemLp (u a) 2 ν) (hg : ∀ a ∈ s, MemLp (g a) 2 ν) {A B : ℝ}
    (hA : ∑ a ∈ s, ∫ x, ‖u a x‖ ^ 2 ∂ν ≤ A) (hB : ∑ a ∈ s, ∫ x, ‖g a x‖ ^ 2 ∂ν ≤ B) :
    ‖∑ a ∈ s, ∫ x, u a x * g a x ∂ν‖ ≤ √(A * B) := by
  have hu0 : ∀ a, 0 ≤ ∫ x, ‖u a x‖ ^ 2 ∂ν := fun a ↦ integral_nonneg fun x ↦ sq_nonneg _
  have hg0 : ∀ a, 0 ≤ ∫ x, ‖g a x‖ ^ 2 ∂ν := fun a ↦ integral_nonneg fun x ↦ sq_nonneg _
  have hbound : ∀ a ∈ s, ‖∫ x, u a x * g a x ∂ν‖ ≤
      √(∫ x, ‖u a x‖ ^ 2 ∂ν) * √(∫ x, ‖g a x‖ ^ 2 ∂ν) := fun a ha ↦ by
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (h2 ▸ hu a ha) (h2 ▸ hg a ha)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [norm_mul] using hcs
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hbound).trans ?_)
  rw [Real.sqrt_mul ((Finset.sum_nonneg fun a _ ↦ hu0 a).trans hA)]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s
    (fun a ↦ √(∫ x, ‖u a x‖ ^ 2 ∂ν)) (fun a ↦ √(∫ x, ‖g a x‖ ^ 2 ∂ν))
  simp only [Real.sq_sqrt, hu0, hg0] at hcs
  exact hcs.trans (by gcongr)

variable [PseudoMetricSpace X] [OpensMeasurableSpace X]

/-- **The transport plan** `∑ δ_{p a} × v_a g_a ν`: the integrals of an `L`-Lipschitz function `f`
against its two marginals differ by at most `L √(A B)`, where `A` bounds the second moments
`∑ ∫ dist (p a) x ² ‖v_a‖²` and `B` bounds `∑ ‖g_a‖²`. -/
theorem norm_sum_sub_integral_le (s : Finset ι) (p : ι → X) {v g : ι → X → 𝕜} {f : X → 𝕜}
    {L : ℝ≥0} (hf : LipschitzWith L f) (hv : ∀ a ∈ s, MemLp (v a) 2 ν)
    (hg : ∀ a ∈ s, MemLp (g a) 2 ν)
    (hdv : ∀ a ∈ s, MemLp (fun x ↦ (dist (p a) x : 𝕜) * v a x) 2 ν) {A B : ℝ}
    (hA : ∑ a ∈ s, ∫ x, dist (p a) x ^ 2 * ‖v a x‖ ^ 2 ∂ν ≤ A)
    (hB : ∑ a ∈ s, ∫ x, ‖g a x‖ ^ 2 ∂ν ≤ B) :
    ‖∑ a ∈ s, (∫ x, v a x * g a x ∂ν) * f (p a) - ∫ x, f x * ∑ a ∈ s, v a x * g a x ∂ν‖ ≤
      L * √(A * B) := by
  have hfm : AEStronglyMeasurable f ν := hf.continuous.aestronglyMeasurable
  have hle : ∀ a x, ‖(f (p a) - f x) * v a x‖ ≤ L * ‖(dist (p a) x : 𝕜) * v a x‖ := fun a x ↦ by
    rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg dist_nonneg, ← mul_assoc,
      ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (hf.dist_le_mul _ x) (norm_nonneg _)
  have hu : ∀ a ∈ s, MemLp (fun x ↦ (f (p a) - f x) * v a x) 2 ν := fun a ha ↦
    (hdv a ha).of_le_mul ((aestronglyMeasurable_const.sub hfm).mul (hv a ha).aestronglyMeasurable)
      (ae_of_all _ (hle a))
  have hvg : ∀ a ∈ s, Integrable (fun x ↦ v a x * g a x) ν :=
    fun a ha ↦ (hv a ha).integrable_mul (hg a ha)
  have hug : ∀ a ∈ s, Integrable (fun x ↦ (f (p a) - f x) * v a x * g a x) ν :=
    fun a ha ↦ (hu a ha).integrable_mul (hg a ha)
  have hfvg : ∀ a ∈ s, Integrable (fun x ↦ f x * (v a x * g a x)) ν := fun a ha ↦ by
    refine (((hvg a ha).const_mul (f (p a))).sub (hug a ha)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply]
    ring
  have heq : ∑ a ∈ s, (∫ x, v a x * g a x ∂ν) * f (p a)
        - ∫ x, f x * ∑ a ∈ s, v a x * g a x ∂ν =
      ∑ a ∈ s, ∫ x, (f (p a) - f x) * v a x * g a x ∂ν := by
    simp only [Finset.mul_sum]
    rw [integral_finsetSum s hfvg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [mul_comm, ← integral_const_mul, ← integral_sub ((hvg a ha).const_mul _) (hfvg a ha)]
    congr 1 with x
    ring
  have hsq : ∑ a ∈ s, ∫ x, ‖(f (p a) - f x) * v a x‖ ^ 2 ∂ν ≤ (L : ℝ) ^ 2 * A := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hA (sq_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have hi : Integrable (fun x ↦ dist (p a) x ^ 2 * ‖v a x‖ ^ 2) ν := by
      refine ((hdv a ha).integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun x ↦ ?_)
      simp only [norm_mul, RCLike.norm_ofReal, abs_of_nonneg dist_nonneg, mul_pow]
    rw [← integral_const_mul]
    refine integral_mono ((hu a ha).integrable_norm_pow two_ne_zero) (hi.const_mul _) fun x ↦ ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (hle a x) 2).trans_eq ?_
    simp only [norm_mul, RCLike.norm_ofReal, abs_of_nonneg dist_nonneg, mul_pow]
  rw [heq]
  refine (norm_sum_integral_mul_le s hu hg hsq hB).trans_eq ?_
  rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq L.coe_nonneg]

end Plan

/-! ### One-sided weak limits -/

variable {X : Type*} [MeasurableSpace X] {ι : Type*} {l : Filter ι} {σ : ι → Measure X}
  {σ₀ : Measure X}

/-- The infimal convolution of `min f j` with `j` times the distance. -/
private noncomputable def infConv [PseudoMetricSpace X] (f : X → ℝ≥0) (j : ℕ) (x : X) : ℝ≥0 :=
  ⨅ y, (min (f y) j + j * nnDist x y)

omit [MeasurableSpace X] in
/-- The infimal convolution lies below `min f j`. -/
private lemma infConv_le [PseudoMetricSpace X] (f : X → ℝ≥0) (j : ℕ) (x : X) :
    infConv f j x ≤ min (f x) j :=
  (ciInf_le (OrderBot.bddBelow _) x).trans (by simp)

omit [MeasurableSpace X] in
/-- The infimal convolution is `j`-Lipschitz. -/
private lemma lipschitzWith_infConv [PseudoMetricSpace X] (f : X → ℝ≥0) (j : ℕ) :
    LipschitzWith j (infConv f j) := by
  refine LipschitzWith.of_le_add_mul _ fun x x' ↦ ?_
  have : Nonempty X := ⟨x⟩
  -- the inequality in `ℝ≥0`
  change infConv f j x ≤ (infConv f j x' : ℝ) + j * dist x x'
  have h : infConv f j x ≤ infConv f j x' + j * nnDist x x' := by
    rw [← tsub_le_iff_right]
    refine le_ciInf fun y ↦ tsub_le_iff_right.2 ?_
    refine (ciInf_le (OrderBot.bddBelow _) y).trans ?_
    rw [add_assoc, ← mul_add, add_comm (nnDist x' y)]
    gcongr
    exact nnDist_triangle x x' y
  exact_mod_cast h

omit [MeasurableSpace X] in
/-- At a point of continuity, the infimal convolutions are eventually close to `f`. -/
private lemma eventually_le_infConv_add [PseudoMetricSpace X] {f : X → ℝ≥0} (hf : Continuous f)
    (x : X) {ε : ℝ≥0} (hε : 0 < ε) : ∀ᶠ j : ℕ in atTop, f x ≤ infConv f j x + ε := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hf x ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (max (f x : ℝ) (f x / δ))] with j hj
  obtain ⟨hj1, hj2⟩ := max_le_iff.1 hj
  have hj1' : f x ≤ j := by exact_mod_cast hj1
  rw [← tsub_le_iff_right]
  refine le_ciInf fun y ↦ ?_
  rcases lt_or_ge (dist y x) δ with hy | hy
  · refine le_add_right (le_min ?_ (tsub_le_self.trans hj1'))
    have h := hball y hy
    rw [NNReal.dist_eq, abs_lt] at h
    rw [tsub_le_iff_right, ← NNReal.coe_le_coe, NNReal.coe_add]
    linarith [h.1]
  · refine le_add_left (tsub_le_self.trans ?_)
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnDist, NNReal.coe_natCast, dist_comm]
    rw [div_le_iff₀ hδ] at hj2
    exact hj2.trans (by gcongr)

omit [MeasurableSpace X] in
/-- In a proper space a nonnegative continuous function is the increasing limit of Lipschitz
functions with compact support. -/
private lemma exists_monotone_lipschitz_hasCompactSupport [PseudoMetricSpace X] [ProperSpace X]
    (x₀ : X) {f : X → ℝ≥0} (hf : Continuous f) :
    ∃ F : ℕ → X → ℝ≥0, (∀ j, ∃ L, LipschitzWith L (F j)) ∧ (∀ j, HasCompactSupport (F j)) ∧
      Monotone F ∧ (∀ j x, F j x ≤ f x) ∧ ∀ x, ⨆ j, (F j x : ℝ≥0∞) = f x := by
  -- `F j` is the truncation of the infimal convolution to a ball
  let c : ℕ → X → ℝ≥0 := fun j x ↦ ((j : ℝ) - dist x x₀).toNNReal
  let F : ℕ → X → ℝ≥0 := fun j x ↦ min (infConv f j x) (c j x)
  have hc_lip : ∀ j : ℕ, LipschitzWith 1 (c j) := fun j ↦ by
    have h : LipschitzWith 1 fun x ↦ (j : ℝ) - dist x x₀ :=
      LipschitzWith.of_le_add fun x x' ↦ by
        linarith [dist_triangle x' x x₀, dist_comm x x']
    have := Real.lipschitzWith_toNNReal.comp h
    rwa [one_mul] at this
  have : Nonempty X := ⟨x₀⟩
  have hF_le : ∀ j x, F j x ≤ f x := fun j x ↦
    (min_le_left _ _).trans ((infConv_le f j x).trans (min_le_left _ _))
  refine ⟨F, fun j ↦ ⟨_, (lipschitzWith_infConv f j).min (hc_lip j)⟩, fun j ↦ ?_,
    fun i j hij x ↦ ?_, hF_le, fun x ↦ ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ j) fun x hx ↦ ?_
    by_contra hxb
    have h : c j x = 0 := by
      rw [mem_closedBall, not_le] at hxb
      exact Real.toNNReal_of_nonpos (by linarith)
    exact hx (by simp [F, h])
  · refine min_le_min (ciInf_mono (OrderBot.bddBelow _) fun y ↦ ?_) ?_
    · gcongr
    · exact Real.toNNReal_le_toNNReal (by gcongr)
  refine le_antisymm (iSup_le fun j ↦ ENNReal.coe_le_coe.2 (hF_le j x)) ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨j, hj, hj3⟩ := ((eventually_le_infConv_add hf x hε).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((f x : ℝ) + dist x x₀))).exists
  have hc_ge : f x ≤ c j x := by
    rw [← NNReal.coe_le_coe]
    exact le_trans (by linarith) (Real.le_coe_toNNReal _)
  have h : f x ≤ F j x + ε := by
    rw [← tsub_le_iff_right]
    exact le_min (tsub_le_iff_right.2 hj) (tsub_le_self.trans hc_ge)
  calc (f x : ℝ≥0∞) ≤ F j x + ε := by exact_mod_cast h
    _ ≤ (⨆ j, (F j x : ℝ≥0∞)) + ε := by
      gcongr
      exact le_iSup (fun j ↦ (F j x : ℝ≥0∞)) j

/-- The supremal convolution of `f` with `j` times the distance. -/
private noncomputable def supConv [PseudoMetricSpace X] (f : X → ℝ≥0) (j : ℕ) (x : X) : ℝ≥0 :=
  ⨆ y, (f y - j * nnDist x y)

omit [MeasurableSpace X] in
/-- The supremum defining the supremal convolution of a bounded function is finite. -/
private lemma bddAbove_supConv [PseudoMetricSpace X] {f : X → ℝ≥0} {B : ℝ≥0} (hB : ∀ x, f x ≤ B)
    (j : ℕ) (x : X) : BddAbove (range fun y ↦ f y - j * nnDist x y) :=
  ⟨B, forall_mem_range.2 fun y ↦ tsub_le_self.trans (hB y)⟩

omit [MeasurableSpace X] in
/-- The supremal convolution keeps the bound of the function. -/
private lemma supConv_le [PseudoMetricSpace X] {f : X → ℝ≥0} {B : ℝ≥0} (hB : ∀ x, f x ≤ B)
    (j : ℕ) (x : X) : supConv f j x ≤ B :=
  have : Nonempty X := ⟨x⟩
  ciSup_le fun y ↦ tsub_le_self.trans (hB y)

omit [MeasurableSpace X] in
/-- The supremal convolution of a bounded function is `j`-Lipschitz. -/
private lemma lipschitzWith_supConv [PseudoMetricSpace X] {f : X → ℝ≥0} {B : ℝ≥0}
    (hB : ∀ x, f x ≤ B) (j : ℕ) : LipschitzWith j (supConv f j) := by
  refine LipschitzWith.of_le_add_mul _ fun x x' ↦ ?_
  -- the inequality in `ℝ≥0`
  change supConv f j x ≤ (supConv f j x' : ℝ) + j * dist x x'
  have h : supConv f j x ≤ supConv f j x' + j * nnDist x x' := by
    have : Nonempty X := ⟨x⟩
    refine ciSup_le fun y ↦ tsub_le_iff_right.2 ?_
    have h1 : f y ≤ supConv f j x' + j * nnDist x' y :=
      tsub_le_iff_right.1 (le_ciSup (bddAbove_supConv hB j x') y)
    refine h1.trans ?_
    rw [add_assoc, ← mul_add]
    gcongr
    rw [nnDist_comm x x']
    exact nnDist_triangle x' x y
  exact_mod_cast h

omit [MeasurableSpace X] in
/-- At a point of continuity, the supremal convolutions of a bounded function tend to it. -/
private lemma tendsto_supConv [PseudoMetricSpace X] {f : X → ℝ≥0} (hf : Continuous f) {B : ℝ≥0}
    (hB : ∀ x, f x ≤ B) (x : X) :
    Tendsto (fun j ↦ (supConv f j x : ℝ≥0∞)) atTop (𝓝 (f x)) := by
  have : Nonempty X := ⟨x⟩
  have hanti : Antitone fun j ↦ (supConv f j x : ℝ≥0∞) := fun i j hij ↦
    ENNReal.coe_le_coe.2 (ciSup_mono (bddAbove_supConv hB i x) fun y ↦
      tsub_le_tsub_left (by gcongr) _)
  have hf_le : ∀ j, f x ≤ supConv f j x := fun j ↦
    le_ciSup_of_le (bddAbove_supConv hB j x) x (by simp)
  have h : ⨅ j, (supConv f j x : ℝ≥0∞) = f x := by
    refine le_antisymm ?_ (le_iInf fun j ↦ ENNReal.coe_le_coe.2 (hf_le j))
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hf x ε hε
    obtain ⟨j, hj⟩ := exists_nat_ge ((B : ℝ) / δ)
    rw [div_le_iff₀ hδ] at hj
    refine iInf_le_of_le j ?_
    have h : supConv f j x ≤ f x + ε := by
      refine ciSup_le fun y ↦ ?_
      rcases lt_or_ge (dist y x) δ with hy | hy
      · refine tsub_le_self.trans ?_
        have h := hball y hy
        rw [NNReal.dist_eq, abs_lt] at h
        rw [← NNReal.coe_le_coe, NNReal.coe_add]
        linarith [h.2]
      · refine (tsub_eq_zero_of_le ((hB y).trans ?_)).trans_le zero_le
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnDist, NNReal.coe_natCast, dist_comm]
        exact hj.trans (by gcongr)
    exact_mod_cast h
  rw [← h]
  exact tendsto_atTop_iInf hanti

/-- In a proper space, if `∫ f ∂σ₀ ≤ liminf ∫ f ∂σ_i` for every nonnegative Lipschitz `f` with
compact support, then the inequality holds for every nonnegative continuous `f`. -/
theorem lintegral_le_liminf_of_lipschitz [PseudoMetricSpace X] [OpensMeasurableSpace X]
    [ProperSpace X]
    (h : ∀ f : X → ℝ≥0, (∃ L, LipschitzWith L f) → HasCompactSupport f →
      ∫⁻ x, f x ∂σ₀ ≤ liminf (fun i ↦ ∫⁻ x, f x ∂σ i) l)
    {f : X → ℝ≥0} (hf : Continuous f) :
    ∫⁻ x, f x ∂σ₀ ≤ liminf (fun i ↦ ∫⁻ x, f x ∂σ i) l := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · simp [Measure.eq_zero_of_isEmpty σ₀]
  obtain ⟨F, hF_lip, hF_supp, hF_mono, hF_le, hF_sup⟩ :=
    exists_monotone_lipschitz_hasCompactSupport x₀ hf
  have hF_meas : ∀ j, Measurable fun x ↦ (F j x : ℝ≥0∞) := fun j ↦
    (hF_lip j).choose_spec.continuous.measurable.coe_nnreal_ennreal
  calc ∫⁻ x, f x ∂σ₀ = ∫⁻ x, ⨆ j, (F j x : ℝ≥0∞) ∂σ₀ := by simp only [hF_sup]
    _ = ⨆ j, ∫⁻ x, F j x ∂σ₀ :=
      lintegral_iSup hF_meas fun i j hij x ↦ ENNReal.coe_le_coe.2 (hF_mono hij x)
    _ ≤ liminf (fun k ↦ ∫⁻ x, f x ∂σ k) l := by
      refine iSup_le fun j ↦ (h (F j) (hF_lip j) (hF_supp j)).trans ?_
      exact liminf_le_liminf (Eventually.of_forall fun k ↦
        lintegral_mono fun x ↦ ENNReal.coe_le_coe.2 (hF_le j x))

/-- If `∫ f ∂σ₀ ≤ liminf ∫ f ∂σ_i` for every Lipschitz `f` with values in `[0, 1]`, then
`σ₀ U ≤ liminf σ_i U` for every open set `U`. -/
theorem measure_le_liminf_of_isOpen [PseudoMetricSpace X] [OpensMeasurableSpace X]
    (h : ∀ f : X → ℝ≥0, (∃ L, LipschitzWith L f) → (∀ x, f x ≤ 1) →
      ∫⁻ x, f x ∂σ₀ ≤ liminf (fun i ↦ ∫⁻ x, f x ∂σ i) l)
    {U : Set X} (hU : IsOpen U) : σ₀ U ≤ liminf (fun i ↦ σ i U) l := by
  let δ : ℕ → ℝ := fun j ↦ 1 / (j + 1)
  have hδ : ∀ j, 0 < δ j := fun j ↦ Nat.one_div_pos_of_nat
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let T : ℕ → X → ℝ≥0 := fun j ↦ thickenedIndicator (hδ j) Uᶜ
  let F : ℕ → X → ℝ≥0 := fun j x ↦ 1 - T j x
  have hT1 : ∀ j x, T j x ≤ 1 := fun j x ↦ thickenedIndicator_le_one (hδ j) Uᶜ x
  have hFL : ∀ j, ∃ L, LipschitzWith L (F j) := fun j ↦ by
    refine ⟨_, LipschitzWith.of_dist_le_mul (K := (δ j).toNNReal⁻¹) fun x y ↦ ?_⟩
    have h1 := (lipschitzWith_thickenedIndicator (hδ j) Uᶜ).dist_le_mul x y
    refine le_trans (le_of_eq ?_) h1
    change dist (1 - T j x) (1 - T j y) = dist (T j x) (T j y)
    rw [NNReal.dist_eq, NNReal.dist_eq, NNReal.coe_sub (hT1 j x), NNReal.coe_sub (hT1 j y),
      abs_sub_comm]
    congr 1; push_cast; ring
  have hFc : ∀ j, Continuous (F j) := fun j ↦ (hFL j).choose_spec.continuous
  have hF_mono : Monotone F := fun i j hij x ↦ by
    refine tsub_le_tsub_left ?_ _
    exact thickenedIndicator_mono (hδ j) (hδ i) (Nat.one_div_le_one_div hij) Uᶜ x
  have hF_le : ∀ j x, (F j x : ℝ≥0∞) ≤ U.indicator 1 x := fun j x ↦ by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact ENNReal.coe_le_one_iff.2 tsub_le_self
    · have : T j x = 1 := thickenedIndicator_one (hδ j) _ (mem_compl hx)
      simp [F, this]
  have hF_sup : ∀ x, ⨆ j, (F j x : ℝ≥0∞) = U.indicator 1 x := fun x ↦ by
    refine le_antisymm (iSup_le fun j ↦ hF_le j x) ?_
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      have hT : Tendsto (fun j ↦ T j x) atTop (𝓝 ((closure Uᶜ).indicator (fun _ ↦ 1) x)) :=
        tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure hδ hδ0 Uᶜ) x
      rw [hU.isClosed_compl.closure_eq, indicator_of_notMem (notMem_compl_iff.2 hx)] at hT
      have hF : Tendsto (fun j ↦ (F j x : ℝ≥0∞)) atTop (𝓝 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ≥0))).sub hT
        rw [tsub_zero] at this
        exact ENNReal.tendsto_coe.2 this
      exact le_of_tendsto' hF fun j ↦ le_iSup (fun j ↦ (F j x : ℝ≥0∞)) j
    · simp [hx]
  calc σ₀ U = ∫⁻ x, ⨆ j, (F j x : ℝ≥0∞) ∂σ₀ := by
        simp only [hF_sup]
        rw [lintegral_indicator_one hU.measurableSet]
    _ = ⨆ j, ∫⁻ x, F j x ∂σ₀ :=
      lintegral_iSup (fun j ↦ (hFc j).measurable.coe_nnreal_ennreal)
        fun i j hij x ↦ ENNReal.coe_le_coe.2 (hF_mono hij x)
    _ ≤ liminf (fun k ↦ σ k U) l := by
      refine iSup_le fun j ↦ (h (F j) (hFL j) fun x ↦ tsub_le_self).trans ?_
      refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
      exact (lintegral_mono (hF_le j)).trans_eq (lintegral_indicator_one hU.measurableSet)

/-- If `limsup ∫ f ∂σ_i ≤ ∫ f ∂σ₀` for every bounded nonnegative Lipschitz `f` and `σ₀` is finite,
then the inequality holds for every bounded nonnegative continuous `f`. -/
theorem limsup_lintegral_le_of_lipschitz [PseudoMetricSpace X] [OpensMeasurableSpace X]
    [IsFiniteMeasure σ₀]
    (h : ∀ f : X → ℝ≥0, (∃ L, LipschitzWith L f) → (∃ B, ∀ x, f x ≤ B) →
      limsup (fun i ↦ ∫⁻ x, f x ∂σ i) l ≤ ∫⁻ x, f x ∂σ₀)
    {f : X → ℝ≥0} (hf : Continuous f) {B : ℝ≥0} (hB : ∀ x, f x ≤ B) :
    limsup (fun i ↦ ∫⁻ x, f x ∂σ i) l ≤ ∫⁻ x, f x ∂σ₀ := by
  set F : ℕ → X → ℝ≥0 := supConv f
  have hF_B : ∀ j x, F j x ≤ B := supConv_le hB
  have hf_le : ∀ j x, f x ≤ F j x := fun j x ↦
    le_ciSup_of_le (bddAbove_supConv hB j x) x (by simp)
  have hF_lip : ∀ j : ℕ, LipschitzWith j (F j) := lipschitzWith_supConv hB
  have hF_anti : Antitone F := fun i j hij x ↦
    ciSup_mono (bddAbove_supConv hB i x) fun y ↦ tsub_le_tsub_left (by gcongr) _
  have hF_lim : ∀ x, Tendsto (fun j ↦ (F j x : ℝ≥0∞)) atTop (𝓝 (f x)) := tendsto_supConv hf hB
  have hlim : Tendsto (fun j ↦ ∫⁻ x, F j x ∂σ₀) atTop (𝓝 (∫⁻ x, f x ∂σ₀)) := by
    refine lintegral_tendsto_of_tendsto_of_antitone
      (fun j ↦ (hF_lip j).continuous.measurable.coe_nnreal_ennreal.aemeasurable)
      (ae_of_all _ fun x i j hij ↦ ENNReal.coe_le_coe.2 (hF_anti hij x)) ?_
      (ae_of_all _ hF_lim)
    refine ne_top_of_le_ne_top (b := ∫⁻ _, (B : ℝ≥0∞) ∂σ₀) ?_
      (lintegral_mono fun x ↦ ENNReal.coe_le_coe.2 (hF_B 0 x))
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  refine ge_of_tendsto' hlim fun j ↦ ?_
  refine le_trans ?_ (h (F j) ⟨_, hF_lip j⟩ ⟨B, hF_B j⟩)
  exact limsup_le_limsup (Eventually.of_forall fun k ↦
    lintegral_mono fun x ↦ ENNReal.coe_le_coe.2 (hf_le j x))

/-- If `limsup ∫ f ∂σ_i ≤ ∫ f ∂σ₀` for every Lipschitz `f` with values in `[0, 1]` and `σ₀` is
finite, then `limsup σ_i C ≤ σ₀ C` for every closed set `C`. -/
theorem limsup_measure_le_of_isClosed [PseudoMetricSpace X] [OpensMeasurableSpace X]
    [IsFiniteMeasure σ₀]
    (h : ∀ f : X → ℝ≥0, (∃ L, LipschitzWith L f) → (∀ x, f x ≤ 1) →
      limsup (fun i ↦ ∫⁻ x, f x ∂σ i) l ≤ ∫⁻ x, f x ∂σ₀)
    {C : Set X} (hC : IsClosed C) : limsup (fun i ↦ σ i C) l ≤ σ₀ C := by
  let δ : ℕ → ℝ := fun j ↦ 1 / (j + 1)
  have hδ : ∀ j, 0 < δ j := fun j ↦ Nat.one_div_pos_of_nat
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F : ℕ → X → ℝ≥0 := fun j ↦ thickenedIndicator (hδ j) C
  have hFc : ∀ j, Continuous (F j) := fun j ↦ (thickenedIndicator (hδ j) C).continuous
  have hF1 : ∀ j x, F j x ≤ 1 := fun j x ↦ thickenedIndicator_le_one (hδ j) C x
  have hbound : ∀ j, limsup (fun i ↦ σ i C) l ≤ ∫⁻ x, F j x ∂σ₀ := fun j ↦ by
    refine le_trans ?_ (h (F j) ⟨_, lipschitzWith_thickenedIndicator (hδ j) C⟩ (hF1 j))
    refine limsup_le_limsup (Eventually.of_forall fun k ↦ ?_)
    change σ k C ≤ ∫⁻ x, F j x ∂σ k
    rw [← lintegral_indicator_one hC.measurableSet]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ C
    · have h1 : F j x = 1 := thickenedIndicator_one (hδ j) C hx
      simp [hx, h1]
    · simp [hx]
  have hlim : Tendsto (fun j ↦ ∫⁻ x, F j x ∂σ₀) atTop (𝓝 (σ₀ C)) := by
    rw [← lintegral_indicator_one hC.measurableSet]
    refine lintegral_tendsto_of_tendsto_of_antitone
      (fun j ↦ (hFc j).measurable.coe_nnreal_ennreal.aemeasurable)
      (ae_of_all _ fun x i j hij ↦ ENNReal.coe_le_coe.2
        (thickenedIndicator_mono (hδ j) (hδ i) (Nat.one_div_le_one_div hij) C x)) ?_
      (ae_of_all _ fun x ↦ ?_)
    · refine ne_top_of_le_ne_top (b := ∫⁻ _, 1 ∂σ₀) ?_
        (lintegral_mono fun x ↦ ENNReal.coe_le_one_iff.2 (hF1 0 x))
      simp [measure_ne_top]
    · have hT : Tendsto (fun j ↦ F j x) atTop (𝓝 ((closure C).indicator (fun _ ↦ 1) x)) :=
        tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure hδ hδ0 C) x
      have := ENNReal.tendsto_coe.2 hT
      rw [hC.closure_eq] at this
      convert this using 2
      by_cases hx : x ∈ C <;> simp [hx]
  exact ge_of_tendsto' hlim hbound

/-- For probability measures on a proper metric space, `∫ f ∂μ ≤ liminf ∫ f ∂μ_i` for every
nonnegative Lipschitz `f` with compact support implies that `μ_i → μ` weakly, along a countably
generated filter. -/
theorem tendsto_probabilityMeasure_of_lipschitz_le_liminf [PseudoMetricSpace X] [BorelSpace X]
    [ProperSpace X] [l.IsCountablyGenerated] {μs : ι → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X}
    (h : ∀ f : X → ℝ≥0, (∃ L, LipschitzWith L f) → HasCompactSupport f →
      ∫⁻ x, f x ∂(μ : Measure X) ≤ liminf (fun i ↦ ∫⁻ x, f x ∂(μs i : Measure X)) l) :
    Tendsto μs l (𝓝 μ) :=
  tendsto_of_forall_isOpen_le_liminf' fun _ hU ↦
    measure_le_liminf_of_isOpen
      (fun _ hf _ ↦ lintegral_le_liminf_of_lipschitz h hf.choose_spec.continuous) hU

end AnalysisToolkit
