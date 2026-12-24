/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Probability.Determinantal.LinearStatistic
public import TauCeti.Probability.Determinantal.Correlation
public import AnalysisToolkit.Determinantal.ProjectionKernel

/-!
# The determinantal process of a projection kernel with finite trace

For a projection kernel `K` of trace `n` on a σ-finite measure space, `dppMeasure μ K n` is the law
of the random vector `(x₁, …, xₙ)` with density `det (K(xᵢ, xⱼ)) / n!` with respect to `μⁿ`.

## Main definitions

* `AnalysisToolkit.dppMeasure μ K n`.
* `AnalysisToolkit.intensityTwo K`: `ρ₂(x, y) = K(x, x) K(y, y) - |K(x, y)|²`.

## Main results

* `dppMeasure_finiteRankKernel`: the bridge to `TauCeti.determinantalEnsemble`.
* `isProbabilityMeasure_dppMeasure`, `ae_injective_dppMeasure`: a simple process of `n` points.
* `isDeterminantal_dppMeasure`: it is a `TauCeti.IsDeterminantal` point process with kernel `K`.
* `lintegral_prod_card_dppMeasure`: the joint intensities are `det (K(xᵢ, xⱼ))`.
* `lintegral_sum_embedding_dppMeasure`, `integral_sum_embedding_dppMeasure`,
  `lintegral_sum_pairs_dppMeasure`, `integral_sum_pairs_dppMeasure`: correlation identities.

The theory of finite determinantal ensembles is Tau Ceti's; the results here are its transport
from orthonormal families to projection kernels.

**Provenance.** `PeriodicRiesz/Dpp/Process.lean` of MR3742810 and
`HarmonicEnsemble/Dpp/Intensities.lean` of MR3550366 (same author, Apache-2.0); the latter is now
on a general measure space.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TauCeti
open scoped ENNReal

namespace AnalysisToolkit

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n k : ℕ} {K : X → X → ℂ}

/-- The determinantal process with `n` points of the kernel `K` with respect to `μ`: the law of the
random vector `(x₁, …, xₙ)` with density `det (K(xᵢ, xⱼ)) / n!` with respect to `μⁿ`. It is a
probability measure if `K` is a projection kernel of trace `n`. -/
def dppMeasure (μ : Measure X) (K : X → X → ℂ) (n : ℕ) : Measure (Fin n → X) :=
  (Measure.pi fun _ ↦ μ).withDensity fun x ↦
    ENNReal.ofReal ((Matrix.of fun i j ↦ K (x i) (x j)).det.re / n.factorial)

/-- The second joint intensity `ρ₂(x, y) = K(x, x) K(y, y) - |K(x, y)|²`. -/
def intensityTwo (K : X → X → ℂ) (p : X × X) : ℝ :=
  (K p.1 p.1).re * (K p.2 p.2).re - ‖K p.1 p.2‖ ^ 2

/-- **The bridge to Tau Ceti**: the process of the Gram kernel of `φ₁, …, φₙ` is the labelled
determinantal ensemble of the `φᵢ`. No orthonormality is needed. -/
theorem dppMeasure_finiteRankKernel (μ : Measure X) (φ : Fin n → X → ℂ) :
    dppMeasure μ (finiteRankKernel φ) n = determinantalEnsemble μ φ := by
  rw [determinantalEnsemble_def, dppMeasure]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  simp only [determinantalDensity_eq_re_det_finiteRankKernel_div_factorial, Fintype.card_fin,
    RCLike.re_to_complex]

/-! ### The second joint intensity -/

/-- The second joint intensity of a projection kernel is measurable. -/
theorem measurable_intensityTwo (hK : IsProjectionKernel μ K) : Measurable (intensityTwo K) := by
  have h : Measurable fun p : X × X ↦ K p.1 p.2 := hK.measurable
  exact ((hK.measurable_re_apply_self.comp measurable_fst).mul
    (hK.measurable_re_apply_self.comp measurable_snd)).sub (h.norm.pow_const 2)

/-- The second joint intensity of a projection kernel is nonnegative. -/
theorem intensityTwo_nonneg (hK : IsProjectionKernel μ K) (p : X × X) : 0 ≤ intensityTwo K p :=
  sub_nonneg.2 (hK.norm_sq_le p.1 p.2)

/-- The second joint intensity of a projection kernel vanishes on the diagonal. -/
theorem intensityTwo_self (hK : IsProjectionKernel μ K) (x : X) : intensityTwo K (x, x) = 0 := by
  have h : ‖K x x‖ = (K x x).re := by
    conv_lhs => rw [← hK.ofReal_re_apply_self x]
    rw [Complex.norm_real, Real.norm_of_nonneg (hK.re_apply_self_nonneg x)]
  simp [intensityTwo, h, sq]

/-- The second joint intensity of a projection kernel of finite trace is integrable. -/
theorem integrable_intensityTwo [SFinite μ] (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) :
    Integrable (intensityTwo K) (μ.prod μ) :=
  have hd : Integrable (fun x ↦ (K x x).re) μ := hn.1.re
  (hd.mul_prod hd).sub (hK.integrable_norm_sq hn)

/-! ### The process -/

variable [SigmaFinite μ]

/-- The process of a projection kernel of trace `n` is a probability measure. -/
theorem isProbabilityMeasure_dppMeasure (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) :
    IsProbabilityMeasure (dppMeasure μ K n) := by
  obtain ⟨φ, -, hφ, ho, rfl⟩ := hK.exists_finiteRankKernel hn
  rw [dppMeasure_finiteRankKernel]
  exact isProbabilityMeasure_determinantalEnsemble hφ ho

/-- Almost surely the `n` points of the process are different. -/
theorem ae_injective_dppMeasure (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) :
    ∀ᵐ x ∂dppMeasure μ K n, Function.Injective x := by
  obtain ⟨φ, -, hφ, -, rfl⟩ := hK.exists_finiteRankKernel hn
  rw [dppMeasure_finiteRankKernel]
  exact ae_injective_determinantalEnsemble fun i ↦ (hφ i).aemeasurable

/-- The process does not depend on the labelling of the points. -/
theorem measurePreserving_comp_perm_dppMeasure (hK : IsProjectionKernel μ K)
    (hn : HasTrace μ K n) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → X ↦ x ∘ σ) (dppMeasure μ K n) (dppMeasure μ K n) := by
  obtain ⟨φ, -, -, -, rfl⟩ := hK.exists_finiteRankKernel hn
  rw [dppMeasure_finiteRankKernel]
  exact measurePreserving_comp_perm_determinantalEnsemble μ φ σ

/-- The point measure `∑ δ_{xᵢ}` of the process is a determinantal point process with kernel `K` in
the sense of `TauCeti.IsDeterminantal`. -/
theorem isDeterminantal_dppMeasure [TopologicalSpace X] (hK : IsProjectionKernel μ K)
    (hn : HasTrace μ K n) :
    IsDeterminantal (dppMeasure μ K n) PointMeasure.ofTuple K μ := by
  obtain ⟨φ, hm, hφ, ho, rfl⟩ := hK.exists_finiteRankKernel hn
  rw [dppMeasure_finiteRankKernel]
  exact isDeterminantal_determinantalEnsemble hm hφ ho

/-! ### Correlation identities -/

/-- The expected sum of `f(x_{a₁}, …, x_{aₖ})` over the injective choices `a` of `k` labels is the
integral of `f` against the kernel determinant `det (K(yᵢ, yⱼ))`, for `f ≥ 0`. -/
theorem lintegral_sum_embedding_dppMeasure (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n)
    {f : (Fin k → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∑ a : Fin k ↪ Fin n, f (x ∘ a) ∂dppMeasure μ K n =
      ∫⁻ y, f y * ENNReal.ofReal (Matrix.of fun i j ↦ K (y i) (y j)).det.re
        ∂Measure.pi fun _ ↦ μ := by
  obtain ⟨φ, -, hφ, ho, rfl⟩ := hK.exists_finiteRankKernel hn
  rw [dppMeasure_finiteRankKernel]
  exact lintegral_sum_embedding_comp_determinantalEnsemble hφ ho hf

/-- The correlation identity of `lintegral_sum_embedding_dppMeasure` for functions with values in a
normed space that are integrable against the kernel determinant. -/
theorem integral_sum_embedding_dppMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) {f : (Fin k → X) → G}
    (hf : Integrable (fun y ↦ (Matrix.of fun i j ↦ K (y i) (y j)).det.re • f y)
      (Measure.pi fun _ ↦ μ)) :
    Integrable (fun x ↦ ∑ a : Fin k ↪ Fin n, f (x ∘ a)) (dppMeasure μ K n) ∧
      ∫ x, ∑ a : Fin k ↪ Fin n, f (x ∘ a) ∂dppMeasure μ K n =
        ∫ y, (Matrix.of fun i j ↦ K (y i) (y j)).det.re • f y ∂Measure.pi fun _ ↦ μ := by
  obtain ⟨φ, -, hφ, ho, rfl⟩ := hK.exists_finiteRankKernel hn
  rw [dppMeasure_finiteRankKernel]
  exact ⟨integrable_finsetSum _ fun a _ ↦ integrable_comp_determinantalEnsemble hφ ho hf a,
    integral_sum_embedding_comp_determinantalEnsemble hφ ho hf⟩

/-- The joint intensities of the process are `ρₖ = det (K(xᵢ, xⱼ))`: for pairwise disjoint sets
`D₁, …, Dₖ`, `𝔼[N(D₁) ⋯ N(Dₖ)] = ∫_{D₁ × ⋯ × Dₖ} det (K(xᵢ, xⱼ)) dμᵏ`, where `N(D)` is the number
of points in `D`. -/
theorem lintegral_prod_card_dppMeasure (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n)
    {D : Fin k → Set X} (hD : ∀ i, MeasurableSet (D i))
    (hdisj : Pairwise fun i j ↦ Disjoint (D i) (D j)) :
    ∫⁻ x, ∏ i, (Nat.card {j // x j ∈ D i} : ℝ≥0∞) ∂dppMeasure μ K n =
      ∫⁻ y in univ.pi D, ENNReal.ofReal (Matrix.of fun i j ↦ K (y i) (y j)).det.re
        ∂Measure.pi fun _ ↦ μ := by
  classical
  set f : (Fin k → X) → ℝ≥0∞ := (univ.pi D).indicator 1 with hf_def
  have hf : Measurable f := measurable_one.indicator (.univ_pi hD)
  have hcount (x : Fin n → X) :
      ∏ i, (Nat.card {j // x j ∈ D i} : ℝ≥0∞) = ∑ a : Fin k ↪ Fin n, f (x ∘ a) := by
    have h1 (i : Fin k) :
        (Nat.card {j // x j ∈ D i} : ℝ≥0∞) = ∑ j, (D i).indicator 1 (x j) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.natCast_card_filter]
      simp only [indicator_apply, Pi.one_apply]
    have h2 (a : Fin k → Fin n) : ∏ i, (D i).indicator (1 : X → ℝ≥0∞) (x (a i)) = f (x ∘ a) := by
      by_cases h : x ∘ a ∈ univ.pi D
      · rw [hf_def, indicator_of_mem h]
        exact Finset.prod_eq_one fun i _ ↦ by
          rw [indicator_of_mem (show x (a i) ∈ D i from h i (mem_univ i)), Pi.one_apply]
      · rw [hf_def, indicator_of_notMem h]
        obtain ⟨i, hi⟩ : ∃ i, x (a i) ∉ D i := by simpa [mem_univ_pi] using h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
    have h3 (a : Fin k → Fin n) (ha : ¬ Function.Injective a) : f (x ∘ a) = 0 := by
      refine indicator_of_notMem (fun h ↦ ha fun i j hij ↦ ?_) _
      by_contra hne
      have hi : x (a i) ∈ D i := h i (mem_univ i)
      have hj : x (a j) ∈ D j := h j (mem_univ j)
      rw [← hij] at hj
      exact disjoint_left.1 (hdisj hne) hi hj
    simp_rw [h1]
    rw [Fintype.prod_sum]
    simp_rw [h2]
    rw [← Finset.sum_filter_of_ne (p := Function.Injective) fun a _ ha ↦
      not_imp_comm.1 (h3 a) ha]
    rw [Finset.sum_subtype (p := Function.Injective) _ (fun a ↦ by simp)]
    exact Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding _ _) _ _ fun _ ↦ rfl
  simp_rw [hcount]
  rw [lintegral_sum_embedding_dppMeasure hK hn hf, ← lintegral_indicator (.univ_pi hD)]
  refine lintegral_congr fun y ↦ ?_
  by_cases h : y ∈ univ.pi D
  · rw [hf_def, indicator_of_mem h, indicator_of_mem h, Pi.one_apply, one_mul]
  · rw [hf_def, indicator_of_notMem h, indicator_of_notMem h, zero_mul]

/-- The sum over the ordered pairs of different indices is the sum over `Fin 2 ↪ Fin n`. -/
private theorem sum_sum_ne_eq_sum_embedding {M : Type*} [AddCommMonoid M]
    (g : Fin n → Fin n → M) :
    ∑ i, ∑ j with j ≠ i, g i j = ∑ a : Fin 2 ↪ Fin n, g (a 0) (a 1) := by
  rw [Fintype.sum_equiv Function.Embedding.twoEmbeddingEquiv (fun a ↦ g (a 0) (a 1))
      (fun p ↦ g p.val.1 p.val.2) fun _ ↦ rfl,
    ← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2) (by simp)
      (fun p ↦ g p.1 p.2), Finset.sum_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Finset.sum_filter, ne_comm]

omit [SigmaFinite μ] in
private theorem re_det_fin_two (hK : IsProjectionKernel μ K) (y : Fin 2 → X) :
    (Matrix.of fun i j ↦ K (y i) (y j)).det.re = intensityTwo K (y 0, y 1) := by
  have h : K (y 0) (y 1) * K (y 1) (y 0) = (‖K (y 0) (y 1)‖ ^ 2 : ℝ) := by
    rw [← hK.conj_apply (y 0) (y 1), Complex.mul_conj']
    norm_cast
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, h]
  rw [← hK.ofReal_re_apply_self (y 0), ← hK.ofReal_re_apply_self (y 1)]
  simp [intensityTwo, -Complex.ofReal_pow]

/-- For a measurable `f ≥ 0`, `𝔼 ∑_{i ≠ j} f(xᵢ, xⱼ) = ∬ ρ₂(x, y) f(x, y) dμ(x) dμ(y)`. -/
theorem lintegral_sum_pairs_dppMeasure (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n)
    {f : X × X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∑ i, ∑ j with j ≠ i, f (x i, x j) ∂dppMeasure μ K n =
      ∫⁻ p, ENNReal.ofReal (intensityTwo K p) * f p ∂μ.prod μ := by
  have hg : Measurable fun y : Fin 2 → X ↦ f (y 0, y 1) :=
    hf.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  simp_rw [sum_sum_ne_eq_sum_embedding]
  refine (lintegral_sum_embedding_dppMeasure hK hn hg).trans ?_
  rw [← (measurePreserving_piFinTwo fun _ : Fin 2 ↦ μ).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun y ↦ ?_
  rw [re_det_fin_two hK, mul_comm]
  rfl

/-- `𝔼 ∑_{i ≠ j} f(xᵢ, xⱼ) = ∬ ρ₂(x, y) f(x, y) dμ(x) dμ(y)` if `ρ₂ f` is integrable. -/
theorem integral_sum_pairs_dppMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hK : IsProjectionKernel μ K) (hn : HasTrace μ K n) {f : X × X → G}
    (hf : Integrable (fun p ↦ intensityTwo K p • f p) (μ.prod μ)) :
    Integrable (fun x ↦ ∑ i, ∑ j with j ≠ i, f (x i, x j)) (dppMeasure μ K n) ∧
      ∫ x, ∑ i, ∑ j with j ≠ i, f (x i, x j) ∂dppMeasure μ K n =
        ∫ p, intensityTwo K p • f p ∂μ.prod μ := by
  have hmp := measurePreserving_piFinTwo fun _ : Fin 2 ↦ μ
  have hF : Integrable (fun y : Fin 2 → X ↦
      (Matrix.of fun i j ↦ K (y i) (y j)).det.re • f (y 0, y 1)) (Measure.pi fun _ ↦ μ) := by
    refine ((hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf).congr
      (.of_forall fun y ↦ ?_)
    simp only [re_det_fin_two hK]
    rfl
  obtain ⟨h1, h2⟩ := integral_sum_embedding_dppMeasure hK hn
    (f := fun y : Fin 2 → X ↦ f (y 0, y 1)) hF
  simp_rw [sum_sum_ne_eq_sum_embedding]
  refine ⟨h1, h2.trans ?_⟩
  rw [← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [re_det_fin_two hK]
  rfl

end AnalysisToolkit
