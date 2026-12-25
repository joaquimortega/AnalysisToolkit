/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Torus.Basic
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous

/-!
# Fourier coefficients on the torus

The Haar measure of the torus `ι → Circle`, `ι` countable: orthogonality of the monomials,
Parseval's formula for trigonometric polynomials, uniqueness of the Fourier coefficients of an
integrable function, images of the measure, and the Hardy space as a subspace of `L^p`.

## Main results

* `AnalysisToolkit.Torus.integral_mono_haarT`, `AnalysisToolkit.Torus.coeff_trigPoly`,
  `AnalysisToolkit.Torus.integral_norm_sq_trigPoly`: orthogonality.
* `AnalysisToolkit.Torus.ae_eq_of_coeff_eq`: an integrable function is determined by its Fourier
  coefficients.
* `AnalysisToolkit.Torus.ext_of_integral_mono`, `AnalysisToolkit.Torus.eq_haarT_of_integral_mono`:
  a finite measure is determined by its Fourier coefficients, and the Haar measure is the only
  probability measure whose nontrivial Fourier coefficients vanish.
* `AnalysisToolkit.Torus.haarT_eq_infinitePi`: the Haar measure is the product of those of the
  circles.
* `AnalysisToolkit.Torus.measurePreserving_monoMap`: monomials whose frequencies are linearly
  independent over `ℤ` are independent uniformly distributed variables.
* `AnalysisToolkit.Torus.coeff_translate`: Fourier coefficients of a translate.
* `AnalysisToolkit.Torus.measurePreserving_toCircle`: the map `AddCircle T → Circle` preserves the
  Haar probability measures.
* `AnalysisToolkit.Torus.mem_hardySubmodule_iff`, `AnalysisToolkit.Torus.isClosed_hardySubmodule`:
  the Hardy space as a closed subspace of `L^p`.

**Provenance.** Formalization of MR4608510, `HilbertPoints/Torus/{Basic,Average}.lean`, copied there
from MR4386412, `IdempotentHardy/{Torus,Average}.lean`, same author. Changed here: orthogonality on
the circle is stated with `haarC`; uniqueness is stated for two finite measures; the Haar measure
as an infinite product, `coeff_mono`, `coeff_add`, `coeff_const_smul`, and the lemmas on the Hardy
spaces after `hardySubmodule`, are new.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace AnalysisToolkit.Torus

variable {ι κ : Type*}

/-- `haarC` has total mass one. -/
instance isProbabilityMeasure_haarC : IsProbabilityMeasure haarC :=
  ⟨by
    rw [haarC, ← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self⟩

/-- `haarC` is a Haar measure. -/
instance isHaarMeasure_haarC : haarC.IsHaarMeasure := by
  unfold haarC
  infer_instance

variable [Countable ι]

/-- `haarT` has total mass one. -/
instance isProbabilityMeasure_haarT : IsProbabilityMeasure (haarT ι) := ⟨by
  rw [haarT, ← TopologicalSpace.PositiveCompacts.coe_top]
  exact Measure.haarMeasure_self⟩

/-- `haarT` is a Haar measure. -/
instance isHaarMeasure_haarT : (haarT ι).IsHaarMeasure := by
  unfold haarT
  infer_instance

/-- For finitely many variables the Haar measure of the torus is the product measure. -/
theorem haarT_eq_pi (ι : Type*) [Fintype ι] :
    haarT ι = Measure.pi fun _ ↦ haarC := by
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- The Haar measure of the torus is the product of the Haar measures of the circles, also for
infinitely many variables. -/
theorem haarT_eq_infinitePi (ι : Type*) [Countable ι] :
    haarT ι = Measure.infinitePi fun _ ↦ haarC := by
  have : (Measure.infinitePi fun _ : ι ↦ haarC).IsMulLeftInvariant := ⟨fun g ↦ by
    simp_rw [Pi.mul_def]
    rw [Measure.infinitePi_map_pi _ fun i ↦ measurable_const_mul (g i)]
    simp_rw [map_mul_left_eq_self]⟩
  rw [Measure.haarMeasure_unique (Measure.infinitePi fun _ : ι ↦ haarC)
    (⊤ : TopologicalSpace.PositiveCompacts (ι → Circle)),
    TopologicalSpace.PositiveCompacts.coe_top, measure_univ, one_smul, haarT]

/-- `AddCircle.toCircle` maps the normalized Haar measure to the normalized Haar measure. -/
theorem measurePreserving_toCircle (T : ℝ) [Fact (0 < T)] :
    MeasurePreserving (AddCircle.toCircle : AddCircle T → Circle) AddCircle.haarAddCircle
      haarC := by
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  have hc : Continuous (AddCircle.toCircle : AddCircle T → Circle) := AddCircle.continuous_toCircle
  refine ⟨hc.measurable, ?_⟩
  have : IsProbabilityMeasure (Measure.map (AddCircle.toCircle : AddCircle T → Circle)
      AddCircle.haarAddCircle) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have : (Measure.map (AddCircle.toCircle : AddCircle T → Circle)
      AddCircle.haarAddCircle).IsMulLeftInvariant := by
    refine ⟨fun a ↦ ?_⟩
    obtain ⟨b, hb⟩ := (AddCircle.homeomorphCircle hT).surjective a
    rw [AddCircle.homeomorphCircle_apply] at hb
    rw [Measure.map_map (measurable_const_mul a) hc.measurable]
    have h : (a * ·) ∘ (AddCircle.toCircle : AddCircle T → Circle) =
        AddCircle.toCircle ∘ (b + ·) := by
      funext x
      simp [← hb, AddCircle.toCircle_add]
    rw [h, ← Measure.map_map hc.measurable (measurable_const_add b), map_add_left_eq_self]
  rw [haarC, Measure.haarMeasure_unique (Measure.map _ _)
    (⊤ : TopologicalSpace.PositiveCompacts Circle), TopologicalSpace.PositiveCompacts.coe_top,
    measure_univ, one_smul]

/-- Rotating one variable of a random point of the torus by an independent random point of the
circle preserves the Haar measure. -/
theorem measurePreserving_mul_mulSingle [DecidableEq ι] (j : ι) :
    MeasurePreserving (fun p : (ι → Circle) × Circle ↦ p.1 * Pi.mulSingle j p.2)
      ((haarT ι).prod haarC) (haarT ι) := by
  have h1 : MeasurePreserving (fun p : Circle × (ι → Circle) ↦ (p.1, p.2 * Pi.mulSingle j p.1))
      (haarC.prod (haarT ι)) (haarC.prod (haarT ι)) :=
    (MeasurePreserving.id _).skew_product (g := fun w z ↦ z * Pi.mulSingle j w)
      (measurable_snd.mul ((continuous_mulSingle j).measurable.comp measurable_fst))
      (.of_forall fun w ↦ map_mul_right_eq_self (haarT ι) _)
  exact (measurePreserving_snd.comp h1).comp Measure.measurePreserving_swap

/-- A continuous function on the torus is in every `L^p`. -/
theorem memLp_of_continuous_haarT {E : Type*} [NormedAddCommGroup E] {g : (ι → Circle) → E}
    (hg : Continuous g) (p : ℝ≥0∞) : MemLp g p (haarT ι) :=
  hg.memLp_of_hasCompactSupport (.of_compactSpace _)

/-- A continuous function on the torus is integrable. -/
theorem integrable_of_continuous_haarT {E : Type*} [NormedAddCommGroup E] {g : (ι → Circle) → E}
    (hg : Continuous g) : Integrable g (haarT ι) :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The integral over the torus is the integral of the averages over one variable. -/
theorem integral_eq_integral_integral_mulSingle [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : (ι → Circle) → E} (hF : Integrable F (haarT ι)) (j : ι) :
    ∫ z, F z ∂haarT ι = ∫ z, ∫ u, F (z * Pi.mulSingle j u) ∂haarC ∂haarT ι := by
  have hmp := measurePreserving_mul_mulSingle (ι := ι) j
  have h := integral_map (μ := (haarT ι).prod haarC) hmp.measurable.aemeasurable (f := F)
    (by rw [hmp.map_eq]; exact hF.aestronglyMeasurable)
  rw [hmp.map_eq] at h
  rw [h]
  exact integral_prod _ (hmp.integrable_comp_of_integrable hF)

/-- `w^k = -1` for `w = e^{iπ/k}`, `k ≠ 0`. -/
private theorem coe_exp_pi_div_zpow {k : ℤ} (hk : k ≠ 0) :
    (Circle.exp (Real.pi / k) : ℂ) ^ k = -1 := by
  rw [Circle.coe_exp, ← Complex.exp_intCast_mul, ← Complex.exp_pi_mul_I]
  have : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
  congr 1
  push_cast
  field_simp

/-- The integral of `w ^ n` over the circle, `n ∈ ℤ`, is `1` if `n = 0` and `0` otherwise. -/
theorem integral_coe_zpow_haarC (n : ℤ) :
    ∫ w : Circle, (w : ℂ) ^ n ∂haarC = if n = 0 then 1 else 0 := by
  unfold haarC
  have : IsProbabilityMeasure
      (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)) :=
    ⟨Measure.haarMeasure_self⟩
  split_ifs with hn
  · simp [hn]
  · refine integral_eq_zero_of_mul_left_eq_neg (g := Circle.exp (Real.pi / n)) fun w ↦ ?_
    rw [Circle.coe_mul, mul_zpow, coe_exp_pi_div_zpow hn, neg_one_mul]

/-- **Orthogonality of the monomials**: the integral of `z^α` over the torus is `1` if `α = 0` and
`0` otherwise. -/
theorem integral_mono_haarT (α : ι →₀ ℤ) [Decidable (α = 0)] :
    ∫ z, mono α z ∂haarT ι = if α = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h, mono_zero]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 h
  rw [Finsupp.zero_apply] at hi
  classical
  refine integral_eq_zero_of_mul_left_eq_neg
    (g := Pi.mulSingle i (Circle.exp (Real.pi / α i))) fun z ↦ ?_
  rw [mono_apply_mul, mono_mulSingle, coe_exp_pi_div_zpow hi, neg_one_mul]

/-- The Fourier coefficients of a trigonometric polynomial are its coefficients. -/
theorem coeff_trigPoly (c : (ι →₀ ℤ) →₀ ℂ) : coeff (trigPoly c) = c := by
  classical
  funext β
  have hint (α : ι →₀ ℤ) : Integrable (fun z ↦ c α * mono (α - β) z) (haarT ι) :=
    (integrable_of_continuous_haarT (continuous_mono _)).const_mul _
  have h (z : ι → Circle) :
      trigPoly c z * conj (mono β z) = ∑ α ∈ c.support, c α * mono (α - β) z := by
    rw [trigPoly, Finsupp.sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [mono_sub, mul_assoc]
  simp_rw [coeff, h]
  rw [integral_finsetSum _ fun α _ ↦ hint α]
  simp_rw [integral_const_mul, integral_mono_haarT, sub_eq_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hβ
  · rfl
  · exact (Finsupp.notMem_support_iff.1 hβ).symm

/-- The Fourier coefficient of the monomial `z^α` at `β` is `1` if `α = β` and `0` otherwise. -/
theorem coeff_mono (α β : ι →₀ ℤ) [Decidable (α = β)] :
    coeff (mono α) β = if α = β then 1 else 0 := by
  classical
  simp_rw [coeff, ← mono_sub]
  rw [integral_mono_haarT]
  simp only [sub_eq_zero]

/-- **Parseval's formula**: the integral of `‖∑ c_α z^α‖ ^ 2` over the torus is `∑ ‖c_α‖ ^ 2`. -/
theorem integral_norm_sq_trigPoly (c : (ι →₀ ℤ) →₀ ℂ) :
    ∫ z, ‖trigPoly c z‖ ^ 2 ∂haarT ι = ∑ α ∈ c.support, ‖c α‖ ^ 2 := by
  have hint (α : ι →₀ ℤ) :
      Integrable (fun z ↦ trigPoly c z * conj (c α * mono α z)) (haarT ι) :=
    integrable_of_continuous_haarT ((continuous_trigPoly c).mul (Complex.continuous_conj.comp
      (continuous_const.mul (continuous_mono α))))
  have h (z : ι → Circle) : ((‖trigPoly c z‖ ^ 2 : ℝ) : ℂ)
      = ∑ α ∈ c.support, trigPoly c z * conj (c α * mono α z) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Finset.mul_sum, ← map_sum]
    rfl
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [h]
  rw [integral_finsetSum _ fun α _ ↦ hint α, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have h' (z : ι → Circle) : trigPoly c z * conj (c α * mono α z)
      = conj (c α) * (trigPoly c z * conj (mono α z)) := by
    rw [map_mul]; ring
  simp_rw [h', integral_const_mul]
  rw [← coeff, coeff_trigPoly, Complex.conj_mul', Complex.ofReal_pow]

/-- Functions that agree a.e. have the same Fourier coefficients. -/
theorem coeff_congr {f g : (ι → Circle) → ℂ} (h : f =ᵐ[haarT ι] g) : coeff f = coeff g := by
  funext α
  exact integral_congr_ae (h.mono fun z hz ↦ by simp only [hz])

/-- The integrand of a Fourier coefficient of an integrable function is integrable. -/
theorem integrable_mul_conj_mono {f : (ι → Circle) → ℂ} (hf : Integrable f (haarT ι))
    (α : ι →₀ ℤ) : Integrable (fun z ↦ f z * conj (mono α z)) (haarT ι) :=
  hf.mul_bdd (c := 1)
    (Complex.continuous_conj.comp (continuous_mono α)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by rw [RCLike.norm_conj, norm_mono])

/-- The Fourier coefficients of the sum of two integrable functions are the sums of their Fourier
coefficients. -/
theorem coeff_add {f g : (ι → Circle) → ℂ} (hf : Integrable f (haarT ι))
    (hg : Integrable g (haarT ι)) : coeff (f + g) = coeff f + coeff g := by
  funext α
  simp only [coeff, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_conj_mono hf α) (integrable_mul_conj_mono hg α)

/-- The Fourier coefficients of `c • f` are `c` times those of `f`. -/
theorem coeff_const_smul (c : ℂ) (f : (ι → Circle) → ℂ) : coeff (c • f) = c • coeff f := by
  funext α
  simp only [coeff, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- The Fourier coefficients of the difference of two integrable functions are the differences of
their Fourier coefficients. -/
theorem coeff_sub {f g : (ι → Circle) → ℂ} (hf : Integrable f (haarT ι))
    (hg : Integrable g (haarT ι)) : coeff (f - g) = coeff f - coeff g := by
  funext α
  simp only [coeff, Pi.sub_apply, sub_mul]
  exact integral_sub (integrable_mul_conj_mono hf α) (integrable_mul_conj_mono hg α)

/-- The Fourier coefficients are bounded by the `L^1` norm. If `f` is not integrable the left side
is `0` by convention, so the bound is trivial. -/
theorem norm_coeff_le (f : (ι → Circle) → ℂ) (α : ι →₀ ℤ) :
    ‖coeff f α‖ ≤ ∫ z, ‖f z‖ ∂haarT ι := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp [norm_mono]

/-- **Uniqueness of the Fourier coefficients of a measure**: two finite measures on the torus with
the same integrals of the monomials are equal. -/
theorem ext_of_integral_mono {μ ν : Measure (ι → Circle)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ α : ι →₀ ℤ, ∫ z, mono α z ∂μ = ∫ z, mono α z ∂ν) : μ = ν := by
  have hint (μ : Measure (ι → Circle)) [IsFiniteMeasure μ] {F : (ι → Circle) → ℂ}
      (hF : Continuous F) : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the two measures agree on trigonometric polynomials
  have hpoly (c : (ι →₀ ℤ) →₀ ℂ) : ∫ z, trigPoly c z ∂μ = ∫ z, trigPoly c z ∂ν := by
    simp only [trigPoly, Finsupp.sum]
    rw [integral_finsetSum, integral_finsetSum]
    · exact Finset.sum_congr rfl fun α _ ↦ by rw [integral_const_mul, integral_const_mul, h]
    all_goals exact fun α _ ↦ (hint _ (continuous_mono α)).const_mul _
  -- hence on continuous functions
  have hcont {F : (ι → Circle) → ℂ} (hF : Continuous F) : ∫ z, F z ∂μ = ∫ z, F z ∂ν := by
    have key (μ : Measure (ι → Circle)) [IsFiniteMeasure μ] {δ : ℝ} {c : (ι →₀ ℤ) →₀ ℂ}
        (hc : ∀ z, ‖F z - trigPoly c z‖ < δ) :
        dist (∫ z, F z ∂μ) (∫ z, trigPoly c z ∂μ) ≤ δ * μ.real univ := by
      rw [dist_eq_norm, ← integral_sub (hint μ hF) (hint μ (continuous_trigPoly c))]
      exact norm_integral_le_of_norm_le_const (ae_of_all _ fun z ↦ (hc z).le)
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    set M := μ.real univ + ν.real univ + 1
    have hM : 0 < M := by positivity
    obtain ⟨c, hc⟩ := exists_trigPoly_near hF (div_pos hε hM)
    have h1 := key μ hc
    have h2 := key ν hc
    rw [hpoly] at h1
    have h3 := dist_triangle_right (∫ z, F z ∂μ) (∫ z, F z ∂ν) (∫ z, trigPoly c z ∂ν)
    have h4 : ε / M * μ.real univ + ε / M * ν.real univ ≤ ε := by
      rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ hM]
      exact mul_le_mul_of_nonneg_left (by simp [M]) hε.le
    linarith
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F ↦ ?_
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact hcont (Complex.continuous_ofReal.comp F.continuous)

/-- A probability measure whose nontrivial Fourier coefficients vanish is the Haar measure. -/
theorem eq_haarT_of_integral_mono {ν : Measure (ι → Circle)} [IsProbabilityMeasure ν]
    (h : ∀ α : ι →₀ ℤ, α ≠ 0 → ∫ z, mono α z ∂ν = 0) : ν = haarT ι := by
  classical
  refine ext_of_integral_mono fun α ↦ ?_
  rw [integral_mono_haarT]
  split_ifs with hα
  · simp [hα, mono_zero]
  · exact h α hα

/-- **Uniqueness of the Fourier coefficients**: two integrable functions on the torus with the same
Fourier coefficients are equal almost everywhere. -/
theorem ae_eq_of_coeff_eq {f g : (ι → Circle) → ℂ} (hf : Integrable f (haarT ι))
    (hg : Integrable g (haarT ι)) (h : coeff f = coeff g) : f =ᵐ[haarT ι] g := by
  have hh : Integrable (f - g) (haarT ι) := hf.sub hg
  have h0 : coeff (f - g) = 0 := by rw [coeff_sub hf hg, h, sub_self]
  suffices f - g =ᵐ[haarT ι] 0 from this.mono fun z hz ↦ sub_eq_zero.1 hz
  generalize f - g = u at hh h0
  let M : (ι →₀ ℤ) → C(ι → Circle, ℂ) := fun α ↦ ⟨mono α, continuous_mono α⟩
  have hM : (Submodule.span ℂ (range M)).topologicalClosure = ⊤ := by
    refine Submodule.dense_iff_topologicalClosure_eq_top.1 fun F ↦
      Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨c, hc⟩ := exists_trigPoly_near F.continuous hε
    refine ⟨∑ α ∈ c.support, c α • M α, Submodule.sum_mem _ fun α _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self α)), ?_⟩
    refine (ContinuousMap.dist_lt_iff hε).2 fun z ↦ ?_
    simpa [dist_eq_norm, M, trigPoly, Finsupp.sum] using hc z
  refine hh.ae_eq_zero_of_forall_integral_smul_eq_zero fun φ ↦ ?_
  have key := hh.integral_smul_eq_zero_of_span_closure_eq_top (𝕜 := ℂ) hM ?_
    ⟨fun z ↦ (φ z : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
  · simpa only [ContinuousMap.coe_mk, Complex.coe_smul] using key
  rintro _ ⟨α, rfl⟩
  have := congrFun h0 (-α)
  simpa only [M, ContinuousMap.coe_mk, coeff, mono_neg, Complex.conj_conj, Pi.zero_apply,
    smul_eq_mul, mul_comm] using this

/-- If the frequencies `a_k` are linearly independent over `ℤ`, the monomials `z^{a_k}` are
independent variables with uniform distribution: the map `z ↦ (z^{a_k})_k` carries the Haar measure
to the Haar measure, which is the product of those of the circles (`haarT_eq_infinitePi`). -/
theorem measurePreserving_monoMap [Countable κ] {a : κ → ι →₀ ℤ} (ha : LinearIndependent ℤ a) :
    MeasurePreserving (monoMap a) (haarT ι) (haarT κ) := by
  classical
  have hm := (continuous_monoMap a).measurable
  refine ⟨hm, ?_⟩
  have : IsProbabilityMeasure ((haarT ι).map (monoMap a)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine eq_haarT_of_integral_mono fun α hα ↦ ?_
  rw [integral_map hm.aemeasurable (continuous_mono α).aestronglyMeasurable]
  simp_rw [mono_monoMap]
  rw [integral_mono_haarT, ite_eq_right]
  intro h
  exact hα (linearIndependent_iff.1 ha α (by rw [Finsupp.linearCombination_apply]; exact h))

/-- The Fourier coefficient at `α` of the translate `z ↦ f (w z)` is `w^α` times that of `f`. -/
theorem coeff_translate (w : ι → Circle) (f : (ι → Circle) → ℂ) (α : ι →₀ ℤ) :
    coeff (fun z ↦ f (w * z)) α = mono α w * coeff f α := by
  have h : coeff f α = conj (mono α w) * coeff (fun z ↦ f (w * z)) α := by
    rw [coeff, ← integral_mul_left_eq_self _ w, coeff, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [mono_apply_mul, map_mul]
    ring
  rw [h, ← mul_assoc, Complex.mul_conj', norm_mono]
  simp

variable {p : ℝ≥0∞}

/-- The Fourier coefficient of a sum in `L^p`, `p ≥ 1`, is the sum of the coefficients. -/
theorem coeff_Lp_add [Fact (1 ≤ p)] (f g : Lp ℂ p (haarT ι)) (α : ι →₀ ℤ) :
    coeff (f + g : Lp ℂ p (haarT ι)) α = coeff f α + coeff g α := by
  rw [coeff_congr (Lp.coeFn_add f g), coeff_add ((Lp.memLp f).integrable Fact.out)
    ((Lp.memLp g).integrable Fact.out), Pi.add_apply]

/-- The Fourier coefficient of `c • f`, `f ∈ L^p`, is `c` times that of `f`. -/
theorem coeff_Lp_smul (c : ℂ) (f : Lp ℂ p (haarT ι)) (α : ι →₀ ℤ) :
    coeff (c • f : Lp ℂ p (haarT ι)) α = c * coeff f α := by
  rw [coeff_congr (Lp.coeFn_smul c f), coeff_const_smul, Pi.smul_apply, smul_eq_mul]

/-- The Hardy space `H^p` of the torus, `p ≥ 1`, as a subspace of `L^p`. -/
@[expose] def hardySubmodule (ι : Type*) [Countable ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℂ (Lp ℂ p (haarT ι)) where
  carrier := {f | ∀ α ∉ cone ι, coeff f α = 0}
  add_mem' hf hg α hα := by rw [coeff_Lp_add, hf α hα, hg α hα, add_zero]
  zero_mem' α _ := by
    rw [← zero_smul ℂ (0 : Lp ℂ p (haarT ι)), coeff_Lp_smul, zero_mul]
  smul_mem' c f hf α hα := by rw [coeff_Lp_smul, hf α hα, mul_zero]

/-- The Hardy spaces decrease with the exponent. -/
theorem MemHardy.mono_exponent {p q : ℝ≥0∞} {f : (ι → Circle) → ℂ} (hf : MemHardy q f)
    (hpq : p ≤ q) : MemHardy p f :=
  ⟨hf.memLp.mono_exponent hpq, hf.coeff_eq_zero⟩

/-- A function that agrees almost everywhere with a function of `H^p` is in `H^p`. -/
theorem MemHardy.congr_ae {f g : (ι → Circle) → ℂ} (hf : MemHardy p f) (h : f =ᵐ[haarT ι] g) :
    MemHardy p g :=
  ⟨hf.memLp.ae_eq h, fun α hα ↦ by rw [← coeff_congr h]; exact hf.coeff_eq_zero α hα⟩

/-- The sum of two functions of `H^p`, `p ≥ 1`, is in `H^p`. -/
theorem MemHardy.add {f g : (ι → Circle) → ℂ} (hf : MemHardy p f) (hg : MemHardy p g)
    (hp : 1 ≤ p) : MemHardy p (f + g) :=
  ⟨hf.memLp.add hg.memLp, fun α hα ↦ by
    rw [coeff_add (hf.memLp.integrable hp) (hg.memLp.integrable hp), Pi.add_apply,
      hf.coeff_eq_zero α hα, hg.coeff_eq_zero α hα, add_zero]⟩

/-- The multiples of a function of `H^p` are in `H^p`. -/
theorem MemHardy.const_smul {f : (ι → Circle) → ℂ} (hf : MemHardy p f) (c : ℂ) :
    MemHardy p (c • f) :=
  ⟨hf.memLp.const_smul c, fun α hα ↦ by
    rw [coeff_const_smul, Pi.smul_apply, hf.coeff_eq_zero α hα, smul_zero]⟩

/-- A trigonometric polynomial is in `H^p` if and only if its frequencies are in `ℕ^(ι)`. -/
theorem memHardy_trigPoly_iff {c : (ι →₀ ℤ) →₀ ℂ} :
    MemHardy p (trigPoly c) ↔ (c.support : Set (ι →₀ ℤ)) ⊆ cone ι := by
  refine ⟨fun h α hα ↦ ?_, fun h ↦ ⟨memLp_of_continuous_haarT (continuous_trigPoly c) p,
    fun α hα ↦ ?_⟩⟩
  · by_contra h0
    exact Finsupp.mem_support_iff.1 hα (by rw [← coeff_trigPoly c]; exact h.coeff_eq_zero α h0)
  · rw [coeff_trigPoly]
    exact Finsupp.notMem_support_iff.1 fun h' ↦ hα (h h')

/-- An element of `L^p`, `p ≥ 1`, is in the subspace `hardySubmodule` if and only if it is a
function of `H^p`. -/
theorem mem_hardySubmodule_iff [Fact (1 ≤ p)] {f : Lp ℂ p (haarT ι)} :
    f ∈ hardySubmodule ι p ↔ MemHardy p f :=
  ⟨fun h ↦ ⟨Lp.memLp f, h⟩, fun h ↦ h.coeff_eq_zero⟩

/-- The class in `L^p`, `p ≥ 1`, of a function of `H^p` is in the subspace `hardySubmodule`. -/
theorem MemHardy.toLp_mem [Fact (1 ≤ p)] {f : (ι → Circle) → ℂ} (hf : MemHardy p f) :
    hf.memLp.toLp f ∈ hardySubmodule ι p :=
  mem_hardySubmodule_iff.2 (hf.congr_ae hf.memLp.coeFn_toLp.symm)

/-- The Hardy space `H^p` of the torus, `p ≥ 1`, is closed in `L^p`. -/
theorem isClosed_hardySubmodule [Fact (1 ≤ p)] :
    IsClosed (hardySubmodule ι p : Set (Lp ℂ p (haarT ι))) := by
  have hc (α : ι →₀ ℤ) : Continuous fun f : Lp ℂ p (haarT ι) ↦ coeff f α := by
    let L : Lp ℂ p (haarT ι) →ₗ[ℂ] ℂ :=
      { toFun f := coeff f α
        map_add' f g := coeff_Lp_add f g α
        map_smul' c f := coeff_Lp_smul c f α }
    refine (L.mkContinuous 1 fun f ↦ ?_).continuous
    rw [one_mul]
    refine (norm_coeff_le f α).trans ?_
    have hi := (Lp.memLp f).integrable Fact.out
    rw [integral_norm_eq_lintegral_eNorm hi.1, ← eLpNorm_one_eq_lintegral_eNorm hi.1, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le Fact.out)
  have : (hardySubmodule ι p : Set (Lp ℂ p (haarT ι))) =
      ⋂ α, ⋂ (_ : α ∉ cone ι), {f : Lp ℂ p (haarT ι) | coeff f α = 0} := by
    ext f
    simp only [mem_iInter, mem_ofPred_eq]
    rfl
  rw [this]
  exact isClosed_iInter fun α ↦ isClosed_iInter fun _ ↦ isClosed_eq (hc α) continuous_const

/-- An element of `L^p`, `p ≥ 1`, is determined by its Fourier coefficients. -/
theorem Lp_ext_coeff {p : ℝ≥0∞} [Fact (1 ≤ p)] {F G : Lp ℂ p (haarT ι)}
    (h : coeff F = coeff G) : F = G :=
  Lp.ext <| ae_eq_of_coeff_eq ((Lp.memLp F).integrable Fact.out)
    ((Lp.memLp G).integrable Fact.out) h

end AnalysisToolkit.Torus
