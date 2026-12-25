/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Torus.Average

/-!
# Fejér means and density of the polynomials

Fejér kernels on the torus `ι → Circle`, `ι` countable, as probability measures with finitely many
nonzero Fourier coefficients; approximation of integrable functions by their Fejér means, which do
not increase the `L^p` norm, `1 ≤ p ≤ ∞`; density of the trigonometric polynomials in `L^p` and in
the Hardy spaces.

## Main results

* `AnalysisToolkit.Torus.exists_fejer`, `AnalysisToolkit.Torus.exists_translationAverage_tendsto`,
  `AnalysisToolkit.Torus.exists_trigPoly_tendsto`.
* `AnalysisToolkit.Torus.exists_trigPoly_eLpNorm_sub_lt`: density in `L^p`, `1 ≤ p < ∞`.
* `AnalysisToolkit.Torus.MemHardy.exists_trigPoly_eLpNorm_sub_lt`,
  `AnalysisToolkit.Torus.MemHardy.exists_trigPoly_tendsto_ae`: density in `H^p`.

**Provenance.** Formalization of MR4608510, `HilbertPoints/Torus/Average.lean`, copied there from
MR4386412, `IdempotentHardy/Average.lean`; the density in the Hardy spaces is from
`IdempotentHardy/InfiniteTorus.lean`, stated there for countably infinitely many variables; same
author. Changed here: density in `H^p` holds for every countable set of variables, and the kernels
do not depend on the function.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace AnalysisToolkit.Torus

variable {ι : Type*} [Countable ι] {p : ℝ≥0∞}

/-- A continuous function bounded by `C` has `L^p` norm at most `C` on the torus. -/
private theorem eLpNorm_le_of_continuous_of_bound {F : (ι → Circle) → ℂ} (hF : Continuous F) {C : ℝ}
    (h : ∀ z, ‖F z‖ ≤ C) (p : ℝ≥0∞) : eLpNorm F p (haarT ι) ≤ ENNReal.ofReal C := by
  simpa using eLpNorm_le_of_ae_bound (p := p) (μ := haarT ι) hF.aestronglyMeasurable
    (.of_forall h)

/-- The box of the frequencies with support in `s` and values in `[0, N]`. -/
private def fejerBox (s : Finset ι) (N : ℕ) : Finset (ι →₀ ℤ) :=
  s.finsupp fun _ ↦ Finset.Icc 0 (N : ℤ)

/-- The measure `|∑_{β ∈ B} z^β|² / #B` times the Haar measure. -/
private def fejerMeasure (B : Finset (ι →₀ ℤ)) : Measure (ι → Circle) :=
  (haarT ι).withDensity fun z ↦ ENNReal.ofReal (‖∑ β ∈ B, mono β z‖ ^ 2 / B.card)

open Classical in
/-- The Fourier coefficient of `fejerMeasure B` at `α` is the proportion of the `β ∈ B` with
`β + α ∈ B`. -/
private theorem integral_mono_fejerMeasure (B : Finset (ι →₀ ℤ)) (α : ι →₀ ℤ) :
    ∫ z, mono α z ∂fejerMeasure B = (B.filter fun β ↦ β + α ∈ B).card / B.card := by
  have hcont : Continuous fun z ↦ ∑ β ∈ B, mono β z :=
    continuous_finsetSum _ fun β _ ↦ continuous_mono β
  have h (z : ι → Circle) : (‖∑ β ∈ B, mono β z‖ ^ 2 / B.card : ℝ) • mono α z =
      (∑ β ∈ B, ∑ β' ∈ B, mono (β - β' + α) z) / B.card := by
    have h2 : ∑ β ∈ B, ∑ β' ∈ B, mono (β - β' + α) z =
        (∑ β ∈ B, mono β z) * conj (∑ β ∈ B, mono β z) * mono α z := by
      rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun β' _ ↦ by rw [mono_add, mono_sub]
    rw [h2, Complex.mul_conj', Complex.real_smul]
    push_cast
    ring
  have hint (γ : ι →₀ ℤ) : Integrable (mono γ) (haarT ι) :=
    integrable_of_continuous_haarT (continuous_mono γ)
  have hm : Measurable fun z ↦ ENNReal.ofReal (‖∑ β ∈ B, mono β z‖ ^ 2 / B.card) :=
    ((hcont.norm.pow 2).div_const _).measurable.ennreal_ofReal
  have htr (z : ι → Circle) :
      (ENNReal.ofReal (‖∑ β ∈ B, mono β z‖ ^ 2 / B.card)).toReal =
        ‖∑ β ∈ B, mono β z‖ ^ 2 / B.card := ENNReal.toReal_ofReal (by positivity)
  rw [fejerMeasure,
    integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [htr, h]
  rw [integral_div, integral_finsetSum _ fun β _ ↦ integrable_finsetSum _ fun β' _ ↦ hint _,
    Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [integral_finsetSum _ fun β' _ ↦ hint _]
  have h0 (β' : ι →₀ ℤ) : β - β' + α = 0 ↔ β + α = β' := by
    rw [sub_add_eq_add_sub, sub_eq_zero]
  simp only [integral_mono_haarT, h0, Finset.sum_ite_eq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- `fejerMeasure B` is a probability measure if `B` is not empty. -/
private theorem isProbabilityMeasure_fejerMeasure {B : Finset (ι →₀ ℤ)} (hB : B.Nonempty) :
    IsProbabilityMeasure (fejerMeasure B) := by
  classical
  have h := integral_mono_fejerMeasure B 0
  simp only [mono_zero, add_zero, Finset.filter_mem_eq_inter, Finset.inter_self,
    integral_const, Complex.real_smul, mul_one] at h
  rw [div_self (by exact_mod_cast hB.card_pos.ne')] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).1 (by exact_mod_cast h)⟩

/-- Only the differences of elements of `B` are frequencies of `fejerMeasure B`. -/
private theorem finite_support_fejerMeasure (B : Finset (ι →₀ ℤ)) :
    {α | ∫ z, mono α z ∂fejerMeasure B ≠ 0}.Finite := by
  classical
  refine ((B ×ˢ B).image fun x ↦ x.2 - x.1).finite_toSet.subset fun α hα ↦ ?_
  rw [mem_ofPred_eq, integral_mono_fejerMeasure] at hα
  obtain ⟨β, hβ⟩ : (B.filter fun β ↦ β + α ∈ B).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    simp [h] at hα
  rw [Finset.mem_filter] at hβ
  exact Finset.mem_image.2 ⟨(β, β + α), Finset.mem_product.2 hβ, add_sub_cancel_left β α⟩

open Classical in
omit [Countable ι] in
/-- The number of `β` in the box with `β + α` in the box. -/
private theorem card_filter_fejerBox {s : Finset ι} {N : ℕ} {α : ι →₀ ℤ} (hs : α.support ⊆ s) :
    ((fejerBox s N).filter fun β ↦ β + α ∈ fejerBox s N).card =
      ∏ i ∈ s, (N + 1 - (α i).natAbs) := by
  have h : ((fejerBox s N).filter fun β ↦ β + α ∈ fejerBox s N) =
      s.finsupp fun i ↦ Finset.Icc (max 0 (-α i)) (min (N : ℤ) (N - α i)) := by
    ext β
    have hsupp : β.support ⊆ s → (β + α).support ⊆ s := fun hβ ↦
      Finsupp.support_add.trans (Finset.union_subset hβ hs)
    simp only [fejerBox, Finset.mem_filter, Finset.mem_finsupp_iff, Finset.mem_Icc,
      Finsupp.add_apply]
    constructor
    · rintro ⟨⟨hβ, h1⟩, -, h2⟩
      refine ⟨hβ, fun i hi ↦ ?_⟩
      have := h1 i hi
      have := h2 i hi
      omega
    · rintro ⟨hβ, h1⟩
      refine ⟨⟨hβ, fun i hi ↦ ?_⟩, hsupp hβ, fun i hi ↦ ?_⟩ <;>
      · have := h1 i hi
        omega
  rw [h, Finset.card_finsupp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Int.card_Icc]
  omega

omit [Countable ι] in
/-- The box has `(N + 1)^{#s}` points. -/
private theorem card_fejerBox (s : Finset ι) (N : ℕ) : (fejerBox s N).card = (N + 1) ^ s.card := by
  rw [fejerBox, Finset.card_finsupp, Finset.prod_const, Int.card_Icc]
  congr 1

/-- There is a sequence of probability measures on the torus, each with finitely many nonzero
Fourier coefficients, such that the coefficient at every frequency tends to `1`. (The proof takes
Fejér kernels.) -/
theorem exists_fejer (ι : Type*) [Countable ι] : ∃ ν : ℕ → Measure (ι → Circle),
    (∀ N, IsProbabilityMeasure (ν N)) ∧ (∀ N, {α | ∫ ζ, mono α ζ ∂ν N ≠ 0}.Finite) ∧
    ∀ α, Tendsto (fun N ↦ ∫ ζ, mono α ζ ∂ν N) atTop (𝓝 1) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let s (N : ℕ) : Finset ι := (Finset.range N).preimage e he.injOn
  let B (N : ℕ) := fejerBox (s N) N
  have hB (N : ℕ) : (B N).Nonempty := by
    rw [← Finset.card_pos, card_fejerBox]
    positivity
  refine ⟨fun N ↦ fejerMeasure (B N), fun N ↦ isProbabilityMeasure_fejerMeasure (hB N),
    fun N ↦ finite_support_fejerMeasure (B N), fun α ↦ ?_⟩
  classical
  have hlim : Tendsto (fun N : ℕ ↦ ∏ i ∈ α.support, (1 - ((α i).natAbs : ℂ) / (N + 1)))
      atTop (𝓝 (∏ _i ∈ α.support, (1 - 0))) := by
    refine tendsto_finsetProd _ fun i _ ↦ tendsto_const_nhds.sub ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul ((α i).natAbs : ℂ)
    simpa [div_eq_mul_inv] using this
  rw [sub_zero, Finset.prod_const_one] at hlim
  refine hlim.congr' ?_
  have hs : ∀ᶠ N in atTop, α.support ⊆ s N := by
    filter_upwards [eventually_gt_atTop (α.support.sup e)] with N hN i hi
    simpa [s] using (Finset.le_sup hi).trans_lt hN
  have hle : ∀ᶠ N in atTop, ∀ i ∈ α.support, (α i).natAbs ≤ N := by
    rw [eventually_all_finset]
    exact fun i _ ↦ eventually_ge_atTop _
  filter_upwards [hs, hle] with N hsN hN
  have hN' (i : ι) : (α i).natAbs ≤ N := by
    by_cases hi : i ∈ α.support
    · exact hN i hi
    · simp [Finsupp.notMem_support_iff.1 hi]
  have hN1 : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
  rw [integral_mono_fejerMeasure]
  simp only [B]
  rw [card_filter_fejerBox hsN, card_fejerBox, ← Finset.prod_const, Nat.cast_prod,
    Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_subset_one_on_sdiff hsN (fun i hi ↦ ?_) fun i _ ↦ ?_
  · rw [Finset.mem_sdiff, Finsupp.notMem_support_iff] at hi
    simp [hi.2, hN1]
  · rw [Nat.cast_sub (le_add_right (hN' i))]
    push_cast
    field_simp

/-- The polynomial whose coefficients are those of the average of `h` is that average. -/
private theorem translationAverage_ae_eq_trigPoly (ν : Measure (ι → Circle))
    [IsProbabilityMeasure ν]
    {h : (ι → Circle) → ℂ} (hh : Integrable h (haarT ι)) {c : (ι →₀ ℤ) →₀ ℂ}
    (hc : ∀ α, c α = (∫ ζ, mono α ζ ∂ν) * coeff h α) :
    translationAverage ν h =ᵐ[haarT ι] trigPoly c := by
  refine ae_eq_of_coeff_eq ?_ ((memLp_of_continuous_haarT (continuous_trigPoly c) 1).integrable
    le_rfl) (funext fun α ↦ ?_)
  · exact (memLp_translationAverage ν le_rfl (memLp_one_iff_integrable.2 hh)).integrable le_rfl
  · rw [coeff_translationAverage ν hh, coeff_trigPoly, hc]

/-- Polynomials whose coefficients are bounded multiples `m N` of those of `q`, with `m N → 1`,
converge to `q` in `L^p`. -/
private theorem tendsto_eLpNorm_trigPoly_sub (q : (ι →₀ ℤ) →₀ ℂ)
    (c : ℕ → (ι →₀ ℤ) →₀ ℂ) (m : ℕ → (ι →₀ ℤ) → ℂ)
    (hm : ∀ α, Tendsto (fun N ↦ m N α) atTop (𝓝 1)) (hc : ∀ N α, c N α = m N α * q α)
    (p : ℝ≥0∞) :
    Tendsto (fun N ↦ eLpNorm (trigPoly q - trigPoly (c N)) p (haarT ι)) atTop (𝓝 0) := by
  have hb : Tendsto (fun N ↦ ∑ α ∈ q.support, ‖q α - m N α * q α‖) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := q.support)]
    refine tendsto_finsetSum _ fun α _ ↦ ?_
    have h := (tendsto_const_nhds (x := q α)).sub ((hm α).mul_const (q α))
    rw [one_mul, sub_self] at h
    simpa using h.norm
  have h0 := ENNReal.tendsto_ofReal hb
  rw [ENNReal.ofReal_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun N ↦ ?_
  refine eLpNorm_le_of_continuous_of_bound ((continuous_trigPoly q).sub (continuous_trigPoly _))
    (fun z ↦ ?_) p
  have hsub : (c N).support ⊆ q.support := fun α hα ↦ by
    rw [Finsupp.mem_support_iff, hc] at hα
    exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hα)
  have h : trigPoly q z - trigPoly (c N) z =
      ∑ α ∈ q.support, (q α - m N α * q α) * mono α z := by
    rw [trigPoly, trigPoly, Finsupp.sum, Finsupp.sum_of_support_subset _ hsub _ (by simp),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hc, sub_mul]
  rw [Pi.sub_apply, h]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun α _ ↦ by
    rw [norm_mul, norm_mono, mul_one])

/-- Trigonometric polynomials approximate a function of `L^p`, `1 ≤ p < ∞`. -/
private theorem exists_trigPoly_eLpNorm_sub_le {f : (ι → Circle) → ℂ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hf : MemLp f p (haarT ι)) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ q : (ι →₀ ℤ) →₀ ℂ, eLpNorm (f - trigPoly q) p (haarT ι) ≤ δ + δ := by
  obtain ⟨F, hF, -⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le hp_top hδ
  obtain ⟨d, hd0, hd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hδ)
  obtain ⟨q, hq⟩ := exists_trigPoly_near F.continuous (ε := d) (by exact_mod_cast hd0)
  refine ⟨q, ?_⟩
  rw [← sub_add_sub_cancel f F]
  refine (eLpNorm_add_le hp).trans (add_le_add hF ?_)
  refine (eLpNorm_le_of_continuous_of_bound (F.continuous.sub (continuous_trigPoly q))
    (fun z ↦ (hq z).le) p).trans ?_
  simpa using hd.le

/-- There is a sequence of probability measures `ν N` on the torus (in the proof, Fejér kernels)
such that, for every integrable `f`, the averages of `f` for `ν N` are almost everywhere equal to
trigonometric polynomials whose coefficients converge to those of `f`; if `f` is in `L^p`, `1 ≤ p ≤
∞`, their norms are at most `‖f‖_p`, and they converge to `f` in `L^p` if `p < ∞`. The coefficient
at `α` is `∫ z^α dν_N · f̂(α)`. The measures do not depend on `f`. See also
`exists_trigPoly_tendsto`. -/
theorem exists_translationAverage_tendsto (ι : Type*) [Countable ι] :
    ∃ ν : ℕ → Measure (ι → Circle), (∀ N, IsProbabilityMeasure (ν N)) ∧
      ∀ f : (ι → Circle) → ℂ, Integrable f (haarT ι) → ∃ c : ℕ → (ι →₀ ℤ) →₀ ℂ,
      (∀ N, translationAverage (ν N) f =ᵐ[haarT ι] trigPoly (c N)) ∧
      (∀ N α, c N α = (∫ ζ, mono α ζ ∂ν N) * coeff f α) ∧
      (∀ α, Tendsto (fun N ↦ c N α) atTop (𝓝 (coeff f α))) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → MemLp f p (haarT ι) →
        (∀ N, eLpNorm (trigPoly (c N)) p (haarT ι) ≤ eLpNorm f p (haarT ι)) ∧
        (p ≠ ∞ → Tendsto (fun N ↦ eLpNorm (f - trigPoly (c N)) p (haarT ι)) atTop (𝓝 0)) := by
  obtain ⟨ν, hν, hfin, hlim⟩ := exists_fejer ι
  refine ⟨ν, hν, fun f hf ↦ ?_⟩
  let c (N : ℕ) : (ι →₀ ℤ) →₀ ℂ :=
    Finsupp.onFinset (hfin N).toFinset (fun α ↦ (∫ ζ, mono α ζ ∂ν N) * coeff f α)
      fun α hα ↦ (hfin N).mem_toFinset.2 (left_ne_zero_of_mul hα)
  have hc (N : ℕ) (α : ι →₀ ℤ) : c N α = (∫ ζ, mono α ζ ∂ν N) * coeff f α := rfl
  have hav (N : ℕ) : translationAverage (ν N) f =ᵐ[haarT ι] trigPoly (c N) :=
    translationAverage_ae_eq_trigPoly (ν N) hf (hc N)
  refine ⟨c, hav, hc, fun α ↦ ?_, fun p hp hfp ↦ ?_⟩
  · simpa [hc] using (hlim α).mul_const (coeff f α)
  refine ⟨fun N ↦ ?_, fun hp_top ↦ ?_⟩
  · rw [← eLpNorm_congr_ae (hav N)]
    exact eLpNorm_translationAverage_le (ν N) hp
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set δ := ε / 6 with hδdef
  have hδ : δ ≠ 0 := (ENNReal.div_pos hε.ne' (by simp)).ne'
  obtain ⟨q, hq⟩ := exists_trigPoly_eLpNorm_sub_le hp hp_top hfp hδ
  have hqint : Integrable (trigPoly q) (haarT ι) :=
    (memLp_of_continuous_haarT (continuous_trigPoly q) 1).integrable le_rfl
  let r (N : ℕ) : (ι →₀ ℤ) →₀ ℂ :=
    Finsupp.onFinset (hfin N).toFinset (fun α ↦ (∫ ζ, mono α ζ ∂ν N) * q α)
      fun α hα ↦ (hfin N).mem_toFinset.2 (left_ne_zero_of_mul hα)
  have hr := tendsto_eLpNorm_trigPoly_sub q r (fun N α ↦ ∫ ζ, mono α ζ ∂ν N) hlim
    (fun _ _ ↦ rfl) p
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hr (δ + δ) (pos_iff_ne_zero.2 (by simp [hδ]))]
    with N hN
  -- `r N - c N` is the average of `q - f`
  have h3 : eLpNorm (trigPoly (r N) - trigPoly (c N)) p (haarT ι) ≤ δ + δ := by
    have hav' : translationAverage (ν N) (trigPoly q - f) =ᵐ[haarT ι] trigPoly (r N - c N) := by
      refine translationAverage_ae_eq_trigPoly (ν N) (hqint.sub hf) fun α ↦ ?_
      rw [coeff_sub hqint hf, Finsupp.sub_apply, Pi.sub_apply, coeff_trigPoly, mul_sub, hc]
      rfl
    have heq : trigPoly (r N) - trigPoly (c N) = trigPoly (r N - c N) :=
      funext fun z ↦ (trigPoly_sub _ _ z).symm
    rw [heq, ← eLpNorm_congr_ae hav']
    refine (eLpNorm_translationAverage_le (ν N) hp).trans ?_
    rwa [eLpNorm_sub_comm]
  have hsplit : f - trigPoly (c N) = (f - trigPoly q) + ((trigPoly q - trigPoly (r N)) +
      (trigPoly (r N) - trigPoly (c N))) := by abel
  rw [hsplit]
  refine (eLpNorm_add_le hp).trans ((add_le_add hq ((eLpNorm_add_le hp).trans
    (add_le_add hN h3))).trans_eq ?_)
  have h6 : δ + δ + (δ + δ + (δ + δ)) = 6 * δ := by ring
  rw [h6, hδdef, ENNReal.mul_div_cancel (by simp) (by simp)]

/-- For an integrable `f` there are trigonometric polynomials (in the proof, Fejér means) with
frequencies in the spectrum of `f` whose coefficients converge to those of `f`; if `f` is in `L^p`,
`1 ≤ p ≤ ∞`, their norms are at most `‖f‖_p`, and they converge to `f` in `L^p` if `p < ∞`. The
spectrum is the set of the `α` with `coeff f α ≠ 0`. The polynomials do not depend on `p`. -/
theorem exists_trigPoly_tendsto {f : (ι → Circle) → ℂ} (hf : Integrable f (haarT ι)) :
    ∃ c : ℕ → (ι →₀ ℤ) →₀ ℂ, (∀ N α, coeff f α = 0 → c N α = 0) ∧
      (∀ α, Tendsto (fun N ↦ c N α) atTop (𝓝 (coeff f α))) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → MemLp f p (haarT ι) →
        (∀ N, eLpNorm (trigPoly (c N)) p (haarT ι) ≤ eLpNorm f p (haarT ι)) ∧
        (p ≠ ∞ → Tendsto (fun N ↦ eLpNorm (f - trigPoly (c N)) p (haarT ι)) atTop (𝓝 0)) := by
  obtain ⟨ν, -, hν⟩ := exists_translationAverage_tendsto ι
  obtain ⟨c, -, hc, hlim, h⟩ := hν f hf
  exact ⟨c, fun N α h0 ↦ by rw [hc, h0, mul_zero], hlim, h⟩

/-- **The trigonometric polynomials are dense in `L^p`** of the torus, `1 ≤ p < ∞`. -/
theorem exists_trigPoly_eLpNorm_sub_lt {f : (ι → Circle) → ℂ} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (hf : MemLp f p (haarT ι)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ q : (ι →₀ ℤ) →₀ ℂ, eLpNorm (f - trigPoly q) p (haarT ι) < ε := by
  obtain ⟨c, -, -, h⟩ := exists_trigPoly_tendsto (hf.integrable hp)
  obtain ⟨N, hN⟩ := (((h p hp hf).2 hpt).eventually_lt_const hε).exists
  exact ⟨c N, hN⟩

/-- **The analytic polynomials are dense in `H^p`** of the torus, `1 ≤ p < ∞`. -/
theorem MemHardy.exists_trigPoly_eLpNorm_sub_lt {f : (ι → Circle) → ℂ} (hf : MemHardy p f)
    (hp : 1 ≤ p) (hpt : p ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ c : (ι →₀ ℤ) →₀ ℂ,
      (c.support : Set (ι →₀ ℤ)) ⊆ cone ι ∧ eLpNorm (f - trigPoly c) p (haarT ι) < ε := by
  obtain ⟨c, hsupp, -, h⟩ := exists_trigPoly_tendsto (hf.memLp.integrable hp)
  obtain ⟨N, hN⟩ := (((h p hp hf.memLp).2 hpt).eventually_lt_const hε).exists
  refine ⟨c N, fun α hα ↦ ?_, hN⟩
  by_contra h0
  exact Finsupp.mem_support_iff.1 hα (hsupp _ _ (hf.coeff_eq_zero α h0))

/-- A function of `H^p` of the torus, `p ≥ 1`, `p = ∞` included, is the limit almost everywhere of
analytic polynomials whose `L^p` norms do not exceed its own. -/
theorem MemHardy.exists_trigPoly_tendsto_ae {f : (ι → Circle) → ℂ} (hf : MemHardy p f)
    (hp : 1 ≤ p) : ∃ c : ℕ → (ι →₀ ℤ) →₀ ℂ,
      (∀ N, ((c N).support : Set (ι →₀ ℤ)) ⊆ cone ι) ∧
      (∀ N, eLpNorm (trigPoly (c N)) p (haarT ι) ≤ eLpNorm f p (haarT ι)) ∧
      ∀ᵐ z ∂haarT ι, Tendsto (fun N ↦ trigPoly (c N) z) atTop (𝓝 (f z)) := by
  obtain ⟨c, hsupp, -, h⟩ := exists_trigPoly_tendsto (hf.memLp.integrable hp)
  have hbound := (h p hp hf.memLp).1
  have h1 := (h 1 le_rfl (hf.memLp.mono_exponent hp)).2 ENNReal.one_ne_top
  have hmeas : TendstoInMeasure (haarT ι) (fun N ↦ trigPoly (c N)) atTop f := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    simpa only [eLpNorm_sub_comm f] using h1
  obtain ⟨ns, -, hns⟩ := hmeas.exists_seq_tendsto_ae
  refine ⟨c ∘ ns, fun N α hα ↦ ?_, fun N ↦ hbound _, hns⟩
  by_contra h0
  exact Finsupp.mem_support_iff.1 hα (hsupp _ _ (hf.coeff_eq_zero α h0))

end AnalysisToolkit.Torus
