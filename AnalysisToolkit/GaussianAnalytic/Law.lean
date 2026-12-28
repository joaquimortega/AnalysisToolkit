/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.GaussianAnalytic.Basic
import all AnalysisToolkit.GaussianAnalytic.Basic
import AnalysisToolkit.Complex.LocalEstimates
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Continuity
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product
import TauCeti.Probability.IndependentSeries.LevyOttaviani

/-!
# Gaussian analytic functions: convergence and law

Almost surely the partial sums of `∑ aₙ uₙ` converge locally uniformly, so the sum is entire, and
the finite-dimensional distributions of the sum are the proper complex Gaussian measures
`TauCeti.Probability.properComplexGaussianMeasure` of covariance `K(zᵢ, zⱼ)`.

## Main results

* `AnalysisToolkit.ae_tendstoLocallyUniformly_gaf`, `AnalysisToolkit.ae_differentiable_gaf`.
* `AnalysisToolkit.ae_tendsto_gaf`: convergence at a point, for functions on any type.
* `AnalysisToolkit.hasLaw_gaf`, `AnalysisToolkit.hasLaw_normGaf`: the joint law of the values.
* `AnalysisToolkit.integral_gaf_mul_conj_gaf`: `E f(z) conj f(w) = K(z, w)`.
* `AnalysisToolkit.exists_measurable_gaf`: joint measurability in `(ω, z)`, up to a null set.

## Implementation notes

The partial sums are regarded as sums of independent variables with values in
`C(closedBall 0 R, ℂ)`.  The second moment of the supremum of a block is bounded by the integral of
the tail of `∑ |uₙ|²` over a larger disc, and the Lévy–Ottaviani inequality of Tau Ceti gives that
the partial sums are almost surely Cauchy.  The finite-dimensional distributions are limits of those
of the partial sums, by the continuity of the proper complex Gaussian measures in their covariance.
A private lemma on the points where `∑ ‖uₙ‖²` diverges is read from
`AnalysisToolkit.GaussianAnalytic.Basic` with `import all`.

**Provenance.** MR3254523, `RandomZeros/GAF/Law.lean` (same author, Apache-2.0); the source's own
standard complex Gaussian is replaced by that of Tau Ceti.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate ComplexOrder Matrix

public section

namespace AnalysisToolkit

/-- A standard proper complex Gaussian has a density. -/
theorem properComplexGaussianScalar_absolutelyContinuous :
    properComplexGaussianScalar ≪ volume := by
  rw [properComplexGaussianScalar_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

/-- A standard proper complex Gaussian is almost surely not zero. -/
theorem ae_ne_zero_properComplexGaussianScalar :
    ∀ᵐ x ∂properComplexGaussianScalar, x ≠ 0 :=
  properComplexGaussianScalar_absolutelyContinuous.ae_le (Measure.ae_ne volume 0)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ}

/-- A space which carries a sequence of independent Gaussians is a probability space. -/
theorem IsStdComplexGaussianSeq.isProbabilityMeasure (ha : IsStdComplexGaussianSeq a P) :
    IsProbabilityMeasure P :=
  ha.iIndepFun.isProbabilityMeasure

/-- The coefficients can be replaced by measurable ones. -/
theorem IsStdComplexGaussianSeq.exists_measurable (ha : IsStdComplexGaussianSeq a P) :
    ∃ a' : ℕ → Ω → ℂ, (∀ n, Measurable (a' n)) ∧ IsStdComplexGaussianSeq a' P ∧
      ∀ᵐ ω ∂P, ∀ n, a n ω = a' n ω := by
  have hm : ∀ n, AEMeasurable (a n) P := fun n ↦ (ha.hasLaw n).aemeasurable
  have h : ∀ n, a n =ᵐ[P] (hm n).mk (a n) := fun n ↦ (hm n).ae_eq_mk
  exact ⟨fun n ↦ (hm n).mk (a n), fun n ↦ (hm n).measurable_mk,
    ⟨fun n ↦ (ha.hasLaw n).congr (h n).symm, (iIndepFun_congr h).1 ha.iIndepFun⟩, ae_all_iff.2 h⟩

/-- The second moment of a finite linear combination of the coefficients. -/
private theorem lintegral_norm_sq_sum (ha : IsStdComplexGaussianSeq a P)
    (hm : ∀ n, Measurable (a n)) (s : Finset ℕ) (c : ℕ → ℂ) :
    ∫⁻ ω, ENNReal.ofReal (‖∑ n ∈ s, a n ω * c n‖ ^ 2) ∂P =
      ENNReal.ofReal (∑ n ∈ s, ‖c n‖ ^ 2) := by
  have := ha.isProbabilityMeasure
  have hL := ha.hasLaw
  have h2 : ∀ n, MemLp (a n) 2 P := fun n ↦ by
    have h := memLp_id_properComplexGaussianScalar 2 (by simp)
    rw [← (hL n).map_eq] at h
    exact h.comp_of_map (hm n).aemeasurable
  have h1 : ∀ n, ∫ ω, a n ω ∂P = 0 := fun n ↦ by
    rw [(hL n).integral_eq, integral_id_properComplexGaussianScalar]
  have hsq : ∀ n, ∫ ω, ‖a n ω‖ ^ 2 ∂P = 1 := fun n ↦ by
    have h := (hL n).integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop)
    rw [integral_norm_sq_properComplexGaussianScalar] at h
    exact h
  have hint : ∀ i j, Integrable (fun ω ↦ a i ω * conj (a j ω)) P := fun i j ↦
    (h2 i).integrable_mul (h2 j).star
  have hE : ∀ i j, ∫ ω, a i ω * conj (a j ω) ∂P = if i = j then 1 else 0 := fun i j ↦ by
    split_ifs with hij
    · subst hij
      simp_rw [mul_conj']
      rw [← ofReal_one, ← hsq i, ← integral_complex_ofReal]
      simp
    · have hi : IndepFun (a i) (fun ω ↦ conj (a j ω)) P :=
        (ha.iIndepFun.indepFun hij).comp measurable_id continuous_conj.measurable
      rw [hi.integral_fun_mul_eq_mul_integral (hm i).aestronglyMeasurable
        (continuous_conj.measurable.comp (hm j)).aestronglyMeasurable, h1, zero_mul]
  have hmem : MemLp (fun ω ↦ ∑ n ∈ s, a n ω * c n) 2 P :=
    memLp_finsetSum s fun n _ ↦ (h2 n).mul_const (c n)
  rw [← ofReal_integral_eq_lintegral_ofReal (hmem.integrable_norm_pow two_ne_zero)
    (.of_forall fun _ ↦ by positivity)]
  congr 1
  apply ofReal_injective
  rw [← integral_complex_ofReal]
  have he : ∀ ω, ((‖∑ n ∈ s, a n ω * c n‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * (a i ω * conj (a j ω)) := fun ω ↦ by
    rw [ofReal_pow, ← mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _,
    ofReal_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hint i j).const_mul _]
  simp_rw [integral_const_mul, hE, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left hi, mul_conj', ofReal_pow]

/-- The **Lévy–Ottaviani inequality** with the constant `1/2`, for measures with values in
`[0, ∞]`. -/
private theorem measure_exists_two_mul_lt_norm_sum_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Y : ℕ → Ω → E}
    (hind : iIndepFun Y P) (hY : ∀ i, Measurable (Y i)) {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hc : ∀ k ≤ n, 2⁻¹ ≤ P {ω | ‖∑ i ∈ Finset.Ico k n, Y i ω‖ ≤ s}) :
    P {ω | ∃ k ≤ n, 2 * s < ‖∑ i ∈ Finset.range k, Y i ω‖} ≤
      2 * P {ω | s < ‖∑ i ∈ Finset.range n, Y i ω‖} := by
  have := hind.isProbabilityMeasure
  have h := hind.mul_measureReal_exists_two_mul_lt_norm_partialSum_le (n := n) (a := s)
    (c := 2⁻¹) (fun i _ ↦ (hY i).aemeasurable) fun k hk ↦ by
      have h1 := ENNReal.toReal_mono (measure_ne_top _ _) (hc k (Finset.mem_Icc.1 hk).2)
      simpa [measureReal_def, partialSum_sub_partialSum Y (Finset.mem_Icc.1 hk).2] using h1
  have he : {ω | ∃ k ≤ n, 2 * s < ‖∑ i ∈ Finset.range k, Y i ω‖} =
      {ω | ∃ k ∈ Finset.Icc 1 n, 2 * s < ‖partialSum Y k ω‖} := by
    ext ω
    simp only [mem_ofPred_eq, Finset.mem_Icc]
    refine ⟨fun ⟨k, hk, hkω⟩ ↦ ⟨k, ⟨?_, hk⟩, by simpa [partialSum_apply] using hkω⟩,
      fun ⟨k, hk, hkω⟩ ↦ ⟨k, hk.2, by simpa [partialSum_apply] using hkω⟩⟩
    by_contra h0
    obtain rfl : k = 0 := by omega
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero] at hkω
    linarith
  rw [he, ← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)), ENNReal.toReal_mul]
  simp only [measureReal_def, partialSum_apply] at h ⊢
  rw [ENNReal.toReal_ofNat]
  linarith

/-- If `P(‖∑_{i ∈ t} Yᵢ‖ > s) ≤ b ≤ 1/2` for all finite sets `t` of indices `≥ m`, then the
partial sums of the independent series starting at `m` exceed `2 s` with probability `≤ 2 b`. -/
private theorem measure_exists_two_mul_lt_norm_tail_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Y : ℕ → Ω → E}
    (hind : iIndepFun Y P) (hY : ∀ i, Measurable (Y i)) {s : ℝ} (hs : 0 ≤ s) {m : ℕ}
    {b : ℝ≥0∞} (hb : b ≤ 2⁻¹)
    (hbd : ∀ (t : Finset ℕ), (∀ i ∈ t, m ≤ i) → P {ω | s < ‖∑ i ∈ t, Y i ω‖} ≤ b) :
    P {ω | ∃ k, 2 * s < ‖∑ i ∈ Finset.range k, Y (m + i) ω‖} ≤ 2 * b := by
  have := hind.isProbabilityMeasure
  have hshift : ∀ (k n : ℕ) ω, ∑ i ∈ Finset.Ico k n, Y (m + i) ω =
      ∑ i ∈ Finset.Ico (m + k) (m + n), Y i ω := fun k n ω ↦
    by rw [Finset.sum_Ico_add (fun i ↦ Y i ω) k n m, add_comm k, add_comm n]
  have hfin : ∀ n, P {ω | ∃ k ≤ n, 2 * s < ‖∑ i ∈ Finset.range k, Y (m + i) ω‖} ≤ 2 * b := by
    intro n
    have hind' : iIndepFun (fun i ↦ Y (m + i)) P := hind.precomp (add_right_injective m)
    refine (measure_exists_two_mul_lt_norm_sum_le hind' (fun i ↦ hY _) (n := n) hs
      fun k _ ↦ ?_).trans ?_
    · have hmeas : MeasurableSet {ω | ‖∑ i ∈ Finset.Ico k n, Y (m + i) ω‖ ≤ s} :=
        measurableSet_le (Finset.measurable_sum _ fun i _ ↦ hY _).norm measurable_const
      have hcompl : P {ω | ‖∑ i ∈ Finset.Ico k n, Y (m + i) ω‖ ≤ s}ᶜ ≤ 2⁻¹ := by
        simp only [compl_ofPred, not_le, hshift]
        refine (hbd _ fun i hi ↦ ?_).trans hb
        exact (Nat.le_add_right m k).trans (Finset.mem_Ico.1 hi).1
      rw [prob_compl_eq_one_sub hmeas, tsub_le_iff_left] at hcompl
      rw [← ENNReal.one_sub_inv_two, tsub_le_iff_right]
      exact hcompl
    · gcongr
      have h := hbd (Finset.Ico (m + 0) (m + n)) fun i hi ↦
        (Nat.le_add_right m 0).trans (Finset.mem_Ico.1 hi).1
      simpa only [← hshift, ← Finset.range_eq_Ico] using h
  have hU : {ω | ∃ k, 2 * s < ‖∑ i ∈ Finset.range k, Y (m + i) ω‖} =
      ⋃ n, {ω | ∃ k ≤ n, 2 * s < ‖∑ i ∈ Finset.range k, Y (m + i) ω‖} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  have hmono : Monotone fun n ↦
      {ω | ∃ k ≤ n, 2 * s < ‖∑ i ∈ Finset.range k, Y (m + i) ω‖} :=
    fun _ _ h _ ⟨k, hk, hk'⟩ ↦ ⟨k, hk.trans h, hk'⟩
  rw [hU, hmono.measure_iUnion]
  exact iSup_le hfin

/-- If `Y` is an independent sequence with `P(‖∑_{i ∈ t} Yᵢ‖ > s) ≤ τ m / s²` for all finite
sets `t` of indices `≥ m`, where `τ → 0`, then for every `s > 0`, almost surely the partial sums
of some tail of the series are bounded by `2 s`. -/
private theorem ae_exists_forall_norm_sum_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Y : ℕ → Ω → E}
    (hind : iIndepFun Y P) (hY : ∀ i, Measurable (Y i)) {τ : ℕ → ℝ≥0∞}
    (hτ : Tendsto τ atTop (𝓝 0))
    (hcheb : ∀ (t : Finset ℕ) (m : ℕ) (s : ℝ), 0 < s → (∀ i ∈ t, m ≤ i) →
      P {ω | s < ‖∑ i ∈ t, Y i ω‖} ≤ τ m / ENNReal.ofReal (s ^ 2))
    {s : ℝ} (hs : 0 < s) :
    ∀ᵐ ω ∂P, ∃ m, ∀ k, ‖∑ i ∈ Finset.range k, Y (m + i) ω‖ ≤ 2 * s := by
  have := hind.isProbabilityMeasure
  set E' : ℕ → Set Ω := fun m ↦ {ω | ∃ k, 2 * s < ‖∑ i ∈ Finset.range k, Y (m + i) ω‖}
  set c : ℝ≥0∞ := (ENNReal.ofReal (s ^ 2))⁻¹ with hc
  have hcfin : c ≠ ∞ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hcτ : Tendsto (fun m ↦ c * τ m) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hτ (Or.inr hcfin)
  have hE : ∀ᶠ m in atTop, P (E' m) ≤ 2 * (c * τ m) := by
    filter_upwards [hcτ.eventually_le_const (u := 2⁻¹) (by simp)] with m hmc
    refine measure_exists_two_mul_lt_norm_tail_le hind hY hs.le hmc fun t ht ↦ ?_
    refine (hcheb t m s hs ht).trans_eq ?_
    rw [hc, ENNReal.div_eq_inv_mul]
  have h0 : P (⋂ m, E' m) = 0 := by
    refine le_antisymm ?_ zero_le
    have h2 : Tendsto (fun m ↦ 2 * (c * τ m)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hcτ (a := 2) (Or.inr (by simp))
    refine ge_of_tendsto h2 ?_
    filter_upwards [hE] with m hm
    exact (measure_mono (iInter_subset _ m)).trans hm
  filter_upwards [compl_mem_ae_iff.2 h0] with ω hω
  simpa only [E', mem_compl_iff, mem_iInter, mem_ofPred_eq, not_forall, not_exists,
    not_lt] using hω

/-- A series of independent variables whose blocks have second moments tending to zero is almost
surely Cauchy: if `E ‖∑_{i ∈ t} Yᵢ‖² ≤ τ m` for all finite sets `t` of indices `≥ m`, where
`τ → 0`, then almost surely the partial sums of `∑ Yᵢ` form a Cauchy sequence. -/
private theorem ae_cauchySeq_sum_of_lintegral_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Y : ℕ → Ω → E}
    (hind : iIndepFun Y P) (hY : ∀ i, Measurable (Y i)) {τ : ℕ → ℝ≥0∞}
    (hτ : Tendsto τ atTop (𝓝 0))
    (hmom : ∀ (t : Finset ℕ) (m : ℕ), (∀ i ∈ t, m ≤ i) →
      ∫⁻ ω, ENNReal.ofReal (‖∑ i ∈ t, Y i ω‖ ^ 2) ∂P ≤ τ m) :
    ∀ᵐ ω ∂P, CauchySeq fun N ↦ ∑ n ∈ Finset.range N, Y n ω := by
  have hcheb : ∀ (t : Finset ℕ) (m : ℕ) (s : ℝ), 0 < s → (∀ i ∈ t, m ≤ i) →
      P {ω | s < ‖∑ i ∈ t, Y i ω‖} ≤ τ m / ENNReal.ofReal (s ^ 2) := by
    intro t m s hs ht
    have hf : Measurable fun ω ↦ ENNReal.ofReal (‖∑ i ∈ t, Y i ω‖ ^ 2) :=
      ((Finset.measurable_sum t fun i _ ↦ hY i).norm.pow_const 2).ennreal_ofReal
    have hsub : {ω | s < ‖∑ i ∈ t, Y i ω‖} ⊆
        {ω | ENNReal.ofReal (s ^ 2) ≤ ENNReal.ofReal (‖∑ i ∈ t, Y i ω‖ ^ 2)} := fun ω hω ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hs.le (le_of_lt hω) 2)
    refine (measure_mono hsub).trans ?_
    refine (meas_ge_le_lintegral_div hf.aemeasurable ?_ ENNReal.ofReal_ne_top).trans ?_
    · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    · exact ENNReal.div_le_div_right (hmom t m ht) _
  have hall : ∀ᵐ ω ∂P, ∀ q : ℕ, ∃ m, ∀ k,
      ‖∑ i ∈ Finset.range k, Y (m + i) ω‖ ≤ 2 * (1 / ((q : ℝ) + 1)) :=
    ae_all_iff.2 fun q ↦ ae_exists_forall_norm_sum_le hind hY hτ hcheb Nat.one_div_pos_of_nat
  filter_upwards [hall] with ω hω
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
  obtain ⟨m, hmq⟩ := hω q
  refine ⟨m, fun k hk l hl ↦ ?_⟩
  have hb : ∀ k ≥ m, dist (∑ n ∈ Finset.range k, Y n ω) (∑ n ∈ Finset.range m, Y n ω) ≤
      2 * (1 / ((q : ℝ) + 1)) := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [dist_eq_norm, Finset.sum_range_add, add_sub_cancel_left]
    exact hmq j
  have h1 := hb k hk
  have h2 := hb l hl
  have h3 := dist_triangle_right (∑ n ∈ Finset.range k, Y n ω)
    (∑ n ∈ Finset.range l, Y n ω) (∑ n ∈ Finset.range m, Y n ω)
  linarith

/-- The integral over a disc of the tail `∑_{j ≥ m} |u_j|²` tends to zero as `m → ∞`. -/
private theorem tendsto_setLIntegral_tail (hu : IsGAFSystem u) (r : ℝ) :
    Tendsto (fun m ↦ ∫⁻ z in ball (0 : ℂ) r, ∑' j, ENNReal.ofReal (‖u (j + m) z‖ ^ 2))
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hu.exists_bound r
  have humeas : ∀ n, Measurable (u n) := fun n ↦ (hu.differentiable n).continuous.measurable
  have hfin : ∀ z, ∑' j, ENNReal.ofReal (‖u j z‖ ^ 2) ≠ ∞ := fun z ↦
    (hu.summable z).tsum_ofReal_ne_top
  have h0 : (0 : ℝ≥0∞) = ∫⁻ _ in ball (0 : ℂ) r, 0 := by simp
  rw [h0]
  refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ ENNReal.ofReal M)
    (fun m ↦ Measurable.tsum fun j ↦ ((humeas _).norm.pow_const 2).ennreal_ofReal)
    (fun m ↦ ?_) ?_ (.of_forall fun z ↦ ENNReal.tendsto_sum_nat_add _ (hfin z))
  · refine (ae_restrict_iff' measurableSet_ball).2 (.of_forall fun z hz ↦ ?_)
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hM z (ball_subset_closedBall hz) ((Finset.range N).map (addRightEmbedding m))
    rwa [Finset.sum_map] at h
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

/-- Mean value inequality for a holomorphic function: on `|z| ≤ R` the supremum of `|h|²` is at
most `π⁻¹` times the integral of `|h|²` over `|z| < R + 1`. -/
private theorem ofReal_norm_sq_le_setLIntegral {R : ℝ} {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (f : C(closedBall (0 : ℂ) R, ℂ)) (hf : ∀ z, f z = h z) :
    ENNReal.ofReal (‖f‖ ^ 2) ≤ ENNReal.ofReal Real.pi⁻¹ *
      ∫⁻ z in ball (0 : ℂ) (R + 1), ENNReal.ofReal (‖h z‖ ^ 2) := by
  set D : Set ℂ := ball 0 (R + 1)
  set I := ∫⁻ z in D, ENNReal.ofReal (‖h z‖ ^ 2)
  have hIfin : I ≠ ∞ :=
    ((((hh.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (R + 1))).mono_set ball_subset_closedBall).lintegral_lt_top).ne
  have hpt : ∀ z : closedBall (0 : ℂ) R, ‖h z‖ ^ 2 ≤ Real.pi⁻¹ * I.toReal := by
    intro z
    have h1 := ofReal_pi_mul_sq_mul_norm_sq_le_setLIntegral_ball (g := h) (a := (z : ℂ))
      one_pos hh.differentiableOn
    have h2 : ball (z : ℂ) 1 ⊆ D := by
      refine ball_subset_ball' ?_
      rw [add_comm R]
      gcongr
      exact mem_closedBall.1 z.property
    have h3 := ENNReal.toReal_mono hIfin (h1.trans (lintegral_mono_set h2))
    rw [ENNReal.toReal_ofReal (by positivity), one_pow, mul_one] at h3
    rwa [le_inv_mul_iff₀ Real.pi_pos]
  have hsup : ‖f‖ ≤ √(Real.pi⁻¹ * I.toReal) := by
    refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).2 fun z ↦ ?_
    rw [hf]
    exact Real.le_sqrt_of_sq_le (hpt z)
  refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hsup 2)).trans_eq ?_
  rw [Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hIfin]

/-- The second moment of the supremum on `|z| ≤ R` of a block of the series: it is at most
`π⁻¹` times the integral of the tail of `∑ |u_j|²` over `|z| < R + 1`. -/
private theorem lintegral_norm_sq_block_le (hu : IsGAFSystem u) (ha : IsStdComplexGaussianSeq a P)
    (hm : ∀ n, Measurable (a n)) (R : ℝ) (g : ℕ → C(closedBall (0 : ℂ) R, ℂ))
    (hg : ∀ n z, g n z = u n z) (t : Finset ℕ) (m : ℕ) (ht : ∀ i ∈ t, m ≤ i) :
    ∫⁻ ω, ENNReal.ofReal (‖∑ i ∈ t, a i ω • g i‖ ^ 2) ∂P ≤ ENNReal.ofReal Real.pi⁻¹ *
      ∫⁻ z in ball (0 : ℂ) (R + 1), ∑' j, ENNReal.ofReal (‖u (j + m) z‖ ^ 2) := by
  have := ha.isProbabilityMeasure
  have humeas : ∀ n, Measurable (u n) := fun n ↦ (hu.differentiable n).continuous.measurable
  set D : Set ℂ := ball 0 (R + 1)
  have hpt : ∀ ω, ENNReal.ofReal (‖∑ i ∈ t, a i ω • g i‖ ^ 2) ≤
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ z in D, ENNReal.ofReal (‖∑ i ∈ t, a i ω * u i z‖ ^ 2) := fun ω ↦
    ofReal_norm_sq_le_setLIntegral
      (Differentiable.fun_sum fun i _ ↦ (hu.differentiable i).const_mul _) _
      fun z ↦ by simp [hg]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  have hjm : Measurable (Function.uncurry fun ω z ↦
      ENNReal.ofReal (‖∑ i ∈ t, a i ω * u i z‖ ^ 2)) := by
    refine ((Finset.measurable_sum t fun i _ ↦ ?_).norm.pow_const 2).ennreal_ofReal
    exact ((hm i).comp measurable_fst).mul ((humeas i).comp measurable_snd)
  rw [lintegral_lintegral_swap hjm.aemeasurable]
  refine lintegral_mono fun z ↦ ?_
  rw [lintegral_norm_sq_sum ha hm, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  have hinj : Set.InjOn (fun i ↦ i - m) t := fun i hi j hj h ↦ by
    have h1 := ht i hi
    have h2 := ht j hj
    simp only at h
    omega
  have h := sum_le_tsum (f := fun j ↦ ENNReal.ofReal (‖u (j + m) z‖ ^ 2))
    (t.image fun i ↦ i - m)
  rw [Finset.sum_image hinj] at h
  refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) h
  rw [Nat.sub_add_cancel (ht i hi)]

/-- Almost surely the partial sums are uniformly Cauchy on every closed disc. -/
private theorem ae_uniformCauchySeqOn (hu : IsGAFSystem u) (ha : IsStdComplexGaussianSeq a P)
    (hm : ∀ n, Measurable (a n)) (R : ℝ) :
    ∀ᵐ ω ∂P, UniformCauchySeqOn (fun (N : ℕ) z ↦ ∑ n ∈ Finset.range N, a n ω * u n z)
      atTop (closedBall 0 R) := by
  -- the partial sums as variables with values in `C(closedBall 0 R, ℂ)`
  let K := closedBall (0 : ℂ) R
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 R)
  let : MeasurableSpace C(K, ℂ) := borel _
  have : BorelSpace C(K, ℂ) := ⟨rfl⟩
  let g : ℕ → C(K, ℂ) := fun n ↦
    ⟨fun z ↦ u n z, (hu.differentiable n).continuous.comp continuous_subtypeVal⟩
  have hgm : ∀ n, Measurable fun c : ℂ ↦ c • g n := fun n ↦
    (continuous_id.smul continuous_const).measurable
  have hτ : Tendsto (fun m ↦ ENNReal.ofReal Real.pi⁻¹ *
      ∫⁻ z in ball (0 : ℂ) (R + 1), ∑' j, ENNReal.ofReal (‖u (j + m) z‖ ^ 2)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (tendsto_setLIntegral_tail hu (R + 1))
      (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [ae_cauchySeq_sum_of_lintegral_norm_sq_le
    (Y := fun n ω ↦ a n ω • g n) (ha.iIndepFun.comp (fun n c ↦ c • g n) hgm)
    (fun n ↦ (hgm n).comp (hm n)) hτ
    (lintegral_norm_sq_block_le hu ha hm R g fun _ _ ↦ rfl)] with ω hω
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hω ε hε
  refine ⟨N, fun k hk l hl z hz ↦ ?_⟩
  have h := ContinuousMap.dist_apply_le_dist (f := ∑ n ∈ Finset.range k, a n ω • g n)
    (g := ∑ n ∈ Finset.range l, a n ω • g n) (⟨z, hz⟩ : K)
  simp only [sum_apply, smul_apply, smul_eq_mul] at h
  exact h.trans_lt (hN k hk l hl)

/-- Almost surely the series `∑ aₙ uₙ` converges locally uniformly. -/
theorem ae_tendstoLocallyUniformly_gaf (hu : IsGAFSystem u) (ha : IsStdComplexGaussianSeq a P) :
    ∀ᵐ ω ∂P, TendstoLocallyUniformly (fun (N : ℕ) z ↦ ∑ n ∈ Finset.range N, a n ω * u n z)
      (gaf u a ω) atTop := by
  obtain ⟨a', hm, ha', hae⟩ := ha.exists_measurable
  filter_upwards [hae, ae_all_iff.2 fun R : ℕ ↦ ae_uniformCauchySeqOn hu ha' hm R] with ω hω hc
  have hga : gaf u a ω = gaf u a' ω := by
    funext z
    simp only [gaf, hω]
  simp only [hω, hga]
  have hlim : ∀ (R : ℕ), ∀ z ∈ closedBall (0 : ℂ) R,
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, a' n ω * u n z) atTop (𝓝 (gaf u a' ω z)) :=
    fun R z hz ↦ tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ((hc R).cauchySeq hz))
  refine tendstoLocallyUniformly_iff_forall_isCompact.2 fun K hK ↦ ?_
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨R, hR⟩ := exists_nat_ge r
  exact ((hc R).tendstoUniformlyOn_of_tendsto (hlim R)).mono
    (hr.trans (closedBall_subset_closedBall hR))

/-- Almost surely `∑ aₙ uₙ` is entire. -/
theorem ae_differentiable_gaf (hu : IsGAFSystem u) (ha : IsStdComplexGaussianSeq a P) :
    ∀ᵐ ω ∂P, Differentiable ℂ (gaf u a ω) := by
  filter_upwards [ae_tendstoLocallyUniformly_gaf hu ha] with ω hω
  rw [← differentiableOn_univ]
  exact (tendstoLocallyUniformlyOn_univ.2 hω).differentiableOn
    (.of_forall fun N ↦ (Differentiable.fun_sum fun n _ ↦
      (hu.differentiable n).const_mul _).differentiableOn) isOpen_univ

section AnyType

variable {X : Type*} {u : ℕ → X → ℂ}

/-- Joint measurability of `(ω, z) ↦ ∑ aₙ(ω) uₙ(z)`, up to a null set of `ω`, for measurable `uₙ`
and a.e. measurable `aₙ`. No convergence is assumed: where the partial sums have no limit, `gaf` is
in Lean a fixed number, the same for all `ω` and `z`. -/
theorem exists_measurable_gaf [MeasurableSpace X] (hu : ∀ n, Measurable (u n))
    (ha : ∀ n, AEMeasurable (a n) P) :
    ∃ F : Ω → X → ℂ, Measurable (Function.uncurry F) ∧ ∀ᵐ ω ∂P, ∀ z, gaf u a ω z = F ω z := by
  refine ⟨gaf u fun n ↦ (ha n).mk (a n), ?_, ?_⟩
  · refine (StronglyMeasurable.limUnder (l := atTop) (f := fun (N : ℕ) (p : Ω × X) ↦
      ∑ n ∈ Finset.range N, (ha n).mk (a n) p.1 * u n p.2) fun N ↦ ?_).measurable
    exact (Finset.measurable_sum _ fun n _ ↦ ((ha n).measurable_mk.comp measurable_fst).mul
      ((hu n).comp measurable_snd)).stronglyMeasurable
  · filter_upwards [ae_all_iff.2 fun n ↦ (ha n).ae_eq_mk] with ω hω z
    simp only [gaf, hω]

/-- If `∑ ‖uₙ(z)‖²` converges at the point `z`, then `∑ aₙ uₙ(z)` converges almost surely. -/
theorem ae_tendsto_gaf (ha : IsStdComplexGaussianSeq a P) {z : X}
    (hz : Summable fun n ↦ ‖u n z‖ ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n ω * u n z) atTop
      (𝓝 (gaf u a ω z)) := by
  -- the constants `uₙ(z)` are a system of entire functions
  have h : IsGAFSystem fun n (_ : ℂ) ↦ u n z :=
    ⟨fun _ ↦ differentiable_const _, fun _ ↦ ⟨_, fun _ _ s ↦ hz.sum_le_tsum s fun _ _ ↦
      by positivity⟩⟩
  filter_upwards [ae_tendstoLocallyUniformly_gaf h ha] with ω hω
  exact (tendstoLocallyUniformlyOn_univ.2 hω).tendsto_at (mem_univ 0)

/-- The law of the values at the points `zᵢ` of a partial sum of the series. -/
private theorem hasLaw_partialSum_gaf (ha : IsStdComplexGaussianSeq a P)
    (hm : ∀ n, Measurable (a n)) {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → X) {N : ℕ}
    (L : Matrix ι (Fin N) ℂ) (hL : ∀ i n, L i n = u n (z i)) :
    HasLaw (fun ω i ↦ ∑ n ∈ Finset.range N, a n ω * u n (z i))
      (properComplexGaussianMeasure 0 (L * Lᴴ)) P := by
  have := ha.isProbabilityMeasure
  have hvec : HasLaw (fun ω (n : Fin N) ↦ a n ω) (properComplexGaussianMeasure 0 1) P := by
    refine ⟨(Measurable.of_eval fun n : Fin N ↦ hm n).aemeasurable, ?_⟩
    rw [properComplexGaussianMeasure_zero_one_eq_pi,
      (iIndepFun_iff_map_fun_eq_pi_map fun n : Fin N ↦ (hm n).aemeasurable).1
        (ha.iIndepFun.precomp Fin.val_injective)]
    congr 1
    funext n
    exact (ha.hasLaw n).map_eq
  have h := HasLaw.affine_properComplexGaussianMeasure hvec Matrix.PosSemidef.one L 0
  rw [Matrix.mulVec_zero, add_zero, Matrix.mul_one] at h
  refine h.congr (.of_forall fun ω ↦ funext fun i ↦ ?_)
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, hL]
  rw [← Fin.sum_univ_eq_sum_range fun n ↦ a n ω * u n (z i)]
  exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

end AnyType

/-- An almost sure limit of proper complex Gaussian vectors with mean `0` whose covariance matrices
converge is a proper complex Gaussian vector with the limit covariance. -/
private theorem hasLaw_properComplexGaussianMeasure_of_tendsto [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ℕ → Ω → ι → ℂ} {F : Ω → ι → ℂ}
    {M : ℕ → Matrix ι ι ℂ} {C : Matrix ι ι ℂ} (hSm : ∀ N, Measurable (S N))
    (hlaw : ∀ N, HasLaw (S N) (properComplexGaussianMeasure 0 (M N)) P)
    (hM : ∀ N, (M N).PosSemidef) (hC : C.PosSemidef) (hcov : Tendsto M atTop (𝓝 C))
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun N ↦ S N ω) atTop (𝓝 (F ω))) :
    HasLaw F (properComplexGaussianMeasure 0 C) P := by
  have hFm : AEMeasurable F P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun N ↦ (hSm N).aemeasurable) hconv
  have : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hFm).2 ‹_›
  have h1 : Tendsto (fun N ↦ (properComplexGaussianMeasure 0 (M N)).toProbabilityMeasure)
      atTop (𝓝 (properComplexGaussianMeasure 0 C).toProbabilityMeasure) := by
    have hsub : Tendsto (fun N ↦ (⟨M N, hM N⟩ : {M : Matrix ι ι ℂ // M.PosSemidef}))
        atTop (𝓝 ⟨C, hC⟩) := tendsto_subtype_rng.2 hcov
    exact ((continuous_properComplexGaussianMeasure (ι := ι)).tendsto (0, ⟨C, hC⟩)).comp
      (tendsto_const_nhds.prodMk_nhds hsub)
  have h2 : Tendsto (fun N ↦ (properComplexGaussianMeasure 0 (M N)).toProbabilityMeasure)
      atTop (𝓝 (P.map F).toProbabilityMeasure) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
    simp only [Measure.coe_toProbabilityMeasure, ← (hlaw _).map_eq]
    simp_rw [integral_map (hSm _).aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hFm f.continuous.aestronglyMeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun N ↦ (f.continuous.comp_aestronglyMeasurable (hSm N).aestronglyMeasurable))
      (integrable_const _) (fun N ↦ .of_forall fun ω ↦ f.norm_coe_le_norm _) ?_
    filter_upwards [hconv] with ω hω
    exact (f.continuous.tendsto _).comp hω
  exact ⟨hFm, congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h2 h1)⟩

section AnyType

variable {X : Type*} {u : ℕ → X → ℂ}

/-- **The finite-dimensional distributions** of `f = ∑ aₙ uₙ`: `(f(zᵢ))ᵢ` is a proper complex
Gaussian vector with mean `0` and covariance `K(zᵢ, zⱼ)`. The `uₙ` are functions on any type, and
`∑ ‖uₙ‖²` converges at the points `zᵢ`; for a Gaussian analytic function this is
`IsGAFSystem.summable`. -/
theorem hasLaw_gaf (ha : IsStdComplexGaussianSeq a P) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (z : ι → X) (hu : ∀ i, Summable fun n ↦ ‖u n (z i)‖ ^ 2) :
    HasLaw (fun ω i ↦ gaf u a ω (z i))
      (properComplexGaussianMeasure 0 (Matrix.of fun i j ↦ covKernel u (z i) (z j))) P := by
  have := ha.isProbabilityMeasure
  obtain ⟨a', hm, ha', hae⟩ := ha.exists_measurable
  set L : (N : ℕ) → Matrix ι (Fin N) ℂ := fun N ↦ Matrix.of fun i n ↦ u n (z i) with hL
  set S : ℕ → Ω → ι → ℂ := fun N ω i ↦ ∑ n ∈ Finset.range N, a' n ω * u n (z i)
  have hSm : ∀ N, Measurable (S N) := fun N ↦ Measurable.of_eval fun i ↦
    Finset.measurable_sum _ fun n _ ↦ (hm n).mul_const _
  -- the law of the partial sums
  have hlawS : ∀ N, HasLaw (S N) (properComplexGaussianMeasure 0 (L N * (L N)ᴴ)) P := fun N ↦
    hasLaw_partialSum_gaf ha' hm z (L N) fun _ _ ↦ rfl
  set C : Matrix ι ι ℂ := Matrix.of fun i j ↦ covKernel u (z i) (z j)
  have hPSD : ∀ N, (L N * (L N)ᴴ).PosSemidef := fun N ↦
    Matrix.posSemidef_self_mul_conjTranspose _
  have hcov : Tendsto (fun N ↦ L N * (L N)ᴴ) atTop (𝓝 C) := by
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    have h := (hasSum_covKernel (hu i) (hu j)).tendsto_sum_nat
    refine h.congr fun N ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range fun n ↦ u n (z i) * conj (u n (z j))]
    simp [hL, Matrix.mul_apply]
  have hCPSD : C.PosSemidef := posSemidef_covKernel z hu
  -- convergence of the laws, from the covariances and from the almost sure convergence
  set F : Ω → ι → ℂ := fun ω i ↦ gaf u a' ω (z i) with hF
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun N ↦ S N ω) atTop (𝓝 (F ω)) := by
    filter_upwards [ae_all_iff.2 fun i ↦ ae_tendsto_gaf ha' (hu i)] with ω hω
    exact tendsto_pi_nhds.2 hω
  have hlaw : HasLaw F (properComplexGaussianMeasure 0 C) P :=
    hasLaw_properComplexGaussianMeasure_of_tendsto hSm hlawS hPSD hCPSD hcov hconv
  refine hlaw.congr ?_
  filter_upwards [hae] with ω hω
  funext i
  simp only [hF, gaf, hω]

/-- **The covariance** of `f = ∑ aₙ uₙ`: `E f(z) conj f(w) = K(z, w)` if `∑ ‖uₙ‖²` converges at
`z` and at `w`. -/
theorem integral_gaf_mul_conj_gaf (ha : IsStdComplexGaussianSeq a P) {z w : X}
    (hz : Summable fun n ↦ ‖u n z‖ ^ 2) (hw : Summable fun n ↦ ‖u n w‖ ^ 2) :
    ∫ ω, gaf u a ω z * conj (gaf u a ω w) ∂P = covKernel u z w := by
  have hu : ∀ i, Summable fun n ↦ ‖u n (![z, w] i)‖ ^ 2 := Fin.forall_fin_two.2 ⟨hz, hw⟩
  have h := hasLaw_gaf ha (![z, w]) hu
  have h1 := h.integral_comp (f := fun x : Fin 2 → ℂ ↦ x 0 * conj (x 1))
    (by fun_prop : Continuous fun x : Fin 2 → ℂ ↦ x 0 * conj (x 1)).aestronglyMeasurable
  have h2 := integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin 2 → ℂ)
    (posSemidef_covKernel (![z, w]) hu) 0 1
  simp only [Pi.zero_apply, sub_zero, ← starRingEnd_apply] at h2
  rw [h2] at h1
  simpa [Function.comp_def] using h1

private theorem hasLaw_normGaf_of_summable (ha : IsStdComplexGaussianSeq a P) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (z : ι → X) (hu : ∀ i, Summable fun n ↦ ‖u n (z i)‖ ^ 2) :
    HasLaw (fun ω i ↦ normGaf u a ω (z i))
      (properComplexGaussianMeasure 0 (Matrix.of fun i j ↦ corrKernel u (z i) (z j))) P := by
  set d : ι → ℂ := fun i ↦ (√(covKernel u (z i) (z i)).re : ℂ)⁻¹ with hd
  have hK := posSemidef_covKernel z hu
  have h := HasLaw.affine_properComplexGaussianMeasure (hasLaw_gaf ha z hu) hK
    (Matrix.diagonal d) 0
  rw [Matrix.mulVec_zero, add_zero] at h
  have hcov : Matrix.diagonal d * (Matrix.of fun i j ↦ covKernel u (z i) (z j)) *
      (Matrix.diagonal d)ᴴ = Matrix.of fun i j ↦ corrKernel u (z i) (z j) := by
    ext i j
    have h0 : 0 ≤ (covKernel u (z i) (z i)).re := by
      rw [covKernel_self, ofReal_re]
      exact tsum_nonneg fun _ ↦ by positivity
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [hd, Matrix.of_apply, corrKernel, Pi.star_apply, star_inv₀, RCLike.star_def,
      conj_ofReal]
    rw [Real.sqrt_mul h0, ofReal_mul, div_eq_mul_inv, mul_inv]
    ring
  rw [hcov] at h
  refine h.congr (.of_forall fun ω ↦ funext fun i ↦ ?_)
  simp only [normGaf, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec_diagonal, hd]
  rw [div_eq_inv_mul]

/-- The finite-dimensional distributions of `f̂`: proper complex Gaussians whose covariance is
the correlation `θ(zᵢ, zⱼ)`. Where `K(zᵢ, zᵢ) = 0`, in particular where `∑ ‖uₙ(zᵢ)‖²` diverges, the
value of `f̂` is `0` in Lean. -/
theorem hasLaw_normGaf (ha : IsStdComplexGaussianSeq a P) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ℕ → X → ℂ) (z : ι → X) :
    HasLaw (fun ω i ↦ normGaf u a ω (z i))
      (properComplexGaussianMeasure 0 (Matrix.of fun i j ↦ corrKernel u (z i) (z j))) P := by
  obtain ⟨v, hv, he, hn⟩ := exists_summable_corrKernel_eq u z
  have hn' : (fun ω i ↦ normGaf u a ω (z i)) = fun ω i ↦ normGaf v a ω i :=
    funext fun ω ↦ funext fun i ↦ hn a ω i
  simp_rw [he, hn']
  exact hasLaw_normGaf_of_summable ha (fun i ↦ i) hv

/-- If `K(z, z) > 0` then `f̂(z)` is a standard complex Gaussian. -/
theorem hasLaw_normGaf_apply (ha : IsStdComplexGaussianSeq a P) {z : X}
    (hz : 0 < (covKernel u z z).re) :
    HasLaw (fun ω ↦ normGaf u a ω z) properComplexGaussianScalar P := by
  have h := hasLaw_normGaf ha u fun _ : Unit ↦ z
  have h1 : (Matrix.of fun _ _ : Unit ↦ corrKernel u z z) = 1 := by
    ext i j
    simp [corrKernel_self hz]
  rw [h1] at h
  have h2 : HasLaw (fun w : Unit → ℂ ↦ w ()) properComplexGaussianScalar
      (properComplexGaussianMeasure 0 1) := by
    refine ⟨(measurable_pi_apply _).aemeasurable, ?_⟩
    rw [properComplexGaussianScalar_def]
    rfl
  exact h2.comp h

end AnyType

end AnalysisToolkit
