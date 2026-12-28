/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.GaussianAnalytic.Law
public import AnalysisToolkit.GaussianAnalytic.Zeros
import all AnalysisToolkit.GaussianAnalytic.Zeros
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The zeros of a Gaussian analytic function as a random measure

For a system `u` as in `IsGAFSystem`, `ω ↦ zeroMeasure (gaf u a ω)` is a random measure, and a point
process in the sense of Tau Ceti. The smooth linear statistics of the zeros are expressed in terms
of the normalized function.

## Main results

* `AnalysisToolkit.aemeasurable_zeroMeasure`, `AnalysisToolkit.exists_measurable_zeroPointMeasure`.
* `AnalysisToolkit.aemeasurable_integral_zeroMeasure`: the linear statistics are random variables.
* `AnalysisToolkit.ae_integral_zeroMeasure_gaf`: the linear statistics in terms of the normalized
  function.
* `AnalysisToolkit.IsGAFSystem.ae_covKernel_self_pos`,
  `AnalysisToolkit.IsGAFSystem.locallyIntegrable_log_covKernel`.

## Implementation notes

The number of zeros in a bounded open set is a limit of smooth linear statistics, and these numbers,
for a countable π-system of open sets, determine the measure.  The private lemmas on the counting
measure of `AnalysisToolkit.GaussianAnalytic.Zeros` are read with `import all`.

**Provenance.** MR3254523, `RandomZeros/GAF/Zeros.lean` (same author, Apache-2.0).  The random
measure and the point process are new; the hypothesis `0 < K(z, z)` is removed.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace AnalysisToolkit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ}

/-- If `K(z, z) > 0` then almost surely `∑ aₙ uₙ` does not vanish at `z`; the `uₙ` are functions
on any type. -/
theorem ae_gaf_ne_zero {X : Type*} {u : ℕ → X → ℂ} (ha : IsStdComplexGaussianSeq a P) {z : X}
    (hz : 0 < (covKernel u z z).re) : ∀ᵐ ω ∂P, gaf u a ω z ≠ 0 := by
  have h := hasLaw_normGaf_apply ha hz
  have h0 := ae_ne_zero_properComplexGaussianScalar
  rw [← h.map_eq] at h0
  filter_upwards [ae_of_ae_map h.aemeasurable h0] with ω hω hg
  exact hω (by rw [normGaf, hg, zero_div])

/-- **Positivity of the kernel**: if one of the `uₙ` is not zero, then `K(z, z) > 0` for almost
every `z`. -/
theorem IsGAFSystem.ae_covKernel_self_pos (hu : IsGAFSystem u) {n : ℕ} (hn : u n ≠ 0) :
    ∀ᵐ z, 0 < (covKernel u z z).re := by
  filter_upwards [((hu.differentiable n).countable_setOf_eq_zero hn).ae_notMem volume] with z hz
  rw [covKernel_self, ofReal_re]
  have : 0 < ‖u n z‖ := norm_pos_iff.2 hz
  exact (hu.summable z).tsum_pos (fun _ ↦ by positivity) n (by positivity)

/-- `log K(z, z)` is locally integrable for every system; where `K(z, z) = 0` its value is `0` in
Lean. -/
theorem IsGAFSystem.locallyIntegrable_log_covKernel (hu : IsGAFSystem u) :
    LocallyIntegrable fun z ↦ Real.log (covKernel u z z).re := by
  by_cases hu0 : ∀ n, u n = 0
  · have h : LocallyIntegrable (fun _ : ℂ ↦ (0 : ℝ)) := locallyIntegrable_const 0
    simpa [covKernel, hu0] using h
  push Not at hu0
  obtain ⟨n, hn⟩ := hu0
  have hc : Continuous fun z ↦ (covKernel u z z).re := continuous_re.comp
    (hu.continuous_covKernel.comp (continuous_id.prodMk continuous_id))
  have h0 : LocallyIntegrable fun z ↦ ‖Real.log ‖u n z‖‖ := fun z ↦
    ((hu.differentiable n).locallyIntegrable_log_norm z).norm
  have h1 : LocallyIntegrable fun z ↦ (2 : ℝ) • ‖Real.log ‖u n z‖‖ := h0.smul (2 : ℝ)
  have h2 : LocallyIntegrable fun z ↦ (covKernel u z z).re := hc.locallyIntegrable
  refine (h1.add h2).mono (Real.measurable_log.comp hc.measurable).aestronglyMeasurable ?_
  filter_upwards [((hu.differentiable n).countable_setOf_eq_zero hn).ae_notMem volume,
    hu.ae_covKernel_self_pos hn] with z hz hp
  have : 0 < ‖u n z‖ := norm_pos_iff.2 hz
  have h4 : ‖u n z‖ ^ 2 ≤ (covKernel u z z).re := by
    rw [covKernel_self, ofReal_re]
    exact (hu.summable z).le_tsum n fun _ _ ↦ by positivity
  have h5 := Real.log_le_log (by positivity) h4
  rw [Real.log_pow, Nat.cast_ofNat] at h5
  have h6 := Real.log_le_sub_one_of_pos hp
  have h7 := neg_abs_le (Real.log ‖u n z‖)
  have h8 := abs_nonneg (Real.log ‖u n z‖)
  simp only [Pi.add_apply, Real.norm_eq_abs, smul_eq_mul]
  rw [abs_of_nonneg (a := 2 * |Real.log ‖u n z‖| + (covKernel u z z).re) (by positivity), abs_le]
  constructor <;> linarith

omit [MeasurableSpace Ω] in
/-- If all the `uₙ` vanish then so does the sum. -/
private theorem gaf_eq_zero (h : ∀ n, u n = 0) (ω : Ω) : gaf u a ω = 0 := by
  funext z
  simp only [gaf, h, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  exact tendsto_const_nhds.limUnder_eq

/-- **The linear statistics in terms of the normalized function** `f̂`: almost surely
`∫ ψ dn = (2π)⁻¹ ∫ Δψ log ‖f̂‖ + (4π)⁻¹ ∫ Δψ log K(z, z)`, where `n` is the counting measure of the
zeros.  The common zeros of the `uₙ` are allowed. -/
theorem ae_integral_zeroMeasure_gaf (hu : IsGAFSystem u) (ha : IsStdComplexGaussianSeq a P)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    ∀ᵐ ω ∂P, ∫ z, ψ z ∂zeroMeasure (gaf u a ω) =
      (2 * Real.pi)⁻¹ * (∫ z, Δ ψ z * Real.log ‖normGaf u a ω z‖) +
        (4 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log (covKernel u z z).re := by
  by_cases hu0 : ∀ n, u n = 0
  · exact .of_forall fun ω ↦ by simp [gaf_eq_zero hu0, normGaf, covKernel, hu0]
  push Not at hu0
  obtain ⟨n, hn⟩ := hu0
  obtain ⟨z₀, hz₀⟩ := (hu.ae_covKernel_self_pos hn).exists
  filter_upwards [ae_differentiable_gaf hu ha, ae_gaf_ne_zero ha hz₀] with ω hd h1
  have h0 : gaf u a ω ≠ 0 := fun h ↦ h1 (by rw [h, Pi.zero_apply])
  have hΔ : Continuous (Δ ψ) := hψ.continuous_laplacian
  have hi1 : Integrable fun z ↦ Δ ψ z * Real.log ‖gaf u a ω z‖ :=
    hd.locallyIntegrable_log_norm.integrable_smul_left_of_hasCompactSupport hΔ hψc.laplacian
  have hi2 : Integrable fun z ↦ Δ ψ z * Real.log (covKernel u z z).re :=
    hu.locallyIntegrable_log_covKernel.integrable_smul_left_of_hasCompactSupport hΔ hψc.laplacian
  have hae : (fun z ↦ Δ ψ z * Real.log ‖normGaf u a ω z‖) =ᵐ[volume] fun z ↦
      Δ ψ z * Real.log ‖gaf u a ω z‖ - 2⁻¹ * (Δ ψ z * Real.log (covKernel u z z).re) := by
    filter_upwards [(hd.countable_setOf_eq_zero h0).ae_notMem volume,
      hu.ae_covKernel_self_pos hn] with z hz hK
    have hs : 0 < √(covKernel u z z).re := Real.sqrt_pos.2 hK
    rw [normGaf, norm_div, norm_real, Real.norm_of_nonneg hs.le,
      Real.log_div (norm_ne_zero_iff.2 hz) hs.ne', Real.log_sqrt hK.le]
    ring
  rw [integral_zeroMeasure hd hψ hψc, integral_congr_ae hae,
    integral_sub hi1 (hi2.const_mul _), integral_const_mul,
    show (4 * Real.pi)⁻¹ = (2 * Real.pi)⁻¹ * 2⁻¹ by rw [← mul_inv]; ring_nf]
  ring

/-- The linear statistics `∫ ψ dn` of the zeros, for `ψ` of class `C²` with compact support, are
random variables. -/
private theorem aemeasurable_integral_zeroMeasure_of_contDiff (hu : IsGAFSystem u)
    (ha : IsStdComplexGaussianSeq a P) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) :
    AEMeasurable (fun ω ↦ ∫ z, ψ z ∂zeroMeasure (gaf u a ω)) P := by
  obtain ⟨F, hF, hFae⟩ := exists_measurable_gaf
    (fun n ↦ (hu.differentiable n).continuous.measurable) fun n ↦ (ha.hasLaw n).aemeasurable
  have hΔ : Continuous (Δ ψ) := hψ.continuous_laplacian
  have hm : StronglyMeasurable
      (Function.uncurry fun ω z ↦ Δ ψ z * Real.log ‖F ω z‖) :=
    ((hΔ.measurable.comp measurable_snd).mul hF.norm.log).stronglyMeasurable
  refine ⟨fun ω ↦ (2 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log ‖F ω z‖,
    (hm.integral_prod_right (ν := volume)).measurable.const_mul _, ?_⟩
  filter_upwards [ae_differentiable_gaf hu ha, hFae] with ω hd hω
  rw [integral_zeroMeasure hd hψ hψc]
  simp_rw [hω]

/-- The number of zeros in a bounded open set is a random variable. -/
private theorem aemeasurable_zeroMeasure_apply (hu : IsGAFSystem u)
    (ha : IsStdComplexGaussianSeq a P) {U : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    AEMeasurable (fun ω ↦ zeroMeasure (gaf u a ω) U) P := by
  obtain ⟨φ, hsupp, hφ, hrange⟩ := hU.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  set ψ : ℕ → ℂ → ℝ := fun k z ↦ Real.smoothTransition (k * φ z) with hψ
  have hψd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (ψ k) := fun k ↦
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hφ)
  have hψ0 : ∀ k, ∀ z ∉ U, ψ k z = 0 := fun k z hz ↦ by
    have : φ z = 0 := by rwa [← hsupp, Function.notMem_support] at hz
    simp [hψ, this]
  have hψc : ∀ k, HasCompactSupport (ψ k) := fun k ↦
    HasCompactSupport.intro hUb.isCompact_closure fun z hz ↦
      hψ0 k z fun h ↦ hz (subset_closure h)
  have hlim : ∀ z, Tendsto (fun k ↦ ψ k z) atTop (𝓝 (U.indicator 1 z)) := by
    intro z
    by_cases hz : z ∈ U
    · have hpos : 0 < φ z := (hrange (mem_range_self z)).1.lt_of_ne'
        (by rwa [← hsupp] at hz)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hpos).eventually_ge_atTop 1]
        with k hk
      rw [indicator_of_mem hz, Pi.one_apply]
      exact (Real.smoothTransition.one_of_one_le hk).symm
    · simp [hψ0 _ z hz, hz]
  refine aemeasurable_of_tendsto_metrizable_ae'
    (f := fun k ω ↦ ENNReal.ofReal (∫ z, ψ k z ∂zeroMeasure (gaf u a ω)))
    (fun k ↦ (aemeasurable_integral_zeroMeasure_of_contDiff hu ha
      ((hψd k).of_le (WithTop.coe_le_coe.2 le_top)) (hψc k)).ennreal_ofReal) ?_
  filter_upwards [ae_differentiable_gaf hu ha] with ω hd
  rcases eq_or_ne (gaf u a ω) 0 with h0 | h0
  · simp [h0]
  rw [zeroMeasure_eq_sum hd h0 hUb.isCompact_closure hU.measurableSet subset_closure]
  have h : ∀ k, ENNReal.ofReal (∫ z, ψ k z ∂zeroMeasure (gaf u a ω)) =
      ∑ z ∈ (finite_zeros_inter hd h0 hUb.isCompact_closure).toFinset,
        (analyticOrderNatAt (gaf u a ω) z : ℝ≥0∞) * ENNReal.ofReal (ψ k z) := fun k ↦ by
    rw [integral_zeroMeasure_eq_sum hUb.isCompact_closure.measurableSet
      (Z := (finite_zeros_inter hd h0 hUb.isCompact_closure).toFinset)
      (fun z hz ↦ ((Set.Finite.mem_toFinset _).1 hz).1)
      (fun z hzK hz ↦ (analyticOrderNatAt_eq_zero_iff_ne hd h0 z).2 fun h ↦
        hz ((Set.Finite.mem_toFinset _).2 ⟨hzK, h⟩))
      (fun z hz ↦ hψ0 k z fun h ↦ hz (subset_closure h)),
      ENNReal.ofReal_sum_of_nonneg fun z _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Real.smoothTransition.nonneg _)]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp_rw [h]
  refine tendsto_finsetSum _ fun z _ ↦ ENNReal.Tendsto.const_mul ?_
    (Or.inr (ENNReal.natCast_ne_top _))
  have he : U.indicator (1 : ℂ → ℝ≥0∞) z = ENNReal.ofReal (U.indicator 1 z) := by
    by_cases hz : z ∈ U <;> simp [hz]
  rw [he]
  exact ENNReal.tendsto_ofReal (hlim z)

/-- There is a countable π-system of open sets, containing `univ`, which generates the Borel sets
of the plane. -/
private theorem exists_piSystem : ∃ C : Set (Set ℂ), C.Countable ∧ IsPiSystem C ∧ univ ∈ C ∧
    (∀ s ∈ C, IsOpen s) ∧ borel ℂ = MeasurableSpace.generateFrom C := by
  set B := TopologicalSpace.countableBasis ℂ
  have hB : TopologicalSpace.IsTopologicalBasis B := TopologicalSpace.isBasis_countableBasis ℂ
  refine ⟨(fun F ↦ ⋂₀ F) '' {F | F.Finite ∧ F ⊆ B}, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Set.countable_ofPred_finite_subset (TopologicalSpace.countable_countableBasis ℂ)).image _
  · rintro _ ⟨F, ⟨hF, hFB⟩, rfl⟩ _ ⟨G, ⟨hG, hGB⟩, rfl⟩ -
    exact ⟨F ∪ G, ⟨hF.union hG, union_subset hFB hGB⟩, sInter_union F G⟩
  · exact ⟨∅, ⟨finite_empty, empty_subset _⟩, sInter_empty⟩
  · rintro _ ⟨F, ⟨hF, hFB⟩, rfl⟩
    exact hF.isOpen_sInter fun s hs ↦ hB.isOpen (hFB hs)
  · refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [hB.borel_eq_generateFrom]
      refine MeasurableSpace.generateFrom_mono fun s hs ↦
        ⟨{s}, ⟨finite_singleton s, ?_⟩, sInter_singleton s⟩
      exact singleton_subset_iff.2 hs
    · rintro _ ⟨F, ⟨hF, hFB⟩, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        (hF.isOpen_sInter fun s hs ↦ hB.isOpen (hFB hs))

/-- A random measure is a.e. measurable if the balls have a.s. finite mass and the masses of the
sets `A ∩ ball 0 k`, for `A` in a countable π-system generating the plane, are a.e. measurable. -/
private theorem aemeasurable_measure_of_isPiSystem {μ : Ω → Measure ℂ} {C : Set (Set ℂ)}
    (hCc : C.Countable) (hCpi : IsPiSystem C) (hCu : univ ∈ C) (hCm : ∀ A ∈ C, MeasurableSet A)
    (hCg : borel ℂ = MeasurableSpace.generateFrom C)
    (hfinμ : ∀ᵐ ω ∂P, ∀ k : ℕ, μ ω (ball 0 k) < ∞)
    (hμ : ∀ (k : ℕ), ∀ A ∈ C, AEMeasurable (fun ω ↦ μ ω (A ∩ ball 0 k)) P) :
    AEMeasurable μ P := by
  have : Countable C := hCc.to_subtype
  have hb (k : ℕ) (A : C) : AEMeasurable (fun ω ↦ μ ω (A.val ∩ ball 0 k)) P := hμ k A A.property
  have hgood : ∀ᵐ ω ∂P, (∀ k : ℕ, μ ω (ball 0 k) < ∞) ∧ ∀ (k : ℕ) (A : C),
      μ ω (A.val ∩ ball 0 k) = (hb k A).mk _ ω :=
    hfinμ.and (ae_all_iff.2 fun k ↦ ae_all_iff.2 fun A ↦ (hb k A).ae_eq_mk)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hNg : ∀ ω ∉ N, (∀ k : ℕ, μ ω (ball 0 k) < ∞) ∧ ∀ (k : ℕ) (A : C),
      μ ω (A.val ∩ ball 0 k) = (hb k A).mk _ ω := fun ω hω ↦ by
    by_contra h
    exact hω (hN h)
  classical
  -- the truncated measures
  set ν : ℕ → Ω → Measure ℂ := fun k ω ↦ if ω ∈ N then 0 else (μ ω).restrict (ball 0 k) with hν
  have hfin (k : ℕ) (ω : Ω) : IsFiniteMeasure (ν k ω) := by
    by_cases hω : ω ∈ N
    · simp only [hν, hω, ite_true]; infer_instance
    · simp only [hν, hω, ite_false]
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact (hNg ω hω).1 k
  have hνA (k : ℕ) (A : Set ℂ) (hA : A ∈ C) : Measurable fun ω ↦ ν k ω A := by
    have h : (fun ω ↦ ν k ω A) = fun ω ↦ if ω ∈ N then 0 else (hb k ⟨A, hA⟩).mk _ ω := by
      funext ω
      by_cases hω : ω ∈ N
      · simp [hν, hω]
      · simp only [hν, hω, ite_false]
        rw [Measure.restrict_apply (hCm A hA)]
        exact (hNg ω hω).2 k ⟨A, hA⟩
    rw [h]
    exact Measurable.ite hNm measurable_const (hb k ⟨A, hA⟩).measurable_mk
  have hνm (k : ℕ) : Measurable (ν k) := by
    have := hfin k
    exact Measurable.measure_of_isPiSystem (S := C)
      ((BorelSpace.measurable_eq (α := ℂ)).trans hCg) hCpi (fun A hA ↦ hνA k A hA) (hνA k univ hCu)
  refine ⟨fun ω ↦ if ω ∈ N then 0 else μ ω, ?_, ?_⟩
  · refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have h : (fun ω ↦ (if ω ∈ N then (0 : Measure ℂ) else μ ω) s) = fun ω ↦ ⨆ k : ℕ, ν k ω s := by
      funext ω
      by_cases hω : ω ∈ N
      · simp [hν, hω]
      · simp only [hν, hω, ite_false, Measure.restrict_apply hs]
        rw [← (monotone_nat_of_le_succ fun k ↦ inter_subset_inter_right s
          (ball_subset_ball (by push_cast; linarith)) :
          Monotone fun k : ℕ ↦ s ∩ ball (0 : ℂ) k).measure_iUnion,
          ← inter_iUnion, iUnion_ball_nat, inter_univ]
    rw [h]
    exact Measurable.iSup fun k ↦ (Measure.measurable_coe hs).comp (hνm k)
  · filter_upwards [compl_mem_ae_iff.2 hN0] with ω hω
    simp only [show ω ∉ N from hω, ite_false]

/-- **The zeros form a random measure**: `ω ↦ zeroMeasure (gaf u a ω)` is a.e. measurable.  In
particular the number of zeros in any measurable set is a random variable. -/
theorem aemeasurable_zeroMeasure (hu : IsGAFSystem u) (ha : IsStdComplexGaussianSeq a P) :
    AEMeasurable (fun ω ↦ zeroMeasure (gaf u a ω)) P := by
  obtain ⟨C, hCc, hCpi, hCu, hCo, hCg⟩ := exists_piSystem
  refine aemeasurable_measure_of_isPiSystem hCc hCpi hCu (fun A hA ↦ (hCo A hA).measurableSet)
    hCg ?_ fun k A hA ↦ aemeasurable_zeroMeasure_apply hu ha ((hCo A hA).inter isOpen_ball)
      (isBounded_ball.subset inter_subset_right)
  exact (ae_differentiable_gaf hu ha).mono fun ω hω k ↦ zeroMeasure_lt_top hω isBounded_ball

/-- The linear statistics `∫ ψ dn` of the zeros are random variables, for every measurable `ψ`.
Where `ψ` is not integrable for the counting measure `n` the value is `0` in Lean; for numbers of
zeros that may be infinite use `aemeasurable_zeroMeasure`. -/
theorem aemeasurable_integral_zeroMeasure (hu : IsGAFSystem u) (ha : IsStdComplexGaussianSeq a P)
    {ψ : ℂ → ℝ} (hψ : Measurable ψ) :
    AEMeasurable (fun ω ↦ ∫ z, ψ z ∂zeroMeasure (gaf u a ω)) P := by
  obtain ⟨M, hM, hMe⟩ := aemeasurable_zeroMeasure hu ha
  refine ⟨fun ω ↦ ∫ z, ψ z ∂M ω, ?_, hMe.mono fun ω hω ↦ by simp only [hω]⟩
  have h {f : ℂ → ℝ≥0∞} (hf : Measurable f) : Measurable fun ω ↦ ∫⁻ z, f z ∂M ω :=
    (Measure.measurable_lintegral hf).comp hM
  have he (ω : Ω) : ∫ z, ψ z ∂M ω = if ∫⁻ z, ‖ψ z‖ₑ ∂M ω < ∞ then
      (∫⁻ z, ENNReal.ofReal (ψ z) ∂M ω).toReal - (∫⁻ z, ENNReal.ofReal (-ψ z) ∂M ω).toReal
      else 0 := by
    split_ifs with hi
    · exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part ⟨hψ.aestronglyMeasurable, hi⟩
    · exact integral_undef fun hi' ↦ hi hi'.2
  simp_rw [he]
  exact Measurable.ite (measurableSet_lt (h hψ.eNorm) measurable_const)
    ((h hψ.ennreal_ofReal).ennreal_toReal.sub (h hψ.neg.ennreal_ofReal).ennreal_toReal)
    measurable_const

/-- **The zeros as a point process**: there is a random element of `TauCeti.PointMeasure ℂ` which is
almost surely the counting measure of the zeros. -/
theorem exists_measurable_zeroPointMeasure (hu : IsGAFSystem u)
    (ha : IsStdComplexGaussianSeq a P) :
    ∃ N : Ω → TauCeti.PointMeasure ℂ, Measurable N ∧
      ∀ᵐ ω ∂P, (N ω : Measure ℂ) = zeroMeasure (gaf u a ω) := by
  classical
  obtain ⟨M, hM, hMe⟩ := aemeasurable_zeroMeasure hu ha
  have hgood : ∀ᵐ ω ∂P, Differentiable ℂ (gaf u a ω) ∧ zeroMeasure (gaf u a ω) = M ω :=
    (ae_differentiable_gaf hu ha).and hMe
  obtain ⟨S, hS, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hSg : ∀ ω ∉ S, Differentiable ℂ (gaf u a ω) ∧ zeroMeasure (gaf u a ω) = M ω := fun ω hω ↦ by
    by_contra h
    exact hω (hS h)
  refine ⟨fun ω ↦ if h : ω ∈ S then 0 else zeroPointMeasure (hSg ω h).1, ?_, ?_⟩
  · rw [TauCeti.PointMeasure.measurable_iff]
    have h : (fun ω ↦ ((if h : ω ∈ S then 0 else zeroPointMeasure (hSg ω h).1 :
        TauCeti.PointMeasure ℂ) : Measure ℂ)) = fun ω ↦ if ω ∈ S then 0 else M ω := by
      funext ω
      by_cases hω : ω ∈ S
      · simp only [dite_eq_left hω, ite_eq_left hω, TauCeti.PointMeasure.toMeasure_zero]
      · simp only [dite_eq_right hω, ite_eq_right hω, toMeasure_zeroPointMeasure, (hSg ω hω).2]
    rw [h]
    exact Measurable.ite hSm measurable_const hM
  · filter_upwards [compl_mem_ae_iff.2 hS0] with ω hω
    rw [dite_eq_right hω]
    exact toMeasure_zeroPointMeasure _

end AnalysisToolkit
