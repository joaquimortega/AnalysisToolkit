/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Weights.Mollifier

/-!
# Local potentials

Given a measure `σ` on an open set `Ω ⊆ ℂ` and a radius function `s`, each point mass of `σ` at `ζ`
is replaced by the smooth probability density `mollifierKernel (s ζ) (· - ζ)`. The result has the
density `smoothedDensity σ s`, and the *local potential*
`localPotential σ s z = ∫ mollifierPotential (s ζ) (z - ζ) dσ ζ` satisfies
`Δ (localPotential σ s) = smoothedDensity σ s - σ` in the sense of distributions on `Ω`.
The hypotheses on `(Ω, σ, s)` are collected in `IsLocalPotentialData`: the discs `D(ζ, s ζ)` lie in
`Ω`, the radii are bounded, and `σ` has a uniformly small logarithmic singularity.

## Main results

* `AnalysisToolkit.IsLocalPotentialData.continuousOn_localPotential`,
  `AnalysisToolkit.IsLocalPotentialData.localPotential_nonneg`: the potential is continuous and
  nonnegative.

The equation for the potential and a pointwise bound are in
`AnalysisToolkit.Weights.LocalPotentialLaplacian`.

* `AnalysisToolkit.IsLocalPotentialData.of_le_smul`: the hypotheses hold if `σ` has a bounded
  density.

**Provenance.** `OrtegaCerdaMultipliers/Potential/Local.lean` of MR1949832 (same author,
Apache-2.0), with `localPot`, `IsLocalPotData`, `bumpKernel`, `bumpPot` renamed to
`localPotential`, `IsLocalPotentialData`, `mollifierKernel`, `mollifierPotential`, and the fields
`locFin`, `logSmall` to `measure_nbhd_lt_top`,
  `exists_setLIntegral_log_le`; `noAtoms` is the theorem
`measure_singleton`.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Laplacian Real Topology

namespace AnalysisToolkit

@[expose] public section Definitions

/-- Density of the smoothed measure `σ̃ = ∫ mollifierKernel_{s(ζ)}(· − ζ) dσ(ζ)`. -/
noncomputable def smoothedDensity (σ : Measure ℂ) (s : ℂ → ℝ) (x : ℂ) : ℝ≥0∞ :=
  ∫⁻ ζ, ENNReal.ofReal (mollifierKernel (s ζ) (x - ζ)) ∂σ

/-- The local potential `V(z) = ∫ G_{s(ζ)}(z − ζ) dσ(ζ)`, with `ΔV = σ̃ − σ`. It is `0` by
convention at the points `z` where the integral does not converge; under `IsLocalPotentialData` it
converges at every point of `Ω`. -/
noncomputable def localPotential (σ : Measure ℂ) (s : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∫ ζ, mollifierPotential (s ζ) (z - ζ) ∂σ

/-- The hypotheses for the local potential of `(Ω, σ, s)`: `Ω` is open and `σ` is carried by `Ω`;
the radius function `s` is measurable, bounded, positive on `Ω`, with `D(ζ, s ζ) ⊆ Ω` for `ζ ∈ Ω`;
for `K ⊆ Ω` compact, the set of `ζ` whose disc `D(ζ, s ζ)` meets `K` has finite measure, and
`∫_{D(z,δ)} (1 + log 1/|z-ζ|) dσ(ζ)` is small, uniformly in `z ∈ K`, for small `δ`.
Example: `Ω = ℂ`, `σ` the area, `s = 1` (`IsLocalPotentialData.of_le_smul`). -/
structure IsLocalPotentialData (Ω : Set ℂ) (σ : Measure ℂ) (s : ℂ → ℝ) : Prop where
  isOpen : IsOpen Ω
  measurable : Measurable s
  pos : ∀ ζ ∈ Ω, 0 < s ζ
  exists_le : ∃ S : ℝ, ∀ ζ, s ζ ≤ S
  ball_subset : ∀ ζ ∈ Ω, ball ζ (s ζ) ⊆ Ω
  measure_compl : σ Ωᶜ = 0
  measure_nbhd_lt_top : ∀ K ⊆ Ω, IsCompact K → σ {ζ | ∃ z ∈ K, dist z ζ < s ζ} < ∞
  exists_setLIntegral_log_le : ∀ K ⊆ Ω, IsCompact K → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K,
    ∫⁻ ζ in ball z δ, ENNReal.ofReal (1 + Real.log (1 / ‖z - ζ‖)) ∂σ ≤ ENNReal.ofReal η

end Definitions

/-- The smoothing kernel of variable radius is jointly measurable. -/
theorem measurable_mollifierKernel_sub {s : ℂ → ℝ} (hs : Measurable s) :
    Measurable fun p : ℂ × ℂ ↦ mollifierKernel (s p.2) (p.1 - p.2) := by
  have : Measurable (fun p : ℂ × ℂ ↦ Function.uncurry mollifierKernel (s p.2, p.1 - p.2)) :=
    measurable_mollifierKernel.comp
      ((hs.comp measurable_snd).prodMk (measurable_fst.sub measurable_snd))
  exact this

/-- The smoothed point mass of variable radius is jointly measurable. -/
theorem measurable_mollifierPotential_sub {s : ℂ → ℝ} (hs : Measurable s) :
    Measurable fun p : ℂ × ℂ ↦ mollifierPotential (s p.2) (p.1 - p.2) := by
  have : Measurable (fun p : ℂ × ℂ ↦ Function.uncurry mollifierPotential (s p.2, p.1 - p.2)) :=
    measurable_mollifierPotential.comp
      ((hs.comp measurable_snd).prodMk (measurable_fst.sub measurable_snd))
  exact this

namespace IsLocalPotentialData
variable {Ω : Set ℂ} {σ : Measure ℂ} {s : ℂ → ℝ}

/-- A constructor: `σ` with a bounded density. -/
theorem of_le_smul {M : ℝ≥0} (hΩ : IsOpen Ω) (hs : Measurable s) (hpos : ∀ ζ ∈ Ω, 0 < s ζ)
    (hbdd : ∃ S : ℝ, ∀ ζ, s ζ ≤ S) (hsub : ∀ ζ ∈ Ω, ball ζ (s ζ) ⊆ Ω) (hσ : σ Ωᶜ = 0)
    (hM : σ ≤ M • volume) : IsLocalPotentialData Ω σ s := by
  refine ⟨hΩ, hs, hpos, hbdd, hsub, hσ, fun K _ hK ↦ ?_, fun K _ _ η hη ↦ ?_⟩
  · obtain ⟨S, hS⟩ := hbdd
    have h1 : {ζ | ∃ z ∈ K, dist z ζ < s ζ} ⊆ cthickening S K := by
      rintro ζ ⟨z, hz, hd⟩
      exact mem_cthickening_of_dist_le ζ z S K hz (by rw [dist_comm]; exact hd.le.trans (hS ζ))
    refine (measure_mono h1).trans_lt ((hM _).trans_lt ?_)
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hK.cthickening.measure_lt_top
  · set δ := min 1 (η / (2 * π * (M + 1)))
    have hδ : 0 < δ := lt_min one_pos (by positivity)
    refine ⟨δ, hδ, fun z _ ↦ ?_⟩
    have hvol : ∫⁻ ζ in ball z δ, ENNReal.ofReal (1 + Real.log (1 / ‖z - ζ‖)) ≤
        ENNReal.ofReal (2 * π * δ) := by
      simp_rw [norm_sub_rev z]
      rw [setLIntegral_ball_comp_norm_sub z δ
        (F := fun t ↦ ENNReal.ofReal (1 + Real.log (1 / t))) (by fun_prop),
        ENNReal.ofReal_mul (p := 2 * π) (by positivity)]
      refine mul_le_mul_right ?_ _
      refine (setLIntegral_mono' (g := fun _ ↦ 1) measurableSet_Ioo fun t ht ↦ ?_).trans (by simp)
      rw [← ENNReal.ofReal_mul ht.1.le, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.2 ht.1)) ht.1.le
      have h2 : t * (1 / t) = 1 := mul_one_div_cancel ht.1.ne'
      have : t < 1 := ht.2.trans_le (min_le_left _ _)
      nlinarith
    refine (lintegral_mono' (Measure.restrict_mono subset_rfl hM) le_rfl).trans ?_
    rw [Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    refine (mul_le_mul_right hvol _).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul M.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : δ ≤ η / (2 * π * (M + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ 2 * π * δ := by positivity
    linear_combination h1 + h2

/-- `σ` is carried by `Ω`: almost every point is in `Ω`. -/
theorem ae_mem (h : IsLocalPotentialData Ω σ s) : ∀ᵐ ζ ∂σ, ζ ∈ Ω := by
  rw [ae_iff]; exact h.measure_compl

/-- `σ` has no atoms. -/
theorem measure_singleton (h : IsLocalPotentialData Ω σ s) (z : ℂ) : σ {z} = 0 := by
  by_cases hz : z ∈ Ω
  · refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_) zero_le
    obtain ⟨δ, hδ, h'⟩ := h.exists_setLIntegral_log_le {z} (singleton_subset_iff.2 hz)
      isCompact_singleton η hη
    have h1 := (lintegral_mono_set (singleton_subset_iff.2 (mem_ball_self hδ))).trans (h' z rfl)
    rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac] at h1
    simpa using h1
  · exact measure_mono_null (singleton_subset_iff.2 hz) h.measure_compl

/-- Almost every point is different from `z`. -/
theorem ae_ne (h : IsLocalPotentialData Ω σ s) (z : ℂ) : ∀ᵐ ζ ∂σ, ζ ≠ z := by
  rw [ae_iff]
  simpa using h.measure_singleton z

/-- `σ` is finite on compact subsets of `Ω`. -/
theorem measure_lt_top (h : IsLocalPotentialData Ω σ s) {K : Set ℂ} (hK : K ⊆ Ω)
    (hKc : IsCompact K) : σ K < ∞ :=
  (measure_mono (show K ⊆ {ζ | ∃ z ∈ K, dist z ζ < s ζ} from
    fun ζ hζ ↦ ⟨ζ, hζ, by rw [dist_self]; exact h.pos ζ (hK hζ)⟩)).trans_lt
    (h.measure_nbhd_lt_top K hK hKc)

/-- `σ` is σ-finite. -/
theorem sigmaFinite (h : IsLocalPotentialData Ω σ s) : SigmaFinite σ := by
  have : LocallyCompactSpace Ω := h.isOpen.locallyCompactSpace
  let K := CompactExhaustion.choice Ω
  refine Measure.sigmaFinite_of_countable
    (S := insert Ωᶜ (range fun n ↦ ((↑) : Ω → ℂ) '' K n)) ((countable_range _).insert _) ?_ ?_
  · rintro t (rfl | ⟨n, rfl⟩)
    · rw [h.measure_compl]; exact ENNReal.zero_lt_top
    · exact h.measure_lt_top (Subtype.coe_image_subset _ _)
        ((K.isCompact n).image continuous_subtypeVal)
  · rw [sUnion_insert, sUnion_range, ← image_iUnion, K.iUnion_eq, image_univ,
      Subtype.range_coe, compl_union_self]

/-- The set `A_K = {ζ | ∃ z ∈ K, dist z ζ < s ζ}` is measurable for compact `K`. -/
theorem measurableSet_nbhd (h : IsLocalPotentialData Ω σ s) {K : Set ℂ} (hKc : IsCompact K) :
    MeasurableSet {ζ | ∃ z ∈ K, dist z ζ < s ζ} := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have e : {ζ | ∃ z ∈ K, dist z ζ < s ζ} = {ζ | infDist ζ K < s ζ} := by
    ext ζ
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, hd⟩
      exact (infDist_le_dist_of_mem hz).trans_lt (by rwa [dist_comm])
    · intro hd
      obtain ⟨z, hz, hzd⟩ := hKc.exists_infDist_eq_dist hne ζ
      exact ⟨z, hz, by rwa [dist_comm, ← hzd]⟩
  rw [e]
  exact measurableSet_lt (continuous_infDist_pt K).measurable h.measurable

/-- The density of the smoothed measure is measurable. -/
theorem measurable_smoothedDensity (h : IsLocalPotentialData Ω σ s) :
    Measurable (smoothedDensity σ s) := by
  have := h.sigmaFinite
  exact (ENNReal.measurable_ofReal.comp (measurable_mollifierKernel_sub
    h.measurable)).lintegral_prod_right'

/-- The smoothed measure is carried by `Ω`. -/
theorem smoothedDensity_eq_zero (h : IsLocalPotentialData Ω σ s) {x : ℂ} (hx : x ∉ Ω) :
    smoothedDensity σ s x = 0 := by
  unfold smoothedDensity
  rw [lintegral_congr_ae (g := fun _ ↦ 0) ?_, lintegral_zero]
  filter_upwards [h.ae_mem] with ζ hζ
  have hd : s ζ ≤ ‖x - ζ‖ := by
    by_contra hcon
    push Not at hcon
    exact hx (h.ball_subset ζ hζ (by rw [mem_ball, dist_eq_norm]; exact hcon))
  simp [mollifierKernel_eq_zero (h.pos ζ hζ) hd]

/-- `∫⁻_S k_r(x − ζ) dx ≤ 1`. -/
private theorem lintegral_ofReal_mollifierKernel_le_one {r : ℝ} (hr : 0 < r) (ζ : ℂ) (S : Set ℂ) :
    ∫⁻ x in S, ENNReal.ofReal (mollifierKernel r (x - ζ)) ≤ 1 := by
  have hint : Integrable (fun x ↦ mollifierKernel r (x - ζ)) :=
    ((contDiff_mollifierKernel r).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollifierKernel hr)).comp_sub_right ζ
  calc ∫⁻ x in S, ENNReal.ofReal (mollifierKernel r (x - ζ))
      ≤ ∫⁻ x, ENNReal.ofReal (mollifierKernel r (x - ζ)) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ x, mollifierKernel r (x - ζ)) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun x ↦ mollifierKernel_nonneg hr _)).symm
    _ = 1 := by
        rw [show (∫ x, mollifierKernel r (x - ζ)) = 1 from integral_mollifierKernel_sub hr ζ]
        simp

/-- The smoothed measure is finite on compact subsets of `Ω`. -/
theorem lintegral_smoothedDensity_lt_top (h : IsLocalPotentialData Ω σ s) {K : Set ℂ} (hK : K ⊆ Ω)
    (hKc : IsCompact K) : ∫⁻ x in K, smoothedDensity σ s x < ∞ := by
  have := h.sigmaFinite
  set A := {ζ | ∃ z ∈ K, dist z ζ < s ζ}
  have hm := ENNReal.measurable_ofReal.comp (measurable_mollifierKernel_sub h.measurable)
  calc ∫⁻ x in K, smoothedDensity σ s x
      = ∫⁻ x in K, ∫⁻ ζ, ENNReal.ofReal (mollifierKernel (s ζ) (x - ζ)) ∂σ := rfl
    _ = ∫⁻ ζ, (∫⁻ x in K, ENNReal.ofReal (mollifierKernel (s ζ) (x - ζ))) ∂σ :=
        lintegral_lintegral_swap (f := fun x ζ ↦ ENNReal.ofReal (mollifierKernel (s ζ) (x - ζ)))
          (μ := volume.restrict K) (ν := σ) hm.aemeasurable
    _ ≤ ∫⁻ ζ, A.indicator 1 ζ ∂σ := by
        refine lintegral_mono_ae ?_
        filter_upwards [h.ae_mem] with ζ hζ
        by_cases hA : ζ ∈ A
        · rw [indicator_of_mem hA, Pi.one_apply]
          exact lintegral_ofReal_mollifierKernel_le_one (h.pos ζ hζ) ζ K
        · rw [indicator_of_notMem hA]
          refine le_of_eq ?_
          rw [← lintegral_zero (μ := volume.restrict K)]
          refine setLIntegral_congr_fun hKc.measurableSet fun x hx ↦ ?_
          have hd : s ζ ≤ ‖x - ζ‖ := by
            by_contra hcon
            push Not at hcon
            exact hA ⟨x, hx, by rwa [dist_eq_norm]⟩
          simp [mollifierKernel_eq_zero (h.pos ζ hζ) hd]
    _ ≤ ∫⁻ _ in A, 1 ∂σ := lintegral_indicator_le _ _
    _ = σ A := by rw [setLIntegral_const, one_mul]
    _ < ∞ := h.measure_nbhd_lt_top K hK hKc

/-- The local potential is nonnegative. -/
theorem localPotential_nonneg (h : IsLocalPotentialData Ω σ s) (z : ℂ) :
    0 ≤ localPotential σ s z := by
  unfold localPotential
  refine integral_nonneg_of_ae ?_
  filter_upwards [h.ae_mem, h.ae_ne z] with ζ hζ hζz
  exact mollifierPotential_nonneg (h.pos ζ hζ) (sub_ne_zero.2 hζz.symm)

/-- Pointwise bound on the singular part: for `‖z − ζ‖ < ρ ≤ 1`,
`G_{s ζ}(z − ζ) ≤ Λ (1 + log (1/‖z − ζ‖))`. -/
private theorem mollifierPotential_le_one_add_log {C₀ S r : ℝ}
    (hC : ∀ s : ℝ, 0 < s → ∀ x : ℂ, x ≠ 0 → ‖x‖ < s →
      mollifierPotential s x ≤ (4 * π)⁻¹ * (Real.log (s ^ 2 / ‖x‖ ^ 2) + C₀))
    (hC₀ : 0 ≤ C₀) (hr : 0 < r) (hrS : r ≤ S) {x : ℂ} (hx : x ≠ 0) (hx1 : ‖x‖ < 1) :
    mollifierPotential r x ≤ (4 * π)⁻¹ * (|Real.log (S ^ 2)| + C₀ + 2) *
      (1 + Real.log (1 / ‖x‖)) := by
  have hd : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hL : 0 ≤ Real.log (1 / ‖x‖) :=
    Real.log_nonneg (by rw [le_div_iff₀ hd, one_mul]; exact hx1.le)
  have hπ : 0 ≤ (4 * π)⁻¹ := by have := Real.pi_pos; positivity
  rcases le_or_gt r ‖x‖ with hrx | hrx
  · rw [mollifierPotential_eq_zero hr hrx]
    have : 0 ≤ |Real.log (S ^ 2)| + C₀ + 2 := by positivity
    positivity
  · refine (hC r hr x hx hrx).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hπ
    have h1 : Real.log (r ^ 2 / ‖x‖ ^ 2) = Real.log (r ^ 2) + 2 * Real.log (1 / ‖x‖) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, one_div,
        Real.log_inv]
      push_cast; ring
    have h2 : Real.log (r ^ 2) ≤ Real.log (S ^ 2) :=
      Real.log_le_log (by positivity) (pow_le_pow_left₀ hr.le hrS 2)
    have h3 := le_abs_self (Real.log (S ^ 2))
    rw [h1]
    nlinarith [abs_nonneg (Real.log (S ^ 2))]

/-- The logarithmic dominating function `Λ (1 + log (1/‖z − ζ‖))` on `ball z ρ`. -/
private noncomputable def logDom (Λ ρ : ℝ) (z ζ : ℂ) : ℝ :=
  (ball z ρ).indicator (fun ζ ↦ Λ * (1 + Real.log (1 / ‖z - ζ‖))) ζ

private theorem logDom_nonneg {Λ ρ : ℝ} (hΛ : 0 ≤ Λ) (hρ1 : ρ ≤ 1) (z ζ : ℂ) :
    0 ≤ logDom Λ ρ z ζ := by
  unfold logDom
  by_cases hmem : ζ ∈ ball z ρ
  · rw [indicator_of_mem hmem]
    refine mul_nonneg hΛ ?_
    by_cases hzζ : z - ζ = 0
    · simp [hzζ]
    · have hd : 0 < ‖z - ζ‖ := norm_pos_iff.2 hzζ
      have hd1 : ‖z - ζ‖ < 1 := by
        rw [mem_ball, dist_comm, dist_eq_norm] at hmem; linarith
      have : 0 ≤ Real.log (1 / ‖z - ζ‖) :=
        Real.log_nonneg (by rw [le_div_iff₀ hd, one_mul]; exact hd1.le)
      linarith
  · rw [indicator_of_notMem hmem]

private theorem measurable_logDom (Λ ρ : ℝ) (z : ℂ) : Measurable (logDom Λ ρ z) := by
  change Measurable ((ball z ρ).indicator fun ζ ↦ Λ * (1 + Real.log (1 / ‖z - ζ‖)))
  refine Measurable.indicator ?_ measurableSet_ball
  exact measurable_const.mul (measurable_const.add (Real.measurable_log.comp (by fun_prop)))

/-- `logDom` is integrable with small integral when the log-singularity is small near `z`. -/
private theorem integral_logDom_le {Λ ρ η : ℝ} (hΛ : 0 ≤ Λ) (hη : 0 ≤ η) (hρ1 : ρ ≤ 1) {z : ℂ}
    (hlog : ∫⁻ ζ in ball z ρ, ENNReal.ofReal (1 + Real.log (1 / ‖z - ζ‖)) ∂σ ≤
      ENNReal.ofReal η) :
    Integrable (logDom Λ ρ z) σ ∧ ∫ ζ, logDom Λ ρ z ζ ∂σ ≤ Λ * η := by
  have hlint : ∫⁻ ζ, ENNReal.ofReal (logDom Λ ρ z ζ) ∂σ ≤ ENNReal.ofReal (Λ * η) := by
    have e : (fun ζ ↦ ENNReal.ofReal (logDom Λ ρ z ζ)) = (ball z ρ).indicator
        (fun ζ ↦ ENNReal.ofReal Λ * ENNReal.ofReal (1 + Real.log (1 / ‖z - ζ‖))) := by
      ext ζ
      simp only [logDom]
      by_cases hmem : ζ ∈ ball z ρ
      · rw [indicator_of_mem hmem, indicator_of_mem hmem, ENNReal.ofReal_mul hΛ]
      · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, ENNReal.ofReal_zero]
    rw [e, lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul hΛ]
    gcongr
  have hnn := logDom_nonneg hΛ hρ1 z
  refine ⟨⟨(measurable_logDom Λ ρ z).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hnn)).2 (hlint.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
    (measurable_logDom Λ ρ z).aestronglyMeasurable]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
  rwa [ENNReal.toReal_ofReal (mul_nonneg hΛ hη)] at this

private theorem measurable_mollifierPotential_at (h : IsLocalPotentialData Ω σ s) (z : ℂ) :
    Measurable fun ζ ↦ mollifierPotential (s ζ) (z - ζ) := by
  have : Measurable (fun ζ : ℂ ↦ (fun p : ℂ × ℂ ↦ mollifierPotential (s p.2) (p.1 - p.2)) (z, ζ)) :=
    (measurable_mollifierPotential_sub h.measurable).comp (measurable_const.prodMk measurable_id)
  exact this

/-- The truncation `min (G_{s ζ}(z − ζ)) T` is dominated by `T` on the neighbourhood set. -/
private theorem trunc_bound (h : IsLocalPotentialData Ω σ s) {K₀ : Set ℂ} {T : ℝ} (hT0 : 0 ≤ T) :
    ∀ z ∈ K₀, ∀ᵐ ζ ∂σ, ‖min (mollifierPotential (s ζ) (z - ζ)) T‖ ≤
      {ζ | ∃ z ∈ K₀, dist z ζ < s ζ}.indicator (fun _ ↦ T) ζ := by
  intro z hz
  filter_upwards [h.ae_mem, h.ae_ne z] with ζ hζ hne
  have hmin0 : 0 ≤ min (mollifierPotential (s ζ) (z - ζ)) T :=
    le_min (mollifierPotential_nonneg (h.pos ζ hζ) (sub_ne_zero.2 hne.symm)) hT0
  rw [Real.norm_eq_abs, abs_of_nonneg hmin0]
  by_cases hζA : ζ ∈ {ζ | ∃ z ∈ K₀, dist z ζ < s ζ}
  · rw [indicator_of_mem hζA]; exact min_le_right _ _
  · rw [indicator_of_notMem hζA]
    have hd : s ζ ≤ ‖z - ζ‖ := by
      rw [← dist_eq_norm]; by_contra hcon; exact hζA ⟨z, hz, not_le.1 hcon⟩
    rw [mollifierPotential_eq_zero (h.pos ζ hζ) hd, min_eq_left hT0]

private theorem integrable_trunc (h : IsLocalPotentialData Ω σ s) {K₀ : Set ℂ} (hK : K₀ ⊆ Ω)
    (hKc : IsCompact K₀) {T : ℝ} (hT0 : 0 ≤ T) {z : ℂ} (hz : z ∈ K₀) :
    Integrable (fun ζ ↦ min (mollifierPotential (s ζ) (z - ζ)) T) σ :=
  Integrable.mono' ((integrable_indicator_iff (h.measurableSet_nbhd hKc)).2
    (integrableOn_const (h.measure_nbhd_lt_top K₀ hK hKc).ne))
      ((h.measurable_mollifierPotential_at z).min measurable_const).aestronglyMeasurable
      (h.trunc_bound hT0 z hz)

/-- The tail `G − min G T` is dominated by `logDom`. -/
private theorem tail_bound (h : IsLocalPotentialData Ω σ s) {C₀ S ρ Λ T : ℝ}
    (hC : ∀ s : ℝ, 0 < s → ∀ x : ℂ, x ≠ 0 → ‖x‖ < s →
      mollifierPotential s x ≤ (4 * π)⁻¹ * (Real.log (s ^ 2 / ‖x‖ ^ 2) + C₀))
    (hC₀ : 0 ≤ C₀) (hS : ∀ ζ, s ζ ≤ S) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hΛ : Λ = (4 * π)⁻¹ * (|Real.log (S ^ 2)| + C₀ + 2))
    (hT : T = max 0 ((4 * π)⁻¹ * (Real.log (S ^ 2 / ρ ^ 2) + C₀)))
    (z ζ : ℂ) (hζ : ζ ∈ Ω) (hne : ζ ≠ z) :
    0 ≤ mollifierPotential (s ζ) (z - ζ) - min (mollifierPotential (s ζ) (z - ζ)) T ∧
      mollifierPotential (s ζ) (z - ζ) - min (mollifierPotential (s ζ) (z - ζ)) T ≤
        logDom Λ ρ z ζ := by
  have hT0 : 0 ≤ T := hT ▸ le_max_left _ _
  have hf0' := mollifierPotential_nonneg (h.pos ζ hζ) (sub_ne_zero.2 hne.symm)
  have hsζ := h.pos ζ hζ
  have hne' : z - ζ ≠ 0 := sub_ne_zero.2 hne.symm
  refine ⟨sub_nonneg.2 (min_le_left _ _), ?_⟩
  by_cases hb : ‖z - ζ‖ < ρ
  · have hmem : ζ ∈ ball z ρ := by rw [mem_ball, dist_comm, dist_eq_norm]; exact hb
    simp only [logDom, indicator_of_mem hmem]
    calc mollifierPotential (s ζ) (z - ζ) - min (mollifierPotential (s ζ) (z - ζ)) T
        ≤ mollifierPotential (s ζ) (z - ζ) :=
          sub_le_self _ (le_min hf0' hT0)
      _ ≤ Λ * (1 + Real.log (1 / ‖z - ζ‖)) := by
          rw [hΛ]; exact mollifierPotential_le_one_add_log hC hC₀ hsζ (hS ζ) hne' (hb.trans_le hρ1)
  · have hnmem : ζ ∉ ball z ρ := by
      rw [mem_ball, dist_comm, dist_eq_norm]; exact hb
    simp only [logDom, indicator_of_notMem hnmem]
    have hfT : mollifierPotential (s ζ) (z - ζ) ≤ T := by
      rcases le_or_gt (s ζ) ‖z - ζ‖ with hd | hd
      · rw [mollifierPotential_eq_zero hsζ hd]; exact hT0
      · refine ((hC (s ζ) hsζ (z - ζ) hne' hd).trans ?_).trans (hT ▸ le_max_right _ _)
        have hπ : 0 ≤ (4 * π)⁻¹ := by have := Real.pi_pos; positivity
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hπ
        refine Real.log_le_log (by positivity) ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : s ζ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hsζ.le (hS ζ) 2
        have h2 : ρ ^ 2 ≤ ‖z - ζ‖ ^ 2 := pow_le_pow_left₀ hρ.le (not_lt.1 hb) 2
        nlinarith [pow_pos hρ 2, pow_pos hsζ 2]
    rw [min_eq_left hfT, sub_self]

/-- Continuity of the truncated part of the local potential. -/
private theorem tendsto_integral_trunc (h : IsLocalPotentialData Ω σ s) {z₀ : ℂ} {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hr₀Ω : closedBall z₀ r₀ ⊆ Ω) {T : ℝ} (hT0 : 0 ≤ T) :
    Tendsto (fun z ↦ ∫ ζ, min (mollifierPotential (s ζ) (z - ζ)) T ∂σ) (𝓝 z₀)
      (𝓝 (∫ ζ, min (mollifierPotential (s ζ) (z₀ - ζ)) T ∂σ)) := by
  have hK₀c : IsCompact (closedBall z₀ r₀) := isCompact_closedBall _ _
  have hAi : Integrable ({ζ | ∃ z ∈ closedBall z₀ r₀, dist z ζ < s ζ}.indicator fun _ ↦ T) σ :=
    (integrable_indicator_iff (h.measurableSet_nbhd hK₀c)).2
      (integrableOn_const (h.measure_nbhd_lt_top _ hr₀Ω hK₀c).ne)
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun z ↦
      ((h.measurable_mollifierPotential_at z).min measurable_const).aestronglyMeasurable) ?_ hAi ?_
  · filter_upwards [closedBall_mem_nhds z₀ hr₀] with z hz using h.trunc_bound hT0 z hz
  · filter_upwards [h.ae_mem, h.ae_ne z₀] with ζ hζ hne
    have hopen : IsOpen {p : ℝ × ℂ | 0 < p.1 ∧ p.2 ≠ 0} :=
      (isOpen_lt continuous_const continuous_fst : IsOpen {p : ℝ × ℂ | 0 < p.1}).inter
        (isOpen_ne_fun continuous_snd continuous_const : IsOpen {p : ℝ × ℂ | p.2 ≠ 0})
    have hmem : (s ζ, z₀ - ζ) ∈ {p : ℝ × ℂ | 0 < p.1 ∧ p.2 ≠ 0} :=
      ⟨h.pos ζ hζ, sub_ne_zero.2 hne.symm⟩
    have hca : ContinuousAt (Function.uncurry mollifierPotential) (s ζ, z₀ - ζ) :=
      continuousOn_mollifierPotential.continuousAt (hopen.mem_nhds hmem)
    have hc2 : ContinuousAt (fun z : ℂ ↦ mollifierPotential (s ζ) (z - ζ)) z₀ :=
      hca.comp (f := fun z : ℂ ↦ (s ζ, z - ζ))
        (continuousAt_const.prodMk (continuousAt_id.sub continuousAt_const))
    exact Filter.Tendsto.min hc2.tendsto (tendsto_const_nhds (x := T))

/-- At a point of `Ω` the integral which defines the local potential converges. -/
theorem integrable_mollifierPotential (h : IsLocalPotentialData Ω σ s) {z : ℂ} (hz : z ∈ Ω) :
    Integrable (fun ζ ↦ mollifierPotential (s ζ) (z - ζ)) σ := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_mollifierPotential_le_log
  obtain ⟨S, hS⟩ := h.exists_le
  have hzs : {z} ⊆ Ω := singleton_subset_iff.2 hz
  obtain ⟨δ, hδ, hlog⟩ := h.exists_setLIntegral_log_le _ hzs isCompact_singleton 1 one_pos
  set ρ := min δ 1
  have hρ : 0 < ρ := lt_min hδ one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  set Λ := (4 * π)⁻¹ * (|Real.log (S ^ 2)| + C₀ + 2) with hΛdef
  have hΛ : 0 ≤ Λ := by positivity
  set T := max 0 ((4 * π)⁻¹ * (Real.log (S ^ 2 / ρ ^ 2) + C₀)) with hTdef
  have hT0 : 0 ≤ T := le_max_left _ _
  have hdom := (integral_logDom_le (σ := σ) (z := z) hΛ zero_le_one hρ1
    ((lintegral_mono_set (ball_subset_ball (min_le_left _ _))).trans (hlog z rfl))).1
  have htail : Integrable (fun ζ ↦
      mollifierPotential (s ζ) (z - ζ) - min (mollifierPotential (s ζ) (z - ζ)) T) σ := by
    refine hdom.mono' ((h.measurable_mollifierPotential_at z).sub
      ((h.measurable_mollifierPotential_at z).min measurable_const)).aestronglyMeasurable ?_
    filter_upwards [h.ae_mem, h.ae_ne z] with ζ h1 h2
    obtain ⟨a, b⟩ := h.tail_bound hC hC₀ hS hρ hρ1 hΛdef hTdef z ζ h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg a]; exact b
  refine ((h.integrable_trunc hzs isCompact_singleton hT0 rfl).add htail).congr
    (Eventually.of_forall fun ζ ↦ ?_)
  simp

/-- The local potential is its truncation at the height `T` plus a tail which is small if the
logarithmic integrals of `σ` near the point are small. -/
private theorem localPotential_eq_trunc_add_tail (h : IsLocalPotentialData Ω σ s)
    {C₀ S ρ Λ T η r₀ : ℝ} {z₀ z : ℂ} [SigmaFinite σ]
    (hC : ∀ s : ℝ, 0 < s → ∀ x : ℂ, x ≠ 0 → ‖x‖ < s →
      mollifierPotential s x ≤ (4 * π)⁻¹ * (Real.log (s ^ 2 / ‖x‖ ^ 2) + C₀))
    (hC₀ : 0 ≤ C₀) (hS : ∀ z, s z ≤ S) (hr₀Ω : closedBall z₀ r₀ ⊆ Ω) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hΛdef : Λ = (4 * π)⁻¹ * (|Real.log (S ^ 2)| + C₀ + 2))
    (hTdef : T = max 0 ((4 * π)⁻¹ * (Real.log (S ^ 2 / ρ ^ 2) + C₀))) (hη : 0 ≤ η)
    (hz : z ∈ closedBall z₀ r₀)
    (hlog : ∫⁻ ζ in ball z ρ, ENNReal.ofReal (1 + Real.log (1 / ‖z - ζ‖)) ∂σ
      ≤ ENNReal.ofReal η) :
    localPotential σ s z = (∫ ζ, min (mollifierPotential (s ζ) (z - ζ)) T ∂σ) +
        ∫ ζ, (mollifierPotential (s ζ) (z - ζ) - min (mollifierPotential (s ζ) (z - ζ)) T) ∂σ ∧
      0 ≤ ∫ ζ, (mollifierPotential (s ζ) (z - ζ) - min (mollifierPotential (s ζ) (z - ζ)) T) ∂σ ∧
      ∫ ζ, (mollifierPotential (s ζ) (z - ζ) - min (mollifierPotential (s ζ) (z - ζ)) T) ∂σ
        ≤ Λ * η := by
  have hΛ : 0 ≤ Λ := by have := Real.pi_pos; rw [hΛdef]; positivity
  have hT0 : 0 ≤ T := hTdef ▸ le_max_left _ _
  have hK₀c : IsCompact (closedBall z₀ r₀) := isCompact_closedBall _ _
  have hφ := integral_logDom_le (σ := σ) (z := z) hΛ hη hρ1 hlog
  have hfm := h.measurable_mollifierPotential_at
  have hti : Integrable (fun ζ ↦
      mollifierPotential (s ζ) (z - ζ) - min (mollifierPotential (s ζ) (z - ζ)) T) σ := by
    refine Integrable.mono' hφ.1
      ((hfm z).sub ((hfm z).min measurable_const)).aestronglyMeasurable ?_
    filter_upwards [h.ae_mem, h.ae_ne z] with ζ h1 h2
    obtain ⟨a, b⟩ := h.tail_bound hC hC₀ hS hρ hρ1 hΛdef hTdef z ζ h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg a]; exact b
  refine ⟨?_, integral_nonneg_of_ae ?_, (integral_mono_ae hti hφ.1 ?_).trans hφ.2⟩
  · rw [← integral_add (h.integrable_trunc hr₀Ω hK₀c hT0 hz) hti]
    simp only [localPotential]
    congr 1; ext ζ; ring
  · filter_upwards [h.ae_mem, h.ae_ne z] with ζ h1 h2
    exact (h.tail_bound hC hC₀ hS hρ hρ1 hΛdef hTdef z ζ h1 h2).1
  · filter_upwards [h.ae_mem, h.ae_ne z] with ζ h1 h2
    exact (h.tail_bound hC hC₀ hS hρ hρ1 hΛdef hTdef z ζ h1 h2).2

/-- The local potential is continuous on `Ω`. -/
theorem continuousOn_localPotential (h : IsLocalPotentialData Ω σ s) :
    ContinuousOn (localPotential σ s) Ω := by
  have := h.sigmaFinite
  intro z₀ hz₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨C₀, hC₀, hC⟩ := exists_mollifierPotential_le_log
  obtain ⟨S, hS⟩ := h.exists_le
  obtain ⟨r₀, hr₀, hr₀Ω⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ closedBall z₀ r₀ ⊆ Ω := by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 h.isOpen z₀ hz₀
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hεU⟩
  have hK₀c : IsCompact (closedBall z₀ r₀) := isCompact_closedBall _ _
  rw [Metric.continuousAt_iff]
  intro ε hε
  set Λ := (4 * π)⁻¹ * (|Real.log (S ^ 2)| + C₀ + 2) with hΛdef
  have : 0 ≤ Λ := by have := Real.pi_pos; positivity
  set η := ε / (3 * (Λ + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hΛη : Λ * η < ε / 3 := by
    rw [hηdef, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨δ, hδ, hlog'⟩ := h.exists_setLIntegral_log_le _ hr₀Ω hK₀c η hη
  set ρ := min δ 1
  have hρ : 0 < ρ := lt_min hδ one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hlog := fun z hz ↦
    (lintegral_mono_set (ball_subset_ball (min_le_left δ 1))).trans (hlog' z hz)
  set T := max 0 ((4 * π)⁻¹ * (Real.log (S ^ 2 / ρ ^ 2) + C₀)) with hTdef
  have hT0 : 0 ≤ T := le_max_left _ _
  have hsplit := fun z (hz : z ∈ closedBall z₀ r₀) ↦
    h.localPotential_eq_trunc_add_tail hC hC₀ hS hr₀Ω hρ hρ1 hΛdef hTdef hη.le hz (hlog z hz)
  have hcont := h.tendsto_integral_trunc hr₀ hr₀Ω hT0
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.tendsto_nhds_nhds.1 hcont (ε / 3) (by positivity)
  refine ⟨min δ₂ r₀, lt_min hδ₂ hr₀, fun z hz ↦ ?_⟩
  have hzK : z ∈ closedBall z₀ r₀ := by
    rw [mem_closedBall]; exact (hz.trans_le (min_le_right _ _)).le
  have hz₀K : z₀ ∈ closedBall z₀ r₀ := mem_closedBall_self hr₀.le
  have h1 := hδ₂' (hz.trans_le (min_le_left _ _))
  rw [Real.dist_eq] at h1 ⊢
  obtain ⟨ea, a1, a2⟩ := hsplit z hzK
  obtain ⟨eb, b1, b2⟩ := hsplit z₀ hz₀K
  rw [ea, eb]
  rw [abs_lt] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

end IsLocalPotentialData

end AnalysisToolkit
