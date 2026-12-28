/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Pluripotential.Equilibrium
public import AnalysisToolkit.Pluripotential.Localization

/-!
# The Monge–Ampère measure of the envelope and the limit of the Bergman measures

Let `K ⊆ ℝⁿ ⊆ ℂⁿ` be compact, `μ` a finite measure on `K` and `φ` a weight, continuous on `ℂⁿ`. Let
`V` be the envelope of `φ` on `K`. The hypotheses are: `V` is finite with logarithmic growth
(`HasGrowthBound`) and continuous, and `(μ, φ)` has the Bernstein–Markov property.

## Main results

* `exists_mongeAmpereMeasure`: there is a probability measure `m` carried by `K` which is the limit
  of the Monge–Ampère densities of every decreasing sequence of smooth plurisubharmonic functions
  with limit `V` on an open set.
* `tendsto_bergman`, the theorem of Berman, Boucksom and Witt Nyström: the Bergman measures
  `N_k⁻¹ B_k μ` converge to the Monge–Ampère measure of `V`.
* `exists_tendsto_bergman`: the existence of the measure and the convergence in one statement (here
  for the decreasing sequences on `ℂⁿ`; `exists_mongeAmpereMeasure` is also for those on an open
  set).

For the weight `0` and a convex set with interior points the first two hypotheses are
`hasGrowthBound_of_interior` and `continuous_polyEnvelope_convex`; the Bernstein–Markov property has
to be proved for each measure.

## The proof

* Take smooth plurisubharmonic `v_i → V` uniformly with `|v_i - log (1 + ‖z‖²)| ≤ C`. Their
  densities are probabilities (`IsSmoothPsh.integral_maDensity_eq_one`) and they are tight, so by
  Prokhorov a subsequence converges weakly to a probability `m`
  (`exists_subseq_tendsto_integral_maDensity`).
* `m` is carried by `ℝⁿ`: compare with the Bergman measures of `μ` for a plurisubharmonic function
  which vanishes on `K` and is positive near a given ball outside `ℝⁿ`
  (`exists_isSmoothPsh_eq_zero`, `measure_compl_range_toCn_eq_zero`).
* By Dini the given decreasing sequence converges locally uniformly, hence its densities have the
  same limit as those of the `v_i` (`tendsto_integral_maDensity_sub`).
* The Bergman measures converge to `m` (`tendsto_bergman_of_range_toCn`). They are carried by `K`,
  so `m` is. By `IsMongeAmpereLimit.unique` every probability measure in `tendsto_bergman` is `m`.

**Provenance.** `Pluripotential/Existence.lean` of MR4348905 (same author, Apache-2.0). The measure
is carried by `K` and not only by `ℝⁿ`, the admissibility is a consequence of the other hypotheses,
and `tendsto_bergman` (there in `Pluripotential/Equilibrium.lean`) has fewer hypotheses;
`exists_tendsto_bergman` is new.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace AnalysisToolkit.Pluripotential

variable {n : ℕ}

/-- A smooth plurisubharmonic function which differs from `log (1 + ‖z‖²)` by a bounded function
has Monge–Ampère mass `1`. -/
theorem IsSmoothPsh.integral_maDensity_eq_one {u : Cn n → ℝ} (hu : IsSmoothPsh u) {C : ℝ}
    (hC : ∀ z, |u z - logWeight z| ≤ C) : ∫ z, maDensity u z = 1 := by
  obtain ⟨hi, hle⟩ := hu.integral_maDensity_le (L := 1) zero_le_one
    ⟨C, fun z ↦ by linarith [(abs_le.1 (hC z)).2]⟩
  refine le_antisymm (by simpa using hle) (le_of_forall_pos_le_add fun η hη ↦ ?_)
  obtain ⟨R, hR⟩ := exists_le_setIntegral_maDensity (n := n) C hη
  have h1 := setIntegral_le_integral (s := ball (0 : Cn n) R) hi
    (Eventually.of_forall hu.maDensity_nonneg)
  linarith [hR u hu hC]

/-- Prokhorov: the densities of smooth plurisubharmonic functions with `|u_i - log (1 + ‖z‖²)| ≤ C`
have a subsequence which converges to a probability measure, tested with the continuous functions of
compact support. -/
theorem exists_subseq_tendsto_integral_maDensity {u : ℕ → Cn n → ℝ} (hu : ∀ i, IsSmoothPsh (u i))
    {C : ℝ} (hC : ∀ i z, |u i z - logWeight z| ≤ C) :
    ∃ (m : Measure (Cn n)) (s : ℕ → ℕ), IsProbabilityMeasure m ∧ StrictMono s ∧
      ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun i ↦ ∫ z, f z * maDensity (u (s i)) z) atTop (𝓝 (∫ z, f z ∂m)) := by
  have hi (i : ℕ) : Integrable (maDensity (u i)) := ((hu i).integral_maDensity_le (L := 1)
    zero_le_one ⟨C, fun z ↦ by linarith [(abs_le.1 (hC i z)).2]⟩).1
  have hme (i : ℕ) : Measurable fun z ↦ ENNReal.ofReal (maDensity (u i) z) :=
    (continuous_maDensity (hu i).contDiff).measurable.ennreal_ofReal
  set ν : ℕ → Measure (Cn n) := fun i ↦ volume.withDensity fun z ↦
    ENNReal.ofReal (maDensity (u i) z) with hν
  have hset (i : ℕ) {A : Set (Cn n)} (hA : MeasurableSet A) :
      ν i A = ENNReal.ofReal (∫ z in A, maDensity (u i) z) := by
    rw [hν, withDensity_apply _ hA, ofReal_integral_eq_lintegral_ofReal (hi i).integrableOn
      (Eventually.of_forall (hu i).maDensity_nonneg)]
  have hp (i : ℕ) : IsProbabilityMeasure (ν i) := ⟨by
    rw [hset i .univ, setIntegral_univ, (hu i).integral_maDensity_eq_one (hC i),
      ENNReal.ofReal_one]⟩
  set P : ℕ → ProbabilityMeasure (Cn n) := fun i ↦ ⟨ν i, hp i⟩
  have ht : IsTightMeasureSet {((μ : ProbabilityMeasure (Cn n)) : Measure (Cn n)) |
      μ ∈ range P} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε := by
      rcases eq_or_ne ε ∞ with rfl | h
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, (ENNReal.ofReal_toReal h).le⟩
    obtain ⟨R, hR⟩ := exists_le_setIntegral_maDensity (n := n) C hη
    refine ⟨closedBall 0 R, isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine le_trans ?_ hηε
    change ν i _ ≤ _ -- the measure of the probability measure `P i` is `ν i`
    refine (measure_mono (compl_subset_compl.2 ball_subset_closedBall)).trans ?_
    rw [hset i measurableSet_ball.compl, setIntegral_compl measurableSet_ball (hi i),
      (hu i).integral_maDensity_eq_one (hC i)]
    exact ENNReal.ofReal_le_ofReal (by linarith [hR (u i) (hu i) (hC i)])
  obtain ⟨m, -, s, hs, hm⟩ := (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq
    fun i ↦ subset_closure (mem_range_self i)
  refine ⟨m, s, inferInstance, hs, fun f hf hfc ↦ ?_⟩
  obtain ⟨B, hB⟩ := hf.bounded_above_of_compact_support hfc
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hm
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf B hB)
  refine h.congr fun i ↦ ?_
  -- the measure of `P (s i)` is `ν (s i)`, the bounded function is `f`
  change ∫ z, f z ∂ν (s i) = _
  rw [hν]
  beta_reduce
  rw [integral_withDensity_eq_integral_toReal_smul (hme _)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [ENNReal.toReal_ofReal ((hu (s i)).maDensity_nonneg z), smul_eq_mul, mul_comm]

/-- For every radius `r` there is a nonnegative smooth plurisubharmonic function of logarithmic
growth which vanishes on the ball of radius `r` of `ℝⁿ` and whose zeros in the ball of radius `r` of
`ℂⁿ` are real. -/
theorem exists_isSmoothPsh_eq_zero (r : ℝ) :
    ∃ (h : Cn n → ℝ) (B : ℝ), IsSmoothPsh h ∧ 0 ≤ B ∧ HasLogGrowth B h ∧ (∀ z, 0 ≤ h z) ∧
      (∀ x : Rn n, ‖x‖ ≤ r → h (toCn x) = 0) ∧
      ∀ z, ‖z‖ ≤ r → h z = 0 → z ∈ range (toCn : Rn n → Cn n) := by
  obtain ⟨ρ, hρ1, hrρ⟩ : ∃ ρ : ℝ, 1 ≤ ρ ∧ r ≤ ρ := ⟨max r 1, le_max_right _ _, le_max_left _ _⟩
  have h0 : IsSmoothPsh fun z : Cn n ↦ ‖imCn z‖ ^ 2 := by
    have h := isSmoothPsh_comp_reCn_add (n := n) (g := fun _ ↦ 0) contDiff_const (Λ := 1)
      fun x ↦ by
        have h : fderiv ℝ (fderiv ℝ fun _ : Rn n ↦ (0 : ℝ)) x = 0 := by simp
        rw [h]
        exact ContinuousLinearMap.opNorm_zero.le.trans zero_le_one
    simpa using h
  have hin (z : Cn n) (ρ : ℝ) : z ∈ closedBall (0 : Cn n) ρ ↔ ‖z‖ ≤ ρ := by simp
  obtain ⟨L, hL, H⟩ := exists_isSmoothPsh_eqOn_closedBall (n := n) (r := ρ) (R := ρ + 1)
    (by linarith) (by linarith) ((ρ + 1) ^ 2)
  obtain ⟨g, hg, hgL, hgw, hge, hout⟩ := H 0 univ isOpen_univ (subset_univ _) _
    (h0.isSmoothPshOn univ) fun z hz ↦ by
      rw [abs_of_nonneg (by positivity)]
      have := (norm_imCn_le z).trans ((hin z _).1 hz)
      gcongr
  refine ⟨g, L, hg, hL, hgL, fun z ↦ ?_, fun x hx ↦ ?_, fun z hz hz0 ↦ ?_⟩
  · by_cases hz : z ∈ closedBall (0 : Cn n) (ρ + 1)
    · exact (by positivity : (0 : ℝ) ≤ ‖imCn z‖ ^ 2).trans (hge z hz)
    · exact (by positivity : (0 : ℝ) ≤ (ρ + 1) ^ 2).trans (hout z hz)
  · rw [hgw _ ((hin _ _).2 (by rw [norm_toCn]; exact hx.trans hrρ)), imCn_toCn]
    simp
  · rw [hgw z ((hin _ _).2 (hz.trans hrρ))] at hz0
    have h1 : imCn z = 0 := by simpa using hz0
    have h2 : toCn (0 : Rn n) = 0 := by ext; simp [toCn]
    exact ⟨reCn z, by simpa [h1, h2] using toCn_reCn_add_I_smul z⟩

variable {K : Set (Cn n)} {φ : Cn n → ℝ}

/-- A weak limit of the Monge–Ampère densities of functions which converge locally uniformly to the
envelope of `K ⊆ ℝⁿ` is carried by `ℝⁿ`. -/
theorem measure_compl_range_toCn_eq_zero {μ : Measure (Cn n)} [IsFiniteMeasure μ]
    (hK : IsCompact K) (hKr : K ⊆ range toCn) (hμ : μ Kᶜ = 0) (hφ : Continuous φ)
    (hgr : HasGrowthBound K φ)
    (hBM : HasBernsteinMarkov μ K φ) {e : (k : ℕ) → Idx n k → MvPolynomial (Fin n) ℂ}
    (he : ∀ k, 1 ≤ k → IsPolyONB μ φ k (e k)) {u : ℕ → Cn n → ℝ} (hu : ∀ i, IsSmoothPsh (u i))
    (hug : ∀ i, HasLogGrowth 1 (u i))
    (hlim : TendstoLocallyUniformly u (polyEnvelope K φ) atTop) {m : Measure (Cn n)}
    [IsFiniteMeasure m]
    (hm : ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ z, f z * maDensity (u i) z) atTop (𝓝 (∫ z, f z ∂m))) :
    m (range toCn)ᶜ = 0 := by
  obtain ⟨rK, hrK⟩ := hK.isBounded.subset_closedBall (0 : Cn n)
  have key (N : ℕ) : ∀ᵐ z ∂m, ‖z‖ ≤ N → z ∈ range (toCn : Rn n → Cn n) := by
    set r : ℝ := max rK (N + 1)
    have hr : 0 < r := lt_max_of_lt_right (by positivity)
    obtain ⟨h, B, hh, -, hhB, hh0, hhr, hhz⟩ := exists_isSmoothPsh_eq_zero (n := n) r
    let χ : ContDiffBump (0 : Cn n) := ⟨r, r + 1, hr, lt_add_one _⟩
    have hF : Continuous fun z ↦ χ z * h z := χ.continuous.mul hh.contDiff.continuous
    have hFc : HasCompactSupport fun z ↦ χ z * h z := χ.hasCompactSupport.mul_right
    have hF0 : ∀ z, 0 ≤ χ z * h z := fun z ↦ mul_nonneg χ.nonneg (hh0 z)
    have hzero (k : ℕ) : ∫ z, h z * bergmanFun φ k (e k) z ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [mem_ae_iff.2 hμ] with z hz
      obtain ⟨x, rfl⟩ := hKr hz
      have h1 : ‖x‖ ≤ r := by
        have := hrK hz
        rw [mem_closedBall_zero_iff, norm_toCn] at this
        exact this.trans (le_max_left _ _)
      simp [hhr x h1]
    have hle : ∫ z, χ z * h z ∂m ≤ 0 := le_of_forall_pos_le_add fun δ hδ ↦ by
      obtain ⟨k₀, i₀, H⟩ := exists_forall_le_integral_bergman hK hμ hφ hgr hBM he hu hug hlim
        hh hhB (M := 0) (by simpa using hh0) χ.contDiff χ.hasCompactSupport
        (fun z ↦ ⟨χ.nonneg, χ.le_one⟩) hδ
      refine le_of_tendsto (hm _ hF hFc) ?_
      filter_upwards [eventually_ge_atTop i₀] with i hi
      have := H k₀ le_rfl i hi
      rw [hzero, mul_zero] at this
      simp only [add_zero] at this
      linarith
    have h0 := (integral_eq_zero_iff_of_nonneg hF0 (hF.integrable_of_hasCompactSupport hFc)).1
      (le_antisymm hle (integral_nonneg hF0))
    filter_upwards [h0] with z hz hzN
    have h1 : ‖z‖ ≤ r := hzN.trans ((by linarith : (N : ℝ) ≤ N + 1).trans (le_max_right _ _))
    have h2 : χ z = 1 := χ.one_of_mem_closedBall (by simpa using h1)
    refine hhz z h1 ?_
    simpa [h2] using hz
  have : ∀ᵐ z ∂m, z ∈ range (toCn : Rn n → Cn n) := by
    filter_upwards [ae_all_iff.2 key] with z hz
    exact hz ⌈‖z‖⌉₊ (Nat.le_ceil _)
  exact mem_ae_iff.1 this

/-- `exists_mongeAmpereMeasure` with a measure carried by `ℝⁿ`. -/
private theorem exists_mongeAmpereMeasure_range {μ : Measure (Cn n)} [IsFiniteMeasure μ]
    (hK : IsCompact K) (hKr : K ⊆ range toCn) (hμ : μ Kᶜ = 0) (hφ : Continuous φ)
    (hgr : HasGrowthBound K φ) (hV : Continuous (polyEnvelope K φ))
    (hBM : HasBernsteinMarkov μ K φ) :
    ∃ m : Measure (Cn n), IsProbabilityMeasure m ∧ m (range toCn)ᶜ = 0 ∧
      ∀ (W : Set (Cn n)) (u : ℕ → Cn n → ℝ), IsOpen W → (∀ j, IsSmoothPshOn (u j) W) →
        (∀ z ∈ W, Antitone fun j ↦ u j z) →
        (∀ z ∈ W, Tendsto (fun j ↦ u j z) atTop (𝓝 (polyEnvelope K φ z))) →
        ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ W →
          Tendsto (fun j ↦ ∫ z, f z * maDensity (u j) z) atTop (𝓝 (∫ z, f z ∂m)) := by
  have hbdd : BddBelow (φ '' K) := (hK.image hφ).bddBelow
  obtain ⟨v, hv, -, hvb, hvu⟩ := (isSubmean_polyEnvelope hgr hbdd hV).exists_antitone
    (uniformContinuous_polyEnvelope hK hφ.continuousOn hgr hV)
  obtain ⟨C₁, hC₁⟩ := hgr.hasLogGrowth
  obtain ⟨C₂, hC₂⟩ := exists_logWeight_sub_le_polyEnvelope hK.isBounded hbdd hgr
  have hvC (i : ℕ) (z : Cn n) : |v i z - logWeight z| ≤ max (C₁ + 1) C₂ := by
    have h1 := hC₁ z
    have h2 := hC₂ z
    have h3 := hvb i z
    rw [abs_le]
    constructor <;> linarith [le_max_left (C₁ + 1) C₂, le_max_right (C₁ + 1) C₂]
  obtain ⟨m, s, hm1, hs, hm⟩ := exists_subseq_tendsto_integral_maDensity hv hvC
  have hw : TendstoUniformly (fun i ↦ v (s i)) (polyEnvelope K φ) atTop := fun U hU ↦
    hs.tendsto_atTop.eventually (hvu U hU)
  choose! e he using fun k (hk : 1 ≤ k) ↦
    (hBM.isAdmissible hgr hk).exists_isPolyONB
  refine ⟨m, hm1, measure_compl_range_toCn_eq_zero hK hKr hμ hφ hgr hBM he (fun i ↦ hv (s i))
    (fun i ↦ ⟨max (C₁ + 1) C₂, fun z ↦ by linarith [(abs_le.1 (hvC (s i) z)).2]⟩)
    hw.tendstoLocallyUniformly hm, fun W u hW hu ha hl f hf hfc hfW ↦ ?_⟩
  have h1 := tendsto_integral_maDensity_sub hW hu
    (fun j ↦ (hv (s j)).isSmoothPshOn W)
    (Antitone.tendstoLocallyUniformlyOn_of_forall_tendsto (fun j ↦ (hu j).1.continuousOn) ha
      hV.continuousOn hl)
    hw.tendstoLocallyUniformly.tendstoLocallyUniformlyOn hf hfc hfW
  simpa using h1.add (hm f hf hfc)

/-- A measure which is the limit of the densities of the decreasing sequences on every open set
satisfies `IsMongeAmpereLimit` with the constant of `maDensity`. -/
private theorem isMongeAmpereLimit_of_forall_isOpen {V : Cn n → ℝ} {m : Measure (Cn n)}
    (hm : ∀ (W : Set (Cn n)) (u : ℕ → Cn n → ℝ), IsOpen W → (∀ j, IsSmoothPshOn (u j) W) →
      (∀ z ∈ W, Antitone fun j ↦ u j z) →
      (∀ z ∈ W, Tendsto (fun j ↦ u j z) atTop (𝓝 (V z))) →
      ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ W →
        Tendsto (fun j ↦ ∫ z, f z * maDensity (u j) z) atTop (𝓝 (∫ z, f z ∂m))) :
    IsMongeAmpereLimit V (n.factorial / Real.pi ^ n) m := by
  intro u hu ha hl f hf hfc
  refine (hm univ u isOpen_univ (fun j ↦ (hu j).isSmoothPshOn univ) (fun z _ ↦ ha z)
    (fun z _ ↦ hl z) f hf hfc (subset_univ _)).congr fun j ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [maDensity]
  ring

/-- The limit of the Bergman measures is carried by `K`. -/
private theorem measure_compl_eq_zero {μ : Measure (Cn n)} [IsFiniteMeasure μ] (hK : IsCompact K)
    (hKr : K ⊆ range toCn) (hμ : μ Kᶜ = 0) (hφ : Continuous φ) (hgr : HasGrowthBound K φ)
    (hV : Continuous (polyEnvelope K φ)) (hBM : HasBernsteinMarkov μ K φ)
    {m : Measure (Cn n)} [IsProbabilityMeasure m] (hmr : m (range toCn)ᶜ = 0) {c : ℝ}
    (hm : IsMongeAmpereLimit (polyEnvelope K φ) c m) : m Kᶜ = 0 := by
  choose! e he using fun k (hk : 1 ≤ k) ↦ (hBM.isAdmissible hgr hk).exists_isPolyONB
  rw [hK.isClosed.isOpen_compl.measure_eq_iSup_isCompact]
  simp only [ENNReal.iSup_eq_zero]
  intro A hA hAc
  obtain ⟨f, h1, h0, hfc, h01⟩ := exists_continuous_one_zero_of_isCompact hAc hK.isClosed
    (disjoint_left.2 hA)
  have h := tendsto_bergman_of_range_toCn hK hKr hμ hφ hgr hV hBM he hmr hm f.continuous hfc
  have hz (k : ℕ) : ∫ z, f z * bergmanFun φ k (e k) z ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [mem_ae_iff.2 hμ] with z hz
    simp [h0 hz]
  simp only [hz, mul_zero] at h
  have h2 : ∫ z, f z ∂m = 0 := (tendsto_nhds_unique tendsto_const_nhds h).symm
  rw [integral_eq_zero_iff_of_nonneg (fun z ↦ (h01 z).1)
    (f.continuous.integrable_of_hasCompactSupport hfc)] at h2
  refine measure_mono_null (t := {z | f z = (0 : Cn n → ℝ) z}ᶜ) (fun z hz hz' ↦ ?_)
    (mem_ae_iff.1 h2)
  have h3 : f z = 0 := hz'
  rw [h1 hz] at h3
  exact one_ne_zero h3

/-- **The Monge–Ampère measure of the envelope exists**: there is a probability measure `m` carried
by the compact set `K ⊆ ℝⁿ` with `∫ f maDensity (u_j) → ∫ f dm` for every decreasing sequence `u_j`
of smooth plurisubharmonic functions with limit the envelope of `φ` on an open set `W`, and every
continuous `f` with compact support in `W`. The finite measure `μ` is used only to prove that `m` is
carried by `K`; `m` does not depend on it (`IsMongeAmpereLimit.unique`, with `W = ℂⁿ`). -/
theorem exists_mongeAmpereMeasure {μ : Measure (Cn n)} [IsFiniteMeasure μ] (hK : IsCompact K)
    (hKr : K ⊆ range toCn) (hμ : μ Kᶜ = 0) (hφ : Continuous φ) (hgr : HasGrowthBound K φ)
    (hV : Continuous (polyEnvelope K φ)) (hBM : HasBernsteinMarkov μ K φ) :
    ∃ m : Measure (Cn n), IsProbabilityMeasure m ∧ m Kᶜ = 0 ∧
      ∀ (W : Set (Cn n)) (u : ℕ → Cn n → ℝ), IsOpen W → (∀ j, IsSmoothPshOn (u j) W) →
        (∀ z ∈ W, Antitone fun j ↦ u j z) →
        (∀ z ∈ W, Tendsto (fun j ↦ u j z) atTop (𝓝 (polyEnvelope K φ z))) →
        ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ W →
          Tendsto (fun j ↦ ∫ z, f z * maDensity (u j) z) atTop (𝓝 (∫ z, f z ∂m)) := by
  obtain ⟨m, hm1, hmr, hm⟩ := exists_mongeAmpereMeasure_range hK hKr hμ hφ hgr hV hBM
  exact ⟨m, hm1, measure_compl_eq_zero hK hKr hμ hφ hgr hV hBM hmr
    (isMongeAmpereLimit_of_forall_isOpen hm), hm⟩

/-- **Theorem of Berman, Boucksom and Witt Nyström** for a finite measure `μ` on a compact set `K ⊆
ℝⁿ ⊆ ℂⁿ` and a weight `φ`, continuous on `ℂⁿ`: `N_k⁻¹ ∫ f B_k dμ → ∫ f dm` for every continuous `f`,
where `B_k` is the Bergman function of `(μ, φ)` and `N_k = #(Idx n k)` the dimension of the space of
the polynomials of degree at most `k`. There is a probability measure `m`, carried by `K`, which
does not depend on `μ` nor on `f`: the limit of `n! / πⁿ det (∂²u_i/∂z_j∂z̄_k) dV` for the
decreasing sequences `u_i` of smooth plurisubharmonic functions with limit the envelope of `φ` on
`K`.

Hypotheses: the envelope is finite, with logarithmic growth (`HasGrowthBound`), and continuous, and
`(μ, φ)` has the Bernstein–Markov property. Decreasing sequences as above exist, by
`isSubmean_polyEnvelope`, `uniformContinuous_polyEnvelope` and `IsSubmean.exists_antitone`; so `m`
is unique, by `IsMongeAmpereLimit.unique`, and depends only on `K` and `φ`.

Example: `K = toCn '' L` with `L ⊆ ℝⁿ` compact, convex and with interior points, `φ = 0`, and `μ`
the image under `toCn` of the Lebesgue measure of `ℝⁿ` on `L`. The hypotheses on the envelope are
`hasGrowthBound_of_interior` and `continuous_polyEnvelope_convex`; the Bernstein–Markov property is
known, but it is not proved in the library. -/
theorem exists_tendsto_bergman {μ : Measure (Cn n)} [IsFiniteMeasure μ] (hK : IsCompact K)
    (hKr : K ⊆ range toCn) (hμ : μ Kᶜ = 0) (hφ : Continuous φ) (hgr : HasGrowthBound K φ)
    (hV : Continuous (polyEnvelope K φ)) (hBM : HasBernsteinMarkov μ K φ) :
    ∃ m : Measure (Cn n), IsProbabilityMeasure m ∧ m Kᶜ = 0 ∧
      IsMongeAmpereLimit (polyEnvelope K φ) (n.factorial / Real.pi ^ n) m ∧
      ∀ e : (k : ℕ) → Idx n k → MvPolynomial (Fin n) ℂ, (∀ k, 1 ≤ k → IsPolyONB μ φ k (e k)) →
        ∀ f : Cn n → ℝ, Continuous f →
          Tendsto (fun k : ℕ ↦ (Fintype.card (Idx n k) : ℝ)⁻¹ *
            ∫ z, f z * bergmanFun φ k (e k) z ∂μ) atTop (𝓝 (∫ z, f z ∂m)) := by
  obtain ⟨m, hm1, hmK, hm⟩ := exists_mongeAmpereMeasure hK hKr hμ hφ hgr hV hBM
  have hmV := isMongeAmpereLimit_of_forall_isOpen hm
  refine ⟨m, hm1, hmK, hmV, fun e he f hf ↦ ?_⟩
  obtain ⟨χ, h1, -, hχc, -⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  have h := tendsto_bergman_of_range_toCn hK hKr hμ hφ hgr hV hBM he
    (measure_mono_null (compl_subset_compl.2 hKr) hmK) hmV (χ.continuous.mul hf)
    (hχc.mul_right (f' := f))
  have h2 : ∫ z, χ z * f z ∂m = ∫ z, f z ∂m := by
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.2 hmK] with z hz
    simp [h1 hz]
  rw [← h2]
  refine h.congr fun k ↦ congrArg _ (integral_congr_ae ?_)
  filter_upwards [mem_ae_iff.2 hμ] with z hz
  simp [h1 hz]

/-- **Theorem of Berman, Boucksom and Witt Nyström** for a finite measure `μ` on a compact set `K ⊆
ℝⁿ ⊆ ℂⁿ` and a weight `φ`, continuous on `ℂⁿ`: the Bergman measures `N_k⁻¹ B_k μ`, where `N_k =
#(Idx n k)` is the dimension of the space of the polynomials of degree at most `k`, converge to
`μeq`, tested with every continuous function `f`. Hypotheses: the envelope of `φ` on `K` is finite,
with logarithmic growth (`HasGrowthBound`), and continuous; `(μ, φ)` has the Bernstein–Markov
property; `μeq` is a probability measure with `IsMongeAmpereLimit`, that is, the Monge–Ampère
measure of the envelope. There is exactly one, and `c = n! / πⁿ`: `exists_tendsto_bergman` gives the
existence and `IsMongeAmpereLimit.unique` the uniqueness. -/
theorem tendsto_bergman {μ : Measure (Cn n)} [IsFiniteMeasure μ] (hK : IsCompact K)
    (hKr : K ⊆ range toCn) (hμ : μ Kᶜ = 0) (hφ : Continuous φ) (hgr : HasGrowthBound K φ)
    (hV : Continuous (polyEnvelope K φ)) (hBM : HasBernsteinMarkov μ K φ)
    {e : (k : ℕ) → Idx n k → MvPolynomial (Fin n) ℂ} (he : ∀ k, 1 ≤ k → IsPolyONB μ φ k (e k))
    {μeq : Measure (Cn n)} [IsProbabilityMeasure μeq] {c : ℝ}
    (hμeq : IsMongeAmpereLimit (polyEnvelope K φ) c μeq) {f : Cn n → ℝ} (hf : Continuous f) :
    Tendsto (fun k : ℕ ↦ (Fintype.card (Idx n k) : ℝ)⁻¹ * ∫ z, f z * bergmanFun φ k (e k) z ∂μ)
      atTop (𝓝 (∫ z, f z ∂μeq)) := by
  obtain ⟨m, hm1, -, hm, h⟩ := exists_tendsto_bergman hK hKr hμ hφ hgr hV hBM
  obtain ⟨v, hv, hva, -, hvu⟩ :=
    (isSubmean_polyEnvelope hgr (hK.image hφ).bddBelow hV).exists_antitone
      (uniformContinuous_polyEnvelope hK hφ.continuousOn hgr hV)
  rw [(hμeq.unique hm hv hva fun z ↦ hvu.tendsto_at z).1]
  exact h e he f hf

end AnalysisToolkit.Pluripotential
