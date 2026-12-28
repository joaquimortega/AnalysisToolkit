/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Pluripotential.Hessian

/-!
# Smoothing

A uniformly continuous function `P` with the sub-mean value property on the circles of the complex
lines is the uniform limit of a decreasing sequence of smooth plurisubharmonic functions
(`IsSubmean.exists_antitone`). The approximants are convolutions of `P` with a smooth kernel which
is a function of `‖z‖²`, hence invariant under `z ↦ e^{iθ} z`. The convolution keeps the sub-mean
value property, is smooth, and lies above `P` by the invariance of the kernel.

**Provenance.** `Pluripotential/Smoothing.lean` of MR4348905 (same author, Apache-2.0), where two
proofs come from MR3805019. No changes.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace AnalysisToolkit.Pluripotential

variable {n : ℕ}

/-- Lebesgue measure is invariant under the multiplication by a complex number of modulus one.
Copied from MR3805019, `RealSampling/Extremal/Hormander/Levi.lean`. -/
private theorem integral_comp_smul_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) (g : Cn n → ℝ) :
    ∫ ζ, g (c • ζ) = ∫ ζ, g ζ := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  let e : Cn n ≃ₗᵢ[ℝ] Cn n :=
    { (LinearEquiv.smulOfNeZero ℂ (Cn n) c hc0).restrictScalars ℝ with
      norm_map' := fun x ↦ show ‖c • x‖ = ‖x‖ by rw [norm_smul, hc, one_mul] }
  exact e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding g

/-- The products of a compactly supported kernel and of the translates of a continuous function are
integrable jointly in the point and the angle. -/
private theorem integrable_kernel_mul {P : Cn n → ℝ} (hP : Continuous P) {k : Cn n → ℝ}
    (hk : Continuous k) (hks : HasCompactSupport k) {g : Cn n × ℝ → Cn n} (hg : Continuous g) :
    Integrable (fun q : Cn n × ℝ ↦ k q.1 * P (g q))
      (volume.prod (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
  have h : IntegrableOn (fun q : Cn n × ℝ ↦ k q.1 * P (g q))
      (tsupport k ×ˢ Icc 0 (2 * Real.pi)) (volume.prod volume) :=
    ((hk.comp continuous_fst).mul (hP.comp hg)).continuousOn.integrableOn_compact
      (hks.prod isCompact_Icc)
  have h' : IntegrableOn (fun q : Cn n × ℝ ↦ k q.1 * P (g q))
      (univ ×ˢ Ioc 0 (2 * Real.pi)) (volume.prod volume) := by
    refine (h.mono_set (prod_mono le_rfl Ioc_subset_Icc_self)).of_forall_sdiff_eq_zero
      (MeasurableSet.univ.prod measurableSet_Ioc) fun q hq ↦ ?_
    have : q.1 ∉ tsupport k := fun h1 ↦ hq.2 ⟨h1, hq.1.2⟩
    rw [image_eq_zero_of_notMem_tsupport this, zero_mul]
  rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h'

/-- The convolution of a continuous function with a smooth, compactly supported kernel invariant
under the sign change is smooth. -/
private theorem contDiff_integral_kernel_mul {P : Cn n → ℝ} (hP : Continuous P) {k : Cn n → ℝ}
    (hk : ContDiff ℝ ∞ k) (hks : HasCompactSupport k) (hneg : ∀ ζ, k (-ζ) = k ζ) :
    ContDiff ℝ ∞ fun z ↦ ∫ ζ, k ζ * P (z + ζ) := by
  have h : (fun z ↦ ∫ ζ, k ζ * P (z + ζ)) =
      convolution k P (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    funext z
    rw [convolution_def, ← integral_neg_eq_self (fun t ↦ (ContinuousLinearMap.lsmul ℝ ℝ (k t))
      (P (z - t)))]
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hneg, sub_neg_eq_add]
  rw [h]
  exact hks.contDiff_convolution_left _ hk hP.locallyIntegrable

/-- The convolution with a nonnegative kernel keeps the sub-mean value property. -/
private theorem isSubmean_integral_kernel_mul {P : Cn n → ℝ} (hP : IsSubmean P)
    (hPc : Continuous P) {k : Cn n → ℝ} (hkc : Continuous k) (hks : HasCompactSupport k)
    (hk0 : ∀ ζ, 0 ≤ k ζ) : IsSubmean fun z ↦ ∫ ζ, k ζ * P (z + ζ) := by
  intro z v
  set F : Cn n → ℝ → ℝ := fun ζ θ ↦ k ζ * P (z + Complex.exp (θ * Complex.I) • v + ζ) with hF
  have hFi : Integrable (Function.uncurry F)
      (volume.prod (volume.restrict (Ioc 0 (2 * Real.pi)))) :=
    integrable_kernel_mul hPc hkc hks
      (g := fun q ↦ z + Complex.exp (q.2 * Complex.I) • v + q.1) (by fun_prop)
  have hint : Integrable fun ζ ↦ k ζ * P (z + ζ) :=
    (hkc.mul (hPc.comp (continuous_const_add z))).integrable_of_hasCompactSupport hks.mul_right
  have h2 : ∫ ζ, k ζ * P (z + ζ) ≤
      ∫ ζ, (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), F ζ θ := by
    refine integral_mono hint (hFi.integral_prod_left.const_mul _) fun ζ ↦ ?_
    have h3 := mul_le_mul_of_nonneg_left (hP (z + ζ) v) (hk0 ζ)
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le] at h3
    refine h3.trans_eq ?_
    simp only [hF, integral_const_mul, add_right_comm z ζ]
    ring
  rw [integral_const_mul, integral_integral_swap hFi] at h2
  rwa [intervalIntegral.integral_of_le Real.two_pi_pos.le]

/-- The convolution of a function with the sub-mean value property with a nonnegative kernel
invariant under `z ↦ cz`, `‖c‖ = 1`, is at least the function times the mass of the kernel. -/
private theorem integral_kernel_mul_le {P : Cn n → ℝ} (hP : IsSubmean P) (hPc : Continuous P)
    {k : Cn n → ℝ} (hkc : Continuous k) (hks : HasCompactSupport k) (hk0 : ∀ ζ, 0 ≤ k ζ)
    (hcirc : ∀ c : ℂ, ‖c‖ = 1 → ∀ ζ, k (c • ζ) = k ζ) (z : Cn n) :
    (∫ ζ, k ζ) * P z ≤ ∫ ζ, k ζ * P (z + ζ) := by
  set F : Cn n → ℝ → ℝ := fun ζ θ ↦ k ζ * P (z + Complex.exp (θ * Complex.I) • ζ) with hF
  have hFi : Integrable (Function.uncurry F)
      (volume.prod (volume.restrict (Ioc 0 (2 * Real.pi)))) :=
    integrable_kernel_mul hPc hkc hks
      (g := fun q ↦ z + Complex.exp (q.2 * Complex.I) • q.1) (by fun_prop)
  have hki : Integrable k := hkc.integrable_of_hasCompactSupport hks
  have h2 : ∫ ζ, k ζ * P z ≤
      ∫ ζ, (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), F ζ θ := by
    refine integral_mono (hki.mul_const _) (hFi.integral_prod_left.const_mul _) fun ζ ↦ ?_
    have h3 := mul_le_mul_of_nonneg_left (hP z ζ) (hk0 ζ)
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le] at h3
    refine h3.trans_eq ?_
    simp only [hF, integral_const_mul]
    ring
  rw [integral_const_mul, integral_integral_swap hFi, integral_mul_const] at h2
  have h3 : ∀ θ : ℝ, ∫ ζ, F ζ θ = ∫ ζ, k ζ * P (z + ζ) := by
    intro θ
    have hc := Complex.norm_exp_ofReal_mul_I θ
    rw [← integral_comp_smul_of_norm_eq_one hc fun ζ ↦ k ζ * P (z + ζ)]
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    simp only [hF, hcirc _ hc]
  simpa only [h3, setIntegral_const, Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero,
    smul_eq_mul, inv_mul_cancel_left₀ Real.two_pi_pos.ne'] using h2

/-- A smooth nonnegative kernel of positive integral, supported in the ball of radius `r` and
invariant under the rotations `ζ ↦ e^{iθ} ζ`. -/
private lemma exists_circular_bump {r : ℝ} (hr0 : 0 < r) :
    ∃ k : Cn n → ℝ, ContDiff ℝ ∞ k ∧ (∀ ζ, 0 ≤ k ζ) ∧ (∀ ζ, k ζ ≠ 0 → ‖ζ‖ ≤ r) ∧
      HasCompactSupport k ∧ (∀ c : ℂ, ‖c‖ = 1 → ∀ ζ, k (c • ζ) = k ζ) ∧ 0 < ∫ ζ, k ζ := by
  set k : Cn n → ℝ := fun ζ ↦ Real.smoothTransition (r ^ 2 - ‖ζ‖ ^ 2) with hk
  have hks' : ContDiff ℝ ∞ k :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hkc : Continuous k := hks'.continuous
  have hk0 : ∀ ζ, 0 ≤ k ζ := fun ζ ↦ Real.smoothTransition.nonneg _
  have hkr : ∀ ζ, k ζ ≠ 0 → ‖ζ‖ ≤ r := by
    intro ζ hζ
    by_contra! h
    refine hζ (Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_))
    exact pow_le_pow_left₀ hr0.le h.le 2
  have hks : HasCompactSupport k :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Cn n) r) fun ζ hζ ↦ by
      by_contra h
      exact hζ (mem_closedBall_zero_iff.2 (hkr ζ h))
  have hcirc : ∀ c : ℂ, ‖c‖ = 1 → ∀ ζ, k (c • ζ) = k ζ := fun c hc ζ ↦ by
    simp [hk, norm_smul, hc]
  have hkI : 0 < ∫ ζ, k ζ :=
    hkc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hks hk0 (x := 0)
      (Real.smoothTransition.pos_of_pos (by simpa using pow_pos hr0 2)).ne'
  exact ⟨k, hks', hk0, hkr, hks, hcirc, hkI⟩

/-- A uniformly continuous function with the sub-mean value property is within `ε` of a smooth
plurisubharmonic function which lies above it. The proof follows `IsLelong.exists_smoothing` of
MR3805019, `RealSampling/Extremal/LeviForm.lean`. -/
theorem IsSubmean.exists_isSmoothPsh_near {P : Cn n → ℝ} (hP : IsSubmean P)
    (hc : UniformContinuous P) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Cn n → ℝ, IsSmoothPsh u ∧ ∀ z, P z ≤ u z ∧ u z ≤ P z + ε := by
  obtain ⟨δ, hδ, hPδ⟩ := Metric.uniformContinuous_iff.1 hc ε hε
  set r : ℝ := δ / 2
  have hr0 : 0 < r := half_pos hδ
  obtain ⟨k, hks', hk0, hkr, hks, hcirc, hkI⟩ := exists_circular_bump (n := n) hr0
  have hkc : Continuous k := hks'.continuous
  have hPc : Continuous P := hc.continuous
  have hki : Integrable k := hkc.integrable_of_hasCompactSupport hks
  have hint : ∀ z : Cn n, Integrable fun ζ ↦ k ζ * P (z + ζ) := fun z ↦
    (hkc.mul (hPc.comp (continuous_const_add z))).integrable_of_hasCompactSupport hks.mul_right
  have hneg : ∀ ζ, k (-ζ) = k ζ := fun ζ ↦ by
    rw [← neg_one_smul ℂ ζ]
    exact hcirc _ (by rw [norm_neg, norm_one]) ζ
  set w : Cn n → ℝ := fun z ↦ (∫ ζ, k ζ)⁻¹ * ∫ ζ, k ζ * P (z + ζ) with hw
  have hwc : ContDiff ℝ ∞ w :=
    contDiff_const.mul (contDiff_integral_kernel_mul hPc hks' hks hneg)
  have hwsub : IsSubmean w := by
    intro z v
    simp only [hw]
    rw [intervalIntegral.integral_const_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (isSubmean_integral_kernel_mul hP hPc hkc hks hk0 z v)
      (inv_nonneg.2 hkI.le)
  have hlow := integral_kernel_mul_le hP hPc hkc hks hk0 hcirc
  refine ⟨w, hwsub.isSmoothPsh hwc, fun z ↦
    ⟨(le_inv_mul_iff₀ hkI).2 (hlow z), (inv_mul_le_iff₀ hkI).2 ?_⟩⟩
  rw [← integral_mul_const]
  refine integral_mono (hint z) (hki.mul_const _) fun ζ ↦ ?_
  rcases eq_or_ne (k ζ) 0 with h | h
  · simp [h]
  refine mul_le_mul_of_nonneg_left ?_ (hk0 ζ)
  have hd : dist (z + ζ) z < δ := by
    rw [dist_self_add_left]
    exact (hkr ζ h).trans_lt (half_lt_self hδ)
  have := hPδ hd
  rw [Real.dist_eq] at this
  have := (abs_lt.1 this).2
  linarith

/-- **Smoothing.** A uniformly continuous function with the sub-mean value property is the uniform
limit of a decreasing sequence of smooth plurisubharmonic functions. -/
theorem IsSubmean.exists_antitone {P : Cn n → ℝ} (hP : IsSubmean P) (hc : UniformContinuous P) :
    ∃ u : ℕ → Cn n → ℝ, (∀ i, IsSmoothPsh (u i)) ∧ (∀ z, Antitone fun i ↦ u i z) ∧
      (∀ i z, P z ≤ u i z ∧ u i z ≤ P z + 1) ∧ TendstoUniformly u P atTop := by
  have h4 : ∀ i : ℕ, (0 : ℝ) < (1 / 4) ^ (i + 1) := fun i ↦ by positivity
  choose v hv hvP using fun i : ℕ ↦ hP.exists_isSmoothPsh_near hc (h4 i)
  set u : ℕ → Cn n → ℝ := fun i z ↦ v i z + 2 * (1 / 4) ^ (i + 1) with hu
  have hbounds : ∀ i z, P z ≤ u i z ∧ u i z ≤ P z + 3 * (1 / 4) ^ (i + 1) := by
    intro i z
    have := hvP i z
    have := h4 i
    simp only [hu]
    constructor <;> linarith
  have hsmall : ∀ i : ℕ, 3 * (1 / 4 : ℝ) ^ (i + 1) ≤ 1 := by
    intro i
    have : (1 / 4 : ℝ) ^ (i + 1) ≤ (1 / 4) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia)
    linarith
  refine ⟨u, fun i ↦ (hv i).add_const _, fun z ↦ antitone_nat_of_succ_le fun i ↦ ?_,
    fun i z ↦ ⟨(hbounds i z).1, (hbounds i z).2.trans (by gcongr; exact hsmall i)⟩, ?_⟩
  · have h1 := (hbounds (i + 1) z).2
    have h2 := (hvP i z).1
    have h3 := h4 i
    rw [pow_succ (1 / 4 : ℝ) (i + 1)] at h1
    change u (i + 1) z ≤ v i z + 2 * (1 / 4) ^ (i + 1)
    linarith
  · have h0 : Tendsto (fun i : ℕ ↦ 3 * (1 / 4 : ℝ) ^ (i + 1)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
        (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul 3
      simpa using! this
    refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    filter_upwards [h0.eventually_lt_const hε] with i hi z
    have := hbounds i z
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 this.1)]
    linarith

end AnalysisToolkit.Pluripotential
