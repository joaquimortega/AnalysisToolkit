/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.GaussianAnalytic.LogCovariance
public import AnalysisToolkit.GaussianAnalytic.Zeros
import AnalysisToolkit.GaussianAnalytic.LogMoments
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Mean and variance of the smooth linear statistics of the zeros

For a system with `K(z, z) > 0` everywhere, `n` the counting measure of the zeros of `∑ aₙ uₙ` and
`ψ` smooth with compact support:
`E ∫ ψ dn = (4π)⁻¹ ∫ Δψ(z) log K(z, z)` (Edelman–Kostlan) and
`Var ∫ ψ dn = (16π²)⁻¹ ∬ Δψ(z) Δψ(w) Li₂(‖θ(z, w)‖²)`.

## Main results

* `AnalysisToolkit.integral_mul_log_normGaf`: mean and variance of `∫ h log ‖f̂‖`.
* `AnalysisToolkit.integral_integral_zeroMeasure`, `AnalysisToolkit.variance_integral_zeroMeasure`.

## Implementation notes

The linear statistic equals, almost surely, a multiple of `∫ Δψ log ‖f̂‖` plus a constant, so its
mean and variance follow from Fubini's theorem and the mean and covariance of `log ‖f̂(z)‖`.

**Provenance.** MR3254523, `RandomZeros/MeanVariance.lean` (same author, Apache-2.0).
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace AnalysisToolkit

/-- `Δψ` is continuous with compact support and has integral zero. -/
private theorem laplacian_facts {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) :
    Continuous (Δ ψ) ∧ HasCompactSupport (Δ ψ) ∧ ∫ z, Δ ψ z = 0 := by
  have h2 : ContDiff ℝ 2 ψ := hψ.of_le (WithTop.coe_le_coe.2 le_top)
  exact ⟨h2.continuous_laplacian, hψc.laplacian,
    TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport h2 hψc⟩

section LogNormGaf

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ}

/-- `log |f̂(z)|` is square integrable. -/
private theorem memLp_log_norm_normGaf (hu : IsGAFSystem u)
    (hK : ∀ z, 0 < (covKernel u z z).re) (ha : IsGaussianSeq a P) (z : ℂ) :
    MemLp (fun ω ↦ Real.log ‖normGaf u a ω z‖) 2 P := by
  have hlaw := hasLaw_normGaf_apply hu ha (hK z)
  have h := memLp_log_norm_properComplexGaussianScalar 2 (by simp)
  rw [← hlaw.map_eq] at h
  exact h.comp_of_map hlaw.aemeasurable

/-- `E log |f̂(z)| = -γ / 2`. -/
private theorem integral_log_norm_normGaf (hu : IsGAFSystem u)
    (hK : ∀ z, 0 < (covKernel u z z).re) (ha : IsGaussianSeq a P) (z : ℂ) :
    ∫ ω, Real.log ‖normGaf u a ω z‖ ∂P = -Real.eulerMascheroniConstant / 2 := by
  rw [← integral_log_norm_properComplexGaussianScalar]
  exact (hasLaw_normGaf_apply hu ha (hK z)).integral_comp
    (Real.measurable_log.comp measurable_norm).aestronglyMeasurable

/-- `E (log |f̂(z)| log |f̂(w)|) = Li₂(|θ(z, w)|²) / 4 + (γ / 2)²`. -/
private theorem integral_log_normGaf_mul (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (ha : IsGaussianSeq a P) (z w : ℂ) :
    ∫ ω, Real.log ‖normGaf u a ω z‖ * Real.log ‖normGaf u a ω w‖ ∂P =
      dilog (‖corr u z w‖ ^ 2) / 4 + (-Real.eulerMascheroniConstant / 2) ^ 2 := by
  have := ha.isProbabilityMeasure
  set θ := corr u z w with hθ
  have hmat : (Matrix.of fun i j ↦ corr u (![z, w] i) (![z, w] j)) = !![1, θ; conj θ, 1] := by
    have h1 : corr u w z = conj θ := (conj_corr u z w).symm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [corr_self (hK _), h1, ← hθ]
  have hlaw := hasLaw_normGaf hu ha (![z, w])
  rw [hmat] at hlaw
  have hcov := covariance_log_norm (norm_corr_le_one hu.summable z w) hlaw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcov
  rw [covariance_eq_sub (memLp_log_norm_normGaf hu hK ha z) (memLp_log_norm_normGaf hu hK ha w),
    integral_log_norm_normGaf hu hK ha, integral_log_norm_normGaf hu hK ha, ← hθ] at hcov
  simp only [Pi.mul_apply] at hcov
  rw [sq (-Real.eulerMascheroniConstant / 2)]
  linarith

end LogNormGaf

/-! ### Integrals of a random field against a test function

`G` is a jointly measurable random field whose values at every point have second moment `M`. -/

section Field

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → ℂ → ℝ} {h : ℂ → ℝ} {M : ℝ}

/-- `h(z) G(ω, z)` is integrable in `(ω, z)` if `h` is integrable. -/
private theorem integrable_mul_field (hGm : Measurable (Function.uncurry G))
    (hmem : ∀ z, MemLp (fun ω ↦ G ω z) 2 P) (hsq : ∀ z, ∫ ω, G ω z ^ 2 ∂P = M)
    (hh : Measurable h) (hhi : Integrable h) :
    Integrable (fun p : Ω × ℂ ↦ h p.2 * G p.1 p.2) (P.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : Ω × ℂ ↦ h p.2 * G p.1 p.2) (P.prod volume) :=
    ((hh.comp measurable_snd).mul hGm).aestronglyMeasurable
  rw [integrable_prod_iff' hm]
  refine ⟨.of_forall fun z ↦ (((hmem z).integrable one_le_two).const_mul (h z) :), ?_⟩
  refine (hhi.norm.mul_const ((1 + M) / 2)).mono' hm.norm.prod_swap.integral_prod_right'
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp only [norm_mul]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hi := (integrable_const (1 : ℝ)).add (hmem z).integrable_sq
  refine (integral_mono ((hmem z).integrable one_le_two).norm (hi.div_const 2)
    fun ω ↦ ?_).trans_eq ?_
  · simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [← sq_abs (G ω z)]
    nlinarith [sq_nonneg (|G ω z| - 1)]
  · simp only [Pi.add_apply]
    rw [integral_div, integral_add (integrable_const _) (hmem z).integrable_sq, hsq,
      integral_const, probReal_univ, one_smul]

/-- `h(z) G(ω, z) h(w) G(ω, w)` is integrable in `(ω, z, w)` if `h` is integrable. -/
private theorem integrable_mul_mul_field (hGm : Measurable (Function.uncurry G))
    (hmem : ∀ z, MemLp (fun ω ↦ G ω z) 2 P) (hsq : ∀ z, ∫ ω, G ω z ^ 2 ∂P = M)
    (hh : Measurable h) (hhi : Integrable h) :
    Integrable (Function.uncurry fun ω (q : ℂ × ℂ) ↦ (h q.1 * G ω q.1) * (h q.2 * G ω q.2))
      (P.prod (volume.prod volume)) := by
  have hHm : Measurable (Function.uncurry fun ω (q : ℂ × ℂ) ↦
      (h q.1 * G ω q.1) * (h q.2 * G ω q.2)) :=
    (((hh.comp (measurable_fst.comp measurable_snd)).mul
      (hGm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul
    ((hh.comp (measurable_snd.comp measurable_snd)).mul
      (hGm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))
  rw [integrable_prod_iff' hHm.aestronglyMeasurable]
  have hi (q : ℂ × ℂ) : Integrable (fun ω ↦ G ω q.1 * G ω q.2) P :=
    (hmem q.1).integrable_mul (hmem q.2)
  constructor
  · refine .of_forall fun q ↦ ((hi q).const_mul (h q.1 * h q.2)).congr (.of_forall fun ω ↦ ?_)
    simp only [Function.uncurry]
    ring
  · refine ((hhi.norm.mul_prod hhi.norm).mul_const M).mono'
      hHm.aestronglyMeasurable.norm.prod_swap.integral_prod_right' (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have e (ω : Ω) : ‖(h q.1 * G ω q.1) * (h q.2 * G ω q.2)‖ =
        ‖h q.1‖ * ‖h q.2‖ * ‖G ω q.1 * G ω q.2‖ := by
      simp only [norm_mul]
      ring
    simp only [Function.uncurry, e]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hs := (hmem q.1).integrable_sq.add (hmem q.2).integrable_sq
    refine (integral_mono (hi q).norm (hs.div_const 2) fun ω ↦ ?_).trans_eq ?_
    · simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
      rw [← sq_abs (G ω q.1), ← sq_abs (G ω q.2)]
      nlinarith [sq_nonneg (|G ω q.1| - |G ω q.2|)]
    · simp only [Pi.add_apply]
      rw [integral_div, integral_add (hmem q.1).integrable_sq (hmem q.2).integrable_sq, hsq,
        hsq, add_self_div_two]

end Field

/-- For `h` continuous with compact support, `∫ h log |f̂| dm` is in `L²(P)`, has mean
`-(γ/2) ∫ h dm` and variance `¼ ∬ h(z) h(w) Li₂(|θ(z, w)|²)`. -/
theorem integral_mul_log_normGaf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℂ}
    {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (ha : IsGaussianSeq a P) {h : ℂ → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h) :
    MemLp (fun ω ↦ ∫ z, h z * Real.log ‖normGaf u a ω z‖) 2 P ∧
      ∫ ω, (∫ z, h z * Real.log ‖normGaf u a ω z‖) ∂P =
        -Real.eulerMascheroniConstant / 2 * ∫ z, h z ∧
      variance (fun ω ↦ ∫ z, h z * Real.log ‖normGaf u a ω z‖) P =
        4⁻¹ * ∫ z, ∫ w, h z * h w * dilog (‖corr u z w‖ ^ 2) := by
  have := ha.isProbabilityMeasure
  -- a jointly measurable version of `log |f̂|`
  obtain ⟨F, hFm, hF⟩ := exists_measurable_gaf hu ha
  set G : Ω → ℂ → ℝ := fun ω z ↦ Real.log ‖F ω z / (√(covKernel u z z).re : ℂ)‖ with hG
  set γ₀ : ℝ := -Real.eulerMascheroniConstant / 2
  have hKc : Continuous fun z ↦ covKernel u z z :=
    hu.continuous_covKernel.comp (continuous_id.prodMk continuous_id)
  have hGm : Measurable (Function.uncurry G) := by
    have hs : Measurable fun z : ℂ ↦ ((√(covKernel u z z).re : ℝ) : ℂ) :=
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hKc).sqrt).measurable
    exact Real.measurable_log.comp (hFm.div (hs.comp measurable_snd)).norm
  have hGn : ∀ᵐ ω ∂P, ∀ z, Real.log ‖normGaf u a ω z‖ = G ω z := by
    filter_upwards [hF] with ω hω z
    simp only [hG, normGaf, hω]
  have hae (z : ℂ) : (fun ω ↦ Real.log ‖normGaf u a ω z‖) =ᵐ[P] fun ω ↦ G ω z :=
    hGn.mono fun ω hω ↦ hω z
  have hmem (z : ℂ) : MemLp (fun ω ↦ G ω z) 2 P :=
    (memLp_log_norm_normGaf hu hK ha z).ae_eq (hae z)
  set M : ℝ := ∫ x, Real.log ‖x‖ ^ 2 ∂properComplexGaussianScalar with hM
  have hsq (z : ℂ) : ∫ ω, G ω z ^ 2 ∂P = M := by
    rw [hM, ← (hasLaw_normGaf_apply hu ha (hK z)).integral_comp (f := fun x ↦ Real.log ‖x‖ ^ 2)
      ((Real.measurable_log.comp measurable_norm).pow_const 2).aestronglyMeasurable]
    exact integral_congr_ae ((hae z).mono fun ω hω ↦ by simp only [Function.comp, hω])
  have hmean (z : ℂ) : ∫ ω, G ω z ∂P = γ₀ := by
    rw [← integral_congr_ae (hae z), integral_log_norm_normGaf hu hK ha]
  have hprodmean (z w : ℂ) : ∫ ω, G ω z * G ω w ∂P =
      dilog (‖corr u z w‖ ^ 2) / 4 + γ₀ ^ 2 := by
    rw [← integral_log_normGaf_mul hu hK ha z w]
    refine integral_congr_ae (hGn.mono fun ω hω ↦ ?_)
    simp only [hω]
  have hhi : Integrable h := hh.integrable_of_hasCompactSupport hhc
  have h1 := integrable_mul_field hGm hmem hsq hh.measurable hhi
  set H : Ω → ℂ × ℂ → ℝ := fun ω q ↦ (h q.1 * G ω q.1) * (h q.2 * G ω q.2) with hH
  have h2 : Integrable (Function.uncurry H) (P.prod (volume.prod volume)) :=
    integrable_mul_mul_field hGm hmem hsq hh.measurable hhi
  set Y : Ω → ℝ := fun ω ↦ ∫ z, h z * G ω z with hY
  have hYae : (fun ω ↦ ∫ z, h z * Real.log ‖normGaf u a ω z‖) =ᵐ[P] Y := by
    refine hGn.mono fun ω hω ↦ ?_
    simp only [hY, hω]
  have hYm : AEStronglyMeasurable Y P := h1.integral_prod_left.aestronglyMeasurable
  have hYsq (ω : Ω) : Y ω ^ 2 = ∫ q, H ω q ∂volume.prod volume := by
    rw [sq]
    exact (integral_prod_mul (fun z ↦ h z * G ω z) (fun z ↦ h z * G ω z)).symm
  have hYL : MemLp Y 2 P := by
    rw [memLp_two_iff_integrable_sq hYm]
    simp only [hYsq]
    exact h2.integral_prod_left
  have hYmean : ∫ ω, Y ω ∂P = γ₀ * ∫ z, h z := by
    simp only [hY]
    rw [integral_integral_swap (f := fun ω z ↦ h z * G ω z) h1]
    simp only [integral_const_mul, hmean]
    rw [integral_mul_const, mul_comm]
  have hval (q : ℂ × ℂ) : ∫ ω, H ω q ∂P =
      4⁻¹ * (h q.1 * h q.2 * dilog (‖corr u q.1 q.2‖ ^ 2)) + γ₀ ^ 2 * (h q.1 * h q.2) := by
    have e (ω : Ω) : H ω q = h q.1 * h q.2 * (G ω q.1 * G ω q.2) := by
      simp only [hH]
      ring
    simp only [e]
    rw [integral_const_mul, hprodmean]
    ring
  have hhh : Integrable (fun q : ℂ × ℂ ↦ γ₀ ^ 2 * (h q.1 * h q.2)) (volume.prod volume) :=
    (hhi.mul_prod hhi).const_mul _
  have hD : Integrable (fun q : ℂ × ℂ ↦
      4⁻¹ * (h q.1 * h q.2 * dilog (‖corr u q.1 q.2‖ ^ 2))) (volume.prod volume) := by
    refine (h2.integral_prod_right.sub hhh).congr (.of_forall fun q ↦ ?_)
    simp only [Pi.sub_apply, Function.uncurry, hval, add_sub_cancel_right]
  refine ⟨hYL.ae_eq hYae.symm, ?_, ?_⟩
  · rw [integral_congr_ae hYae, hYmean]
  · rw [variance_congr hYae, variance_eq_sub hYL]
    simp only [Pi.pow_apply, hYsq]
    rw [integral_integral_swap (f := H) h2]
    simp only [hval]
    rw [integral_add hD hhh, integral_const_mul, integral_const_mul,
      integral_prod_mul h h, hYmean]
    have hD' : Integrable (fun q : ℂ × ℂ ↦ h q.1 * h q.2 * dilog (‖corr u q.1 q.2‖ ^ 2))
        (volume.prod volume) := by
      refine (hD.const_mul 4).congr (.of_forall fun q ↦ ?_)
      simp only [mul_inv_cancel_left₀ (four_ne_zero (α := ℝ))]
    rw [integral_prod _ hD']
    ring

/-- **The Edelman–Kostlan formula**: `E ∫ ψ dn = (4π)⁻¹ ∫ Δψ(z) log K(z, z)`, where `n` is the
counting measure of the zeros; the linear statistic is moreover in `L²`. -/
theorem integral_integral_zeroMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (ha : IsGaussianSeq a P) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) :
    MemLp (fun ω ↦ ∫ z, ψ z ∂zeroMeasure (gaf u a ω)) 2 P ∧
      ∫ ω, (∫ z, ψ z ∂zeroMeasure (gaf u a ω)) ∂P =
        (4 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log (covKernel u z z).re := by
  have := ha.isProbabilityMeasure
  obtain ⟨hc, hcs, h0⟩ := laplacian_facts hψ hψc
  obtain ⟨hL, hE, -⟩ := integral_mul_log_normGaf hu hK ha hc hcs
  have hae := ae_integral_zeroMeasure_gaf hu hK ha hψ hψc
  have hL' := (hL.const_mul (2 * Real.pi)⁻¹).add (memLp_const (p := 2)
    ((4 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log (covKernel u z z).re))
  refine ⟨hL'.ae_eq (hae.mono fun ω hω ↦ hω.symm), ?_⟩
  rw [integral_congr_ae hae, integral_add ((hL.integrable one_le_two).const_mul _)
    (integrable_const _), integral_const_mul, hE, h0, integral_const, probReal_univ, one_smul]
  ring

/-- The variance of a smooth linear statistic of the zeros. -/
theorem variance_integral_zeroMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (ha : IsGaussianSeq a P) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) :
    variance (fun ω ↦ ∫ z, ψ z ∂zeroMeasure (gaf u a ω)) P =
      (16 * Real.pi ^ 2)⁻¹ * ∫ z, ∫ w, Δ ψ z * Δ ψ w * dilog (‖corr u z w‖ ^ 2) := by
  have := ha.isProbabilityMeasure
  obtain ⟨hc, hcs, -⟩ := laplacian_facts hψ hψc
  obtain ⟨hL, -, hV⟩ := integral_mul_log_normGaf hu hK ha hc hcs
  have hae := ae_integral_zeroMeasure_gaf hu hK ha hψ hψc
  rw [variance_congr hae, variance_add_const (hL.aestronglyMeasurable.const_mul _),
    variance_const_mul, hV]
  ring

end AnalysisToolkit
