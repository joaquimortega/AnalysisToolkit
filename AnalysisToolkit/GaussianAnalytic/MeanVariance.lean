/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.GaussianAnalytic.LogCovariance
public import AnalysisToolkit.GaussianAnalytic.RandomZeros
import all AnalysisToolkit.GaussianAnalytic.RandomZeros
import AnalysisToolkit.GaussianAnalytic.LogMoments
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Mean and variance of the smooth linear statistics of the zeros

For a system `u`, `n` the counting measure of the zeros of `∑ aₙ uₙ` and `ψ` of class `C²` with
compact support:
`E ∫ ψ dn = (4π)⁻¹ ∫ Δψ(z) log K(z, z)` (Edelman–Kostlan) and
`Var ∫ ψ dn = (16π²)⁻¹ ∬ Δψ(z) Δψ(w) Li₂(‖θ(z, w)‖²)`.

## Main results

* `AnalysisToolkit.covariance_log_norm_normGaf`: the covariance of `log ‖f̂(z)‖`.
* `AnalysisToolkit.memLp_integral_mul_log_normGaf`,
  `AnalysisToolkit.integral_integral_mul_log_normGaf`,
  `AnalysisToolkit.variance_integral_mul_log_normGaf`: mean and variance of `∫ h log ‖f̂‖`.
* `AnalysisToolkit.memLp_integral_zeroMeasure`, `AnalysisToolkit.integral_integral_zeroMeasure`,
  `AnalysisToolkit.variance_integral_zeroMeasure`.

## Implementation notes

The linear statistic equals, almost surely, a multiple of `∫ Δψ log ‖f̂‖` plus a constant, so its
mean and variance follow from Fubini's theorem and the mean and covariance of `log ‖f̂(z)‖`.  If
all the `uₙ` vanish, both sides are `0`; otherwise `K(z, z) > 0` almost everywhere.  A private lemma
on this case is read from `AnalysisToolkit.GaussianAnalytic.RandomZeros` with `import all`.

**Provenance.** MR3254523, `RandomZeros/MeanVariance.lean` (same author, Apache-2.0).  The
hypothesis `0 < K(z, z)` everywhere is removed.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace AnalysisToolkit

/-- `Δψ` is continuous with compact support and has integral zero. -/
private theorem laplacian_facts {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    Continuous (Δ ψ) ∧ HasCompactSupport (Δ ψ) ∧ ∫ z, Δ ψ z = 0 :=
  ⟨hψ.continuous_laplacian, hψc.laplacian,
    TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport hψ hψc⟩

section LogNormGaf

variable {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℂ} {u : ℕ → X → ℂ}

/-- `log |f̂(z)|` is square integrable. -/
private theorem memLp_log_norm_normGaf (ha : IsStdComplexGaussianSeq a P) {z : X}
    (hz : 0 < (covKernel u z z).re) :
    MemLp (fun ω ↦ Real.log ‖normGaf u a ω z‖) 2 P := by
  have hlaw := hasLaw_normGaf_apply ha hz
  have h := memLp_log_norm_properComplexGaussianScalar 2 (by simp)
  rw [← hlaw.map_eq] at h
  exact h.comp_of_map hlaw.aemeasurable

/-- `E log |f̂(z)| = -γ / 2`. -/
private theorem integral_log_norm_normGaf (ha : IsStdComplexGaussianSeq a P) {z : X}
    (hz : 0 < (covKernel u z z).re) :
    ∫ ω, Real.log ‖normGaf u a ω z‖ ∂P = -Real.eulerMascheroniConstant / 2 := by
  rw [← integral_log_norm_properComplexGaussianScalar]
  exact (hasLaw_normGaf_apply ha hz).integral_comp
    (Real.measurable_log.comp measurable_norm).aestronglyMeasurable

/-- **Covariance of the logarithms** of two values of the normalized function:
`Cov(log ‖f̂(z)‖, log ‖f̂(w)‖) = Li₂(‖θ(z, w)‖²) / 4`; the `uₙ` are functions on any type. If
`K(z, z) = 0` or `K(w, w) = 0` both sides are `0` in Lean. -/
theorem covariance_log_norm_normGaf (ha : IsStdComplexGaussianSeq a P) (u : ℕ → X → ℂ) (z w : X) :
    covariance (fun ω ↦ Real.log ‖normGaf u a ω z‖) (fun ω ↦ Real.log ‖normGaf u a ω w‖) P =
      dilog (‖corrKernel u z w‖ ^ 2) / 4 := by
  have := ha.isProbabilityMeasure
  have h0 (x : X) : 0 ≤ (covKernel u x x).re := by
    rw [covKernel_self, ofReal_re]
    exact tsum_nonneg fun _ ↦ by positivity
  rcases (h0 z).eq_or_lt with hz | hz
  · simp [normGaf, corrKernel, ← hz, dilog]
  rcases (h0 w).eq_or_lt with hw | hw
  · simp [normGaf, corrKernel, ← hw, dilog]
  have hmat : (Matrix.of fun i j ↦ corrKernel u (![z, w] i) (![z, w] j)) =
      !![1, corrKernel u z w; conj (corrKernel u z w), 1] := by
    have h1 : corrKernel u w z = conj (corrKernel u z w) := (conj_corrKernel u z w).symm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [corrKernel_self hz, corrKernel_self hw, h1]
  have hlaw := hasLaw_normGaf ha u (![z, w])
  rw [hmat] at hlaw
  simpa using covariance_log_norm hlaw

/-- `E (log |f̂(z)| log |f̂(w)|) = Li₂(|θ(z, w)|²) / 4 + (γ / 2)²`. -/
private theorem integral_log_normGaf_mul (ha : IsStdComplexGaussianSeq a P)
    {z w : X} (hz : 0 < (covKernel u z z).re) (hw : 0 < (covKernel u w w).re) :
    ∫ ω, Real.log ‖normGaf u a ω z‖ * Real.log ‖normGaf u a ω w‖ ∂P =
      dilog (‖corrKernel u z w‖ ^ 2) / 4 + (-Real.eulerMascheroniConstant / 2) ^ 2 := by
  have := ha.isProbabilityMeasure
  have hcov := covariance_log_norm_normGaf ha u z w
  rw [covariance_eq_sub (memLp_log_norm_normGaf ha hz) (memLp_log_norm_normGaf ha hw),
    integral_log_norm_normGaf ha hz, integral_log_norm_normGaf ha hw] at hcov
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
    (hmem : ∀ᵐ z, MemLp (fun ω ↦ G ω z) 2 P) (hsq : ∀ᵐ z, ∫ ω, G ω z ^ 2 ∂P = M)
    (hh : Measurable h) (hhi : Integrable h) :
    Integrable (fun p : Ω × ℂ ↦ h p.2 * G p.1 p.2) (P.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : Ω × ℂ ↦ h p.2 * G p.1 p.2) (P.prod volume) :=
    ((hh.comp measurable_snd).mul hGm).aestronglyMeasurable
  rw [integrable_prod_iff' hm]
  refine ⟨hmem.mono fun z hz ↦ ((hz.integrable one_le_two).const_mul (h z) :), ?_⟩
  refine (hhi.norm.mul_const ((1 + M) / 2)).mono' hm.norm.prod_swap.integral_prod_right' ?_
  filter_upwards [hmem, hsq] with z hmem hsq
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp only [norm_mul]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hi := (integrable_const (1 : ℝ)).add hmem.integrable_sq
  refine (integral_mono (hmem.integrable one_le_two).norm (hi.div_const 2)
    fun ω ↦ ?_).trans_eq ?_
  · simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [← sq_abs (G ω z)]
    nlinarith [sq_nonneg (|G ω z| - 1)]
  · simp only [Pi.add_apply]
    rw [integral_div, integral_add (integrable_const _) hmem.integrable_sq, hsq,
      integral_const, probReal_univ, one_smul]

/-- `h(z) G(ω, z) h(w) G(ω, w)` is integrable in `(ω, z, w)` if `h` is integrable. -/
private theorem integrable_mul_mul_field (hGm : Measurable (Function.uncurry G))
    (hmem : ∀ᵐ z, MemLp (fun ω ↦ G ω z) 2 P) (hsq : ∀ᵐ z, ∫ ω, G ω z ^ 2 ∂P = M)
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
  have q1 := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℂ))
    (ν := (volume : Measure ℂ))
  have q2 := Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℂ))
    (ν := (volume : Measure ℂ))
  have m1 := q1.ae hmem
  have m2 := q2.ae hmem
  have s1 := q1.ae hsq
  have s2 := q2.ae hsq
  constructor
  · filter_upwards [m1, m2] with q m1 m2
    have hi : Integrable (fun ω ↦ G ω q.1 * G ω q.2) P := m1.integrable_mul m2
    refine (hi.const_mul (h q.1 * h q.2)).congr (.of_forall fun ω ↦ ?_)
    simp only [Function.uncurry]
    ring
  · refine ((hhi.norm.mul_prod hhi.norm).mul_const M).mono'
      hHm.aestronglyMeasurable.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [m1, m2, s1, s2] with q m1 m2 s1 s2
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have e (ω : Ω) : ‖(h q.1 * G ω q.1) * (h q.2 * G ω q.2)‖ =
        ‖h q.1‖ * ‖h q.2‖ * ‖G ω q.1 * G ω q.2‖ := by
      simp only [norm_mul]
      ring
    simp only [Function.uncurry, e]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hs := m1.integrable_sq.add m2.integrable_sq
    have hi : Integrable (fun ω ↦ G ω q.1 * G ω q.2) P := m1.integrable_mul m2
    refine (integral_mono hi.norm (hs.div_const 2) fun ω ↦ ?_).trans_eq ?_
    · simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
      rw [← sq_abs (G ω q.1), ← sq_abs (G ω q.2)]
      nlinarith [sq_nonneg (|G ω q.1| - |G ω q.2|)]
    · simp only [Pi.add_apply]
      rw [integral_div, integral_add m1.integrable_sq m2.integrable_sq, s1,
        s2, add_self_div_two]

variable {γ₀ : ℝ}

/-- `E ∫ h G dm = γ₀ ∫ h dm` if `E G(z) = γ₀` almost everywhere. -/
private theorem integral_integral_mul_field (hGm : Measurable (Function.uncurry G))
    (hmem : ∀ᵐ z, MemLp (fun ω ↦ G ω z) 2 P) (hsq : ∀ᵐ z, ∫ ω, G ω z ^ 2 ∂P = M)
    (hh : Measurable h) (hhi : Integrable h) (hmean : ∀ᵐ z, ∫ ω, G ω z ∂P = γ₀) :
    ∫ ω, (∫ z, h z * G ω z) ∂P = γ₀ * ∫ z, h z := by
  rw [integral_integral_swap (f := fun ω z ↦ h z * G ω z)
    (integrable_mul_field hGm hmem hsq hh hhi)]
  simp only [integral_const_mul]
  rw [integral_congr_ae (g := fun z ↦ h z * γ₀) (hmean.mono fun z hz ↦ by simp only [hz]),
    integral_mul_const, mul_comm]

omit [MeasurableSpace Ω] in
/-- The square of `∫ h G dm` is the double integral of `h(z) G(z) h(w) G(w)`. -/
private theorem sq_integral_mul_field (ω : Ω) :
    (∫ z, h z * G ω z) ^ 2 =
      ∫ q : ℂ × ℂ, (h q.1 * G ω q.1) * (h q.2 * G ω q.2) ∂volume.prod volume := by
  rw [sq]
  exact (integral_prod_mul (fun z ↦ h z * G ω z) (fun z ↦ h z * G ω z)).symm

/-- `∫ h G dm` is square integrable. -/
private theorem memLp_integral_mul_field (hGm : Measurable (Function.uncurry G))
    (hmem : ∀ᵐ z, MemLp (fun ω ↦ G ω z) 2 P) (hsq : ∀ᵐ z, ∫ ω, G ω z ^ 2 ∂P = M)
    (hh : Measurable h) (hhi : Integrable h) :
    MemLp (fun ω ↦ ∫ z, h z * G ω z) 2 P := by
  rw [memLp_two_iff_integrable_sq
    (integrable_mul_field hGm hmem hsq hh hhi).integral_prod_left.aestronglyMeasurable]
  simp only [sq_integral_mul_field]
  exact (integrable_mul_mul_field hGm hmem hsq hh hhi).integral_prod_left

/-- `Var ∫ h G dm = ∬ h(z) h(w) k(z, w)` if `k` is the covariance of the field. -/
private theorem variance_integral_mul_field (hGm : Measurable (Function.uncurry G))
    (hmem : ∀ᵐ z, MemLp (fun ω ↦ G ω z) 2 P) (hsq : ∀ᵐ z, ∫ ω, G ω z ^ 2 ∂P = M)
    (hh : Measurable h) (hhi : Integrable h) (hmean : ∀ᵐ z, ∫ ω, G ω z ∂P = γ₀)
    {k : ℂ → ℂ → ℝ}
    (hprod : ∀ᵐ q : ℂ × ℂ ∂volume.prod volume,
      ∫ ω, G ω q.1 * G ω q.2 ∂P = k q.1 q.2 + γ₀ ^ 2) :
    variance (fun ω ↦ ∫ z, h z * G ω z) P = ∫ z, ∫ w, h z * h w * k z w := by
  set H : Ω → ℂ × ℂ → ℝ := fun ω q ↦ (h q.1 * G ω q.1) * (h q.2 * G ω q.2) with hH
  have h2 : Integrable (Function.uncurry H) (P.prod (volume.prod volume)) :=
    integrable_mul_mul_field hGm hmem hsq hh hhi
  have hval : ∀ᵐ q ∂(volume.prod volume : Measure (ℂ × ℂ)), ∫ ω, H ω q ∂P =
      h q.1 * h q.2 * k q.1 q.2 + γ₀ ^ 2 * (h q.1 * h q.2) := by
    refine hprod.mono fun q hq ↦ ?_
    have e (ω : Ω) : H ω q = h q.1 * h q.2 * (G ω q.1 * G ω q.2) := by
      simp only [hH]
      ring
    simp only [e]
    rw [integral_const_mul, hq]
    ring
  have hhh : Integrable (fun q : ℂ × ℂ ↦ γ₀ ^ 2 * (h q.1 * h q.2)) (volume.prod volume) :=
    (hhi.mul_prod hhi).const_mul _
  have hD : Integrable (fun q : ℂ × ℂ ↦ h q.1 * h q.2 * k q.1 q.2) (volume.prod volume) := by
    refine (h2.integral_prod_right.sub hhh).congr (hval.mono fun q hq ↦ ?_)
    simp only [Pi.sub_apply, Function.uncurry, hq, add_sub_cancel_right]
  rw [variance_eq_sub (memLp_integral_mul_field hGm hmem hsq hh hhi)]
  simp only [Pi.pow_apply, sq_integral_mul_field]
  rw [integral_integral_swap (f := H) h2, integral_congr_ae hval, integral_add hD hhh,
    integral_const_mul, integral_prod_mul h h,
    integral_integral_mul_field hGm hmem hsq hh hhi hmean, integral_prod _ hD]
  ring

end Field

/-- There is a jointly measurable version of `log |f̂|`. -/
private theorem exists_measurable_log_norm_normGaf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u)
    (ha : IsStdComplexGaussianSeq a P) :
    ∃ G : Ω → ℂ → ℝ, Measurable (Function.uncurry G) ∧
      ∀ᵐ ω ∂P, ∀ z, Real.log ‖normGaf u a ω z‖ = G ω z := by
  obtain ⟨F, hFm, hF⟩ := exists_measurable_gaf
    (fun n ↦ (hu.differentiable n).continuous.measurable) fun n ↦ (ha.hasLaw n).aemeasurable
  refine ⟨fun ω z ↦ Real.log ‖F ω z / (√(covKernel u z z).re : ℂ)‖, ?_, ?_⟩
  · have hKc : Continuous fun z ↦ covKernel u z z :=
      hu.continuous_covKernel.comp (continuous_id.prodMk continuous_id)
    have hs : Measurable fun z : ℂ ↦ ((√(covKernel u z z).re : ℝ) : ℂ) :=
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hKc).sqrt).measurable
    exact Real.measurable_log.comp (hFm.div (hs.comp measurable_snd)).norm
  · filter_upwards [hF] with ω hω z
    simp only [normGaf, hω]

/-- For `h` measurable and integrable, `∫ h log |f̂| dm` is in `L²(P)`, has mean
`-(γ/2) ∫ h dm` and variance `¼ ∬ h(z) h(w) Li₂(|θ(z, w)|²)`, if `K(z, z) > 0` almost
everywhere. -/
private theorem integral_mul_log_normGaf_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u)
    (hK : ∀ᵐ z, 0 < (covKernel u z z).re) (ha : IsStdComplexGaussianSeq a P)
    {h : ℂ → ℝ} (hh : Measurable h) (hhi : Integrable h) :
    MemLp (fun ω ↦ ∫ z, h z * Real.log ‖normGaf u a ω z‖) 2 P ∧
      ∫ ω, (∫ z, h z * Real.log ‖normGaf u a ω z‖) ∂P =
        -Real.eulerMascheroniConstant / 2 * ∫ z, h z ∧
      variance (fun ω ↦ ∫ z, h z * Real.log ‖normGaf u a ω z‖) P =
        4⁻¹ * ∫ z, ∫ w, h z * h w * dilog (‖corrKernel u z w‖ ^ 2) := by
  have := ha.isProbabilityMeasure
  obtain ⟨G, hGm, hGn⟩ := exists_measurable_log_norm_normGaf hu ha
  set γ₀ : ℝ := -Real.eulerMascheroniConstant / 2
  have hae (z : ℂ) : (fun ω ↦ Real.log ‖normGaf u a ω z‖) =ᵐ[P] fun ω ↦ G ω z :=
    hGn.mono fun ω hω ↦ hω z
  have hmem : ∀ᵐ z, MemLp (fun ω ↦ G ω z) 2 P := hK.mono fun z hz ↦
    (memLp_log_norm_normGaf ha hz).ae_eq (hae z)
  set M : ℝ := ∫ x, Real.log ‖x‖ ^ 2 ∂properComplexGaussianScalar with hM
  have hsq : ∀ᵐ z, ∫ ω, G ω z ^ 2 ∂P = M := hK.mono fun z hz ↦ by
    rw [hM, ← (hasLaw_normGaf_apply ha hz).integral_comp (f := fun x ↦ Real.log ‖x‖ ^ 2)
      ((Real.measurable_log.comp measurable_norm).pow_const 2).aestronglyMeasurable]
    exact integral_congr_ae ((hae z).mono fun ω hω ↦ by simp only [Function.comp, hω])
  have hmean : ∀ᵐ z, ∫ ω, G ω z ∂P = γ₀ := hK.mono fun z hz ↦ by
    rw [← integral_congr_ae (hae z), integral_log_norm_normGaf ha hz]
  have hprod : ∀ᵐ q : ℂ × ℂ ∂volume.prod volume,
      ∫ ω, G ω q.1 * G ω q.2 ∂P = dilog (‖corrKernel u q.1 q.2‖ ^ 2) / 4 + γ₀ ^ 2 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℂ))
      (ν := (volume : Measure ℂ))).ae hK, (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ))).ae hK] with q k1 k2
    rw [← integral_log_normGaf_mul ha k1 k2]
    refine integral_congr_ae (hGn.mono fun ω hω ↦ ?_)
    simp only [hω]
  have hYae : (fun ω ↦ ∫ z, h z * Real.log ‖normGaf u a ω z‖) =ᵐ[P]
      fun ω ↦ ∫ z, h z * G ω z := hGn.mono fun ω hω ↦ by simp only [hω]
  refine ⟨(memLp_integral_mul_field hGm hmem hsq hh hhi).ae_eq hYae.symm, ?_, ?_⟩
  · rw [integral_congr_ae hYae, integral_integral_mul_field hGm hmem hsq hh hhi hmean]
  · rw [variance_congr hYae, variance_integral_mul_field hGm hmem hsq hh hhi hmean
      (k := fun z w ↦ dilog (‖corrKernel u z w‖ ^ 2) / 4) hprod, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    ring

/-- The same for `h` integrable. -/
private theorem integral_mul_log_normGaf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u) (hK : ∀ᵐ z, 0 < (covKernel u z z).re)
    (ha : IsStdComplexGaussianSeq a P) {h : ℂ → ℝ} (hh : Integrable h) :
    MemLp (fun ω ↦ ∫ z, h z * Real.log ‖normGaf u a ω z‖) 2 P ∧
      ∫ ω, (∫ z, h z * Real.log ‖normGaf u a ω z‖) ∂P =
        -Real.eulerMascheroniConstant / 2 * ∫ z, h z ∧
      variance (fun ω ↦ ∫ z, h z * Real.log ‖normGaf u a ω z‖) P =
        4⁻¹ * ∫ z, ∫ w, h z * h w * dilog (‖corrKernel u z w‖ ^ 2) := by
  obtain ⟨h', hm, hae⟩ : ∃ h' : ℂ → ℝ, Measurable h' ∧ h =ᵐ[volume] h' :=
    ⟨_, hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable, hh.aestronglyMeasurable.ae_eq_mk⟩
  have e₁ (g : ℂ → ℝ) : ∫ z, h z * g z = ∫ z, h' z * g z :=
    integral_congr_ae (hae.mono fun z hz ↦ by simp only [hz])
  have e₂ : ∫ z, ∫ w, h z * h w * dilog (‖corrKernel u z w‖ ^ 2) =
      ∫ z, ∫ w, h' z * h' w * dilog (‖corrKernel u z w‖ ^ 2) :=
    integral_congr_ae (hae.mono fun z hz ↦ integral_congr_ae (hae.mono fun w hw ↦ by
      simp only [hz, hw]))
  simp only [e₁, e₂, integral_congr_ae hae]
  exact integral_mul_log_normGaf_of_measurable hu hK ha hm (hh.congr hae)

section Statements

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ}

omit [MeasurableSpace Ω] in
/-- If all the `uₙ` vanish then so does the normalized function. -/
private theorem normGaf_eq_zero (h : ∀ n, u n = 0) (ω : Ω) (z : ℂ) : normGaf u a ω z = 0 := by
  simp [normGaf, covKernel, h]

omit [MeasurableSpace Ω] in
/-- If all the `uₙ` vanish then so does the counting measure of the zeros of the sum. -/
private theorem zeroMeasure_gaf_eq_zero (h : ∀ n, u n = 0) (ω : Ω) :
    zeroMeasure (gaf u a ω) = 0 := by
  rw [gaf_eq_zero h, zeroMeasure_zero]

/-- For `h` integrable, `∫ h log ‖f̂‖` is in `L²(P)`.  The common zeros of the `uₙ` are allowed. -/
theorem memLp_integral_mul_log_normGaf (hu : IsGAFSystem u) (ha : IsStdComplexGaussianSeq a P)
    {h : ℂ → ℝ} (hh : Integrable h) :
    MemLp (fun ω ↦ ∫ z, h z * Real.log ‖normGaf u a ω z‖) 2 P := by
  have := ha.isProbabilityMeasure
  by_cases hu0 : ∀ n, u n = 0
  · simp [normGaf_eq_zero hu0]
  push Not at hu0
  obtain ⟨n, hn⟩ := hu0
  exact (integral_mul_log_normGaf hu (hu.ae_covKernel_self_pos hn) ha hh).1

/-- `E ∫ h log ‖f̂‖ = -(γ/2) ∫ h` for `h` integrable, if `K(z, z) > 0` for almost every `z`. -/
theorem integral_integral_mul_log_normGaf (hu : IsGAFSystem u)
    (hK : ∀ᵐ z, 0 < (covKernel u z z).re) (ha : IsStdComplexGaussianSeq a P) {h : ℂ → ℝ}
    (hh : Integrable h) :
    ∫ ω, (∫ z, h z * Real.log ‖normGaf u a ω z‖) ∂P =
      -Real.eulerMascheroniConstant / 2 * ∫ z, h z :=
  (integral_mul_log_normGaf hu hK ha hh).2.1

/-- `Var ∫ h log ‖f̂‖ = ¼ ∬ h(z) h(w) Li₂(‖θ(z, w)‖²)` for `h` integrable.  The
common zeros of the `uₙ` are allowed. -/
theorem variance_integral_mul_log_normGaf (hu : IsGAFSystem u)
    (ha : IsStdComplexGaussianSeq a P) {h : ℂ → ℝ} (hh : Integrable h) :
    variance (fun ω ↦ ∫ z, h z * Real.log ‖normGaf u a ω z‖) P =
      4⁻¹ * ∫ z, ∫ w, h z * h w * dilog (‖corrKernel u z w‖ ^ 2) := by
  by_cases hu0 : ∀ n, u n = 0
  · have h0 (z w : ℂ) : h z * h w * dilog (‖corrKernel u z w‖ ^ 2) = 0 := by
      simp [corrKernel, covKernel, hu0, dilog]
    simp only [normGaf_eq_zero hu0, norm_zero, Real.log_zero, mul_zero, integral_zero, h0]
    exact variance_zero P
  push Not at hu0
  obtain ⟨n, hn⟩ := hu0
  exact (integral_mul_log_normGaf hu (hu.ae_covKernel_self_pos hn) ha hh).2.2

private theorem memLp_integral_zeroMeasure_of_contDiff (hu : IsGAFSystem u)
    (ha : IsStdComplexGaussianSeq a P) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) :
    MemLp (fun ω ↦ ∫ z, ψ z ∂zeroMeasure (gaf u a ω)) 2 P := by
  have := ha.isProbabilityMeasure
  obtain ⟨hc, hcs, -⟩ := laplacian_facts hψ hψc
  have hL := memLp_integral_mul_log_normGaf hu ha (hc.integrable_of_hasCompactSupport hcs)
  have hL' := (hL.const_mul (2 * Real.pi)⁻¹).add (memLp_const (p := 2)
    ((4 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log (covKernel u z z).re))
  exact hL'.ae_eq ((ae_integral_zeroMeasure_gaf hu ha hψ hψc).mono fun ω hω ↦ hω.symm)

/-- The linear statistics `∫ ψ dn` of the zeros, for `ψ` measurable and bounded with compact
support, are square integrable.  In particular the number of zeros in a bounded Borel set has
finite variance.  The common zeros of the `uₙ` are allowed. -/
theorem memLp_integral_zeroMeasure (hu : IsGAFSystem u) (ha : IsStdComplexGaussianSeq a P)
    {ψ : ℂ → ℝ} (hψ : Measurable ψ) (hψb : ∃ C, ∀ z, ‖ψ z‖ ≤ C) (hψc : HasCompactSupport ψ) :
    MemLp (fun ω ↦ ∫ z, ψ z ∂zeroMeasure (gaf u a ω)) 2 P := by
  obtain ⟨C, hC⟩ := hψb
  obtain ⟨R, hR0, hR⟩ := hψc.isCompact.isBounded.subset_closedBall_lt 0 0
  -- `|ψ|` is at most a multiple of a smooth function
  let f : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR0, lt_add_one R⟩
  have hf : ∀ z, ‖ψ z‖ ≤ C * f z := fun z ↦ by
    by_cases hz : z ∈ tsupport ψ
    · rw [f.one_of_mem_closedBall (hR hz), mul_one]
      exact hC z
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans (hC 0)) f.nonneg
  refine ((memLp_integral_zeroMeasure_of_contDiff hu ha (f.contDiff (n := 2))
    f.hasCompactSupport).const_mul C).mono
    (aemeasurable_integral_zeroMeasure hu ha hψ).aestronglyMeasurable ?_
  filter_upwards [ae_differentiable_gaf hu ha] with ω hω
  have := isFiniteMeasureOnCompacts_zeroMeasure hω
  have hi : Integrable (fun z ↦ C * f z) (zeroMeasure (gaf u a ω)) :=
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).const_mul C
  refine (norm_integral_le_of_norm_le hi (.of_forall hf)).trans ?_
  rw [integral_const_mul]
  exact le_abs_self _

/-- **The Edelman–Kostlan formula**: `E ∫ ψ dn = (4π)⁻¹ ∫ Δψ(z) log K(z, z)`, where `n` is the
counting measure of the zeros and `ψ` is of class `C²` with compact support.  The common zeros of
the `uₙ` are allowed. -/
theorem integral_integral_zeroMeasure (hu : IsGAFSystem u) (ha : IsStdComplexGaussianSeq a P)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    ∫ ω, (∫ z, ψ z ∂zeroMeasure (gaf u a ω)) ∂P =
      (4 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log (covKernel u z z).re := by
  have := ha.isProbabilityMeasure
  obtain ⟨hc, hcs, h0⟩ := laplacian_facts hψ hψc
  by_cases hu0 : ∀ n, u n = 0
  · simp [zeroMeasure_gaf_eq_zero hu0, covKernel, hu0]
  push Not at hu0
  obtain ⟨n, hn⟩ := hu0
  have hL := memLp_integral_mul_log_normGaf hu ha (hc.integrable_of_hasCompactSupport hcs)
  have hE := integral_integral_mul_log_normGaf hu (hu.ae_covKernel_self_pos hn) ha
    (hc.integrable_of_hasCompactSupport hcs)
  rw [integral_congr_ae (ae_integral_zeroMeasure_gaf hu ha hψ hψc),
    integral_add ((hL.integrable one_le_two).const_mul _)
    (integrable_const _), integral_const_mul, hE, h0, integral_const, probReal_univ, one_smul]
  ring

/-- **The variance of a smooth linear statistic** of the zeros:
`Var ∫ ψ dn = (16π²)⁻¹ ∬ Δψ(z) Δψ(w) Li₂(‖θ(z, w)‖²)`, for `ψ` of class `C²` with compact
support.  The common zeros of the `uₙ` are allowed. -/
theorem variance_integral_zeroMeasure (hu : IsGAFSystem u) (ha : IsStdComplexGaussianSeq a P)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    variance (fun ω ↦ ∫ z, ψ z ∂zeroMeasure (gaf u a ω)) P =
      (16 * Real.pi ^ 2)⁻¹ * ∫ z, ∫ w, Δ ψ z * Δ ψ w * dilog (‖corrKernel u z w‖ ^ 2) := by
  have := ha.isProbabilityMeasure
  obtain ⟨hc, hcs, -⟩ := laplacian_facts hψ hψc
  have hL := memLp_integral_mul_log_normGaf hu ha (hc.integrable_of_hasCompactSupport hcs)
  rw [variance_congr (ae_integral_zeroMeasure_gaf hu ha hψ hψc),
    variance_add_const (hL.aestronglyMeasurable.const_mul _), variance_const_mul,
    variance_integral_mul_log_normGaf hu ha (hc.integrable_of_hasCompactSupport hcs)]
  ring

end Statements

end AnalysisToolkit
