/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import AnalysisToolkit.Special.Dilog
import AnalysisToolkit.GaussianAnalytic.Law
import AnalysisToolkit.GaussianAnalytic.LogMoments
import TauCeti.Analysis.SpecialFunctions.Integrals.FrullaniExp
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product

/-!
# The covariance of the logarithms of two complex Gaussian variables

If `(ξ, η)` is a centred proper complex Gaussian vector with `E ‖ξ‖² = E ‖η‖² = 1` and
`E ξ η̄ = θ`, then `Cov(log ‖ξ‖, log ‖η‖) = Li₂(‖θ‖²) / 4`, where `Li₂(t) = ∑_{n ≥ 1} tⁿ / n²`
is `AnalysisToolkit.dilog`.

## Main results

* `AnalysisToolkit.covariance_log_norm`.
* `AnalysisToolkit.posSemidef_fin_two_of_norm_le_one`: the covariance matrix of the pair.

## Implementation notes

By Frullani's formula `log r = ∫₀^∞ (e^{-u} - e^{-ur}) / u du`, whose integrand has constant sign,
Fubini's theorem gives
`Cov(log‖X‖², log‖Y‖²) = ∫∫ (E e^{-u‖X‖² - v‖Y‖²} - E e^{-u‖X‖²} E e^{-v‖Y‖²}) / (uv)`, and
`E e^{-u‖X‖² - v‖Y‖²} = ((1+u)(1+v) - uv‖θ‖²)⁻¹`.  The geometric series in
`‖θ‖² u/(1+u) v/(1+v)` integrates term by term to `∑ ‖θ‖^{2n}/n²`.  This works for all `‖θ‖ ≤ 1`.

**Provenance.** MR3254523, `RandomZeros/LogCovariance.lean` (same author, Apache-2.0); Frullani's
formula is now the one of Tau Ceti.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate ComplexOrder

public section

namespace AnalysisToolkit

/-! ### Frullani's formula -/

/-- The integrand of Frullani's formula `log r = ∫₀^∞ (e^{-u} - e^{-ur}) / u du`. -/
private noncomputable def frul (r u : ℝ) : ℝ :=
  (Real.exp (-u) - Real.exp (-(u * r))) / u

private theorem measurable_frul : Measurable (Function.uncurry frul) := by
  unfold frul Function.uncurry
  fun_prop

/-- `frul` in the form of `Real.integral_Ioi_inv_mul_exp_neg_mul_sub`. -/
private theorem frul_eq (r u : ℝ) :
    frul r u = u⁻¹ * (Real.exp (-(1 * u)) - Real.exp (-(r * u))) := by
  rw [frul, one_mul, mul_comm r, div_eq_inv_mul]

private theorem integrableOn_frul {r : ℝ} (hr : 0 < r) : IntegrableOn (frul r) (Ioi 0) :=
  (Real.integrableOn_inv_mul_exp_neg_mul_sub one_pos hr).congr_fun
    (fun u _ ↦ (frul_eq r u).symm) measurableSet_Ioi

private theorem integral_frul {r : ℝ} (hr : 0 < r) : ∫ u in Ioi 0, frul r u = Real.log r := by
  simp_rw [frul_eq]
  rw [Real.integral_Ioi_inv_mul_exp_neg_mul_sub one_pos hr, div_one]

private theorem integral_abs_frul {r : ℝ} (hr : 0 < r) :
    ∫ u in Ioi 0, |frul r u| = |Real.log r| := by
  simp_rw [frul_eq]
  rw [Real.integral_Ioi_abs_inv_mul_exp_neg_mul_sub one_pos hr, div_one]

/-- A standard complex Gaussian has almost surely positive modulus. -/
private theorem ae_norm_pos : ∀ᵐ z : ℂ ∂properComplexGaussianScalar, 0 < ‖z‖ :=
  ae_ne_zero_properComplexGaussianScalar.mono fun _ ↦ norm_pos_iff.2

/-! ### The covariance -/

/-- `∫₀^∞ uⁿ / (1 + u)^{n+2} du = 1 / (n + 1)`. -/
private theorem integral_pow_div_Ioi (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ n / (1 + u) ^ (n + 2)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), u ^ n / (1 + u) ^ (n + 2) = ((n : ℝ) + 1)⁻¹ := by
  set g : ℝ → ℝ := fun u ↦ (1 - (1 + u)⁻¹) ^ (n + 1) / (n + 1) with hg
  have hd (u : ℝ) (hu : u ∈ Ici (0 : ℝ)) :
      HasDerivAt g (u ^ n / (1 + u) ^ (n + 2)) u := by
    have h1 : (1 + u) ≠ 0 := by
      have : (0 : ℝ) ≤ u := hu
      positivity
    have h := (((((hasDerivAt_id u).const_add 1).fun_inv h1).const_sub 1).fun_pow
      (n + 1)).div_const ((n : ℝ) + 1)
    refine h.congr_deriv ?_
    have h2 : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
    simp only [id_eq, h2, add_tsub_cancel_right, Nat.cast_add, Nat.cast_one, div_pow]
    field_simp
    ring
  have hpos : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ u ^ n / (1 + u) ^ (n + 2) := fun u (hu : 0 < u) ↦ by
    positivity
  have hlim : Tendsto g atTop (𝓝 ((n : ℝ) + 1)⁻¹) := by
    have h : Tendsto (fun u : ℝ ↦ (1 + u)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
    have := ((h.const_sub 1).pow (n + 1)).div_const ((n : ℝ) + 1)
    simpa [hg, one_div] using this
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim]
  simp [hg]

/-- The sum of the series whose integral over `(0, ∞)²` is `Li₂(t)`. -/
private theorem tsum_pow_div_mul_pow_div {t u v : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hu : 0 < u)
    (hv : 0 < v) :
    ∑' n : ℕ, t ^ (n + 1) * (u ^ n / (1 + u) ^ (n + 2) * (v ^ n / (1 + v) ^ (n + 2))) =
      (((1 + u) * (1 + v) - u * v * t)⁻¹ - (1 + u)⁻¹ * (1 + v)⁻¹) / (u * v) := by
  set q : ℝ := u / (1 + u) * (v / (1 + v)) * t with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have ha : u / (1 + u) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have hb : v / (1 + v) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    exact (mul_le_of_le_one_right (by positivity) h1).trans_lt
      ((mul_le_of_le_one_right (by positivity) hb).trans_lt ha)
  have hterm (n : ℕ) : t ^ (n + 1) * (u ^ n / (1 + u) ^ (n + 2) * (v ^ n / (1 + v) ^ (n + 2))) =
      q * ((1 + u) * (1 + v) * (u * v))⁻¹ * q ^ n := by
    simp only [hq, mul_pow, div_pow]
    field_simp
    ring
  have hne : (1 + u) * (1 + v) - u * v * t ≠ 0 := by
    have : u * v * t ≤ u * v := mul_le_of_le_one_right (by positivity) h1
    nlinarith
  rw [tsum_congr hterm, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have h1q : 1 - q = ((1 + u) * (1 + v) - u * v * t) / ((1 + u) * (1 + v)) := by
    rw [hq]
    field_simp
  rw [h1q, hq]
  field_simp
  ring

/-- The double integral which gives the covariance:
`∫∫ (((1+u)(1+v) - uvt)⁻¹ - (1+u)⁻¹ (1+v)⁻¹) / (uv) du dv = Li₂(t)`. -/
private theorem integral_covKernel_frul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∫ p : ℝ × ℝ, (((1 + p.1) * (1 + p.2) - p.1 * p.2 * t)⁻¹ - (1 + p.1)⁻¹ * (1 + p.2)⁻¹) /
        (p.1 * p.2) ∂(volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)) = dilog t := by
  set k : ℕ → ℝ → ℝ := fun n u ↦ u ^ n / (1 + u) ^ (n + 2) with hk
  set F : ℕ → ℝ × ℝ → ℝ := fun n p ↦ t ^ (n + 1) * (k n p.1 * k n p.2) with hF
  have hFi (n : ℕ) : Integrable (F n)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    ((integral_pow_div_Ioi n).1.mul_prod (integral_pow_div_Ioi n).1).const_mul _
  have hFv (n : ℕ) : ∫ p, F n p ∂(volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)) =
      t ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
    simp only [hF, hk]
    rw [integral_const_mul, integral_prod_mul (fun u : ℝ ↦ u ^ n / (1 + u) ^ (n + 2))
      (fun u : ℝ ↦ u ^ n / (1 + u) ^ (n + 2)), (integral_pow_div_Ioi n).2, div_eq_mul_inv,
      ← inv_pow, sq ((n : ℝ) + 1)⁻¹]
  have hFn : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))),
      p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  have hsum : Summable fun n ↦
      ∫ p, ‖F n p‖ ∂(volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)) := by
    refine (summable_dilog ((abs_of_nonneg h0).trans_le h1)).congr fun n ↦ ?_
    rw [← hFv n]
    refine integral_congr_ae ?_
    filter_upwards [hFn] with p ⟨(hu : 0 < p.1), (hv : 0 < p.2)⟩
    rw [Real.norm_of_nonneg]
    simp only [hF, hk]
    positivity
  rw [dilog, ← tsum_congr hFv, integral_tsum_of_summable_integral_norm hFi hsum]
  refine integral_congr_ae ?_
  filter_upwards [hFn] with p ⟨(hu : 0 < p.1), (hv : 0 < p.2)⟩
  exact (tsum_pow_div_mul_pow_div h0 h1 hu hv).symm

/-! ### The covariance of the logarithms of two positive random variables

`R` and `S` are positive random variables with square integrable logarithms, and
`E e^{-uR} = E e^{-uS} = (1 + u)⁻¹`. -/

section Laplace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {R S T : Ω → ℝ}

/-- `exp(-uT)` is integrable for a positive random variable `T`. -/
private theorem integrable_exp_neg_mul (hT : Measurable T) (hTp : ∀ᵐ p ∂P, 0 < T p) {u : ℝ}
    (hu : 0 < u) : Integrable (fun p ↦ Real.exp (-(u * T p))) P := by
  refine Integrable.of_bound (by fun_prop) 1 (hTp.mono fun p hp ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- Frullani's integrand, composed with `T`, is integrable in both variables. -/
private theorem integrable_frul_comp (hT : Measurable T) (hTp : ∀ᵐ p ∂P, 0 < T p)
    (hTL : MemLp (fun p ↦ Real.log (T p)) 2 P) :
    Integrable (fun q : Ω × ℝ ↦ frul (T q.1) q.2) (P.prod (volume.restrict (Ioi 0))) := by
  have hm : Measurable fun q : Ω × ℝ ↦ frul (T q.1) q.2 :=
    measurable_frul.comp ((hT.comp measurable_fst).prodMk measurable_snd)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨hTp.mono fun p hp ↦ integrableOn_frul hp, ?_⟩
  refine (hTL.integrable one_le_two).norm.congr (hTp.mono fun p hp ↦ ?_)
  exact (integral_abs_frul hp).symm

/-- `E log T = ∫₀^∞ (E (e^{-u} - e^{-uT})) / u du`. -/
private theorem integral_log_comp (hT : Measurable T) (hTp : ∀ᵐ p ∂P, 0 < T p)
    (hTL : MemLp (fun p ↦ Real.log (T p)) 2 P) :
    ∫ p, Real.log (T p) ∂P = ∫ u in Ioi 0, ∫ p, frul (T p) u ∂P := by
  rw [integral_integral_swap (f := fun u p ↦ frul (T p) u)
    (integrable_frul_comp hT hTp hTL).swap]
  exact integral_congr_ae (hTp.mono fun p hp ↦ (integral_frul hp).symm)

/-- The expectation of Frullani's integrand when `E e^{-uT} = (1 + u)⁻¹`. -/
private theorem integral_frul_of_laplace (hT : Measurable T) (hTp : ∀ᵐ p ∂P, 0 < T p) {u : ℝ}
    (hu : 0 < u) (hL : ∫ p, Real.exp (-(u * T p)) ∂P = (1 + u)⁻¹) :
    ∫ p, frul (T p) u ∂P = (Real.exp (-u) - (1 + u)⁻¹) / u := by
  simp only [frul]
  rw [integral_div, integral_sub (integrable_const _) (integrable_exp_neg_mul hT hTp hu), hL,
    integral_const, probReal_univ, one_smul]

/-- The expectation of the product of two Frullani integrands: the product of the expectations
plus a term which involves the joint Laplace transform `L` of `R` and `S`. -/
private theorem integral_frul_mul_frul (hR : Measurable R) (hS : Measurable S)
    (hRp : ∀ᵐ p ∂P, 0 < R p) (hSp : ∀ᵐ p ∂P, 0 < S p) {u v L : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hRL : ∫ p, Real.exp (-(u * R p)) ∂P = (1 + u)⁻¹)
    (hSL : ∫ p, Real.exp (-(v * S p)) ∂P = (1 + v)⁻¹)
    (hL : ∫ p, Real.exp (-(u * R p)) * Real.exp (-(v * S p)) ∂P = L) :
    ∫ p, frul (R p) u * frul (S p) v ∂P =
      (Real.exp (-u) - (1 + u)⁻¹) / u * ((Real.exp (-v) - (1 + v)⁻¹) / v) +
        (L - (1 + u)⁻¹ * (1 + v)⁻¹) / (u * v) := by
  have i1 := (integrable_exp_neg_mul hS hSp hv).const_mul (Real.exp (-u))
  have i2 := (integrable_exp_neg_mul hR hRp hu).const_mul (Real.exp (-v))
  have i12 : Integrable (fun p ↦ Real.exp (-(u * R p)) * Real.exp (-(v * S p))) P := by
    refine (integrable_exp_neg_mul hS hSp hv).bdd_mul (c := 1) (by fun_prop)
      (hRp.mono fun p hp ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hexpand (p : Ω) : frul (R p) u * frul (S p) v = (Real.exp (-u) * Real.exp (-v) -
      Real.exp (-u) * Real.exp (-(v * S p)) - Real.exp (-v) * Real.exp (-(u * R p)) +
      Real.exp (-(u * R p)) * Real.exp (-(v * S p))) / (u * v) := by
    simp only [frul]
    field_simp
    ring
  have i0 : Integrable (fun _ : Ω ↦ Real.exp (-u) * Real.exp (-v)) P := integrable_const _
  have i01 : Integrable (fun p ↦ Real.exp (-u) * Real.exp (-v) -
      Real.exp (-u) * Real.exp (-(v * S p))) P := i0.sub i1
  have i012 : Integrable (fun p ↦ Real.exp (-u) * Real.exp (-v) -
      Real.exp (-u) * Real.exp (-(v * S p)) - Real.exp (-v) * Real.exp (-(u * R p))) P :=
    i01.sub i2
  simp only [hexpand]
  rw [integral_div, integral_add i012 i12, integral_sub i01 i2, integral_sub i0 i1,
    integral_const, probReal_univ, one_smul]
  simp only [integral_const_mul]
  rw [hRL, hSL, hL]
  field_simp
  ring

/-- `E log T = ∫₀^∞ g` for `g (u) = (e^{-u} - (1 + u)⁻¹) / u` if `E e^{-uT} = (1 + u)⁻¹`. -/
private theorem integral_log_of_laplace (hT : Measurable T) (hTp : ∀ᵐ p ∂P, 0 < T p)
    (hTL : MemLp (fun p ↦ Real.log (T p)) 2 P)
    (hlap : ∀ u, 0 < u → ∫ p, Real.exp (-(u * T p)) ∂P = (1 + u)⁻¹) :
    IntegrableOn (fun u ↦ (Real.exp (-u) - (1 + u)⁻¹) / u) (Ioi 0) ∧
      ∫ p, Real.log (T p) ∂P = ∫ u in Ioi 0, (Real.exp (-u) - (1 + u)⁻¹) / u := by
  have hg' : (fun u ↦ ∫ p, frul (T p) u ∂P) =ᵐ[volume.restrict (Ioi 0)]
      fun u ↦ (Real.exp (-u) - (1 + u)⁻¹) / u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact integral_frul_of_laplace hT hTp hu (hlap u hu)
  exact ⟨(integrable_frul_comp hT hTp hTL).integral_prod_right.congr hg',
    (integral_log_comp hT hTp hTL).trans (integral_congr_ae hg')⟩

omit [IsProbabilityMeasure P] in
/-- The product of the two Frullani integrands is integrable in the three variables. -/
private theorem integrable_frul_mul_frul (hR : Measurable R) (hS : Measurable S)
    (hRp : ∀ᵐ p ∂P, 0 < R p) (hSp : ∀ᵐ p ∂P, 0 < S p)
    (hRL : MemLp (fun p ↦ Real.log (R p)) 2 P) (hSL : MemLp (fun p ↦ Real.log (S p)) 2 P) :
    Integrable (Function.uncurry fun p (q : ℝ × ℝ) ↦ frul (R p) q.1 * frul (S p) q.2)
      (P.prod ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) := by
  have hHm : Measurable (Function.uncurry fun p (q : ℝ × ℝ) ↦ frul (R p) q.1 * frul (S p) q.2) :=
    (measurable_frul.comp ((hR.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).mul
    (measurable_frul.comp ((hS.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)))
  rw [integrable_prod_iff hHm.aestronglyMeasurable]
  constructor
  · filter_upwards [hRp, hSp] with p h1 h2
    exact (integrableOn_frul h1).mul_prod (integrableOn_frul h2)
  · have h : Integrable (fun p ↦ |Real.log (R p)| * |Real.log (S p)|) P :=
      hRL.norm.integrable_mul hSL.norm
    refine h.congr ?_
    filter_upwards [hRp, hSp] with p h1 h2
    simp only [Function.uncurry, norm_mul, Real.norm_eq_abs]
    rw [integral_prod_mul (fun u ↦ |frul (R p) u|) (fun v ↦ |frul (S p) v|),
      integral_abs_frul h1, integral_abs_frul h2]

/-- If moreover `E e^{-uR - vS} = ((1 + u)(1 + v) - uvt)⁻¹` with `0 ≤ t ≤ 1`, then
`Cov(log R, log S) = Li₂(t)`. -/
private theorem integral_log_mul_log_of_laplace (hR : Measurable R) (hS : Measurable S)
    (hRp : ∀ᵐ p ∂P, 0 < R p) (hSp : ∀ᵐ p ∂P, 0 < S p)
    (hRL : MemLp (fun p ↦ Real.log (R p)) 2 P) (hSL : MemLp (fun p ↦ Real.log (S p)) 2 P)
    (hRlap : ∀ u, 0 < u → ∫ p, Real.exp (-(u * R p)) ∂P = (1 + u)⁻¹)
    (hSlap : ∀ v, 0 < v → ∫ p, Real.exp (-(v * S p)) ∂P = (1 + v)⁻¹)
    {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (hpair : ∀ u v, 0 < u → 0 < v → ∫ p, Real.exp (-(u * R p)) * Real.exp (-(v * S p)) ∂P =
      ((1 + u) * (1 + v) - u * v * t)⁻¹) :
    ∫ p, Real.log (R p) * Real.log (S p) ∂P =
      (∫ p, Real.log (R p) ∂P) * (∫ p, Real.log (S p) ∂P) + dilog t := by
  set U : Measure ℝ := volume.restrict (Ioi 0) with hU
  set g : ℝ → ℝ := fun u ↦ (Real.exp (-u) - (1 + u)⁻¹) / u
  -- the marginal expectations
  obtain ⟨hgR, hER⟩ := integral_log_of_laplace hR hRp hRL hRlap
  obtain ⟨-, hES⟩ := integral_log_of_laplace hS hSp hSL hSlap
  have hgSR : ∫ u, g u ∂U = ∫ p, Real.log (R p) ∂P := hER.symm
  -- two variables
  set H : Ω → ℝ × ℝ → ℝ := fun p q ↦ frul (R p) q.1 * frul (S p) q.2 with hH
  have hHi : Integrable (Function.uncurry H) (P.prod (U.prod U)) :=
    integrable_frul_mul_frul hR hS hRp hSp hRL hSL
  set c : ℝ × ℝ → ℝ := fun q ↦
    (((1 + q.1) * (1 + q.2) - q.1 * q.2 * t)⁻¹ - (1 + q.1)⁻¹ * (1 + q.2)⁻¹) /
      (q.1 * q.2)
  have hval : (fun q ↦ ∫ p, H p q ∂P) =ᵐ[U.prod U] fun q ↦ g q.1 * g q.2 + c q := by
    rw [hU, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
      with q ⟨(hu : 0 < q.1), (hv : 0 < q.2)⟩
    exact integral_frul_mul_frul hR hS hRp hSp hu hv (hRlap _ hu) (hSlap _ hv) (hpair _ _ hu hv)
  have hHr : Integrable (fun q ↦ g q.1 * g q.2 + c q) (U.prod U) :=
    hHi.integral_prod_right.congr hval
  have hgg : Integrable (fun q : ℝ × ℝ ↦ g q.1 * g q.2) (U.prod U) := hgR.mul_prod hgR
  have hci : Integrable c (U.prod U) := by
    refine (hHr.sub hgg).congr (.of_forall fun q ↦ ?_)
    simp
  calc ∫ p, Real.log (R p) * Real.log (S p) ∂P = ∫ p, ∫ q, H p q ∂U.prod U ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hRp, hSp] with p h1 h2
        simp only [hH]
        rw [integral_prod_mul (fun u ↦ frul (R p) u) (fun v ↦ frul (S p) v), integral_frul h1,
          integral_frul h2]
    _ = ∫ q, ∫ p, H p q ∂P ∂U.prod U := integral_integral_swap hHi
    _ = (∫ u, g u ∂U) * (∫ u, g u ∂U) + ∫ q, c q ∂U.prod U := by
        rw [integral_congr_ae hval, integral_add hgg hci, integral_prod_mul g g]
    _ = _ := by
        rw [hgSR]
        nth_rewrite 2 [← hgSR]
        rw [← hES]
        congr 1
        exact integral_covKernel_frul t0 t1

end Laplace

/-- `E log|X|² log|Y|² = E log|X|² E log|Y|² + Li₂(|θ|²)`, in the model `X = x`,
`Y = conj θ x + (1 - |θ|²)^{1/2} ζ`. -/
private theorem integral_log_mul_log {θ : ℂ} (hθ : ‖θ‖ ≤ 1)
    (hRm : MeasurePreserving (fun p : ℂ × ℂ ↦ p.1)
      (properComplexGaussianScalar.prod properComplexGaussianScalar) properComplexGaussianScalar)
    (hSm : MeasurePreserving
      (fun p : ℂ × ℂ ↦ conj θ * p.1 + (√(1 - ‖θ‖ ^ 2) : ℂ) * p.2)
      (properComplexGaussianScalar.prod properComplexGaussianScalar) properComplexGaussianScalar) :
    ∫ p, Real.log (‖p.1‖ ^ 2) * Real.log (‖conj θ * p.1 + (√(1 - ‖θ‖ ^ 2) : ℂ) * p.2‖ ^ 2)
        ∂properComplexGaussianScalar.prod properComplexGaussianScalar =
      (∫ p, Real.log (‖p.1‖ ^ 2) ∂properComplexGaussianScalar.prod properComplexGaussianScalar) *
          (∫ p, Real.log (‖conj θ * p.1 + (√(1 - ‖θ‖ ^ 2) : ℂ) * p.2‖ ^ 2)
            ∂properComplexGaussianScalar.prod properComplexGaussianScalar) +
        dilog (‖θ‖ ^ 2) := by
  have hsq (z : ℂ) : Real.log (‖z‖ ^ 2) = 2 * Real.log ‖z‖ := by
    rw [Real.log_pow, Nat.cast_ofNat]
  refine integral_log_mul_log_of_laplace (by fun_prop) (by fun_prop)
    ((hRm.quasiMeasurePreserving.ae ae_norm_pos).mono fun _ hp ↦ by positivity)
    ((hSm.quasiMeasurePreserving.ae ae_norm_pos).mono fun _ hp ↦ by positivity)
    ?_ ?_ (fun u hu ↦ ?_) (fun v hv ↦ ?_) (sq_nonneg _) (pow_le_one₀ (norm_nonneg θ) hθ)
    fun u v hu hv ↦ integral_exp_neg_pair_properComplexGaussianScalar hθ hu.le hv.le
  · simp only [hsq]
    exact ((memLp_log_norm_properComplexGaussianScalar 2 (by simp)).comp_measurePreserving
      hRm).const_mul 2
  · simp only [hsq]
    exact ((memLp_log_norm_properComplexGaussianScalar 2 (by simp)).comp_measurePreserving
      hSm).const_mul 2
  · have h := integral_exp_neg_pair_properComplexGaussianScalar hθ hu.le le_rfl
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one, add_zero, mul_zero, sub_zero] using h
  · have h := integral_exp_neg_pair_properComplexGaussianScalar hθ le_rfl hv.le
    simpa only [zero_mul, neg_zero, Real.exp_zero, one_mul, add_zero, sub_zero] using h

/-- The factorization `(1, θ; conj θ, 1) = L Lᴴ` with `L` lower triangular. -/
private theorem lowerTriangular_mul_conjTranspose {θ : ℂ} (hθ : ‖θ‖ ≤ 1) :
    !![1, 0; conj θ, (√(1 - ‖θ‖ ^ 2) : ℂ)] *
        !![1, 0; conj θ, (√(1 - ‖θ‖ ^ 2) : ℂ)].conjTranspose = !![1, θ; conj θ, 1] := by
  have h0 : 0 ≤ 1 - ‖θ‖ ^ 2 := by
    nlinarith [norm_nonneg θ]
  have h1 : conj θ * θ + (√(1 - ‖θ‖ ^ 2) : ℂ) * (√(1 - ‖θ‖ ^ 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0, Complex.conj_mul']
    push_cast
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h1]

/-- The matrix with rows `(1, θ)` and `(conj θ, 1)` is positive semidefinite if `‖θ‖ ≤ 1`. It is the
covariance matrix of a pair of complex variables with unit variances. For matrices of size two in
general see `Matrix.IsHermitian.posSemidef_iff_trace_nonneg_and_det_nonneg` of Tau Ceti. -/
theorem posSemidef_fin_two_of_norm_le_one {θ : ℂ} (hθ : ‖θ‖ ≤ 1) :
    (!![1, θ; conj θ, 1] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
  rw [← lowerTriangular_mul_conjTranspose hθ]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- The pair `(x, conj θ x + (1 - |θ|²)^{1/2} ζ)`, with `x`, `ζ` independent standard complex
Gaussians, is proper complex Gaussian with covariance `(1, θ; conj θ, 1)`. -/
private theorem map_pair_properComplexGaussianScalar {θ : ℂ} (hθ : ‖θ‖ ≤ 1) :
    (properComplexGaussianScalar.prod properComplexGaussianScalar).map
        (fun p ↦ ![p.1, conj θ * p.1 + (√(1 - ‖θ‖ ^ 2) : ℂ) * p.2]) =
      properComplexGaussianMeasure 0 !![1, θ; conj θ, 1] := by
  have hTm : Measurable fun p : ℂ × ℂ ↦
      (![p.1, conj θ * p.1 + (√(1 - ‖θ‖ ^ 2) : ℂ) * p.2] : Fin 2 → ℂ) := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    fin_cases i
    · exact measurable_fst
    · exact (by fun_prop :
        Measurable fun p : ℂ × ℂ ↦ conj θ * p.1 + (√(1 - ‖θ‖ ^ 2) : ℂ) * p.2)
  have h := map_mulVec_pi_properComplexGaussianScalar
    !![1, 0; conj θ, (√(1 - ‖θ‖ ^ 2) : ℂ)]
  rw [lowerTriangular_mul_conjTranspose hθ] at h
  rw [← h, ← (measurePreserving_finTwoArrow properComplexGaussianScalar).map_eq,
    Measure.map_map hTm (MeasurableEquiv.measurable _)]
  congr 1
  funext x i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, MeasurableEquiv.finTwoArrow]

/-- The coordinates of a proper complex Gaussian pair with unit variances are standard complex
Gaussians. -/
private theorem map_eval_properComplexGaussianMeasure_fin_two {θ : ℂ} (hθ : ‖θ‖ ≤ 1)
    (i : Fin 2) :
    (properComplexGaussianMeasure 0 !![1, θ; conj θ, 1]).map (fun x ↦ x i) =
      properComplexGaussianScalar := by
  have h := map_comp_properComplexGaussianMeasure (0 : Fin 2 → ℂ)
    (posSemidef_fin_two_of_norm_le_one hθ) (fun _ : Unit ↦ i)
  have hsub : (!![1, θ; conj θ, 1] : Matrix (Fin 2) (Fin 2) ℂ).submatrix
      (fun _ : Unit ↦ i) (fun _ : Unit ↦ i) = 1 := by
    ext a b
    fin_cases i <;> simp
  have h0 : ((0 : Fin 2 → ℂ) ∘ fun _ : Unit ↦ i) = fun _ ↦ 0 := rfl
  rw [hsub, h0] at h
  rw [properComplexGaussianScalar_def, ← h, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The covariance of the logarithms if `‖θ‖ ≤ 1`. -/
private theorem covariance_log_norm_of_norm_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Fin 2 → ℂ} {θ : ℂ} (hθ : ‖θ‖ ≤ 1)
    (hX : HasLaw X (properComplexGaussianMeasure 0 !![1, θ; conj θ, 1]) P) :
    covariance (fun ω ↦ Real.log ‖X ω 0‖) (fun ω ↦ Real.log ‖X ω 1‖) P =
      dilog (‖θ‖ ^ 2) / 4 := by
  set s : ℝ := √(1 - ‖θ‖ ^ 2) with hs
  set Q := properComplexGaussianScalar.prod properComplexGaussianScalar
  set T : ℂ × ℂ → Fin 2 → ℂ := fun p ↦ ![p.1, conj θ * p.1 + (s : ℂ) * p.2] with hT
  have hTm : Measurable T := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    fin_cases i
    · exact measurable_fst
    · exact (by fun_prop : Measurable fun p : ℂ × ℂ ↦ conj θ * p.1 + (s : ℂ) * p.2)
  have hTlaw : Q.map T = properComplexGaussianMeasure 0 !![1, θ; conj θ, 1] :=
    map_pair_properComplexGaussianScalar hθ
  have hmarg (i : Fin 2) : MeasurePreserving (fun p ↦ T p i) Q properComplexGaussianScalar := by
    refine ⟨(measurable_pi_apply i).comp hTm, ?_⟩
    rw [← map_eval_properComplexGaussianMeasure_fin_two hθ i, ← hTlaw,
      Measure.map_map (measurable_pi_apply i) hTm]
    rfl
  have hm (i : Fin 2) : Measurable fun x : Fin 2 → ℂ ↦ Real.log ‖x i‖ := by fun_prop
  have hXT : HasLaw X (Q.map T) P := hTlaw ▸ hX
  have hcov : covariance (fun ω ↦ Real.log ‖X ω 0‖) (fun ω ↦ Real.log ‖X ω 1‖) P =
      covariance (fun p ↦ Real.log ‖T p 0‖) (fun p ↦ Real.log ‖T p 1‖) Q := by
    have h := hXT.covariance_comp (hm 0).aemeasurable (hm 1).aemeasurable
    rw [covariance_map (hm 0).aestronglyMeasurable (hm 1).aestronglyMeasurable
      hTm.aemeasurable] at h
    exact h
  have hsq (z : ℂ) : Real.log (‖z‖ ^ 2) = 2 * Real.log ‖z‖ := by
    rw [Real.log_pow, Nat.cast_ofNat]
  have hL2 (i : Fin 2) : MemLp (fun p ↦ Real.log ‖T p i‖) 2 Q :=
    (memLp_log_norm_properComplexGaussianScalar 2 (by simp)).comp_measurePreserving (hmarg i)
  have h := integral_log_mul_log hθ (hmarg 0) (hmarg 1)
  rw [← hs] at h
  simp only [hsq] at h
  have e4 (p : ℂ × ℂ) : 2 * Real.log ‖p.1‖ * (2 * Real.log ‖conj θ * p.1 + (s : ℂ) * p.2‖) =
      4 * (Real.log ‖p.1‖ * Real.log ‖conj θ * p.1 + (s : ℂ) * p.2‖) := by ring
  simp only [e4, integral_const_mul] at h
  rw [hcov, covariance_eq_sub (hL2 0) (hL2 1)]
  simp only [Pi.mul_apply, hT, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- **Covariance of the logarithms of two complex Gaussian variables**: if `(ξ, η)` is proper
complex Gaussian with unit variances and `E ξ η̄ = θ`, then
`Cov(log ‖ξ‖, log ‖η‖) = Li₂(‖θ‖²) / 4`.  This is a statement on `‖θ‖ ≤ 1`: otherwise the matrix is
not a covariance, Tau Ceti's measure is a Dirac mass, and both sides are `0` in Lean. -/
theorem covariance_log_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Fin 2 → ℂ}
    {θ : ℂ} (hX : HasLaw X (properComplexGaussianMeasure 0 !![1, θ; conj θ, 1]) P) :
    covariance (fun ω ↦ Real.log ‖X ω 0‖) (fun ω ↦ Real.log ‖X ω 1‖) P =
      dilog (‖θ‖ ^ 2) / 4 := by
  rcases le_or_gt ‖θ‖ 1 with hθ | hθ
  · exact covariance_log_norm_of_norm_le_one hθ hX
  have hpsd : ¬(!![1, θ; conj θ, 1] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := fun h ↦ by
    have h1 := h.det_nonneg
    rw [Matrix.det_fin_two_of, mul_one, Complex.mul_conj', sub_nonneg] at h1
    have h2 : ‖θ‖ ^ 2 ≤ 1 := by exact_mod_cast h1
    nlinarith
  rw [properComplexGaussianMeasure_of_not_posSemidef _ hpsd] at hX
  have hm (i : Fin 2) : Measurable fun x : Fin 2 → ℂ ↦ Real.log ‖x i‖ := by fun_prop
  refine (hX.covariance_comp (hm 0).aemeasurable (hm 1).aemeasurable).trans ?_
  rw [dilog_of_one_lt_abs (by rw [abs_of_nonneg (by positivity)]; nlinarith), covariance]
  simp

end AnalysisToolkit
