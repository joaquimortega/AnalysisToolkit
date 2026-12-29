/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The normalized volume of the unit ball of `ℂⁿ` and polar coordinates

`σ` is Tau Ceti's uniform probability measure `uniformSphereMeasure` of the unit sphere.

## Main definitions

* `AnalysisToolkit.ballVolume n`: the Lebesgue measure of the unit ball of `ℂⁿ`, normalized to a
  probability measure `ν`.
* `AnalysisToolkit.ballRadiusMeasure n`: the measure `2n r^(2n-1) dr` of `(0, 1)`, the law of `‖z‖`.

## Main results

* `lintegral_ballVolume`, `map_smul_prod_ballVolume`, `integral_ballVolume_polar`: integration in
  polar coordinates, `dν = 2n r^(2n-1) dr dσ`.
* `lintegral_ballVolume_comp_norm_sq`: `∫ g(‖z‖²) dν = ∫₀¹ n t^(n-1) g(t) dt`.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set TauCeti.Probability
open scoped ENNReal

namespace AnalysisToolkit

variable {n : ℕ}

/-- The normalized volume `ν` of the unit ball of `ℂⁿ`, as a measure of `ℂⁿ`. It is Mathlib's
conditional measure `volume[|ball 0 1]` (`ballVolume_eq_cond`), the uniform law of the ball, which
is also Tau Ceti's `uniformBallMeasure 0 1`. For `n = 0` it is the Dirac measure of the point. -/
def ballVolume (n : ℕ) : Measure (EuclideanSpace ℂ (Fin n)) :=
  (volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1))⁻¹ • volume.restrict (ball 0 1)

/-- `ν` is a probability measure. -/
instance isProbabilityMeasure_ballVolume (n : ℕ) : IsProbabilityMeasure (ballVolume n) := by
  refine ⟨?_⟩
  rw [ballVolume, _root_.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

/-- `ν` is Lebesgue measure conditioned on the unit ball. -/
theorem ballVolume_eq_cond (n : ℕ) :
    ballVolume n = ProbabilityTheory.cond volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1) :=
  rfl

/-- `ν`-almost every point is in the open unit ball. -/
theorem ae_mem_ball_ballVolume (n : ℕ) :
    ∀ᵐ z ∂ballVolume n, z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_ball) _

/-- The integral for `ν` is the normalized integral on the ball. -/
theorem integral_ballVolume {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : EuclideanSpace ℂ (Fin n) → G) :
    ∫ z, f z ∂ballVolume n = (volume.real (ball (0 : EuclideanSpace ℂ (Fin n)) 1))⁻¹ •
      ∫ z in ball 0 1, f z := by
  rw [ballVolume, integral_smul_measure, ENNReal.toReal_inv, measureReal_def]

/-- A function that is continuous on the closed ball is `ν`-integrable. -/
theorem integrable_ballVolume_of_continuousOn {G : Type*} [NormedAddCommGroup G]
    {f : EuclideanSpace ℂ (Fin n) → G} (hf : ContinuousOn f (closedBall 0 1)) :
    Integrable f (ballVolume n) :=
  ((hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    ball_subset_closedBall).smul_measure
    (ENNReal.inv_ne_top.2 (measure_ball_pos volume _ one_pos).ne')

/-- The measure `2n r^(2n-1) dr` of `(0, 1)`: the law of `‖z‖` for the normalized volume `ν` of the
ball of `ℂⁿ`, `n ≥ 1`. It is Mathlib's `betaMeasure (2n) 1`
(`ballRadiusMeasure_eq_betaMeasure`). For `n = 0` it is `0`. -/
def ballRadiusMeasure (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun r ↦ ENNReal.ofReal (2 * n * r ^ (2 * n - 1))

/-- `ballRadiusMeasure n` is s-finite. -/
instance sFinite_ballRadiusMeasure (n : ℕ) : SFinite (ballRadiusMeasure n) := by
  unfold ballRadiusMeasure; infer_instance

/-- `ballRadiusMeasure`-almost every `r` is in `(0, 1)`. -/
theorem ae_ballRadiusMeasure_mem (n : ℕ) : ∀ᵐ r ∂ballRadiusMeasure n, r ∈ Ioo (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

/-- The integral for `ballRadiusMeasure`:
`∫ g d(ballRadiusMeasure n) = ∫₀¹ 2n r^(2n-1) g(r) dr`. -/
theorem lintegral_ballRadiusMeasure (n : ℕ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ r, g r ∂ballRadiusMeasure n =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * n * r ^ (2 * n - 1)) * g r :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g

/-- `ballRadiusMeasure n` is Mathlib's `betaMeasure (2n) 1`; for `n = 0` both are `0`. -/
theorem ballRadiusMeasure_eq_betaMeasure (n : ℕ) :
    ballRadiusMeasure n = ProbabilityTheory.betaMeasure (2 * n) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : ProbabilityTheory.betaPDF 0 1 = 0 := funext fun x ↦ by
      simp [ProbabilityTheory.betaPDF_eq, ProbabilityTheory.beta]
    simp [ballRadiusMeasure, ProbabilityTheory.betaMeasure, h]
  have hn' : (0 : ℝ) < 2 * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hB : ProbabilityTheory.beta (2 * n) 1 = 1 / (2 * n) := by
    rw [ProbabilityTheory.beta, Real.Gamma_one, mul_one, Real.Gamma_add_one hn'.ne']
    have := (Real.Gamma_pos_of_pos hn').ne'
    field_simp
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hb : Measurable (ProbabilityTheory.betaPDF (2 * n) 1) :=
    (ProbabilityTheory.measurable_betaPDFReal _ _).ennreal_ofReal
  rw [lintegral_ballRadiusMeasure, ProbabilityTheory.betaMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hb hf, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t ↦ ?_
  rw [Pi.mul_apply, ProbabilityTheory.betaPDF_eq]
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · have ht' : 0 < t ∧ t < 1 := ht
    rw [indicator_of_mem ht, ite_eq_left ht', hB, sub_self, Real.rpow_zero, mul_one,
      one_div_one_div,
      show (2 * n : ℝ) - 1 = ((2 * n - 1 : ℕ) : ℝ) by
        rw [Nat.cast_pred (by omega)]; push_cast; ring, Real.rpow_natCast]
  · have ht' : ¬ (0 < t ∧ t < 1) := ht
    rw [indicator_of_notMem ht, ite_eq_right ht', ENNReal.ofReal_zero, zero_mul]

/-- On the ray through a unit vector the integral over `(0, ∞)` of a function that is cut off
outside the ball is an integral over `(0, 1)`. -/
private theorem lintegral_Ioi_indicator_ball (f : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) (k : ℕ)
    (u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ k) *
        (ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator f (r • (u : EuclideanSpace ℂ (Fin n))) =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ k) * f (r • (u : EuclideanSpace ℂ (Fin n))) := by
  have h1 : ∀ r : ℝ, 0 ≤ r → ‖r • (u : EuclideanSpace ℂ (Fin n))‖ = r := fun r hr ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr]
  rw [← Ioo_union_Ici_eq_Ioi one_pos, lintegral_union measurableSet_Ici
    (Set.disjoint_left.2 fun r (hr : r ∈ Ioo (0 : ℝ) 1) (hr' : r ∈ Ici (1 : ℝ)) ↦
      not_le.2 hr.2 hr'), setLIntegral_eq_zero measurableSet_Ici, add_zero]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [Set.indicator_of_mem (by simpa [h1 r hr.1.le] using hr.2)]
  · intro r (hr : 1 ≤ r)
    have h : r • (u : EuclideanSpace ℂ (Fin n)) ∉ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
      simpa [h1 r (zero_le_one.trans hr)] using hr
    simp only [Set.indicator_of_notMem h, mul_zero, Pi.zero_apply]

/-- **Integration in polar coordinates** for the normalized volume of the ball of `ℂⁿ`, `n ≥ 1`. -/
theorem lintegral_ballVolume (hn : 1 ≤ n) {f : EuclideanSpace ℂ (Fin n) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f z ∂ballVolume n = ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * n * r ^ (2 * n - 1)) *
      ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, f (r • (ζ : EuclideanSpace ℂ (Fin n)))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  have : NeZero n := ⟨by omega⟩
  set μ := (volume : Measure (EuclideanSpace ℂ (Fin n))) with hμ
  set σ := uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
  set V := μ (ball 0 1) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  have htot : μ.toSphere univ = (2 * n : ℕ) * V := by rw [μ.toSphere_apply_univ, hdim]
  have hσ : μ.toSphere = ((2 * n : ℕ) * V) • σ := by
    simp only [σ]
    rw [uniformSphereMeasure_def, ← hμ, htot, smul_smul,
      ENNReal.mul_inv_cancel (mul_ne_zero (by simp; omega) hV0)
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hVt), one_smul]
  have hm : Measurable fun q : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 × ℝ ↦
      ENNReal.ofReal (q.2 ^ (2 * n - 1)) * f (q.2 • (q.1 : EuclideanSpace ℂ (Fin n))) := by
    fun_prop
  rw [ballVolume, lintegral_smul_measure, ← lintegral_indicator measurableSet_ball, ← hμ, ← hV,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := μ)
      (hf.indicator measurableSet_ball), hdim]
  simp_rw [lintegral_Ioi_indicator_ball f (2 * n - 1)]
  rw [hσ, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, mul_comm ((2 * n : ℕ) : ℝ≥0∞),
    mul_assoc, ← mul_assoc V⁻¹, ENNReal.inv_mul_cancel hV0 hVt, one_mul,
    lintegral_lintegral_swap hm.aemeasurable, ← lintegral_const_mul]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    rw [lintegral_const_mul _ (by fun_prop), ← mul_assoc,
      ENNReal.ofReal_mul (p := 2 * (n : ℝ)) (by positivity)]
    norm_num [ENNReal.ofReal_mul]
  · exact hm.lintegral_prod_left'

/-- **Polar coordinates, as a map.** The normalized volume of the ball of `ℂⁿ`, `n ≥ 1`, is the
image of `(2n r^(2n-1) dr) × σ` by `(r, ζ) ↦ r ζ`. -/
theorem map_smul_prod_ballVolume (hn : 1 ≤ n) :
    ((ballRadiusMeasure n).prod (uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))).map
      (fun p ↦ p.1 • (p.2 : EuclideanSpace ℂ (Fin n))) = ballVolume n := by
  have hm : Measurable fun p : ℝ × sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      p.1 • (p.2 : EuclideanSpace ℂ (Fin n)) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hm' : Measurable fun p : ℝ × sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      f (p.1 • (p.2 : EuclideanSpace ℂ (Fin n))) := hf.comp hm
  rw [lintegral_map hf hm, lintegral_prod _ hm'.aemeasurable,
    lintegral_ballRadiusMeasure, lintegral_ballVolume hn hf]

/-- Integration in polar coordinates for an integrable function on the ball of `ℂⁿ`, `n ≥ 1`. -/
theorem integral_ballVolume_polar (hn : 1 ≤ n) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : EuclideanSpace ℂ (Fin n) → G} (hf : Integrable f (ballVolume n)) :
    ∫ z, f z ∂ballVolume n =
      ∫ r, ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, f (r • (ζ : EuclideanSpace ℂ (Fin n)))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) ∂ballRadiusMeasure n := by
  have hm : Measurable fun p : ℝ × sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      p.1 • (p.2 : EuclideanSpace ℂ (Fin n)) := by fun_prop
  rw [← map_smul_prod_ballVolume hn] at hf ⊢
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ (hf.comp_measurable hm)

/-- The law of `‖z‖²` for the normalized volume of the ball of `ℂⁿ`, `n ≥ 1`:
`∫ g(‖z‖²) dν = ∫₀¹ n t^(n-1) g(t) dt`. -/
theorem lintegral_ballVolume_comp_norm_sq (hn : 1 ≤ n) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : EuclideanSpace ℂ (Fin n), g (‖z‖ ^ 2) ∂ballVolume n =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (n * t ^ (n - 1)) * g t := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have himage : (fun r : ℝ ↦ r ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
    refine Subset.antisymm ?_ fun t ht ↦ ⟨√t, ⟨Real.sqrt_pos.2 ht.1, ?_⟩, Real.sq_sqrt ht.1.le⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨pow_pos hr.1 2, pow_lt_one₀ hr.1.le hr.2 two_ne_zero⟩
    · exact (Real.sqrt_lt' one_pos).2 (by simpa using ht.2)
  rw [lintegral_ballVolume (f := fun z ↦ g (‖z‖ ^ 2)) hn (by fun_prop)]
  conv_rhs => rw [← himage]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f := fun r : ℝ ↦ r ^ 2) (f' := fun r ↦ 2 * r)
    (fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt)
    (fun a ha b hb h ↦ (sq_eq_sq₀ ha.1.le hb.1.le).1 h)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have h1 (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      ‖r • (ζ : EuclideanSpace ℂ (Fin n))‖ ^ 2 = r ^ 2 := by
    rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg hr.1.le]
  have h2 : 2 * n * r ^ (2 * n - 1) = 2 * r * (n * (r ^ 2) ^ (n - 1)) := by
    rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, pow_add, pow_mul, pow_one]
    ring
  have h3 : 0 ≤ 2 * r := by linarith [hr.1]
  simp only [h1, lintegral_const, measure_univ, mul_one]
  rw [abs_of_nonneg h3, h2, ENNReal.ofReal_mul h3, mul_assoc]

/-- `ballRadiusMeasure n` is a probability measure for `n ≥ 1`. -/
theorem isProbabilityMeasure_ballRadiusMeasure (hn : 1 ≤ n) :
    IsProbabilityMeasure (ballRadiusMeasure n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨?_⟩
  have h := congrArg (fun μ : Measure (EuclideanSpace ℂ (Fin n)) ↦ μ univ)
    (map_smul_prod_ballVolume hn)
  have hm : Measurable fun p : ℝ × sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      p.1 • (p.2 : EuclideanSpace ℂ (Fin n)) := by fun_prop
  simp only [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ] at h
  rwa [← univ_prod_univ, Measure.prod_prod,
    measure_univ (μ := uniformSphereMeasure (EuclideanSpace ℂ (Fin n))), mul_one] at h

end AnalysisToolkit
