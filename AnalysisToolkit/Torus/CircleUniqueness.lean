/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Torus.Fourier
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Complex.Radial.Uniqueness
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Uniqueness for functions of `H^1` of the circle

The uniqueness theorem of F. and M. Riesz for integrable functions: if the Fourier coefficients
of negative index of `u ∈ L^1` of the circle vanish, then `u` is zero almost everywhere or different
from zero almost everywhere. Tau Ceti has the case of `L^2` (`TauCeti.HardySpace.ae_ne_zero`).

The proof takes the power series `F z = ∑ û(n) zⁿ`, which is the Poisson integral of `u`, so it
tends to `u` along a sequence of circles, and `F = 0` if `u` vanishes on a set of positive measure.

## Main results

* `AnalysisToolkit.Torus.ae_eq_zero_or_ae_ne_zero_circle`: the theorem on `Circle`.
* `AnalysisToolkit.Torus.ae_eq_zero_of_fourierCoeff_neg`: the theorem on `AddCircle T`.

**Provenance.** Formalization of MR4608510,
`HilbertPoints/Torus/{CircleUniqueness,Nonvanishing}.lean`, copied there from MR4386412,
`IdempotentHardy/{CircleUniqueness,Nonvanishing}.lean`, same author; the circle part came to these
from MR4198688 and MR3858278. The argument with the set of angles follows
`TauCeti.HardySpace.ae_ne_zero`. Changed here: the theorem on `AddCircle T` holds for every `T`.
-/

open MeasureTheory Set Filter Topology AddCircle
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace AnalysisToolkit.Torus

/-! ### Poisson means of an integrable function on the circle -/

/-- The function `s ↦ e^{2πis}`, with values in `ℂ`, is continuous. -/
private theorem continuous_coe_toCircle : Continuous fun s : UnitAddCircle ↦ (toCircle s : ℂ) :=
  continuous_subtypeVal.comp continuous_toCircle

/-- `|ρ e^{2πis}| = ρ` for `ρ ≥ 0`. -/
private theorem norm_mul_toCircle {ρ : ℝ} (hρ : 0 ≤ ρ) (s : UnitAddCircle) :
    ‖(ρ : ℂ) * toCircle s‖ = ρ := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hρ]

/-- `ρ e^{2πis}` is in the open unit disc for `0 ≤ ρ < 1`. -/
private theorem mul_toCircle_mem_ball {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) (s : UnitAddCircle) :
    (ρ : ℂ) * toCircle s ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul_toCircle hρ.1]
  exact hρ.2

/-- The Poisson integral of a function on the circle. -/
private noncomputable def poisson (v : UnitAddCircle → ℂ) (z : ℂ) : ℂ :=
  ∫ s : UnitAddCircle, poissonKernel 0 z (toCircle s) • v s ∂haarAddCircle

variable {v w : UnitAddCircle → ℂ} {z : ℂ} {ρ : ℝ}

/-- The Poisson kernel has `L¹` norm 1. -/
private theorem lintegral_eNorm_kernel (hz : ‖z‖ < 1) :
    ∫⁻ s : UnitAddCircle, ‖poissonKernel 0 z (toCircle s)‖ₑ ∂haarAddCircle = 1 := by
  rw [← ofReal_integral_norm_eq_lintegral_eNorm
    (TauCeti.continuous_poissonKernel_toCircle hz).integrable_of_compactSpace]
  have h0 (s : UnitAddCircle) : 0 ≤ poissonKernel 0 z (toCircle s) :=
    TauCeti.poissonKernel_nonneg (by simpa using hz.le)
  simp_rw [Real.norm_of_nonneg (h0 _)]
  rw [TauCeti.integral_poissonKernel_toCircle hz, ENNReal.ofReal_one]

/-- The integrand of the Poisson integral of an integrable function is integrable. -/
private theorem integrable_kernel_smul (hv : Integrable v haarAddCircle) (hz : ‖z‖ < 1) :
    Integrable (fun s : UnitAddCircle ↦ poissonKernel 0 z (toCircle s) • v s) haarAddCircle := by
  have hc : Continuous fun s : UnitAddCircle ↦ poissonKernel 0 z (toCircle s) :=
    TauCeti.continuous_poissonKernel_toCircle hz
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact hv.bdd_smul C hc.aestronglyMeasurable (ae_of_all _ fun s ↦ hC s (mem_univ s))

/-- The Poisson integral is additive on integrable functions (stated for differences). -/
private theorem poisson_sub (hv : Integrable v haarAddCircle) (hw : Integrable w haarAddCircle)
    (hz : ‖z‖ < 1) : poisson (v - w) z = poisson v z - poisson w z := by
  simp only [poisson, Pi.sub_apply, smul_sub]
  exact integral_sub (integrable_kernel_smul hv hz) (integrable_kernel_smul hw hz)

/-- The Poisson integral of a function bounded by `C` is bounded by `C`. -/
private theorem eNorm_poisson_le {C : ℝ≥0∞} (hC : ∀ᵐ s ∂haarAddCircle, ‖v s‖ₑ ≤ C)
    (hz : ‖z‖ < 1) : ‖poisson v z‖ₑ ≤ C := by
  have hm : Measurable fun s : UnitAddCircle ↦ ‖poissonKernel 0 z (toCircle s)‖ₑ :=
    (TauCeti.continuous_poissonKernel_toCircle hz).measurable.eNorm
  calc ‖poisson v z‖ₑ
      ≤ ∫⁻ s, ‖poissonKernel 0 z (toCircle s) • v s‖ₑ ∂haarAddCircle :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ s, ‖poissonKernel 0 z (toCircle s)‖ₑ * C ∂haarAddCircle :=
        lintegral_mono_ae (hC.mono fun s hs ↦ by rw [eNorm_smul]; gcongr)
    _ = C := by rw [lintegral_mul_const _ hm, lintegral_eNorm_kernel hz, one_mul]

/-- The Poisson means as a convolution. -/
private theorem poisson_mul_toCircle (v : UnitAddCircle → ℂ) (ρ : ℝ) (t : UnitAddCircle) :
    poisson v (ρ * toCircle t) =
      ∫ u : UnitAddCircle, poissonKernel 0 ρ (toCircle u) • v (t + u) ∂haarAddCircle := by
  have hk : ∀ u : UnitAddCircle, poissonKernel 0 (ρ * toCircle t) (toCircle (t + u)) =
      poissonKernel 0 ρ (toCircle u) := by
    intro u
    have h : (toCircle (t + u) : ℂ) - ρ * toCircle t = toCircle t * (toCircle u - ρ) := by
      rw [toCircle_add, Circle.coe_mul]
      ring
    simp only [poissonKernel_def, sub_zero, h, norm_mul, Circle.norm_coe, one_mul, mul_one]
  rw [poisson, ← integral_add_left_eq_self _ t]
  simp only [hk]

/-- The Poisson means are contractions of `L¹(𝕋)`. -/
private theorem eLpNorm_poisson_le (hv : Integrable v haarAddCircle) (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    eLpNorm (fun t : UnitAddCircle ↦ poisson v (ρ * toCircle t)) 1 haarAddCircle ≤
      eLpNorm v 1 haarAddCircle := by
  have hρ1 : ‖(ρ : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hρ.1]; exact hρ.2
  have hP : Continuous fun u : UnitAddCircle ↦ poissonKernel 0 ρ (toCircle u) :=
    TauCeti.continuous_poissonKernel_toCircle hρ1
  have hmeas : AEStronglyMeasurable (fun x : UnitAddCircle × UnitAddCircle ↦
      poissonKernel 0 ρ (toCircle x.2) • v (x.1 + x.2)) (haarAddCircle.prod haarAddCircle) :=
    (hP.comp continuous_snd).aestronglyMeasurable.smul
      (hv.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_add haarAddCircle haarAddCircle))
  have he (u : UnitAddCircle) :
      eLpNorm (fun t ↦ poissonKernel 0 ρ (toCircle u) • v (t + u)) 1 haarAddCircle =
        ‖poissonKernel 0 ρ (toCircle u)‖ₑ * eLpNorm v 1 haarAddCircle := by
    rw [← eLpNorm_comp_measurePreserving hv.aestronglyMeasurable
      (measurePreserving_add_right haarAddCircle u)]
    exact eLpNorm_const_smul (poissonKernel 0 ρ (toCircle u)) (v ∘ fun t ↦ t + u) 1
      haarAddCircle
  simp only [poisson_mul_toCircle]
  refine (TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top
    (F := fun t u ↦ poissonKernel 0 ρ (toCircle u) • v (t + u)) hmeas le_rfl
    ENNReal.one_ne_top).trans_eq ?_
  simp_rw [he]
  rw [lintegral_mul_const _ hP.measurable.eNorm, lintegral_eNorm_kernel hρ1, one_mul]

/-- The Poisson mean of radius `ρ < 1` of an integrable function is continuous. -/
private theorem continuous_poisson (hv : Integrable v haarAddCircle) (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    Continuous fun t : UnitAddCircle ↦ poisson v (ρ * toCircle t) := by
  have h1 : Continuous fun p : UnitAddCircle × UnitAddCircle ↦ (ρ : ℂ) * toCircle p.1 :=
    continuous_const.mul (continuous_coe_toCircle.comp continuous_fst)
  have h2 := continuous_coe_toCircle.comp (continuous_snd (X := UnitAddCircle))
  have hK : Continuous fun p : UnitAddCircle × UnitAddCircle ↦
      poissonKernel 0 (ρ * toCircle p.1) (toCircle p.2) := by
    simp only [poissonKernel_def, sub_zero]
    refine ((h2.norm.pow 2).sub (h1.norm.pow 2)).div ((h2.sub h1).norm.pow 2) fun p ↦
      pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ ?_))
    have h3 : ‖(ρ : ℂ) * toCircle p.1‖ < 1 := by
      exact mem_ball_zero_iff.1 (mul_toCircle_mem_ball hρ p.1)
    rw [← show (toCircle p.2 : ℂ) = ρ * toCircle p.1 from h, Circle.norm_coe] at h3
    exact lt_irrefl _ h3
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  refine continuous_of_dominated (bound := fun s ↦ C * ‖v s‖) (fun t ↦
    (integrable_kernel_smul hv (mem_ball_zero_iff.1
      (mul_toCircle_mem_ball hρ t))).aestronglyMeasurable)
    (fun t ↦ ae_of_all _ fun s ↦ ?_) (hv.norm.const_mul C) (ae_of_all _ fun s ↦ ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC (t, s) (mem_univ _)) (norm_nonneg _)
  · exact (hK.comp (continuous_id.prodMk continuous_const)).smul continuous_const

/-- The Poisson means of a continuous real function converge pointwise. -/
private theorem tendsto_poisson_ofReal {a : UnitAddCircle → ℝ} (ha : Continuous a)
    (t : UnitAddCircle) :
    Tendsto (fun ρ : ℝ ↦ poisson (fun s ↦ (a s : ℂ)) (ρ * toCircle t)) (𝓝[<] 1) (𝓝 (a t)) := by
  -- `a` is the restriction to the circle of a function `G` on the plane
  let e := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) (Metric.isClosed_sphere (x := (0 : ℂ))
    (ε := 1)) ⟨fun z ↦ a (e.symm z), ha.comp e.symm.continuous⟩
  have hGa (s : UnitAddCircle) : G (toCircle s) = a s := by
    have h : G (e s) = a (e.symm (e s)) := DFunLike.congr_fun hG (e s)
    rwa [e.symm_apply_apply, AddCircle.homeomorphCircle_apply] at h
  have h := TauCeti.tendsto_planarPoissonIntegral (c := 0) (R := 1) (z := toCircle t)
    G.continuous.continuousOn (by simp)
  have hpath : Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) * toCircle t) (𝓝[<] 1)
      (𝓝[Metric.ball (0 : ℂ) |1|] (toCircle t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Continuous fun ρ : ℝ ↦ (ρ : ℂ) * toCircle t := by fun_prop
      simpa using (h1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
      rw [abs_one]
      exact mul_toCircle_mem_ball (Ioo_subset_Ico_self hρ) t
  rw [hGa] at h
  refine ((Complex.continuous_ofReal.tendsto _).comp (h.comp hpath)).congr fun ρ ↦ ?_
  have hav := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
    (fun x ↦ poissonKernel 0 (ρ * toCircle t) x • G x) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at hav
  rw [Function.comp_apply, Function.comp_apply, TauCeti.planarPoissonIntegral_def, poisson]
  simp only [Complex.real_smul, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal]
  congr 1
  simp only [← hGa, ← smul_eq_mul]
  exact hav.symm

/-- The Poisson means of a continuous function converge pointwise. -/
private theorem tendsto_poisson_of_continuous (hv : Continuous v) (t : UnitAddCircle) :
    Tendsto (fun ρ : ℝ ↦ poisson v (ρ * toCircle t)) (𝓝[<] 1) (𝓝 (v t)) := by
  have hre := tendsto_poisson_ofReal (Complex.continuous_re.comp hv) t
  have him := tendsto_poisson_ofReal (Complex.continuous_im.comp hv) t
  have h := hre.add (him.const_mul Complex.I)
  rw [Function.comp_apply, Function.comp_apply, mul_comm Complex.I, Complex.re_add_im] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
  have hz := mem_ball_zero_iff.1 (mul_toCircle_mem_ball (Ioo_subset_Ico_self hρ) t)
  have hi : Integrable (fun s ↦ ((v s).re : ℂ)) haarAddCircle :=
    (Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp hv)).integrable_of_compactSpace
  have hj : Integrable (fun s ↦ ((v s).im : ℂ)) haarAddCircle :=
    (Complex.continuous_ofReal.comp
      (Complex.continuous_im.comp hv)).integrable_of_compactSpace
  simp only [poisson, Function.comp_apply]
  rw [← integral_const_mul, ← integral_add (integrable_kernel_smul hi hz)
    ((integrable_kernel_smul hj hz).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  simp only [Complex.real_smul]
  nth_rw 3 [← Complex.re_add_im (v s)]
  ring

/-- The Poisson means of a continuous function converge to it in `L¹(𝕋)`. -/
private theorem tendsto_eLpNorm_poisson_sub_of_continuous (hv : Continuous v) :
    Tendsto (fun ρ : ℝ ↦ eLpNorm (fun t : UnitAddCircle ↦ poisson v (ρ * toCircle t) - v t) 1
      haarAddCircle) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hvi : Integrable v haarAddCircle := hv.integrable_of_compactSpace
  have hC' : ∀ᵐ s ∂haarAddCircle, ‖v s‖ₑ ≤ ENNReal.ofReal C := ae_of_all _ fun s ↦ by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC s (mem_univ s))
  have hIoo : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hm : ∀ᶠ ρ : ℝ in 𝓝[<] 1, Continuous fun t : UnitAddCircle ↦
      poisson v (ρ * toCircle t) - v t := hIoo.mono fun ρ hρ ↦
    (continuous_poisson hvi (Ioo_subset_Ico_self hρ)).sub hv
  have h : Tendsto (fun ρ : ℝ ↦ ∫⁻ t : UnitAddCircle, ‖poisson v (ρ * toCircle t) - v t‖ₑ
      ∂haarAddCircle) (𝓝[<] 1) (𝓝 (∫⁻ _ : UnitAddCircle, 0 ∂haarAddCircle)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun _ ↦ ENNReal.ofReal C + ENNReal.ofReal C) (hm.mono fun ρ h ↦ h.measurable.eNorm)
      (hIoo.mono fun ρ hρ ↦ hC'.mono fun t ht ↦ ?_) (by simp) (ae_of_all _ fun t ↦ ?_)
    · exact eNorm_sub_le.trans (add_le_add (eNorm_poisson_le hC' (mem_ball_zero_iff.1
        (mul_toCircle_mem_ball (Ioo_subset_Ico_self hρ) t))) ht)
    · simpa using ((tendsto_poisson_of_continuous hv t).sub_const (v t)).eNorm
  rw [lintegral_zero] at h
  exact h.congr' (hm.mono fun ρ h ↦ (eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable).symm)

/-- The Poisson means of an integrable function converge to it in `L¹(𝕋)`. -/
private theorem tendsto_eLpNorm_poisson_sub (hv : Integrable v haarAddCircle) :
    Tendsto (fun ρ : ℝ ↦ eLpNorm (fun t : UnitAddCircle ↦ poisson v (ρ * toCircle t) - v t) 1
      haarAddCircle) (𝓝[<] 1) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨a, ha, haL⟩ := (memLp_one_iff_integrable.2 hv).exists_boundedContinuous_eLpNorm_sub_le
    ENNReal.one_ne_top hε3.ne'
  have hai : Integrable a haarAddCircle := memLp_one_iff_integrable.1 haL
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_poisson_sub_of_continuous a.continuous) (ε / 3) hε3] with ρ hρ h
  have he : (fun t : UnitAddCircle ↦ poisson v (ρ * toCircle t) - v t) =
      (fun t : UnitAddCircle ↦ poisson (v - ⇑a) (ρ * toCircle t)) +
        (fun t : UnitAddCircle ↦ poisson a (ρ * toCircle t) - a t) - (v - ⇑a) := by
    funext t
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [poisson_sub hv hai (mem_ball_zero_iff.1
      (mul_toCircle_mem_ball (Ioo_subset_Ico_self hρ) t))]
    ring
  rw [he]
  calc _ ≤ eLpNorm (v - ⇑a) 1 haarAddCircle + ε / 3 + eLpNorm (v - ⇑a) 1 haarAddCircle :=
        (eLpNorm_sub_le le_rfl).trans (add_le_add_left ((eLpNorm_add_le le_rfl).trans (add_le_add
          (eLpNorm_poisson_le (hv.sub hai) (Ioo_subset_Ico_self hρ)) h)) _)
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by gcongr
    _ = ε := ENNReal.add_thirds ε

/-! ### The theorem on the circle -/

/-- The power series `∑ û(n) zⁿ`. -/
private noncomputable def series (u : UnitAddCircle → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, AddCircle.fourierCoeff u n * z ^ n

variable {u : UnitAddCircle → ℂ}

/-- The Fourier coefficients are bounded by the `L¹` norm. -/
private theorem norm_fourierCoeff_le (hu : Integrable u haarAddCircle) (n : ℤ) :
    ‖AddCircle.fourierCoeff u n‖ ≤ ∫ t, ‖u t‖ ∂haarAddCircle :=
  norm_integral_le_of_norm_le hu.norm <| .of_forall fun t ↦ by
    rw [norm_smul, TauCeti.norm_fourier_apply, one_mul]

/-- The power series `∑ û(n) zⁿ` is holomorphic in the disc. -/
private theorem differentiableOn_series (hu : Integrable u haarAddCircle) :
    DifferentiableOn ℂ (series u) (Metric.ball 0 1) := by
  intro z hz
  obtain ⟨r, hzr, hr1⟩ := exists_between (mem_ball_zero_iff.1 hz)
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hzr.le
  have h : DifferentiableOn ℂ (series u) (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun n ↦ (∫ t, ‖u t‖ ∂haarAddCircle) * r ^ n)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left _)
      (fun n ↦ by fun_prop) Metric.isOpen_ball fun n w hw ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul (norm_fourierCoeff_le hu n)
      (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.1 hw).le n) (by positivity)
      (integral_nonneg fun _ ↦ norm_nonneg _)
  exact (h.differentiableAt
    (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzr))).differentiableWithinAt

/-- Without coefficients of negative index, `∑ û(n) zⁿ` is the Poisson integral of `u`. -/
private theorem poisson_eq_series (hu : Integrable u haarAddCircle)
    (hneg : ∀ n < 0, AddCircle.fourierCoeff u n = 0) (hz : ‖z‖ < 1) :
    poisson u z = series u z := by
  have hz' : ‖(starRingEnd ℂ) z‖ < 1 := by rwa [RCLike.norm_conj]
  have h1 := TauCeti.hasSum_integral_inv_one_sub_mul_fourier hu hz (-1)
  have h2 := TauCeti.hasSum_integral_inv_one_sub_mul_fourier hu hz' 1
  have i1 : Integrable (fun t ↦ (1 - z * AddCircle.fourier (-1) t)⁻¹ * u t) haarAddCircle :=
    hu.continuous_mul_of_compactSpace (TauCeti.continuous_inv_one_sub_mul_fourier (T := 1) hz (-1))
  have i2 : Integrable (fun t ↦ (1 - (starRingEnd ℂ) z * AddCircle.fourier 1 t)⁻¹ * u t)
      haarAddCircle :=
    hu.continuous_mul_of_compactSpace (TauCeti.continuous_inv_one_sub_mul_fourier (T := 1) hz' 1)
  have e1 : (∫ t, (1 - z * AddCircle.fourier (-1) t)⁻¹ * u t ∂haarAddCircle) = series u z := by
    refine h1.tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
    rw [mul_neg_one, neg_neg, mul_comm]
  have e2 : (∫ t, (1 - (starRingEnd ℂ) z * AddCircle.fourier 1 t)⁻¹ * u t ∂haarAddCircle) =
      ∫ t, u t ∂haarAddCircle := by
    rw [← h2.tsum_eq, tsum_eq_single 0 fun n hn ↦ by
      rw [mul_one, hneg _ (by omega), mul_zero]]
    simp [AddCircle.fourierCoeff]
  have h : poisson u z = (∫ t, (1 - z * AddCircle.fourier (-1) t)⁻¹ * u t ∂haarAddCircle) +
      (∫ t, (1 - (starRingEnd ℂ) z * AddCircle.fourier 1 t)⁻¹ * u t ∂haarAddCircle) -
      ∫ t, u t ∂haarAddCircle := by
    rw [← integral_add i1 i2, ← integral_sub (i1.fun_add i2) hu, poisson]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hk := TauCeti.ofReal_poissonKernel_eq (Circle.norm_coe (toCircle t)) hz
    simp only [Complex.real_smul, hk, AddCircle.fourier_neg, AddCircle.fourier_one]
    ring
  rw [h, e1, e2, add_sub_cancel_right]

/-- Along a sequence of radii, `∑ û(n) zⁿ` tends to `u` almost everywhere on the circle. -/
private theorem exists_seq_tendsto_series (hu : Integrable u haarAddCircle)
    (hneg : ∀ n < 0, AddCircle.fourierCoeff u n = 0) :
    ∃ ρ : ℕ → ℝ, (∀ n, ρ n ∈ Ico (1 / 2 : ℝ) 1) ∧ ∀ᵐ t ∂haarAddCircle,
      Tendsto (fun n ↦ series u (ρ n * toCircle t)) atTop (𝓝 (u t)) := by
  set r : ℕ → ℝ := fun n ↦ 1 - (1 / 2) ^ (n + 1) with hr
  have hr1 : ∀ n, r n ∈ Ico (1 / 2 : ℝ) 1 := by
    intro n
    have h1 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
      pow_le_of_le_one (by norm_num) (by norm_num) n.succ_ne_zero
    have h2 : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
    simp only [hr, mem_Ico]
    constructor <;> linarith
  have hr0 : ∀ n, r n ∈ Ico (0 : ℝ) 1 := fun n ↦ ⟨by linarith [(hr1 n).1], (hr1 n).2⟩
  have hlim : Tendsto r atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ (hr1 n).2⟩
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa [hr, Function.comp_def] using h.const_sub 1
  have hm : TendstoInMeasure haarAddCircle
      (fun (n : ℕ) (t : UnitAddCircle) ↦ poisson u (r n * toCircle t)) atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      ((tendsto_eLpNorm_poisson_sub hu).comp hlim)
  obtain ⟨ns, -, hae⟩ := hm.exists_seq_tendsto_ae
  refine ⟨r ∘ ns, fun n ↦ hr1 (ns n), hae.mono fun t ht ↦ ht.congr fun n ↦ ?_⟩
  exact poisson_eq_series hu hneg
    (mem_ball_zero_iff.1 (mul_toCircle_mem_ball (hr0 (ns n)) t))

/-- If `∑ û(n) zⁿ` vanishes in the disc, then `u = 0` almost everywhere. -/
private theorem ae_eq_zero_of_series (hu : Integrable u haarAddCircle)
    (hneg : ∀ n < 0, AddCircle.fourierCoeff u n = 0) (h : EqOn (series u) 0 (Metric.ball 0 1)) :
    u =ᵐ[haarAddCircle] 0 := by
  obtain ⟨ρ, hρ, hae⟩ := exists_seq_tendsto_series hu hneg
  filter_upwards [hae] with t ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n ↦ (h ?_).symm)
  exact mul_toCircle_mem_ball ⟨by linarith [(hρ n).1], (hρ n).2⟩ t

/-- The averages of `log⁺ ‖∑ û(n) zⁿ‖` on the circles of radius `< 1` are at most `‖u‖₁`. -/
private theorem circleAverage_posLog_series_le (hu : Integrable u haarAddCircle)
    (hneg : ∀ n < 0, AddCircle.fourierCoeff u n = 0) (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    Real.circleAverage (fun z ↦ Real.posLog ‖series u z‖) 0 ρ ≤ ∫ t, ‖u t‖ ∂haarAddCircle := by
  have hz : ∀ t : UnitAddCircle, ‖(ρ : ℂ) * toCircle t‖ < 1 := fun t ↦
    mem_ball_zero_iff.1 (mul_toCircle_mem_ball hρ t)
  have hc : Continuous fun t : UnitAddCircle ↦ series u (ρ * toCircle t) :=
    (differentiableOn_series hu).continuousOn.comp_continuous
      (continuous_const.mul continuous_coe_toCircle) (mul_toCircle_mem_ball hρ)
  have hav := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
    (fun z ↦ Real.posLog ‖series u z‖) 0 ρ
  simp only [add_zero] at hav
  have h1 : ∫ t : UnitAddCircle, ‖series u (ρ * toCircle t)‖ ∂haarAddCircle ≤
      ∫ t, ‖u t‖ ∂haarAddCircle := by
    have h := eLpNorm_poisson_le hu hρ
    simp only [poisson_eq_series hu hneg (hz _)] at h
    rw [hc.integrable_of_compactSpace.eLpNorm_one_eq_ofReal_integral_norm,
      hu.eLpNorm_one_eq_ofReal_integral_norm] at h
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).1 h
  rw [← hav]
  refine le_trans (integral_mono (Real.continuous_posLog.comp hc.norm).integrable_of_compactSpace
    hc.norm.integrable_of_compactSpace fun t ↦ ?_) h1
  exact (Real.posLog_le_abs _).trans_eq (abs_norm _)

/-- The theorem of F. and M. Riesz on `UnitAddCircle`. -/
private theorem ae_eq_zero_of_fourierCoeff_neg_unit
    {u : UnitAddCircle → ℂ} (hu : Integrable u haarAddCircle)
    (hneg : ∀ n < 0, AddCircle.fourierCoeff u n = 0) (h0 : ¬ ∀ᵐ t ∂haarAddCircle, u t ≠ 0) :
    u =ᵐ[haarAddCircle] 0 := by
  obtain ⟨ρ, hρ, hae⟩ := exists_seq_tendsto_series hu hneg
  refine ae_eq_zero_of_series hu hneg ?_
  have hρ0 : ∀ n, ρ n ∈ Ico (0 : ℝ) 1 := fun n ↦ ⟨by linarith [(hρ n).1], (hρ n).2⟩
  have hC := fun n ↦ circleAverage_posLog_series_le hu hneg (hρ0 n)
  -- `W` is a measurable set of zeros of `u` at which the circle restrictions converge to `u`.
  set C := (toMeasurable haarAddCircle
    {t | ¬Tendsto (fun n ↦ series u (ρ n * toCircle t)) atTop (𝓝 (u t))})ᶜ
  set W := {t | u t = 0} ∩ C
  have hW : haarAddCircle W ≠ 0 := by
    rw [measure_inter_conull (by rw [compl_compl, measure_toMeasurable, ← ae_iff]; exact hae)]
    rw [ae_iff] at h0
    simpa using h0
  -- The angles `θ` with `θ / (2π) ∈ W` form a set of positive measure.
  set E := ((2 * π)⁻¹ * ·) ⁻¹' (((↑) : ℝ → UnitAddCircle) ⁻¹' W)
  have hE : volume E ≠ 0 := by
    rw [Real.volume_preimage_mul_left (by positivity), inv_inv]
    refine mul_ne_zero (by simpa using Real.pi_pos) fun h ↦ hW ?_
    rwa [AddCircle.volume_preimage_coe_eq_zero_iff,
      ← TauCeti.UnitAddCircle.haarAddCircle_eq_volume] at h
  refine TauCeti.eqOn_zero_ball_of_tendsto_circleMap_of_circleAverage_posLog_le
    (differentiableOn_series hu) (by norm_num : (0 : ℝ) < 1 / 2) hρ hC hE fun θ hθ ↦ ?_
  have hcirc : ∀ n, circleMap 0 (ρ n) θ =
      ρ n * toCircle (((2 * π)⁻¹ * θ : ℝ) : UnitAddCircle) := fun n ↦ by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, circleMap_zero]
    congr 2
    field_simp
  have hlim := not_not.1 fun h ↦ hθ.2 (subset_toMeasurable _ _ h)
  rw [hθ.1] at hlim
  simpa only [hcirc] using hlim

/-- An integrable function on the circle whose Fourier coefficients of negative index vanish is zero
almost everywhere or different from zero almost everywhere (**uniqueness theorem of F. and
M. Riesz**). -/
theorem ae_eq_zero_or_ae_ne_zero_circle {u : Circle → ℂ}
    (hu : Integrable u (haarC))
    (h : ∀ n : ℕ, ∫ w, u w * (w : ℂ) ^ (n + 1) ∂haarC = 0) :
    (∀ᵐ w ∂haarC, u w = 0) ∨ ∀ᵐ w ∂haarC, u w ≠ 0 := by
  have hT : MeasurableEmbedding (AddCircle.toCircle : UnitAddCircle → Circle) := by
    have h := (AddCircle.homeomorphCircle (one_ne_zero' ℝ)).measurableEmbedding
    rwa [funext (AddCircle.homeomorphCircle_apply (one_ne_zero' ℝ))] at h
  have hm : MeasurePreserving (AddCircle.toCircle : UnitAddCircle → Circle)
      AddCircle.haarAddCircle haarC := measurePreserving_toCircle 1
  have hae : ∀ P : Circle → Prop, (∀ᵐ w ∂haarC, P w) ↔
      ∀ᵐ t ∂AddCircle.haarAddCircle, P (AddCircle.toCircle (t : UnitAddCircle)) := fun P ↦ by
    rw [← hm.map_eq, hT.ae_map_iff]
  by_cases h0 : ∀ᵐ w ∂haarC, u w ≠ 0
  · exact .inr h0
  refine .inl ((hae _).2 ?_)
  refine ae_eq_zero_of_fourierCoeff_neg_unit (u := u ∘ AddCircle.toCircle)
    (hm.integrable_comp_of_integrable hu) (fun n hn ↦ ?_) (fun h' ↦ h0 ((hae _).2 h'))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, -n = k + 1 := ⟨(-n - 1).toNat, by omega⟩
  rw [← h k, ← hm.integral_comp hT]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul, hk, smul_eq_mul, mul_comm, Circle.coe_zpow]
  norm_cast

/-- An integrable function on `AddCircle T` whose Fourier coefficients of negative index vanish, and
that vanishes on a set of positive measure is zero almost everywhere (**uniqueness theorem of F. and
M. Riesz**). -/
theorem ae_eq_zero_of_fourierCoeff_neg {T : ℝ} [Fact (0 < T)] {u : AddCircle T → ℂ}
    (hu : Integrable u haarAddCircle) (hneg : ∀ n < 0, AddCircle.fourierCoeff u n = 0)
    (h0 : ¬ ∀ᵐ t ∂haarAddCircle, u t ≠ 0) : u =ᵐ[haarAddCircle] 0 := by
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  set e : AddCircle T ≃ᵐ Circle := (AddCircle.homeomorphCircle hT).toMeasurableEquiv
  have he : ⇑e = (AddCircle.toCircle : AddCircle T → Circle) :=
    funext (AddCircle.homeomorphCircle_apply hT)
  have hm : MeasurePreserving e haarAddCircle haarC := he ▸ measurePreserving_toCircle T
  have hv : Integrable (u ∘ e.symm) haarC := (hm.symm e).integrable_comp_of_integrable hu
  have hue (t : AddCircle T) : (u ∘ e.symm) (e t) = u t := by
    rw [Function.comp_apply, e.symm_apply_apply]
  have hae (P : Circle → Prop) : (∀ᵐ w ∂haarC, P w) ↔ ∀ᵐ t ∂haarAddCircle, P (e t) := by
    rw [← hm.map_eq, e.measurableEmbedding.ae_map_iff]
  have h1 (n : ℕ) : ∫ w, (u ∘ e.symm) w * (w : ℂ) ^ (n + 1) ∂haarC = 0 := by
    have h := hneg (-(n + 1 : ℕ)) (by omega)
    rw [AddCircle.fourierCoeff] at h
    rw [← hm.integral_comp e.measurableEmbedding, ← h]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [neg_neg, smul_eq_mul, hue]
    rw [mul_comm, AddCircle.fourier_apply, AddCircle.toCircle_zsmul, he, Circle.coe_zpow,
      zpow_natCast]
  rcases ae_eq_zero_or_ae_ne_zero_circle hv h1 with h | h
  · exact ((hae _).1 h).mono fun t ht ↦ (hue t).symm.trans ht
  · exact absurd (((hae _).1 h).mono fun t ht ↦ by rwa [hue] at ht) h0

end AnalysisToolkit.Torus
