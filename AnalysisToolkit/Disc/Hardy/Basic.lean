/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Disc.Hardy.Defs
import AnalysisToolkit.CirclePolynomials.Hardy
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Hardy norms of the unit disc: basic properties

The `L^p` norms of a holomorphic function on the circles of radius `r` increase with `r` and tend to
the Hardy norm; the norm of a function holomorphic in the disc and continuous on the closed disc is
its norm on the unit circle. The radial limits of a function continuous in the disc form a
measurable function.

## Main results

* `AnalysisToolkit.monotoneOn_eLpNorm_circle`, `AnalysisToolkit.tendsto_eLpNorm_circle`,
  `AnalysisToolkit.monotoneOn_lintegral_eNorm_rpow_circle`.
* `AnalysisToolkit.hardyNorm_eq_eLpNorm`: the norm of a `DiffContOnCl` function, with its
  consequences `memHardy_of_diffContOnCl` and `hardyNorm_dilate`.
* `AnalysisToolkit.hardyNorm_dilate_le`, `iSup_hardyNorm_dilate`, `memHardy_of_norm_le`.
* `AnalysisToolkit.measurable_radialLimit`.
* `AnalysisToolkit.hardyNorm_top`: `‖f‖_∞` is the supremum of `|f|` in the disc.
* `AnalysisToolkit.hardyNorm_mono_exponent`, `hardyNorm_const_mul`, `hardyNorm_eq_zero_iff`.
* `AnalysisToolkit.hardyNorm_ofReal_eq_iSup` (and `…_Ico`, `hardyNorm_two_sq_eq_iSup`): for
  `0 < p < ∞`, `‖f‖_p^p` is the supremum of the circle averages of `|f|^p`.

## Implementation notes

The monotonicity for `p < ∞` is `AnalysisToolkit.monotoneOn_circleAverage_norm_rpow`; for `p = ∞`
it is the maximum principle. The inequality `‖f‖_{L^p(𝕋)} ≤ ‖f‖_{H^p}` for `f` continuous on the
closed disc is Fatou's lemma along radii tending to `1`.

**Provenance.** `ContractiveHardy/{Circle,Hardy/Basic}.lean` of MR3858278; the forms with circle
averages correspond to the definitions of MR3240999 (`ReverseCarleson/Defs.lean`) and MR4289270
(`MZPolynomials/Defs.lean`). Same author, Apache-2.0. Changed: the norm of a function analytic in a
neighbourhood of the closed disc, or in a larger disc, is now a single statement for
`DiffContOnCl` functions.
-/

public section

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

namespace AnalysisToolkit

variable {f g : ℂ → ℂ} {p q : ℝ≥0∞} {r : ℝ}

/-! ### Circles in the disc -/

/-- The point `r e^{2πit}`, `0 ≤ r < 1`, lies in the unit disc. -/
theorem mul_toCircle_mem_ball (hr : r ∈ Ico (0 : ℝ) 1) (t : UnitAddCircle) :
    (r : ℂ) * toCircle t ∈ ball (0 : ℂ) 1 := by
  simpa [abs_of_nonneg hr.1] using hr.2

/-- A function continuous in the unit disc is continuous along the circles of radius `r < 1`. -/
theorem continuous_comp_mul_toCircle {X : Type*} [TopologicalSpace X] {f : ℂ → X}
    (hf : ContinuousOn f (ball 0 1)) (hr : r ∈ Ico (0 : ℝ) 1) :
    Continuous fun t : UnitAddCircle ↦ f (r * toCircle t) :=
  hf.comp_continuous (continuous_const.mul (continuous_subtypeVal.comp continuous_toCircle))
    (mul_toCircle_mem_ball hr)

/-- Circle averages centred at `0` as integrals for the Haar measure of `UnitAddCircle`. -/
private lemma circleAverage_eq_integral_haar (h : ℂ → ℝ) (r : ℝ) :
    Real.circleAverage h 0 r = ∫ t : UnitAddCircle, h (r * toCircle t) ∂haarAddCircle := by
  simpa only [add_zero] using (integral_haarAddCircle_comp_toCircle (T := 1) h 0 r).symm

/-- For `p > 0` real, the `p`-th power of the `L^p` norm on a circle is the circle average of
`|f|^p`, if `f` is continuous along the circle. -/
theorem eLpNorm_circle_rpow_eq_circleAverage {p : ℝ} (hp : 0 < p)
    (hf : Continuous fun t : UnitAddCircle ↦ f (r * toCircle t)) :
    eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) (ENNReal.ofReal p) haarAddCircle ^ p =
      ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) := by
  have hgp : Continuous fun t : UnitAddCircle ↦ ‖f (r * toCircle t)‖ ^ p :=
    hf.norm.rpow_const fun _ ↦ Or.inr hp.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, one_div,
    ENNReal.rpow_inv_rpow hp.ne', circleAverage_eq_integral_haar,
    ofReal_integral_eq_lintegral_ofReal hgp.integrable_of_compactSpace
      (ae_of_all _ fun _ ↦ by positivity)]
  refine lintegral_congr fun t ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- For `p = 0` the Hardy norm of a function continuous in the disc is `0`. -/
theorem hardyNorm_exponent_zero (hf : ContinuousOn f (ball 0 1)) : hardyNorm 0 f = 0 := by
  refine nonpos_iff_eq_zero.1 (iSup₂_le fun r hr ↦ ?_)
  rw [eLpNorm_exponent_zero
    (continuous_comp_mul_toCircle hf (Ioo_subset_Ico_self hr)).aestronglyMeasurable]

/-! ### Monotonicity in the radius -/

/-- The points of the circle of radius `r > 0` are the points `r e^{2πit}`. -/
private lemma exists_mul_toCircle_eq {w : ℂ} (hr : 0 < r) (hw : ‖w‖ = r) :
    ∃ t : UnitAddCircle, (r : ℂ) * toCircle t = w := by
  have hw' : w / r ∈ Submonoid.unitSphere ℂ := by
    simp [Submonoid.unitSphere, hw, abs_of_pos hr, hr.ne']
  obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (one_ne_zero' ℝ)).surjective ⟨_, hw'⟩
  rw [AddCircle.homeomorphCircle_apply] at ht
  refine ⟨t, ?_⟩
  rw [ht]
  exact mul_div_cancel₀ w (by exact_mod_cast hr.ne')

/-- A continuous function on the circle is bounded everywhere by its essential supremum. -/
private lemma eNorm_le_eLpNormEssSup_of_continuous {g : UnitAddCircle → ℂ} (hg : Continuous g)
    (t : UnitAddCircle) : ‖g t‖ₑ ≤ eLpNormEssSup g haarAddCircle := by
  by_contra! hlt
  have hopen : IsOpen {t | eLpNormEssSup g haarAddCircle < ‖g t‖ₑ} :=
    isOpen_lt continuous_const hg.eNorm
  refine hopen.measure_ne_zero haarAddCircle ⟨t, hlt⟩ (measure_mono_null (fun t ht ↦ ?_)
    (ae_iff.1 (eNorm_ae_le_eLpNormEssSup g haarAddCircle)))
  exact not_le.2 ht

/-- The maximum principle on the circles: if `f` is holomorphic in the disc of radius `r' > 0` and
continuous on its closure, the values of `f` on the circle of radius `r ≤ r'` are bounded by the
essential supremum on the circle of radius `r'`. -/
private lemma eNorm_le_essSup_circle {r' : ℝ} (h0 : 0 < r')
    (hf : DiffContOnCl ℂ f (ball 0 r')) {z : ℂ} (hz : ‖z‖ ≤ r') :
    ‖f z‖ₑ ≤ eLpNormEssSup (fun t : UnitAddCircle ↦ f (r' * toCircle t)) haarAddCircle := by
  have hc : Continuous fun t : UnitAddCircle ↦ f (r' * toCircle t) :=
    hf.continuousOn.comp_continuous
      (continuous_const.mul (continuous_subtypeVal.comp continuous_toCircle)) fun t ↦ by
        simp [closure_ball _ h0.ne', abs_of_pos h0]
  obtain ⟨t₀, ht₀⟩ := hc.norm.exists_forall_ge_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine le_trans ?_ (eNorm_le_eLpNormEssSup_of_continuous hc t₀)
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := ball (0 : ℂ) r') isBounded_ball hf (fun w hw ↦ ?_)
    (by simpa [closure_ball _ h0.ne'] using hz))
  rw [frontier_ball _ h0.ne', mem_sphere_zero_iff_norm] at hw
  obtain ⟨s, e⟩ := exists_mul_toCircle_eq h0 hw
  simpa only [e] using ht₀ s

/-- The `L^p` norms of a holomorphic function on the circles increase with the radius. -/
theorem monotoneOn_eLpNorm_circle (hf : DifferentiableOn ℂ f (ball 0 1)) (p : ℝ≥0∞) :
    MonotoneOn (fun r : ℝ ↦ eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) p haarAddCircle)
      (Ico 0 1) := by
  intro r hr r' hr' h
  obtain rfl | hlt := h.eq_or_lt
  · exact le_rfl
  dsimp only
  have hg := continuous_comp_mul_toCircle hf.continuousOn hr
  have hg' := continuous_comp_mul_toCircle hf.continuousOn hr'
  obtain rfl | hp := eq_or_ne p 0
  · rw [eLpNorm_exponent_zero hg.aestronglyMeasurable]
    exact zero_le
  obtain rfl | htop := eq_or_ne p ∞
  · have h0 : 0 < r' := hr.1.trans_lt hlt
    have hd : DiffContOnCl ℂ f (ball 0 r') :=
      DifferentiableOn.diffContOnCl_ball hf (closedBall_subset_ball hr'.2)
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable,
      eLpNorm_exponent_top hg'.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun t ↦
      eNorm_le_essSup_circle h0 hd ?_)
    simpa [abs_of_nonneg hr.1] using h
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp htop
  rw [← ENNReal.rpow_le_rpow_iff hp']
  have e := ENNReal.ofReal_toReal htop
  have h1 := eLpNorm_circle_rpow_eq_circleAverage hp' hg
  have h2 := eLpNorm_circle_rpow_eq_circleAverage hp' hg'
  rw [e] at h1 h2
  rw [h1, h2]
  exact ENNReal.ofReal_le_ofReal (monotoneOn_circleAverage_norm_rpow hp' hf hr hr' h)

/-- **Hardy's monotonicity theorem** for lower integrals: the integrals of `|f|^q` over the circles
of radius `r ∈ [0, 1)` increase with `r`, `f` holomorphic in the disc, `0 < q`. -/
theorem monotoneOn_lintegral_eNorm_rpow_circle {q : ℝ} (hq : 0 < q)
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    MonotoneOn (fun r : ℝ ↦
      ∫⁻ t : UnitAddCircle, ‖f (r * toCircle t)‖ₑ ^ q ∂haarAddCircle) (Ico 0 1) := by
  intro r hr s hs hrs
  have hq0 : ENNReal.ofReal q ≠ 0 := by simpa using hq
  have h (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :=
    lintegral_rpow_enorm_eq_eLpNorm_rpow (μ := haarAddCircle) hq0 ENNReal.ofReal_ne_top
      (continuous_comp_mul_toCircle hf.continuousOn hx).aestronglyMeasurable
  simp only [ENNReal.toReal_ofReal hq.le] at h
  dsimp only
  rw [h r hr, h s hs]
  exact ENNReal.rpow_le_rpow (monotoneOn_eLpNorm_circle hf _ hr hs hrs) hq.le

/-- The supremum in the Hardy norm is the limit as `r → 1⁻`. -/
theorem tendsto_eLpNorm_circle (hf : DifferentiableOn ℂ f (ball 0 1)) (p : ℝ≥0∞) :
    Tendsto (fun r : ℝ ↦ eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) p haarAddCircle)
      (𝓝[<] 1) (𝓝 (hardyNorm p f)) := by
  have h := MonotoneOn.tendsto_nhdsWithin_Ioo_left (x := (1 : ℝ)) (y := 0)
    (nonempty_Ioo.2 one_pos) ((monotoneOn_eLpNorm_circle hf p).mono Ioo_subset_Ico_self)
    (OrderTop.bddAbove _)
  rwa [sSup_image] at h

/-- The norm on a circle of radius `0 < r < 1` is at most the Hardy norm. -/
theorem eLpNorm_circle_le_hardyNorm (p : ℝ≥0∞) (f : ℂ → ℂ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) p haarAddCircle ≤ hardyNorm p f :=
  le_iSup₂ (f := fun s (_ : s ∈ Ioo (0 : ℝ) 1) ↦
    eLpNorm (fun t : UnitAddCircle ↦ f (s * toCircle t)) p haarAddCircle) r hr

/-! ### Elementary properties of the norm -/

/-- The Hardy norm depends only on the values in the disc. -/
theorem hardyNorm_congr (h : EqOn f g (ball 0 1)) (p : ℝ≥0∞) : hardyNorm p f = hardyNorm p g := by
  refine iSup_congr fun r ↦ iSup_congr fun hr ↦ congrArg (eLpNorm · p haarAddCircle) ?_
  exact funext fun t ↦ h (mul_toCircle_mem_ball (Ioo_subset_Ico_self hr) t)

/-- The Hardy norms are homogeneous: `‖c f‖_p = |c| ‖f‖_p`. -/
theorem hardyNorm_const_mul (c : ℂ) (f : ℂ → ℂ) (p : ℝ≥0∞) :
    hardyNorm p (fun z ↦ c * f z) = ‖c‖ₑ * hardyNorm p f := by
  rw [hardyNorm, hardyNorm, ENNReal.mul_iSup]
  refine iSup_congr fun r ↦ ?_
  rw [ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦
    eLpNorm_const_smul c (fun t : UnitAddCircle ↦ f (r * toCircle t)) p haarAddCircle

/-- The Hardy spaces are closed under multiplication by constants. -/
theorem MemHardy.const_mul (hf : MemHardy p f) (c : ℂ) : MemHardy p (fun z ↦ c * f z) :=
  ⟨hf.differentiableOn.const_mul c, by
    rw [hardyNorm_const_mul]
    exact ENNReal.mul_lt_top eNorm_lt_top hf.hardyNorm_lt_top⟩

/-- The Hardy norms increase with the exponent. -/
theorem hardyNorm_mono_exponent (hpq : p ≤ q) (f : ℂ → ℂ) : hardyNorm p f ≤ hardyNorm q f :=
  iSup₂_mono fun _ _ ↦ eLpNorm_le_eLpNorm_of_exponent_le hpq

/-- `H^q ⊆ H^p` for `p ≤ q`. -/
theorem MemHardy.mono_exponent (hf : MemHardy q f) (hpq : p ≤ q) : MemHardy p f :=
  ⟨hf.differentiableOn, (hardyNorm_mono_exponent hpq f).trans_lt hf.hardyNorm_lt_top⟩

/-- A bound for the function in the disc is a bound for all its Hardy norms. -/
theorem hardyNorm_le_of_norm_le (hf : ContinuousOn f (ball 0 1)) {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) (p : ℝ≥0∞) : hardyNorm p f ≤ ENNReal.ofReal M := by
  refine iSup₂_le fun r hr ↦ ?_
  have hr' := Ioo_subset_Ico_self hr
  refine (eLpNorm_le_of_ae_bound (continuous_comp_mul_toCircle hf hr').aestronglyMeasurable
    (.of_forall fun t ↦ hM _ (mul_toCircle_mem_ball hr' t))).trans_eq ?_
  rw [measure_univ, ENNReal.one_rpow, one_mul]

/-- A holomorphic function bounded in the disc belongs to every Hardy space. -/
theorem memHardy_of_norm_le (hf : DifferentiableOn ℂ f (ball 0 1)) {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) (p : ℝ≥0∞) : MemHardy p f :=
  ⟨hf, (hardyNorm_le_of_norm_le hf.continuousOn hM p).trans_lt ENNReal.ofReal_lt_top⟩

/-- For `p ≠ 0`, the norm of a holomorphic function is `0` only if the function vanishes in the
disc. -/
theorem hardyNorm_eq_zero_iff (hp0 : p ≠ 0) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    hardyNorm p f = 0 ↔ EqOn f 0 (ball 0 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have h0 : eLpNorm (fun t : UnitAddCircle ↦ f ((1 / 2 : ℝ) * toCircle t)) p haarAddCircle
        = 0 := nonpos_iff_eq_zero.1 (h ▸ eLpNorm_circle_le_hardyNorm p f h2)
    have hg := continuous_comp_mul_toCircle hf.continuousOn (Ioo_subset_Ico_self h2)
    rw [eLpNorm_eq_zero_iff hp0] at h0
    replace h0 := (hg.ae_eq_iff_eq haarAddCircle continuous_const).1 h0
    have hhalf : (0 : ℝ) < 1 / 2 := h2.1
    have hd : DiffContOnCl ℂ f (ball 0 (1 / 2)) :=
      DifferentiableOn.diffContOnCl_ball hf (closedBall_subset_ball h2.2)
    have hz : ∀ z ∈ ball (0 : ℂ) (1 / 2), f z = 0 := fun z hz ↦ by
      have := eNorm_le_essSup_circle hhalf hd (mem_ball_zero_iff.1 hz).le
      rw [show (fun t : UnitAddCircle ↦ f ((1 / 2 : ℝ) * toCircle t)) = 0 from h0,
        eLpNormEssSup_zero] at this
      simpa using this
    exact (hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 1).isPreconnected (mem_ball_self one_pos)
      (eventually_of_mem (ball_mem_nhds 0 hhalf) hz)
  · refine nonpos_iff_eq_zero.1 ((hardyNorm_le_of_norm_le hf.continuousOn (M := 0)
      (fun z hz ↦ by simp [h hz]) p).trans_eq ENNReal.ofReal_zero)

/-! ### Functions continuous on the closed disc -/

/-- A function continuous on the closed disc is continuous along the unit circle. -/
private lemma continuous_comp_toCircle (hf : ContinuousOn f (closedBall 0 1)) :
    Continuous fun t : UnitAddCircle ↦ f (toCircle t) :=
  hf.comp_continuous (continuous_subtypeVal.comp continuous_toCircle) fun t ↦ by simp

/-- The norm on the unit circle is at most the Hardy norm (Fatou's lemma). -/
private lemma eLpNorm_unitCircle_le_hardyNorm (hf : ContinuousOn f (closedBall 0 1)) :
    eLpNorm (fun t : UnitAddCircle ↦ f (toCircle t)) p haarAddCircle ≤ hardyNorm p f := by
  obtain ⟨r, -, hr, hr1⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  have hmem : ∀ n, ∀ t : UnitAddCircle, (r n : ℂ) * toCircle t ∈ ball (0 : ℂ) 1 := fun n ↦
    mul_toCircle_mem_ball (Ioo_subset_Ico_self (hr n))
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n (t : UnitAddCircle) ↦ f (r n * toCircle t))
    (fun n ↦ (continuous_comp_mul_toCircle (hf.mono ball_subset_closedBall)
      (Ioo_subset_Ico_self (hr n))).aestronglyMeasurable) _
    (continuous_comp_toCircle hf).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦
      eLpNorm_circle_le_hardyNorm p f (hr n)))
  refine (hf (toCircle t) (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨?_, Eventually.of_forall fun n ↦ ball_subset_closedBall (hmem n t)⟩)
  simpa using ((Complex.continuous_ofReal.tendsto 1).comp hr1).mul_const (toCircle t : ℂ)

/-- The norms on the circles of radius `r` of a function holomorphic in the disc and continuous on
the closed disc are bounded by the norm on the unit circle, `0 < p ≤ ∞`. -/
private lemma eLpNorm_circle_le_unitCircle (hf : DiffContOnCl ℂ f (ball 0 1)) (hp : p ≠ 0)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) p haarAddCircle ≤
      eLpNorm (fun t : UnitAddCircle ↦ f (toCircle t)) p haarAddCircle := by
  have hc : ContinuousOn f (closedBall 0 1) := by
    simpa [closure_ball (0 : ℂ) one_ne_zero] using hf.continuousOn
  have hr' := Ioo_subset_Ico_self hr
  have hg := continuous_comp_mul_toCircle (hc.mono ball_subset_closedBall) hr'
  have hg1 := continuous_comp_toCircle hc
  obtain rfl | htop := eq_or_ne p ∞
  · rw [eLpNorm_exponent_top hg.aestronglyMeasurable,
      eLpNorm_exponent_top hg1.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun t ↦ ?_)
    have h := eNorm_le_essSup_circle one_pos hf (z := r * toCircle t)
      (mem_ball_zero_iff.1 (mul_toCircle_mem_ball hr' t)).le
    simpa only [Complex.ofReal_one, one_mul] using h
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp htop
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  have hlim : Tendsto (fun s : ℝ ↦ ∫⁻ t : UnitAddCircle, ‖f (s * toCircle t)‖ₑ ^ p.toReal
      ∂haarAddCircle) (𝓝[<] 1)
      (𝓝 (∫⁻ t : UnitAddCircle, ‖f (toCircle t)‖ₑ ^ p.toReal ∂haarAddCircle)) := by
    have hev : ∀ᶠ s : ℝ in 𝓝[<] 1, s ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT one_pos
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun _ ↦ ENNReal.ofReal M ^ p.toReal) (hev.mono fun s hs ↦
        (continuous_comp_mul_toCircle (hc.mono ball_subset_closedBall) hs).eNorm.measurable
          |>.pow_const _) (hev.mono fun s hs ↦ ae_of_all _ fun t ↦ ?_)
      (by simp [ENNReal.rpow_eq_top_iff, hp'.not_gt])
      (ae_of_all _ fun t ↦ ?_)
    · rw [← ofReal_norm]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hM _ (ball_subset_closedBall
        (mul_toCircle_mem_ball hs t)))) hp'.le
    · have h : Tendsto (fun s : ℝ ↦ f (s * toCircle t)) (𝓝[<] 1) (𝓝 (f (toCircle t))) := by
        refine (hc (toCircle t) (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨?_, hev.mono fun s hs ↦ ball_subset_closedBall (mul_toCircle_mem_ball hs t)⟩)
        have h1 : Continuous fun s : ℝ ↦ (s : ℂ) * toCircle t := by fun_prop
        simpa using (h1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      exact h.eNorm.ennrpow_const _
  have hd : DifferentiableOn ℂ f (ball 0 1) := hf.differentiableOn
  rw [← ENNReal.rpow_le_rpow_iff hp']
  have key (g : UnitAddCircle → ℂ) (hgm : AEStronglyMeasurable g haarAddCircle) :
      eLpNorm g p haarAddCircle ^ p.toReal = ∫⁻ t, ‖g t‖ₑ ^ p.toReal ∂haarAddCircle := by
    rw [TauCeti.lintegral_rpow_eq_eLpNorm_ofReal_rpow hgm.eNorm hp',
      ENNReal.ofReal_toReal htop, eLpNorm_eNorm _ hgm]
  rw [key _ hg.aestronglyMeasurable, key _ hg1.aestronglyMeasurable]
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hr.2] with s hs
  have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le.trans hs.1.le, hs.2⟩
  rw [← key _ hg.aestronglyMeasurable, ← key _ (continuous_comp_mul_toCircle
    (hc.mono ball_subset_closedBall) hs').aestronglyMeasurable]
  exact ENNReal.rpow_le_rpow (monotoneOn_eLpNorm_circle hd p hr' hs' hs.1.le) hp'.le

/-- The Hardy norm of a function holomorphic in the disc and continuous on the closed disc is its
norm on the unit circle. -/
theorem hardyNorm_eq_eLpNorm (hf : DiffContOnCl ℂ f (ball 0 1)) (p : ℝ≥0∞) :
    hardyNorm p f = eLpNorm (fun t : UnitAddCircle ↦ f (toCircle t)) p haarAddCircle := by
  have hc : ContinuousOn f (closedBall 0 1) := by
    simpa [closure_ball (0 : ℂ) one_ne_zero] using hf.continuousOn
  obtain rfl | hp := eq_or_ne p 0
  · rw [hardyNorm_exponent_zero hf.differentiableOn.continuousOn,
      eLpNorm_exponent_zero (continuous_comp_toCircle hc).aestronglyMeasurable]
  exact le_antisymm (iSup₂_le fun _ hr ↦ eLpNorm_circle_le_unitCircle hf hp hr)
    (eLpNorm_unitCircle_le_hardyNorm hc)

/-- A function holomorphic in the disc and continuous on the closed disc belongs to all Hardy
spaces. -/
theorem memHardy_of_diffContOnCl (hf : DiffContOnCl ℂ f (ball 0 1)) (p : ℝ≥0∞) :
    MemHardy p f := by
  have hc : ContinuousOn f (closedBall 0 1) := by
    simpa [closure_ball (0 : ℂ) one_ne_zero] using hf.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  exact ⟨hf.differentiableOn, (hardyNorm_le_of_norm_le hf.differentiableOn.continuousOn
    (fun z hz ↦ hM z (ball_subset_closedBall hz)) p).trans_lt ENNReal.ofReal_lt_top⟩

/-- A function analytic in a neighbourhood of the closed disc belongs to all Hardy spaces. -/
theorem memHardy_of_analyticOnNhd (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (p : ℝ≥0∞) :
    MemHardy p f :=
  memHardy_of_diffContOnCl (hf.differentiableOn.diffContOnCl_ball subset_rfl) p

/-- For `f` holomorphic in the disc and `|ρ| < 1`, the dilation `z ↦ f(ρz)` is holomorphic in the
disc and continuous on its closure. -/
theorem diffContOnCl_comp_mul (hf : DifferentiableOn ℂ f (ball 0 1)) {ρ : ℂ} (hρ : ‖ρ‖ < 1) :
    DiffContOnCl ℂ (fun z ↦ f (ρ * z)) (ball 0 1) := by
  refine DifferentiableOn.diffContOnCl ?_
  rw [closure_ball (0 : ℂ) one_ne_zero]
  refine hf.comp (differentiableOn_id.const_mul _) fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff] at hz
  rw [mem_ball_zero_iff, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hρ

/-- The Hardy norm of a dilation `z ↦ f(ρz)`, `0 ≤ ρ < 1`, is the norm of `f` on the circle of
radius `ρ`. -/
theorem hardyNorm_dilate (hf : DifferentiableOn ℂ f (ball 0 1)) (p : ℝ≥0∞) {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) : hardyNorm p (fun z ↦ f (ρ * z)) =
      eLpNorm (fun t : UnitAddCircle ↦ f (ρ * toCircle t)) p haarAddCircle :=
  hardyNorm_eq_eLpNorm (diffContOnCl_comp_mul hf
    (by rw [Complex.norm_of_nonneg hρ.1]; exact hρ.2)) p

/-- **Dilations do not increase the Hardy norm**: `‖f(ρ ·)‖_p ≤ ‖f‖_p` for `0 ≤ ρ ≤ 1`, every
`p` and `f` holomorphic in the disc. -/
theorem hardyNorm_dilate_le (hf : DifferentiableOn ℂ f (ball 0 1)) (p : ℝ≥0∞) {ρ : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) : hardyNorm p (fun z ↦ f (ρ * z)) ≤ hardyNorm p f := by
  rcases hρ.2.eq_or_lt with rfl | h1
  · simp
  rw [hardyNorm_dilate hf p ⟨hρ.1, h1⟩]
  obtain ⟨s, hs, hs1⟩ := exists_between h1
  exact (monotoneOn_eLpNorm_circle hf p ⟨hρ.1, h1⟩ ⟨hρ.1.trans hs.le, hs1⟩ hs.le).trans
    (eLpNorm_circle_le_hardyNorm p f ⟨hρ.1.trans_lt hs, hs1⟩)

/-- The supremum of the Hardy norms of the dilations `f(ρ ·)`, `0 < ρ < 1`, is the norm of
`f`. -/
theorem iSup_hardyNorm_dilate (hf : DifferentiableOn ℂ f (ball 0 1)) (p : ℝ≥0∞) :
    ⨆ ρ ∈ Ioo (0 : ℝ) 1, hardyNorm p (fun z ↦ f (ρ * z)) = hardyNorm p f :=
  iSup_congr fun _ ↦ iSup_congr fun hr ↦ hardyNorm_dilate hf p (Ioo_subset_Ico_self hr)

/-! ### The norm for `p = ∞` -/

/-- For `f` continuous in the disc, `‖f‖_{H^∞}` is the supremum of `|f|` in the disc. -/
theorem hardyNorm_top (hf : ContinuousOn f (ball 0 1)) :
    hardyNorm ∞ f = ⨆ z ∈ ball (0 : ℂ) 1, ‖f z‖ₑ := by
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) (iSup₂_le fun z hz ↦ ?_)
  · have hr' := Ioo_subset_Ico_self hr
    rw [eLpNorm_exponent_top (continuous_comp_mul_toCircle hf hr').aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun t ↦
      le_biSup (fun z ↦ ‖f z‖ₑ) (mul_toCircle_mem_ball hr' t))
  have key : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → ‖f w‖ₑ ≤ hardyNorm ∞ f := fun w hw hw0 ↦ by
    have hr : ‖w‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hw0, mem_ball_zero_iff.1 hw⟩
    have hc := continuous_comp_mul_toCircle hf (Ioo_subset_Ico_self hr)
    obtain ⟨t, ht⟩ := exists_mul_toCircle_eq hr.1 rfl
    refine le_trans ?_ (eLpNorm_circle_le_hardyNorm ∞ f hr)
    rw [eLpNorm_exponent_top hc.aestronglyMeasurable]
    have h := eNorm_le_eLpNormEssSup_of_continuous hc t
    rwa [ht] at h
  rcases eq_or_ne z 0 with rfl | hz0
  swap
  · exact key z hz hz0
  have h0 : ContinuousAt f 0 := hf.continuousAt (isOpen_ball.mem_nhds hz)
  refine le_of_tendsto (h0.eNorm.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)] with w hw0 hw
  exact key w hw hw0

/-! ### The norm as a supremum of circle averages -/

/-- For `0 < p < ∞` and `f` continuous in the disc,
`‖f‖_p^p = sup_{0<r<1} ∫₀^{2π} |f(re^{iθ})|^p dθ / 2π`. -/
theorem hardyNorm_ofReal_eq_iSup {p : ℝ} (hp : 0 < p) (hf : ContinuousOn f (ball 0 1)) :
    hardyNorm (ENNReal.ofReal p) f ^ p =
      ⨆ r ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) := by
  simp only [hardyNorm, ← ENNReal.orderIsoRpow_apply p hp, OrderIso.map_iSup]
  refine iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
  exact eLpNorm_circle_rpow_eq_circleAverage hp
    (continuous_comp_mul_toCircle hf (Ioo_subset_Ico_self hr))

/-- The value of `|g|` at `0` is bounded by the circle averages of `|g|` on small circles. -/
private lemma ofReal_apply_zero_le_iSup_circleAverage {g : ℂ → ℝ} (hg : ContinuousOn g (ball 0 1)) :
    ENNReal.ofReal (g 0) ≤
      ⨆ r ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.circleAverage g 0 r) := by
  have key (ε : ℝ) (hε : 0 < ε) : ENNReal.ofReal (g 0 - ε) ≤
      ⨆ r ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.circleAverage g 0 r) := by
    have hc := hg.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc ε hε
    set s := min (δ / 2) (1 / 2)
    have hs0 : 0 < s := by positivity
    have hs1 : s < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hsδ : s < δ := (min_le_left _ _).trans_lt (by linarith)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) ↦
      ENNReal.ofReal (Real.circleAverage g 0 r)) s ⟨hs0, hs1⟩)
    rw [← Real.circleAverage_const (g 0 - ε) 0 s]
    refine Real.circleAverage_mono (circleIntegrable_const _ _ _) ?_ fun z hz ↦ ?_
    · refine (hg.mono fun z hz ↦ ?_).circleIntegrable hs0.le
      rw [mem_sphere_zero_iff_norm] at hz
      exact mem_ball_zero_iff.2 (hz ▸ hs1)
    · rw [mem_sphere_zero_iff_norm, abs_of_pos hs0] at hz
      have := h (x := z) (by rw [dist_zero_right, hz]; exact hsδ)
      rw [Real.dist_eq, abs_lt] at this
      linarith
  have ht : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (g 0 - ε)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (g 0))) := by
    have : Continuous fun ε : ℝ ↦ ENNReal.ofReal (g 0 - ε) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε hε ↦ key ε hε)

/-- The same as `hardyNorm_ofReal_eq_iSup` with the radii `0 ≤ r < 1`. -/
theorem hardyNorm_ofReal_eq_iSup_Ico {p : ℝ} (hp : 0 < p) (hf : ContinuousOn f (ball 0 1)) :
    hardyNorm (ENNReal.ofReal p) f ^ p =
      ⨆ r ∈ Ico (0 : ℝ) 1, ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) := by
  rw [hardyNorm_ofReal_eq_iSup hp hf]
  refine le_antisymm (biSup_mono Ioo_subset_Ico_self) (iSup₂_le fun r hr ↦ ?_)
  rcases hr.1.eq_or_lt with rfl | h0
  swap
  · exact le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) ↦
      ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)) r ⟨h0, hr.2⟩
  rw [Real.circleAverage_zero]
  exact ofReal_apply_zero_le_iSup_circleAverage
    (hf.norm.rpow_const fun _ _ ↦ Or.inr hp.le)

/-- For `f` continuous in the disc, `‖f‖_2^2 = sup_{0<r<1} ∫₀^{2π} |f(re^{iθ})|^2 dθ / 2π`. -/
theorem hardyNorm_two_sq_eq_iSup (hf : ContinuousOn f (ball 0 1)) :
    hardyNorm 2 f ^ 2 =
      ⨆ r ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r) := by
  have h := hardyNorm_ofReal_eq_iSup two_pos hf
  simpa only [ENNReal.ofReal_ofNat, ENNReal.rpow_two, Real.rpow_two] using h

/-! ### Measurability of the radial limits -/

/-- For `u` continuous on `(0, 1)`, the limits at `1⁻` along all numbers and along the rational
numbers are the same. -/
private lemma tendsto_ratCast_nhdsLT_iff {u : ℝ → ℂ} (hu : ContinuousOn u (Ioo 0 1)) (x : ℂ) :
    Tendsto (fun q : ℚ ↦ u q) (comap ((↑) : ℚ → ℝ) (𝓝[<] 1)) (𝓝 x) ↔
      Tendsto u (𝓝[<] 1) (𝓝 x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp tendsto_comap⟩
  refine (nhds_basis_closedBall.tendsto_right_iff).2 fun ε hε ↦ ?_
  have h1 := h.eventually (closedBall_mem_nhds x hε)
  rw [eventually_comap] at h1
  obtain ⟨b, hb, hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).1
    (inter_mem h1 (Ioo_mem_nhdsLT zero_lt_one))
  filter_upwards [Ioo_mem_nhdsLT hb] with r hr
  by_contra hc
  have hopen : IsOpen (Ioo b 1 ∩ u ⁻¹' (closedBall x ε)ᶜ) :=
    (hu.mono fun y hy ↦ (hs hy).2).isOpen_inter_preimage isOpen_Ioo
      isClosed_closedBall.isOpen_compl
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨r, hr, hc⟩
  exact hq.2 ((hs hq.1).1 q rfl)

/-- The radial limits of a function continuous in the disc form a measurable function of the
circle (with the value of `radialLimit` where the limit does not exist). -/
theorem measurable_radialLimit (hf : ContinuousOn f (ball 0 1)) : Measurable (radialLimit f) := by
  classical
  set F : ℚ → UnitAddCircle → ℂ := fun q t ↦
    if (q : ℝ) ∈ Ioo (0 : ℝ) 1 then f ((q : ℝ) * toCircle t) else 0 with hF
  have hFm (q : ℚ) : StronglyMeasurable (F q) := by
    by_cases hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1
    · simp only [hF, ite_eq_left hq]
      exact (continuous_comp_mul_toCircle hf (Ioo_subset_Ico_self hq)).stronglyMeasurable
    · simp only [hF, ite_eq_right hq]
      exact stronglyMeasurable_const
  have h := (StronglyMeasurable.limUnder (l := comap ((↑) : ℚ → ℝ) (𝓝[<] 1)) hFm).measurable
  convert h using 1
  funext t
  have hc : ContinuousOn (fun r : ℝ ↦ f (r * toCircle t)) (Ioo 0 1) :=
    hf.comp (by fun_prop) fun r hr ↦ mul_toCircle_mem_ball (Ioo_subset_Ico_self hr) t
  have he : (fun q : ℚ ↦ F q t) =ᶠ[comap ((↑) : ℚ → ℝ) (𝓝[<] 1)]
      fun q : ℚ ↦ f ((q : ℝ) * toCircle t) := by
    filter_upwards [preimage_mem_comap (Ioo_mem_nhdsLT zero_lt_one)] with q hq
    exact ite_eq_left hq
  rw [radialLimit, limUnder, limUnder, Filter.map_congr he, lim, lim]
  congr 1
  funext x
  exact propext (tendsto_ratCast_nhdsLT_iff hc x).symm

end AnalysisToolkit
