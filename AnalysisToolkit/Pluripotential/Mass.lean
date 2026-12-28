/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Pluripotential.Piola

/-!
# Total mass of the Monge–Ampère density

The Monge–Ampère mass of a smooth plurisubharmonic function `u ≤ L log (1 + ‖z‖²) + C` is at most
`Lⁿ` (`IsSmoothPsh.integral_maDensity_le`), and for `|u - log (1 + ‖z‖²)| ≤ C` all the mass `1` up
to `η` is in a ball whose radius depends only on `C` and `η` (`exists_le_setIntegral_maDensity`).
Both follow by gluing `u` with a multiple of the logarithmic weight (`exists_glue`, a regularized
maximum) and using that two smooth functions equal outside a ball have the same mass in the ball
(`setIntegral_maDensity_eq_of_eqOn`).

**Provenance.** The first part of `Pluripotential/Mass.lean` of MR4348905 (same author, Apache-2.0).
`setIntegral_maDensity_eq_of_eqOn` is stated for smooth functions.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace AnalysisToolkit.Pluripotential

variable {n : ℕ}

/-- The average of `smoothTransition ((t + 1) / 2)` on `[-1, 1]`, by symmetry. -/
private lemma integral_smoothTransition_add_one_div_two :
    ∫ t in (-1 : ℝ)..1, Real.smoothTransition ((t + 1) / 2) = 1 := by
  set d : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t + 1) / 2) with hd
  have hdc : Continuous d := Real.smoothTransition.continuous.comp (by fun_prop)
  have hsym (t : ℝ) : d t + d (-t) = 1 := by
    have h (x : ℝ) : Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
      have := (Real.smoothTransition.pos_denom x).ne'
      simp only [Real.smoothTransition, sub_sub_cancel]
      rw [add_comm (expNegInvGlue (1 - x)), ← add_div, div_self this]
    have e : (-t + 1) / 2 = 1 - (t + 1) / 2 := by ring
    simp only [hd, e]
    exact h _
  have hn : ∫ t in (-1 : ℝ)..1, d (-t) = ∫ t in (-1 : ℝ)..1, d t := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  have : (∫ t in (-1 : ℝ)..1, d t) + ∫ t in (-1 : ℝ)..1, d (-t) = 2 := by
    rw [← intervalIntegral.integral_add (hdc.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t ↦ d (-t)).intervalIntegrable _ _)]
    simp only [hsym, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [hn] at this
  linarith

/-- A function with slope in `[0, 1]` which is `0` below `-1` and the identity above `1` lies above
the positive part. -/
private lemma max_le_of_deriv_mem_unit {θ : ℝ → ℝ} (hdiff : Differentiable ℝ θ)
    (h0 : ∀ s, 0 ≤ deriv θ s) (h1 : ∀ s, deriv θ s ≤ 1) (hl : ∀ s ≤ -1, θ s = 0)
    (hr : ∀ s, 1 ≤ s → θ s = s) (s : ℝ) : max s 0 ≤ θ s := by
  have hm : Monotone θ := monotone_of_deriv_nonneg hdiff h0
  have hm2 : Monotone fun t ↦ t - θ t := by
    refine monotone_of_deriv_nonneg (differentiable_id.sub hdiff) fun t ↦ ?_
    have : HasDerivAt (fun t ↦ t - θ t) (1 - deriv θ t) t :=
      (hasDerivAt_id t).sub (hdiff t).hasDerivAt
    rw [this.deriv]
    linarith [h1 t]
  refine max_le ?_ ?_
  · have := hm2 (le_max_left s 1)
    simp only [hr _ (le_max_right s 1)] at this
    linarith
  · have := hm (min_le_left s (-1))
    rwa [hl _ (min_le_right s (-1))] at this

/-- There is a smooth convex function `θ ≥ max(·, 0)` with `0 ≤ θ' ≤ 1` which is `0` on `(-∞, -1]`
and the identity on `[1, ∞)`. -/
theorem exists_smooth_convex_pos_part : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ s, 0 ≤ deriv θ s) ∧
    (∀ s, deriv θ s ≤ 1) ∧ (∀ s, 0 ≤ deriv (deriv θ) s) ∧ (∀ s ≤ -1, θ s = 0) ∧
    (∀ s, 1 ≤ s → θ s = s) ∧ ∀ s, max s 0 ≤ θ s := by
  set d : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t + 1) / 2)
  have hds : ContDiff ℝ ∞ d :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
  have hdc : Continuous d := hds.continuous
  set θ : ℝ → ℝ := fun s ↦ ∫ t in (-1 : ℝ)..s, d t with hθ
  have hder (s : ℝ) : HasDerivAt θ (d s) s := hdc.integral_hasStrictDerivAt (-1) s |>.hasDerivAt
  have hderiv : deriv θ = d := funext fun s ↦ (hder s).deriv
  have hsmooth : ContDiff ℝ ∞ θ := by
    rw [contDiff_infty_iff_deriv, hderiv]
    exact ⟨fun s ↦ (hder s).differentiableAt, hds⟩
  have h0 (s : ℝ) : 0 ≤ deriv θ s := by
    rw [hderiv]
    exact Real.smoothTransition.nonneg _
  have h1 (s : ℝ) : deriv θ s ≤ 1 := by
    rw [hderiv]
    exact Real.smoothTransition.le_one _
  have h2 (s : ℝ) : 0 ≤ deriv (deriv θ) s := by
    rw [hderiv]
    have hm : Monotone d := fun a b hab ↦
      Real.smoothTransition.monotone (by linarith)
    exact hm.deriv_nonneg
  have hl (s : ℝ) (hs : s ≤ -1) : θ s = 0 := by
    have : EqOn d (fun _ ↦ 0) (uIcc (-1) s) := fun t ht ↦ by
      rw [uIcc_of_ge hs] at ht
      exact Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])
    simp only [hθ]
    rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
  have hone : θ 1 = 1 := integral_smoothTransition_add_one_div_two
  have hr (s : ℝ) (hs : 1 ≤ s) : θ s = s := by
    have : EqOn d (fun _ ↦ 1) (uIcc 1 s) := fun t ht ↦ by
      rw [uIcc_of_le hs] at ht
      exact Real.smoothTransition.one_of_one_le (by linarith [ht.1])
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hdc.intervalIntegrable (-1) 1) (hdc.intervalIntegrable 1 s)
    rw [intervalIntegral.integral_congr this] at hadd
    simp only [hθ] at hone ⊢
    rw [← hadd, hone]
    simp
  refine ⟨θ, hsmooth, h0, h1, h2, hl, hr,
    max_le_of_deriv_mem_unit (fun s ↦ (hder s).differentiableAt) h0 h1 hl hr⟩

/-- **Gluing**: there is a smooth plurisubharmonic function equal to `w` on the ball of radius `r`
and to `v` outside the ball of radius `R > r`, and at least `max v w` in the ball of radius `R`, if
`v` and `w` are smooth and plurisubharmonic, `v + 1 ≤ w` on the ball of radius `r` and `w + 1 < v`
on the sphere of radius `R`. -/
theorem exists_glue {v w : Cn n → ℝ} (hv : IsSmoothPsh v) (hw : IsSmoothPsh w) {r R : ℝ}
    (hrR : r < R) (h1 : ∀ z ∈ closedBall (0 : Cn n) r, v z + 1 ≤ w z)
    (h2 : ∀ z ∈ sphere (0 : Cn n) R, w z + 1 < v z) :
    ∃ g : Cn n → ℝ, IsSmoothPsh g ∧ (∀ z ∈ closedBall (0 : Cn n) r, g z = w z) ∧
      (∀ z, R ≤ ‖z‖ → g z = v z) ∧ ∀ z ∈ closedBall (0 : Cn n) R, max (v z) (w z) ≤ g z := by
  obtain ⟨θ, hθ, h0, h1', h2', hl, hr', hmax⟩ := exists_smooth_convex_pos_part
  set f : Cn n → ℝ := fun z ↦ v z + θ (w z - v z) with hf
  have hfs : IsSmoothPsh f := hv.regularizedMax hw hθ h0 h1' h2'
  set g : Cn n → ℝ := fun z ↦ if ‖z‖ < R then f z else v z with hg
  have hloc (z : Cn n) : g =ᶠ[𝓝 z] f ∨ g =ᶠ[𝓝 z] v := by
    rcases lt_trichotomy ‖z‖ R with h | h | h
    · left
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
      exact ite_eq_left hy
    · right
      have hc : Continuous fun y ↦ w y - v y :=
        hw.contDiff.continuous.sub hv.contDiff.continuous
      have hz : w z - v z < -1 := by
        have := h2 z (by simpa using h)
        linarith
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hz] with y hy
      simp only [hg, hf, hl _ (le_of_lt hy), add_zero, ite_self]
    · right
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
      exact ite_eq_right (not_lt.2 (le_of_lt hy))
  have hgs : IsSmoothPsh g := by
    refine ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_, fun z ↦ ?_⟩
    · rcases hloc z with h | h
      · exact hfs.contDiff.contDiffAt.congr_of_eventuallyEq h
      · exact hv.contDiff.contDiffAt.congr_of_eventuallyEq h
    · rcases hloc z with h | h
      · rw [complexHessian_congr h]
        exact hfs.posSemidef z
      · rw [complexHessian_congr h]
        exact hv.posSemidef z
  have hout (z : Cn n) (hz : R ≤ ‖z‖) : g z = v z := ite_eq_right (not_lt.2 hz)
  refine ⟨g, hgs, fun z hz ↦ ?_, hout, fun z hz ↦ ?_⟩
  · have hzR : ‖z‖ < R := lt_of_le_of_lt (by simpa using hz) hrR
    have := h1 z hz
    simp only [hg, ite_eq_left hzR, hf, hr' (w z - v z) (by linarith)]
    ring
  · rcases (show ‖z‖ ≤ R by simpa using hz).lt_or_eq with h | h
    · have := hmax (w z - v z)
      simp only [hg, ite_eq_left h, hf]
      refine max_le ?_ ?_
      · linarith [le_max_right (w z - v z) 0]
      · linarith [le_max_left (w z - v z) 0]
    · have := h2 z (by simpa using h)
      rw [hout z h.ge]
      exact max_le le_rfl (by linarith)

/-- Smooth functions that are equal outside a ball have the same Monge–Ampère mass in the ball. -/
theorem setIntegral_maDensity_eq_of_eqOn {u v : Cn n → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) {R : ℝ} (h : ∀ z, R ≤ ‖z‖ → u z = v z) :
    ∫ z in ball (0 : Cn n) R, maDensity u z = ∫ z in ball (0 : Cn n) R, maDensity v z := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  have hdu : Continuous fun z ↦ (complexHessian u z).det :=
    (contDiff_det_complexHessian hu).continuous
  have hdv : Continuous fun z ↦ (complexHessian v z).det :=
    (contDiff_det_complexHessian hv).continuous
  have hc : HasCompactSupport fun z ↦ u z - v z := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Cn n) R) fun z hz ↦ ?_
    rw [h z (le_of_lt (by simpa using hz)), sub_self]
  have h0 := integral_det_sub_eq_zero hu hv hc
  have hout : ∀ z ∉ closedBall (0 : Cn n) R,
      (complexHessian u z).det - (complexHessian v z).det = 0 := by
    intro z hz
    have hz' : R < ‖z‖ := by simpa using hz
    have he : u =ᶠ[𝓝 z] v := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz'] with y hy
      exact h y (le_of_lt hy)
    rw [complexHessian_congr he, sub_self]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout] at h0
  have hae : closedBall (0 : Cn n) R =ᵐ[volume] ball (0 : Cn n) R := by
    refine (ae_eq_set.2 ⟨?_, by simp [sdiff_eq_empty.2 ball_subset_closedBall]⟩)
    rw [closedBall_sdiff_ball]
    exact Measure.addHaar_sphere_of_ne_zero volume _ hR.ne'
  rw [setIntegral_congr_set hae] at h0
  have hiu : IntegrableOn (fun z ↦ (complexHessian u z).det) (ball (0 : Cn n) R) :=
    (hdu.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hiv : IntegrableOn (fun z ↦ (complexHessian v z).det) (ball (0 : Cn n) R) :=
    (hdv.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  rw [integral_sub hiu hiv, sub_eq_zero] at h0
  simp only [maDensity, integral_const_mul]
  have e1 := integral_re hiu
  have e2 := integral_re hiv
  simp only [RCLike.re_eq_complex_re] at e1 e2
  rw [e1, e2, h0]

/-- The Monge–Ampère density of a smooth plurisubharmonic function is integrable on balls. -/
private lemma integrableOn_maDensity {u : Cn n → ℝ} (hu : IsSmoothPsh u) (R : ℝ) :
    IntegrableOn (maDensity u) (ball (0 : Cn n) R) :=
  ((continuous_maDensity hu.contDiff).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Cn n) R)).mono_set ball_subset_closedBall

/-- Functions that agree on the closed ball have the same mass in the open ball. -/
private lemma setIntegral_maDensity_congr {u v : Cn n → ℝ} {R : ℝ}
    (h : ∀ z ∈ closedBall (0 : Cn n) R, u z = v z) :
    ∫ z in ball (0 : Cn n) R, maDensity u z = ∫ z in ball (0 : Cn n) R, maDensity v z := by
  refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ maDensity_congr ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  exact h y (ball_subset_closedBall hy)

/-- `a log (1 + ‖z‖²) + b` is smooth and plurisubharmonic for `a ≥ 0`. -/
private lemma isSmoothPsh_const_mul_logWeight_add {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    IsSmoothPsh fun z : Cn n ↦ a * logWeight z + b := by
  have h := (isSmoothPsh_logWeight (n := n)).combo isSmoothPsh_logWeight ha le_rfl
  simpa only [zero_mul, add_zero] using h.add_const b

/-- The Monge–Ampère density of `a log (1 + ‖z‖²) + b` is `aⁿ` times that of the weight. -/
private lemma maDensity_const_mul_logWeight_add (a b : ℝ) (z : Cn n) :
    maDensity (fun w : Cn n ↦ a * logWeight w + b) z = a ^ n * maDensity logWeight z := by
  rw [maDensity_add_const (fun w ↦ a * logWeight w), maDensity_const_mul]

/-- The mass of `a log (1 + ‖z‖²) + b` in a ball is `aⁿ` times that of the weight. -/
private lemma setIntegral_maDensity_const_mul_logWeight_add (a b R : ℝ) :
    ∫ z in ball (0 : Cn n) R, maDensity (fun w : Cn n ↦ a * logWeight w + b) z =
      a ^ n * ∫ z in ball (0 : Cn n) R, maDensity logWeight z := by
  simp only [maDensity_const_mul_logWeight_add, integral_const_mul]

/-- The value of the logarithmic weight on the sphere of radius `R`. -/
private lemma logWeight_eq_of_mem_sphere {R : ℝ} {z : Cn n} (hz : z ∈ sphere (0 : Cn n) R) :
    logWeight z = Real.log (1 + R ^ 2) := by
  rw [logWeight, show ‖z‖ = R by simpa using hz]

/-- The logarithmic weight on the ball of radius `R` is at most its value on the sphere. -/
private lemma logWeight_le_of_mem_closedBall {R : ℝ} {z : Cn n}
    (hz : z ∈ closedBall (0 : Cn n) R) : logWeight z ≤ Real.log (1 + R ^ 2) := by
  have h : ‖z‖ ≤ R := by simpa using hz
  exact Real.log_le_log (by positivity) (by gcongr)

/-- `log (1 + R²)` tends to infinity with `R`. -/
private lemma eventually_lt_log_one_add_sq (M : ℝ) :
    ∀ᶠ R : ℝ in atTop, M < Real.log (1 + R ^ 2) :=
  (Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))).eventually_gt_atTop M

/-- The mass in a ball is at most `(L + ε)ⁿ`, by comparison with `(L + ε) log (1 + ‖z‖²)`. -/
private lemma setIntegral_maDensity_le_add_pow {u : Cn n → ℝ} (hu : IsSmoothPsh u) {L : ℝ}
    (hL : 0 ≤ L) (hg : HasLogGrowth L u) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ z in ball (0 : Cn n) R, maDensity u z ≤ (L + ε) ^ n := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : Cn n) R).bddBelow_image
    hu.contDiff.continuous.continuousOn
  set A := (L + ε) * Real.log (1 + R ^ 2) - m + 1 with hA
  set v : Cn n → ℝ := fun z ↦ (L + ε) * logWeight z + -A with hv
  have hLε : 0 ≤ L + ε := by positivity
  have hvs : IsSmoothPsh v := isSmoothPsh_const_mul_logWeight_add hLε _
  obtain ⟨R', hR', hlog⟩ := ((eventually_gt_atTop R).and
    (eventually_lt_log_one_add_sq ((1 + A + C) / ε))).exists
  have h1 : ∀ z ∈ closedBall (0 : Cn n) R, v z + 1 ≤ u z := by
    intro z hz
    have hmz : m ≤ u z := hm (mem_image_of_mem u hz)
    have := mul_le_mul_of_nonneg_left (logWeight_le_of_mem_closedBall hz) hLε
    simp only [hv, hA]
    linarith
  have h2 : ∀ z ∈ sphere (0 : Cn n) R', u z + 1 < v z := by
    intro z hz
    have hz' := hC z
    rw [logWeight_eq_of_mem_sphere hz] at hz'
    rw [div_lt_iff₀ hε] at hlog
    simp only [hv, logWeight_eq_of_mem_sphere hz]
    linarith
  obtain ⟨g, hgs, hin, hout, -⟩ := exists_glue hvs hu hR' h1 h2
  calc ∫ z in ball (0 : Cn n) R, maDensity u z
      = ∫ z in ball (0 : Cn n) R, maDensity g z :=
        setIntegral_maDensity_congr fun z hz ↦ (hin z hz).symm
    _ ≤ ∫ z in ball (0 : Cn n) R', maDensity g z :=
        setIntegral_mono_set (integrableOn_maDensity hgs R')
          (Eventually.of_forall hgs.maDensity_nonneg)
          (ae_of_all _ (ball_subset_ball hR'.le))
    _ = ∫ z in ball (0 : Cn n) R', maDensity v z :=
        setIntegral_maDensity_eq_of_eqOn hgs.contDiff hvs.contDiff hout
    _ = (L + ε) ^ n * ∫ z in ball (0 : Cn n) R', maDensity logWeight z :=
        setIntegral_maDensity_const_mul_logWeight_add _ _ _
    _ ≤ (L + ε) ^ n * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hLε n)
        rw [← integral_maDensity_logWeight (n := n)]
        exact setIntegral_le_integral integrable_maDensity_logWeight
          (Eventually.of_forall isSmoothPsh_logWeight.maDensity_nonneg)
    _ = (L + ε) ^ n := mul_one _

/-- **Total mass**: a smooth plurisubharmonic function with `u ≤ L log (1 + ‖z‖²) + C` has
Monge–Ampère mass at most `Lⁿ`. -/
theorem IsSmoothPsh.integral_maDensity_le {u : Cn n → ℝ} (hu : IsSmoothPsh u) {L : ℝ} (hL : 0 ≤ L)
    (hg : HasLogGrowth L u) :
    Integrable (maDensity u) ∧ ∫ z, maDensity u z ≤ L ^ n := by
  have hb (R : ℝ) : ∫ z in ball (0 : Cn n) R, maDensity u z ≤ L ^ n := by
    have hc : Tendsto (fun ε : ℝ ↦ (L + ε) ^ n) (𝓝[>] 0) (𝓝 (L ^ n)) := by
      have : Continuous fun ε : ℝ ↦ (L + ε) ^ n := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun ε hε ↦
      setIntegral_maDensity_le_add_pow hu hL hg R hε)
  have hcov : AECover (volume : Measure (Cn n)) atTop fun R : ℝ ↦ ball (0 : Cn n) R :=
    aecover_ball tendsto_id
  have hi : Integrable (maDensity u) :=
    hcov.integrable_of_integral_bounded_of_nonneg_ae (L ^ n) (integrableOn_maDensity hu)
      (Eventually.of_forall hu.maDensity_nonneg) (Eventually.of_forall hb)
  exact ⟨hi, le_of_tendsto' (hcov.integral_tendsto_of_countably_generated hi) hb⟩

/-- **Lower bound of the mass**: for every `C` and `η > 0` there is a ball in which the Monge–Ampère
mass of every smooth plurisubharmonic `u` with `|u - log (1 + ‖z‖²)| ≤ C` is at least `1 - η`. -/
theorem exists_le_setIntegral_maDensity (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∀ u : Cn n → ℝ, IsSmoothPsh u → (∀ z, |u z - logWeight z| ≤ C) →
      1 - η ≤ ∫ z in ball (0 : Cn n) R, maDensity u z := by
  have hcov : AECover (volume : Measure (Cn n)) atTop fun R : ℝ ↦ ball (0 : Cn n) R :=
    aecover_ball tendsto_id
  have ht := hcov.integral_tendsto_of_countably_generated
    (integrable_maDensity_logWeight (n := n))
  rw [integral_maDensity_logWeight] at ht
  obtain ⟨R, hR, -⟩ := ((ht.eventually_const_lt (show 1 - η / 2 < 1 by linarith)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  set I := ∫ z in ball (0 : Cn n) R, maDensity logWeight z
  have hεt : Tendsto (fun ε : ℝ ↦ (1 - ε) ^ n * I) (𝓝[>] 0) (𝓝 I) := by
    have : Continuous fun ε : ℝ ↦ (1 - ε) ^ n * I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε0, hε1⟩ := ((hεt.eventually_const_lt (show 1 - η < I by linarith)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  set A := ε * Real.log (1 + R ^ 2) + C + 1 with hA
  obtain ⟨R', hR', hlog⟩ := ((eventually_gt_atTop R).and
    (eventually_lt_log_one_add_sq ((A + 1 + C) / ε))).exists
  refine ⟨R', fun u hu hC ↦ ?_⟩
  set w : Cn n → ℝ := fun z ↦ (1 - ε) * logWeight z + A with hw
  have hws : IsSmoothPsh w := isSmoothPsh_const_mul_logWeight_add (by linarith) _
  have h1 : ∀ z ∈ closedBall (0 : Cn n) R, u z + 1 ≤ w z := by
    intro z hz
    have hz' := (abs_le.1 (hC z)).2
    have := mul_le_mul_of_nonneg_left (logWeight_le_of_mem_closedBall hz) hε0.le
    simp only [hw, hA]
    linarith
  have h2 : ∀ z ∈ sphere (0 : Cn n) R', w z + 1 < u z := by
    intro z hz
    have hz' := (abs_le.1 (hC z)).1
    rw [logWeight_eq_of_mem_sphere hz] at hz'
    rw [div_lt_iff₀ hε0] at hlog
    simp only [hw, logWeight_eq_of_mem_sphere hz]
    linarith
  obtain ⟨g, hgs, hin, hout, -⟩ := exists_glue hu hws hR' h1 h2
  calc 1 - η ≤ (1 - ε) ^ n * I := hε.le
    _ = ∫ z in ball (0 : Cn n) R, maDensity w z :=
        (setIntegral_maDensity_const_mul_logWeight_add _ _ _).symm
    _ = ∫ z in ball (0 : Cn n) R, maDensity g z :=
        setIntegral_maDensity_congr fun z hz ↦ (hin z hz).symm
    _ ≤ ∫ z in ball (0 : Cn n) R', maDensity g z :=
        setIntegral_mono_set (integrableOn_maDensity hgs R')
          (Eventually.of_forall hgs.maDensity_nonneg)
          (ae_of_all _ (ball_subset_ball hR'.le))
    _ = ∫ z in ball (0 : Cn n) R', maDensity u z :=
        setIntegral_maDensity_eq_of_eqOn hgs.contDiff hu.contDiff hout

end AnalysisToolkit.Pluripotential
