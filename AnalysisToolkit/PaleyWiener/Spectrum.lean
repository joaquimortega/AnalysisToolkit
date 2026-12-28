/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.PaleyWiener.ExpType
import AnalysisToolkit.PaleyWiener.PlancherelPolyaBounds
import AnalysisToolkit.PaleyWiener.Theorem
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.PaleyWiener.Regularization

/-!
# The spectrum of the functions of `PW_t^p`

The `L^p` form of the Paley–Wiener theorem, `1 ≤ p ≤ ∞`: a function of `L^p(ℝ)` is (almost
everywhere) the restriction of a function of `paleyWienerLp t p` if and only if the Fourier
transform of the tempered distribution that it defines vanishes outside the closed ball of radius
`t / (2π)`. The normalization is that of Mathlib's Fourier transform, with `e^{-2πixξ}`, so the
exponential type `t` corresponds to the band `|ξ| ≤ t / (2π)`. With `∫ f(x) e^{-ixξ} dx`, as in
MR4802989, the band is `|ξ| ≤ t`. This is the notion of band-limited distribution of
`TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein`, in any dimension.

## Main results

* `IsExpTypeLE.integral_fourier_smul_eq_zero`: a bounded entire function of type at most `t`
  is orthogonal to the Fourier transforms of the Schwartz functions supported off the band.
* `isVanishingOn_fourier_of_mem_paleyWienerLp`: the spectrum of a function of `PW_t^p`.
* `exists_mem_paleyWienerLp_ae_eq_of_isVanishingOn`: the converse.
* `isVanishingOn_fourier_iff_exists_mem_paleyWienerLp`: the equivalence.
* `fourier_eq_zero_of_mem_paleyWienerLp_one`: for `p = 1`, the Fourier integral vanishes at every
  point outside the band.

**Provenance.** Written for this library; the statement is classical (L. Schwartz; see
L. Hörmander, *The analysis of linear partial differential operators I*, Theorem 7.3.1, and
B. Ya. Levin, *Lectures on entire functions*, Lectures 10 and 16). It is needed for MR4802989
and MR5028029.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Metric Distribution SchwartzMap
open scoped ENNReal FourierTransform SchwartzMap Real Topology ContDiff

namespace AnalysisToolkit

variable {t : ℝ} {p : ℝ≥0∞}

/-! ## The spectrum of an entire function of exponential type -/

/-- The support of a test function that avoids the band stays at a positive distance from it. -/
private theorem exists_pos_le_of_tsupport_subset (ht : 0 ≤ t) (φ : 𝓢(ℝ, ℂ))
    (hφ : tsupport φ ⊆ (closedBall 0 (t / (2 * π)))ᶜ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ : ℝ, φ ξ ≠ 0 → t + 2 * π * δ ≤ 2 * π * |ξ| := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℝ) (t / (2 * π))).exists_thickening_subset_open
    (isClosed_tsupport φ).isOpen_compl (subset_compl_comm.1 hφ)
  rw [thickening_closedBall hδ (by positivity)] at hsub
  refine ⟨δ, hδ, fun ξ hξ ↦ ?_⟩
  have h : ξ ∉ ball (0 : ℝ) (δ + t / (2 * π)) := fun h ↦ hsub h (subset_tsupport φ hξ)
  rw [mem_ball_zero_iff, not_lt, Real.norm_eq_abs] at h
  have h' := mul_le_mul_of_nonneg_left h Real.two_pi_pos.le
  rwa [mul_add, mul_div_cancel₀ _ Real.two_pi_pos.ne', add_comm] at h'

/-- The sinc regularizations of a bounded entire function of type at most `t` are integrable on the
real line and belong to `PW_{t+2r}^2`. -/
private theorem integrable_and_mem_paleyWienerLp_entireSincRegularization {f : ℂ → ℂ} {M r : ℝ}
    (ht : 0 ≤ t) (hexp : IsExpTypeLE t f) (hf : Differentiable ℂ f) (hM : ∀ x : ℝ, ‖f x‖ ≤ M)
    (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ TauCeti.entireSincRegularization r f x) ∧
      TauCeti.entireSincRegularization r f ∈ paleyWienerLp (t + 2 * r) 2 := by
  set F : ℂ → ℂ := TauCeti.entireSincRegularization r f
  have hF : Differentiable ℂ F := TauCeti.differentiable_entireSincRegularization hf _
  have hbd (x y : ℝ) := TauCeti.norm_entireSincRegularization_le_of_horizontal_bound
    (F := f) (a := t) (C := M) hr (fun x y ↦ by
      simpa using hexp.norm_le_mul_exp_abs_im hf hM (x + y * I)) x y
  have hcont : Continuous fun x : ℝ ↦ F x := hF.continuous.comp continuous_ofReal
  have hbdr (x : ℝ) : ‖F x‖ ≤ M * (1 + r⁻¹ ^ 2) * (1 + x ^ 2)⁻¹ := by
    simpa [F] using hbd x 0
  have hint : Integrable fun x : ℝ ↦ F x :=
    (integrable_inv_one_add_sq.const_mul _).mono' hcont.aestronglyMeasurable (.of_forall hbdr)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hL2 : MemLp (fun x : ℝ ↦ F x) 2 := by
    refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 ?_
    refine (hint.norm.const_mul (M * (1 + r⁻¹ ^ 2))).mono'
      (hcont.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), sq]
    refine mul_le_mul_of_nonneg_right ((hbdr x).trans ?_) (norm_nonneg _)
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by nlinarith))
  refine ⟨hint, mem_paleyWienerLp_of_norm_le_im (by positivity) hF
    (C := M * (1 + r⁻¹ ^ 2)) (fun z ↦ ?_) hL2⟩
  have h := hbd z.re z.im
  rw [re_add_im] at h
  exact h.trans (mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (by nlinarith)))

/-- The orthogonality holds for every sinc regularization of small enough parameter. -/
private theorem integral_fourier_smul_entireSincRegularization_eq_zero {f : ℂ → ℂ} {M r : ℝ}
    (ht : 0 ≤ t) (hexp : IsExpTypeLE t f) (hf : Differentiable ℂ f) (hM : ∀ x : ℝ, ‖f x‖ ≤ M)
    (hr : 0 < r) (φ : 𝓢(ℝ, ℂ)) (hfar : ∀ ξ : ℝ, φ ξ ≠ 0 → t + 2 * r < 2 * π * |ξ|) :
    ∫ x : ℝ, (𝓕 φ : 𝓢(ℝ, ℂ)) x • TauCeti.entireSincRegularization r f x = 0 := by
  obtain ⟨hint, hPW⟩ :=
    integrable_and_mem_paleyWienerLp_entireSincRegularization ht hexp hf hM hr
  have h1 := ae_fourier_eq_zero_of_mem_paleyWienerLp_two hPW
  have h2 := hint.coeFn_fourier_toLp hPW.2.2
  have h3 : ∫ x : ℝ, (𝓕 φ : 𝓢(ℝ, ℂ)) x • TauCeti.entireSincRegularization r f x
      = ∫ ξ : ℝ, φ ξ • 𝓕 (fun x : ℝ ↦ TauCeti.entireSincRegularization r f x) ξ := by
    rw [SchwartzMap.fourier_coe]
    exact VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner φ.integrable hint |>.trans
        (by rw [flip_innerₗ]; rfl)
  rw [h3]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h1, h2] with ξ hξ1 hξ2
  by_cases hξ : φ ξ = 0
  · simp [hξ]
  · rw [← hξ2, hξ1 (hfar ξ hξ), smul_zero, Pi.zero_apply]

/-- The pairings with the sinc regularizations of `f` tend to the pairing with `f`. -/
private theorem tendsto_integral_fourier_smul_entireSincRegularization {f : ℂ → ℂ} {M : ℝ}
    (hf : Differentiable ℂ f) (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (φ : 𝓢(ℝ, ℂ)) {r : ℕ → ℝ}
    (hr0 : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x : ℝ, (𝓕 φ : 𝓢(ℝ, ℂ)) x • TauCeti.entireSincRegularization (r n) f x)
      atTop (𝓝 (∫ x : ℝ, (𝓕 φ : 𝓢(ℝ, ℂ)) x • f x)) := by
  have hcont (n : ℕ) : Continuous fun x : ℝ ↦ TauCeti.entireSincRegularization (r n) f x :=
    (TauCeti.differentiable_entireSincRegularization hf _).continuous.comp continuous_ofReal
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖(𝓕 φ : 𝓢(ℝ, ℂ)) x‖ * M)
    (fun n ↦ ((𝓕 φ : 𝓢(ℝ, ℂ)).continuous.smul (hcont n)).aestronglyMeasurable)
    ((𝓕 φ : 𝓢(ℝ, ℂ)).integrable.norm.mul_const M) (fun n ↦ .of_forall fun x ↦ ?_)
    (.of_forall fun x ↦ ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((TauCeti.norm_entireSincRegularization_ofReal_le _ _ _).trans (hM x)) (norm_nonneg _)
  · have hc : Continuous fun s : ℝ ↦ TauCeti.entireSincRegularization s f x := by
      simp only [TauCeti.entireSincRegularization_def]
      exact ((continuous_const.mul
        ((TauCeti.differentiable_paleyWienerFunction 1 1).continuous.comp
          (continuous_ofReal.mul continuous_const))).pow 2).mul continuous_const
    have h := (hc.tendsto 0).comp hr0
    rw [TauCeti.entireSincRegularization_scale_zero] at h
    exact h.const_smul _

/-- A bounded entire function of exponential type at most `t` is orthogonal on the real line to
the Fourier transform of every Schwartz function whose support is disjoint from the band
`|ξ| ≤ t / (2π)`. -/
theorem IsExpTypeLE.integral_fourier_smul_eq_zero {f : ℂ → ℂ} (hexp : IsExpTypeLE t f)
    (hf : Differentiable ℂ f) (hb : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M)
    (φ : 𝓢(ℝ, ℂ)) (hφ : tsupport φ ⊆ (closedBall 0 (t / (2 * π)))ᶜ) :
    ∫ x : ℝ, (𝓕 φ : 𝓢(ℝ, ℂ)) x • f x = 0 := by
  rcases lt_or_ge t 0 with ht | ht
  · simp [hexp.eq_zero_of_neg hf ht]
  obtain ⟨M, hM⟩ := hb
  obtain ⟨δ, hδ, hfar⟩ := exists_pos_le_of_tsupport_subset ht φ hφ
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hzero : ∀ᶠ n in atTop,
      ∫ x : ℝ, (𝓕 φ : 𝓢(ℝ, ℂ)) x • TauCeti.entireSincRegularization (r n) f x = 0 := by
    filter_upwards [hr0.eventually_lt_const (show 0 < π * δ by positivity)] with n hn
    refine integral_fourier_smul_entireSincRegularization_eq_zero ht hexp hf hM
      (by positivity) φ fun ξ hξ ↦ ?_
    have := hfar ξ hξ
    nlinarith
  exact tendsto_nhds_unique (tendsto_integral_fourier_smul_entireSincRegularization hf hM φ hr0)
    (tendsto_const_nhds.congr' (hzero.mono fun n hn ↦ hn.symm))

/-- **The spectrum of a function of `PW_t^p`.** The Fourier transform of the tempered distribution
defined by the restriction to `ℝ` of `f ∈ PW_t^p` vanishes outside the closed ball of radius
`t / (2π)`. -/
theorem isVanishingOn_fourier_of_mem_paleyWienerLp [Fact (1 ≤ p)] {f : ℂ → ℂ}
    (hf : f ∈ paleyWienerLp t p) :
    IsVanishingOn (𝓕 (hf.2.2.toLp (fun x : ℝ ↦ f x) : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ))
      (closedBall 0 (t / (2 * π)))ᶜ := by
  intro φ hφ
  have hb := (mem_paleyWienerLp_top_iff.1
    (paleyWienerLp_le_top t p hf)).2.2
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    ← hf.2.1.integral_fourier_smul_eq_zero hf.1 hb φ hφ]
  refine integral_congr_ae ?_
  filter_upwards [hf.2.2.coeFn_toLp] with x hx
  rw [hx]

/-! ## The entire function of a compactly supported symbol -/

/-- `∫ χ(ξ) e^{2πizξ} dξ`, the entire extension of the inverse Fourier transform of `χ`. -/
private def bandKernel (χ : ℝ → ℂ) (z : ℂ) : ℂ := ∫ ξ : ℝ, χ ξ * exp (2 * π * I * z * ξ)

section bandKernel

variable {χ : ℝ → ℂ} {b : ℝ}

private theorem norm_bandKernel_le (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ closedBall 0 b) (z : ℂ) :
    ‖bandKernel χ z‖ ≤ (∫ ξ, ‖χ ξ‖) * Real.exp (2 * π * b * |z.im|) := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((hχ.integrable_of_hasCompactSupport hc).norm.mul_const _) (.of_forall fun ξ ↦ ?_)
  by_cases hξ : χ ξ = 0
  · simp [hξ]
  have hξb : |ξ| ≤ b := by simpa using hs (subset_tsupport χ hξ)
  rw [norm_mul, norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have h : (2 * π * I * z * ξ).re = 2 * π * (-(z.im * ξ)) := by
    simp [mul_re, mul_im]
    ring
  rw [h, mul_assoc (2 * π)]
  refine mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ?_) Real.two_pi_pos.le
  rw [abs_mul, mul_comm b]
  exact mul_le_mul_of_nonneg_left hξb (abs_nonneg _)

private theorem hasDerivAt_exp_band (z : ℂ) (ξ : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ exp (2 * π * I * z * ξ))
      (exp (2 * π * I * z * ξ) * (2 * π * I * z)) ξ := by
  simpa using (((hasDerivAt_id ξ).ofReal_comp).const_mul (2 * π * I * z)).cexp

private theorem bandKernel_deriv (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (z : ℂ) :
    bandKernel (deriv χ) z = -(2 * π * I * z) * bandKernel χ z := by
  have he : Continuous fun ξ : ℝ ↦ exp (2 * π * I * z * ξ) := by fun_prop
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := χ) (u' := deriv χ) (v := fun ξ : ℝ ↦ exp (2 * π * I * z * ξ))
    (v' := fun ξ : ℝ ↦ exp (2 * π * I * z * ξ) * (2 * π * I * z))
    (fun ξ _ ↦ (hχ.differentiable one_ne_zero ξ).hasDerivAt)
    (fun ξ _ ↦ hasDerivAt_exp_band z ξ)
    ((hχ.continuous.mul (he.mul continuous_const)).integrable_of_hasCompactSupport hc.mul_right)
    (((hχ.continuous_deriv le_rfl).mul he).integrable_of_hasCompactSupport hc.deriv.mul_right)
    ((hχ.continuous.mul he).integrable_of_hasCompactSupport hc.mul_right)
  simp only [← mul_assoc, integral_mul_const] at h
  unfold bandKernel
  linear_combination h

/-- Quadratic decay of the kernel in horizontal strips. -/
private theorem exists_norm_bandKernel_le (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ closedBall 0 b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
      ‖bandKernel χ z‖ ≤ C * Real.exp (2 * π * b * |z.im|) * (1 + z.re ^ 2)⁻¹ := by
  have h1 : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 hχ).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv χ)) := (contDiff_infty_iff_deriv.1 h1).2
  refine ⟨(∫ ξ, ‖χ ξ‖) + ∫ ξ, ‖deriv (deriv χ) ξ‖, by positivity, fun z ↦ ?_⟩
  have h0 := norm_bandKernel_le hχ.continuous hc hs z
  have h := norm_bandKernel_le h2.continuous hc.deriv.deriv
    (((tsupport_deriv_subset).trans tsupport_deriv_subset).trans hs) z
  rw [bandKernel_deriv (h1.of_le (by exact_mod_cast le_top)) hc.deriv,
    bandKernel_deriv (hχ.of_le (by exact_mod_cast le_top)) hc] at h
  have h2π : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  have hn : ‖z‖ ^ 2 * ‖bandKernel χ z‖ ≤
      ‖-(2 * π * I * z) * (-(2 * π * I * z) * bandKernel χ z)‖ := by
    have : ‖-(2 * π * I * z)‖ = 2 * π * ‖z‖ := by
      simp [abs_of_pos Real.pi_pos]
    rw [norm_mul, norm_mul, this, ← mul_assoc, ← sq]
    gcongr
    exact le_mul_of_one_le_left (norm_nonneg _) h2π
  have hre : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm z) 2
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), add_mul]
  calc ‖bandKernel χ z‖ * (1 + z.re ^ 2)
      = ‖bandKernel χ z‖ + z.re ^ 2 * ‖bandKernel χ z‖ := by ring
    _ ≤ ‖bandKernel χ z‖ + ‖z‖ ^ 2 * ‖bandKernel χ z‖ := by gcongr
    _ ≤ _ := add_le_add h0 (hn.trans h)

private theorem hasDerivAt_bandKernel (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ closedBall 0 b) (z : ℂ) :
    HasDerivAt (bandKernel χ) (bandKernel (fun ξ ↦ 2 * π * I * ξ * χ ξ) z) z := by
  let χ' : ℝ → ℂ := fun ξ ↦ 2 * π * I * ξ * χ ξ
  have hχ' : Continuous χ' := by fun_prop
  have hc' : HasCompactSupport χ' := hc.mul_left
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun w (ξ : ℝ) ↦ χ ξ * exp (2 * π * I * w * ξ))
    (F' := fun w (ξ : ℝ) ↦ χ' ξ * exp (2 * π * I * w * ξ))
    (bound := fun ξ ↦ ‖χ' ξ‖ * Real.exp (2 * π * b * (|z.im| + 1)))
    (ball_mem_nhds z one_pos)
    (.of_forall fun w ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    ((by fun_prop : Continuous _).integrable_of_hasCompactSupport hc.mul_right)
    (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun ξ w hw ↦ ?_)
    ((hχ'.integrable_of_hasCompactSupport hc').norm.mul_const _)
    (.of_forall fun ξ w _ ↦ ?_)).2
  · by_cases hξ : χ ξ = 0
    · simp [χ', hξ]
    have hξb : |ξ| ≤ b := by simpa using hs (subset_tsupport χ hξ)
    have hb0 : 0 ≤ b := (abs_nonneg _).trans hξb
    rw [norm_mul, norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h : (2 * π * I * w * ξ).re = 2 * π * (-(w.im * ξ)) := by
      simp [mul_re, mul_im]
      ring
    have hw' : |w.im| ≤ |z.im| + 1 := by
      have h1 := abs_im_le_norm (w - z)
      rw [mem_ball, dist_eq_norm] at hw
      rw [sub_im] at h1
      linarith [abs_sub_abs_le_abs_sub w.im z.im]
    rw [h, mul_assoc (2 * π)]
    refine mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ?_) Real.two_pi_pos.le
    rw [abs_mul, mul_comm b]
    exact mul_le_mul hw' hξb (abs_nonneg _) (by positivity)
  · have h := (((hasDerivAt_id w).const_mul (2 * π * I)).mul_const (ξ : ℂ)).cexp.const_mul (χ ξ)
    simp only [id_eq, mul_one] at h
    exact h.congr_deriv (by simp only [χ']; ring)

end bandKernel

/-! ## Convolution with the decaying kernel -/

private theorem memLp_inv_one_add_sq (q : ℝ≥0∞) (hq : 1 ≤ q) :
    MemLp (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) q := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) volume :=
    (by fun_prop : Measurable fun x : ℝ ↦ (1 + x ^ 2)⁻¹).aestronglyMeasurable
  have h1 (x : ℝ) : ‖(1 + x ^ 2)⁻¹‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith)
  rcases eq_or_ne q ∞ with rfl | hqt
  · exact memLp_top_of_bound hm 1 (.of_forall h1)
  have hq1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqt hq
  refine (integrable_norm_rpow_iff hm (zero_lt_one.trans_le hq).ne' hqt).1 ?_
  refine integrable_inv_one_add_sq.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (h1 x) zero_le_one hq1).trans_eq ?_
  rw [Real.rpow_one, Real.norm_of_nonneg (by positivity)]

private theorem exists_integral_norm_mul_inv_one_add_sq_le [Fact (1 ≤ p)] {g : ℝ → ℂ}
    (hg : MemLp g p) :
    ∃ A : ℝ, ∀ a : ℝ, Integrable (fun x ↦ ‖g x‖ * (1 + (a - x) ^ 2)⁻¹) ∧
      ∫ x, ‖g x‖ * (1 + (a - x) ^ 2)⁻¹ ≤ A := by
  have hp : 1 ≤ p := Fact.out
  have : ENNReal.HolderConjugate p (ENNReal.conjExponent p) := .conjExponent hp
  have hq : 1 ≤ ENNReal.conjExponent p := ENNReal.HolderConjugate.one_le _ p
  have hk := memLp_inv_one_add_sq _ hq
  refine ⟨(eLpNorm (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (ENNReal.conjExponent p) volume *
    eLpNorm g p volume).toReal, fun a ↦ ?_⟩
  have hm := Measure.measurePreserving_sub_left (volume : Measure ℝ) a
  have hka := hk.comp_measurePreserving hm
  have hint : Integrable ((fun x : ℝ ↦ (1 + (a - x) ^ 2)⁻¹) • fun x ↦ ‖g x‖) :=
    memLp_one_iff_integrable.1 (hka.smul hg.norm)
  have heq : (fun x ↦ ‖g x‖ * (1 + (a - x) ^ 2)⁻¹)
      = (fun x : ℝ ↦ (1 + (a - x) ^ 2)⁻¹) • fun x ↦ ‖g x‖ := by
    funext x
    simp [mul_comm]
  refine ⟨heq ▸ hint, ?_⟩
  have h := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.conjExponent p) (q := p) (r := 1)
    hka.aestronglyMeasurable hg.norm.aestronglyMeasurable
  rw [eLpNorm_comp_measurePreserving hk.aestronglyMeasurable hm,
    eLpNorm_norm] at h
  swap
  · exact hg.aestronglyMeasurable
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hk.eLpNorm_ne_top hg.eLpNorm_ne_top) h
  refine le_trans (le_of_eq ?_) h'
  have hm' : AEStronglyMeasurable
      (((fun x : ℝ ↦ (1 + x ^ 2)⁻¹) ∘ fun t ↦ a - t) • fun x ↦ ‖g x‖) volume :=
    hint.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm, ← integral_norm_eq_lintegral_eNorm hm']
  on_goal 2 => exact hm'
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hk0 : (0 : ℝ) ≤ (1 + (a - x) ^ 2)⁻¹ := by positivity
  simp only [Pi.smul_apply', Function.comp_apply, smul_eq_mul, norm_mul, norm_norm,
    Real.norm_of_nonneg hk0, mul_comm]

/-! ## The converse -/

/-- A smooth cutoff with support in `[-b, b]`, equal to one on the ball of radius `(R + b) / 2`. -/
private theorem exists_bandCutoff {R b : ℝ} (hR : 0 ≤ R) (hRb : R < b) :
    ∃ χ : ℝ → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ closedBall 0 b ∧
      ∀ ξ ∈ ball (0 : ℝ) ((R + b) / 2), χ ξ = 1 := by
  let β : ContDiffBump (0 : ℝ) := ⟨(R + b) / 2, b, by linarith, by linarith⟩
  refine ⟨fun ξ ↦ (β ξ : ℂ), ofRealCLM.contDiff.comp β.contDiff,
    β.hasCompactSupport.comp_left ofReal_zero, ?_, fun ξ hξ ↦ ?_⟩
  · refine (tsupport_comp_subset ofReal_zero β).trans ?_
    rw [β.tsupport_eq]
  · simp [β.one_of_mem_closedBall (ball_subset_closedBall hξ)]

/-- The Fourier transform of `χ · 𝓕⁻ Φ` is the convolution of `Φ` with the kernel of `χ`. -/
private theorem fourier_smulLeftCLM_fourierInv_apply {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (Φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (𝓕 (SchwartzMap.smulLeftCLM ℂ χ (𝓕⁻ Φ)) : 𝓢(ℝ, ℂ)) x
      = ∫ y : ℝ, Φ y * bandKernel χ (y - x) := by
  have htg : χ.HasTemperateGrowth := hc.hasTemperateGrowth hχ
  have hχi : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hc
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  have h1 (ξ : ℝ) : cexp (↑(-2 * π * ξ * x) * I) • SchwartzMap.smulLeftCLM ℂ χ (𝓕⁻ Φ) ξ
      = ∫ y : ℝ, (χ ξ * Φ y) * cexp (2 * π * I * (y - x) * ξ) := by
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have he : cexp (2 * π * I * (y - x) * ξ)
        = cexp (↑(-2 * π * ξ * x) * I) * cexp (↑(2 * π * inner ℝ y ξ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    simp only [he, smul_eq_mul]
    ring
  simp_rw [h1]
  rw [integral_integral_swap]
  · refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [bandKernel]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ξ ↦ by ring)
  · have hΦc : Continuous Φ := Φ.continuous
    refine (hχi.norm.mul_prod (Φ.integrable (μ := volume)).norm).mono'
      ((hχ.continuous.comp continuous_fst).mul (hΦc.comp continuous_snd) |>.mul
        (by fun_prop)).aestronglyMeasurable (.of_forall fun q ↦ ?_)
    have : ‖cexp (2 * π * I * ((q.2 : ℂ) - x) * q.1)‖ = 1 := by
      rw [norm_exp]
      simp [mul_re, mul_im]
    rw [Function.uncurry_apply_pair, norm_mul, this, mul_one, norm_mul]

/-- The convolution of `g` with the kernel of `χ`, an entire function when `g ∈ L^p`. -/
private def bandConv (g χ : ℝ → ℂ) (z : ℂ) : ℂ := ∫ x : ℝ, g x * bandKernel χ (z - x)

section bandConv

variable {g χ : ℝ → ℂ} {b : ℝ}

/-- The integrand of the convolution is dominated by the decay of the kernel. -/
private theorem norm_mul_bandKernel_sub_le {C : ℝ}
    (hC : ∀ z : ℂ, ‖bandKernel χ z‖ ≤ C * Real.exp (2 * π * b * |z.im|) * (1 + z.re ^ 2)⁻¹)
    (z : ℂ) (x : ℝ) : ‖g x * bandKernel χ (z - x)‖
      ≤ C * Real.exp (2 * π * b * |z.im|) * (‖g x‖ * (1 + (z.re - x) ^ 2)⁻¹) := by
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (hC (z - x)) (norm_nonneg _)).trans_eq ?_
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
  ring

variable [Fact (1 ≤ p)] (hg : MemLp g p) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
  (hs : tsupport χ ⊆ closedBall 0 b)
include hg hχ hc hs

private theorem integrable_mul_bandKernel_sub (z : ℂ) :
    Integrable fun x : ℝ ↦ g x * bandKernel χ (z - x) := by
  obtain ⟨C, -, hC⟩ := exists_norm_bandKernel_le hχ hc hs
  obtain ⟨A, hA⟩ := exists_integral_norm_mul_inv_one_add_sq_le hg
  have hK : Continuous (bandKernel χ) := continuous_iff_continuousAt.2 fun w ↦
    (hasDerivAt_bandKernel hχ.continuous hc hs w).continuousAt
  exact ((hA z.re).1.const_mul _).mono'
    (hg.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable)
    (.of_forall (norm_mul_bandKernel_sub_le hC z))

private theorem exists_norm_bandConv_le :
    ∃ C : ℝ, ∀ z, ‖bandConv g χ z‖ ≤ C * Real.exp (2 * π * b * |z.im|) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_bandKernel_le hχ hc hs
  obtain ⟨A, hA⟩ := exists_integral_norm_mul_inv_one_add_sq_le hg
  refine ⟨C * A, fun z ↦ ?_⟩
  refine (norm_integral_le_of_norm_le ((hA z.re).1.const_mul _)
    (.of_forall (norm_mul_bandKernel_sub_le hC z))).trans ?_
  rw [integral_const_mul, mul_right_comm]
  gcongr
  exact (hA z.re).2

/-- The convolution is entire: differentiation under the integral sign. -/
private theorem differentiable_bandConv : Differentiable ℂ (bandConv g χ) := by
  intro z₀
  have hχ' : ContDiff ℝ ∞ fun ξ : ℝ ↦ 2 * π * I * ξ * χ ξ :=
    (contDiff_const.mul ofRealCLM.contDiff).mul hχ
  have hs' : tsupport (fun ξ : ℝ ↦ 2 * π * I * ξ * χ ξ) ⊆ closedBall 0 b :=
    (tsupport_mul_subset_right).trans hs
  obtain ⟨D, hD0, hD⟩ := exists_norm_bandKernel_le hχ' (hc.mul_left) hs'
  obtain ⟨A, hA⟩ := exists_integral_norm_mul_inv_one_add_sq_le hg
  let Ψ' : ℂ → ℂ := bandKernel fun ξ : ℝ ↦ 2 * π * I * ξ * χ ξ
  have hΨ'c : Continuous Ψ' := continuous_iff_continuousAt.2 fun z ↦
    (hasDerivAt_bandKernel hχ'.continuous hc.mul_left hs' z).continuousAt
  have hb0 (z : ℂ) (x : ℝ) (hz : z ∈ ball z₀ 1) : ‖g x * Ψ' (z - x)‖
      ≤ 3 * D * Real.exp (2 * π * |b| * (|z₀.im| + 1)) * (‖g x‖ * (1 + (z₀.re - x) ^ 2)⁻¹) := by
    have hz' : ‖z - z₀‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hz
    have him : |z.im| ≤ |z₀.im| + 1 := by
      have h1 := abs_im_le_norm (z - z₀)
      rw [sub_im] at h1
      linarith [abs_sub_abs_le_abs_sub z.im z₀.im]
    have hre : (1 + (z.re - x) ^ 2)⁻¹ ≤ 3 * (1 + (z₀.re - x) ^ 2)⁻¹ := by
      have h1 := abs_re_le_norm (z - z₀)
      rw [sub_re] at h1
      have h2 := abs_le.1 (h1.trans hz'.le)
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (z₀.re - x + 2 * (z.re - z₀.re)), sq_nonneg (z.re - z₀.re)]
    have hexp : Real.exp (2 * π * b * |z.im|) ≤ Real.exp (2 * π * |b| * (|z₀.im| + 1)) := by
      refine Real.exp_le_exp.2 (mul_le_mul ?_ him (abs_nonneg _) (by positivity))
      exact mul_le_mul_of_nonneg_left (le_abs_self b) Real.two_pi_pos.le
    rw [norm_mul]
    have h := hD (z - x)
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero] at h
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hexp hD0) hre (by positivity) (by positivity)))
      (norm_nonneg _)).trans_eq ?_
    ring
  have hGm (z : ℂ) := (integrable_mul_bandKernel_sub hg hχ hc hs z).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z (x : ℝ) ↦ g x * bandKernel χ (z - x))
    (F' := fun z (x : ℝ) ↦ g x * Ψ' (z - x))
    (bound := fun x ↦ 3 * D * Real.exp (2 * π * |b| * (|z₀.im| + 1)) *
      (‖g x‖ * (1 + (z₀.re - x) ^ 2)⁻¹))
    (ball_mem_nhds z₀ one_pos) (.of_forall hGm) (integrable_mul_bandKernel_sub hg hχ hc hs z₀)
    (hg.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable)
    (.of_forall fun x z hz ↦ hb0 z x hz) ((hA z₀.re).1.const_mul _)
    (.of_forall fun x z _ ↦ ?_)).2.differentiableAt
  have h1 := (hasDerivAt_bandKernel hχ.continuous hc hs (z - x)).comp z
    ((hasDerivAt_id z).sub_const (x : ℂ))
  rw [mul_one] at h1
  exact h1.const_mul (g x)

/-- The double integral of `g(x) ψ(y) K(y - x)` converges absolutely. -/
private theorem integrable_prod_mul_bandKernel_sub {ψ : ℝ → ℂ} (hψ : Continuous ψ)
    (hψi : Integrable ψ) :
    Integrable (Function.uncurry fun x y : ℝ ↦ g x * (ψ y * bandKernel χ (y - x)))
      (volume.prod volume) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_bandKernel_le hχ hc hs
  obtain ⟨A, hA⟩ := exists_integral_norm_mul_inv_one_add_sq_le hg
  have hK : Continuous (bandKernel χ) := continuous_iff_continuousAt.2 fun w ↦
    (hasDerivAt_bandKernel hχ.continuous hc hs w).continuousAt
  have hm : AEStronglyMeasurable (Function.uncurry fun x y : ℝ ↦
      g x * (ψ y * bandKernel χ (y - x))) (volume.prod volume) := by
    refine hg.aestronglyMeasurable.comp_fst.mul (Continuous.aestronglyMeasurable ?_)
    exact (hψ.comp continuous_snd).mul (hK.comp (by fun_prop))
  have hle' (x y : ℝ) : ‖g x * (ψ y * bandKernel χ (y - x))‖
      ≤ C * ‖ψ y‖ * (‖g x‖ * (1 + (y - x) ^ 2)⁻¹) := by
    have h1 := mul_le_mul_of_nonneg_left
      (norm_mul_bandKernel_sub_le (g := g) hC y x) (norm_nonneg (ψ y))
    simp only [ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one, ofReal_re] at h1
    rw [mul_left_comm, norm_mul]
    exact h1.trans_eq (by ring)
  refine (integrable_prod_iff' hm).2 ⟨.of_forall fun y ↦ ?_, ?_⟩
  · refine ((hA y).1.const_mul _).mono' (hg.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable ?_)) (.of_forall fun x ↦ hle' x y)
    -- Unfold the uncurried function at the fixed `y`.
    change Continuous fun x : ℝ ↦ ψ y * bandKernel χ ((y : ℂ) - (x : ℂ))
    exact continuous_const.mul (hK.comp (continuous_const.sub continuous_ofReal))
  · refine (hψi.norm.const_mul (C * A)).mono'
      hm.norm.prod_swap.integral_prod_right' (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      ((hA y).1.const_mul _) (.of_forall fun x ↦ hle' x y)).trans ?_
    rw [integral_const_mul, mul_right_comm]
    gcongr
    exact (hA y).2

omit hg in
/-- Spectrum in the band means that `g` annihilates `Φ - 𝓕(χ · 𝓕⁻ Φ)` for every Schwartz `Φ`,
and Fubini turns the second term into the pairing of `Φ` with the convolution. -/
private theorem integral_mul_eq_integral_mul_bandConv {R : ℝ} (g : Lp ℂ p volume)
    (h : IsVanishingOn (𝓕 (g : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) (closedBall 0 R)ᶜ) {r : ℝ} (hr : R < r)
    (hχ1 : ∀ ξ ∈ ball (0 : ℝ) r, χ ξ = 1) (Φ : 𝓢(ℝ, ℂ)) (hΦc : HasCompactSupport Φ) :
    ∫ y : ℝ, Φ y * g y = ∫ y : ℝ, Φ y * bandConv g χ y := by
  have hg := Lp.memLp g
  let ν : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ χ (𝓕⁻ Φ)
  have htg : χ.HasTemperateGrowth := hc.hasTemperateGrowth hχ
  -- `𝓕⁻ Φ - ν` vanishes near the band.
  have hsupp : tsupport (𝓕⁻ Φ - ν : 𝓢(ℝ, ℂ)) ⊆ (closedBall 0 R)ᶜ := by
    have h1 : Function.support (𝓕⁻ Φ - ν : 𝓢(ℝ, ℂ)) ⊆ (ball 0 r)ᶜ := by
      intro ξ hξ hball
      apply hξ
      simp [ν, SchwartzMap.smulLeftCLM_apply_apply htg, hχ1 ξ hball]
    refine (closure_minimal h1 isOpen_ball.isClosed_compl).trans (compl_subset_compl.2 ?_)
    exact closedBall_subset_ball hr
  have hvan := h _ hsupp
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    FourierTransform.fourier_sub, FourierTransform.fourier_fourierInv_eq] at hvan
  have h𝓕ν (x : ℝ) : (𝓕 ν : 𝓢(ℝ, ℂ)) x = ∫ y : ℝ, Φ y * bandKernel χ (y - x) :=
    fourier_smulLeftCLM_fourierInv_apply hχ hc Φ x
  have hprod := integrable_prod_mul_bandKernel_sub hg hχ hc hs Φ.continuous Φ.integrable
  have hswap : ∫ x : ℝ, (𝓕 ν : 𝓢(ℝ, ℂ)) x • g x = ∫ y : ℝ, Φ y * bandConv g χ y := by
    simp_rw [h𝓕ν, smul_eq_mul, ← integral_mul_const]
    simp_rw [mul_comm _ (g _)]
    rw [integral_integral_swap hprod]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [bandConv]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have hi1 : Integrable fun y ↦ Φ y * g y := by
    simpa [smul_eq_mul] using
      (hg.locallyIntegrable Fact.out).integrable_smul_left_of_hasCompactSupport Φ.continuous hΦc
  have hi3 : Integrable fun x : ℝ ↦ (𝓕 ν : 𝓢(ℝ, ℂ)) x • g x := by
    refine hprod.integral_prod_left.congr (.of_forall fun x ↦ ?_)
    simp only [Function.uncurry_apply_pair, h𝓕ν, smul_eq_mul]
    rw [integral_const_mul, mul_comm]
  have hsplit : ∫ x : ℝ, (Φ - 𝓕 ν : 𝓢(ℝ, ℂ)) x • g x
      = (∫ y : ℝ, Φ y * g y) - ∫ x : ℝ, (𝓕 ν : 𝓢(ℝ, ℂ)) x • g x := by
    rw [← integral_sub hi1 hi3]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [sub_apply, smul_eq_mul]
    exact sub_mul _ _ _
  rw [hsplit, hswap] at hvan
  exact sub_eq_zero.1 hvan

end bandConv

/-- The convolution reproduces a function whose spectrum is in the band, by testing against smooth
compactly supported functions. -/
private theorem ae_eq_bandConv [Fact (1 ≤ p)] {χ : ℝ → ℂ} {R r b : ℝ} (g : Lp ℂ p volume)
    (h : IsVanishingOn (𝓕 (g : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) (closedBall 0 R)ᶜ) (hr : R < r)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ closedBall 0 b)
    (hχ1 : ∀ ξ ∈ ball (0 : ℝ) r, χ ξ = 1) :
    (g : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ bandConv g χ x := by
  have hg := Lp.memLp g
  have hGr : Continuous fun y : ℝ ↦ bandConv g χ y :=
    (differentiable_bandConv hg hχ hc hs).continuous.comp continuous_ofReal
  have hgloc : LocallyIntegrable (g : ℝ → ℂ) volume := hg.locallyIntegrable Fact.out
  suffices hae : ∀ᵐ y : ℝ, g y - bandConv g χ y = 0 by
    filter_upwards [hae] with y hy using sub_eq_zero.1 hy
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hgloc.sub hGr.locallyIntegrable)
    fun φ hφ hφc ↦ ?_
  have hΦc : HasCompactSupport fun y ↦ (φ y : ℂ) := hφc.comp_left ofReal_zero
  have hΦs : ContDiff ℝ ∞ fun y ↦ (φ y : ℂ) := ofRealCLM.contDiff.comp hφ
  have heq : ∫ y : ℝ, (φ y : ℂ) * g y = ∫ y : ℝ, (φ y : ℂ) * bandConv g χ y :=
    integral_mul_eq_integral_mul_bandConv hχ hc hs g h hr hχ1 (hΦc.toSchwartzMap hΦs) hΦc
  have hi1 : Integrable fun y ↦ (φ y : ℂ) * g y := by
    simpa [smul_eq_mul] using hgloc.integrable_smul_left_of_hasCompactSupport hΦs.continuous hΦc
  have hi2 : Integrable fun y : ℝ ↦ (φ y : ℂ) * bandConv g χ y :=
    (hΦs.continuous.mul hGr).integrable_of_hasCompactSupport hΦc.mul_right
  rw [← sub_eq_zero, ← integral_sub hi1 hi2] at heq
  rw [← heq]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [real_smul, mul_sub]

/-- A function of `L^p` with spectrum in the band is almost everywhere equal to an entire function
of type at most `t + ε` given by a convolution. -/
private theorem exists_differentiable_ae_eq [Fact (1 ≤ p)] (ht : 0 ≤ t) (g : Lp ℂ p volume)
    (h : IsVanishingOn (𝓕 (g : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) (closedBall 0 (t / (2 * π)))ᶜ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (g : ℝ → ℂ) =ᵐ[volume] (fun x : ℝ ↦ G x) ∧
      ∃ C : ℝ, ∀ z, ‖G z‖ ≤ C * Real.exp ((t + ε) * |z.im|) := by
  -- The cutoff: one near the band, supported in `|ξ| ≤ (t + ε) / (2π)`.
  set R : ℝ := t / (2 * π) with hR
  set b : ℝ := (t + ε) / (2 * π) with hb
  have hRb : R < b := by
    rw [hR, hb]
    gcongr
    linarith
  obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ := exists_bandCutoff (by positivity : 0 ≤ R) hRb
  have htype : 2 * π * b = t + ε := by rw [hb, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  obtain ⟨C, hC⟩ := exists_norm_bandConv_le (Lp.memLp g) hχ hχc hχs
  rw [htype] at hC
  exact ⟨bandConv g χ, differentiable_bandConv (Lp.memLp g) hχ hχc hχs,
    ae_eq_bandConv g h (by linarith : R < (R + b) / 2) hχ hχc hχs hχ1, C, hC⟩

/-- **The converse.** A function of `L^p`, `1 ≤ p ≤ ∞`, whose Fourier transform vanishes outside
the closed ball of radius `t / (2π)` is almost everywhere equal to the restriction of a function of
`PW_t^p`. -/
theorem exists_mem_paleyWienerLp_ae_eq_of_isVanishingOn [Fact (1 ≤ p)]
    (g : Lp ℂ p volume)
    (h : IsVanishingOn (𝓕 (g : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) (closedBall 0 (t / (2 * π)))ᶜ) :
    ∃ F ∈ paleyWienerLp t p, (g : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ F x := by
  rcases lt_or_ge t 0 with ht | ht
  · have hb : closedBall (0 : ℝ) (t / (2 * π)) = ∅ :=
      closedBall_eq_empty.2 (div_neg_of_neg_of_pos ht Real.two_pi_pos)
    have hz : (𝓕 (g : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) = 0 := by
      ext φ
      exact h φ (by rw [hb, compl_empty]; exact subset_univ _)
    have hz' : (g : 𝓢'(ℝ, ℂ)) = 0 := by
      have := congrArg (fun T : 𝓢'(ℝ, ℂ) ↦ (𝓕⁻ T : 𝓢'(ℝ, ℂ))) hz
      simpa using this
    have : g = 0 := by
      have hk := LinearMap.ker_eq_bot.1 (Lp.ker_toTemperedDistributionCLM_eq_bot
        (F := ℂ) (E := ℝ) (μ := (volume : Measure ℝ)) (p := p))
      exact hk (by simpa using hz')
    exact ⟨0, zero_mem _, this ▸ Lp.coeFn_zero _ _ _⟩
  obtain ⟨F, hFd, hFg, -⟩ := exists_differentiable_ae_eq ht g h one_pos
  refine ⟨F, ⟨hFd, isExpTypeLE_of_forall_lt fun t' ht' ↦ ?_, (Lp.memLp g).ae_eq hFg⟩, hFg⟩
  -- The entire functions obtained with different cutoffs agree.
  obtain ⟨G, hGd, hGg, C, hC⟩ := exists_differentiable_ae_eq ht g h (sub_pos.2 ht')
  rw [add_sub_cancel] at hC
  have hreal : (fun x : ℝ ↦ F x) = fun x : ℝ ↦ G x :=
    Measure.eq_of_ae_eq (hFg.symm.trans hGg) (hFd.continuous.comp continuous_ofReal)
      (hGd.continuous.comp continuous_ofReal)
  have hFG : F = G := by
    refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0)
      (analyticOnNhd_univ_iff_differentiable.2 hFd)
      (analyticOnNhd_univ_iff_differentiable.2 hGd) ?_
    have htends : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun x hx ↦ by simpa using hx⟩
    exact htends.frequently (Frequently.of_forall fun x ↦ congrFun hreal x)
  rw [hFG]
  exact isExpTypeLE_of_norm_le_im (ht.trans ht'.le) hC

/-- **The Paley–Wiener theorem in `L^p`.** For `g ∈ L^p(ℝ)`, `1 ≤ p ≤ ∞`, the Fourier transform of
`g` vanishes outside the closed ball of radius `t / (2π)` if and only if `g` is almost everywhere
the restriction of a function of `PW_t^p`. -/
theorem isVanishingOn_fourier_iff_exists_mem_paleyWienerLp [Fact (1 ≤ p)]
    (g : Lp ℂ p volume) :
    IsVanishingOn (𝓕 (g : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) (closedBall 0 (t / (2 * π)))ᶜ ↔
      ∃ F ∈ paleyWienerLp t p, (g : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ F x := by
  refine ⟨exists_mem_paleyWienerLp_ae_eq_of_isVanishingOn g, fun ⟨F, hF, hg⟩ ↦ ?_⟩
  have he : g = hF.2.2.toLp (fun x : ℝ ↦ F x) := Lp.ext (hg.trans hF.2.2.coeFn_toLp.symm)
  rw [he]
  exact isVanishingOn_fourier_of_mem_paleyWienerLp hF

/-- The Fourier integral of a function of `PW_t^1` vanishes at every point outside the band
`2π|ξ| ≤ t`. -/
theorem fourier_eq_zero_of_mem_paleyWienerLp_one {f : ℂ → ℂ} (hf : f ∈ paleyWienerLp t 1) {ξ : ℝ}
    (hξ : t < 2 * π * |ξ|) : 𝓕 (fun x : ℝ ↦ f x) ξ = 0 := by
  have h2 := paleyWienerLp_mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf
  have hi : Integrable fun x : ℝ ↦ f x := memLp_one_iff_integrable.1 hf.2.2
  have hae := ae_fourier_eq_zero_of_mem_paleyWienerLp_two h2
  have hc : Continuous (𝓕 fun x : ℝ ↦ f x) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hi
  have ho : IsOpen {ξ : ℝ | t < 2 * π * |ξ|} := isOpen_lt continuous_const (by fun_prop)
  have h := Measure.eqOn_open_of_ae_eq (μ := volume) (f := 𝓕 fun x : ℝ ↦ f x)
    (g := fun _ ↦ (0 : ℂ)) (U := {ξ : ℝ | t < 2 * π * |ξ|}) ?_ ho hc.continuousOn
    continuousOn_const
  · exact h hξ
  · refine (ae_restrict_iff' ho.measurableSet).2 ?_
    filter_upwards [hae, hi.coeFn_fourier_toLp h2.2.2] with x hx hx' hxt
    rw [← hx']; exact hx hxt

end AnalysisToolkit
