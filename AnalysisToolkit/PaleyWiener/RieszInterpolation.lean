/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.PaleyWiener.ExpType
import AnalysisToolkit.PaleyWiener.RieszSeries
import AnalysisToolkit.PaleyWiener.Theorem

/-!
# The interpolation formula of M. Riesz

For an entire function `f` of exponential type at most `t`, bounded on the real line,

`f' x = ∑_{n ∈ ℤ} (4 t (-1)^n / (π² (2n+1)²)) f (x + π (2n+1) / (2t))`,

and the absolute values of the weights add up to `t`.

Main results:

* `IsExpTypeLE.hasSum_riesz_interpolation`: the formula, for every `t ≥ 0`.
* `hasSum_riesz_weight`: `∑ 4 t / (π² (2n+1)²) = t`.
* `IsExpTypeLE.norm_deriv_mul_sin_sub_le`: Boas's form, `‖f' x sin θ - t f x cos θ‖ ≤ t M` for
  every real `θ`, if `t ≥ 0` and `‖f‖ ≤ M` on `ℝ`.
* `IsExpTypeLE.apply_eq_apply_of_type_zero`: a function of type `0` bounded on `ℝ` is constant.

**Provenance.** `PointEvaluation/Variation/Bernstein.lean` of MR4802989 (the same proof is in
`BandlimitedLipschitz/BernsteinInequality.lean` of MR3223467), same author, Apache-2.0. There the
type is `π`; here it is any `t ≥ 0`, by rescaling, and the case `t = 0` is added.
The Fourier series is in `AnalysisToolkit.PaleyWiener.RieszSeries`.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped ENNReal

namespace AnalysisToolkit

variable {f : ℂ → ℂ} {t : ℝ}

/-! ### Reduction of bounded functions to `PW^2` -/

/-- The entire function `sin w / w`. -/
private noncomputable def csinc : ℂ → ℂ := dslope Complex.sin 0

/-- `sin w / w` is entire. -/
private lemma differentiable_csinc : Differentiable ℂ csinc := by
  rw [← differentiableOn_univ, csinc, Complex.differentiableOn_dslope Filter.univ_mem]
  exact Complex.differentiable_sin.differentiableOn

/-- The value of `sin w / w` at `0` is `1`. -/
private lemma csinc_zero : csinc 0 = 1 := by
  rw [csinc, dslope_same, (Complex.hasDerivAt_sin 0).deriv, Complex.cos_zero]

/-- On the real line `csinc` is `Real.sinc`. -/
private lemma csinc_ofReal (y : ℝ) : csinc y = (Real.sinc y : ℂ) := by
  by_cases hy : y = 0
  · simp [hy, csinc_zero]
  · have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
    rw [csinc, dslope_of_ne _ hy', slope_def_field, Real.sinc_of_ne_zero hy]
    simp

/-- `|sin x / x| ≤ 1` for real `x`. -/
private lemma norm_csinc_ofReal_le (y : ℝ) : ‖csinc y‖ ≤ 1 := by
  rw [csinc_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sinc_le_one y

/-- `sin w / w` has exponential type at most `1`. -/
private lemma isExpTypeLE_csinc : IsExpTypeLE 1 csinc := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    differentiable_csinc.continuous.continuousOn
  refine isExpTypeLE_of_norm_le (C := max B 1) fun z ↦ ?_
  rw [one_mul]
  have he : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg z)
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · calc ‖csinc z‖ ≤ B := hB z (by simpa using hz)
      _ ≤ max B 1 * 1 := by rw [mul_one]; exact le_max_left _ _
      _ ≤ _ := by gcongr
  · have hz0 : z ≠ 0 := norm_pos_iff.mp (one_pos.trans hz)
    have hsin : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
      have h1 : ∀ w : ℂ, ‖w‖ = ‖z‖ → ‖Complex.exp w‖ ≤ Real.exp ‖z‖ := fun w hw ↦ by
        rw [Complex.norm_exp, ← hw]
        exact Real.exp_le_exp.mpr (Complex.re_le_norm w)
      rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
      have h2 := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
      have h3 := h1 (-z * Complex.I) (by simp)
      have h4 := h1 (z * Complex.I) (by simp)
      linarith
    rw [csinc, dslope_of_ne _ hz0, slope_def_field, Complex.sin_zero, sub_zero, sub_zero,
      norm_div]
    calc ‖Complex.sin z‖ / ‖z‖ ≤ ‖Complex.sin z‖ := div_le_self (norm_nonneg _) hz.le
      _ ≤ 1 * Real.exp ‖z‖ := by rw [one_mul]; exact hsin
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The approximation `f((1 - δ) z) sinc(π δ z)` of a bounded function by functions of `PW^2`. -/
private noncomputable def damp (f : ℂ → ℂ) (δ : ℝ) (z : ℂ) : ℂ :=
  f (((1 - δ : ℝ) : ℂ) * z) * csinc (((Real.pi * δ : ℝ) : ℂ) * z)

/-- The approximations `damp f δ` are entire. -/
private lemma differentiable_damp {f : ℂ → ℂ} (hf : Differentiable ℂ f) (δ : ℝ) :
    Differentiable ℂ (damp f δ) :=
  (hf.comp (differentiable_id.const_mul _)).mul
    (differentiable_csinc.comp (differentiable_id.const_mul _))

/-- The approximations `damp f δ` have type at most `π`. -/
private lemma isExpTypeLE_damp {f : ℂ → ℂ} (ht : IsExpTypeLE Real.pi f)
    {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : IsExpTypeLE Real.pi (damp f δ) := by
  have h := (ht.comp_const_mul ((1 - δ : ℝ) : ℂ)).mul
    (isExpTypeLE_csinc.comp_const_mul ((Real.pi * δ : ℝ) : ℂ))
  have hπ := Real.pi_pos
  rw [Complex.norm_of_nonneg (by linarith), Complex.norm_of_nonneg (by positivity)] at h
  exact h.mono (le_of_eq (by ring))

/-- The approximations `damp f δ` have the same bound on `ℝ` as `f`. -/
private lemma norm_damp_le {f : ℂ → ℂ} {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (δ x : ℝ) :
    ‖damp f δ x‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [damp, norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  calc _ ≤ M * 1 := mul_le_mul (hM _) (norm_csinc_ofReal_le _) (norm_nonneg _) hM0
    _ = M := mul_one M

/-- The approximations `damp f δ` of a bounded function are in `L²`. -/
private lemma memLp_damp {f : ℂ → ℂ} (hf : Differentiable ℂ f) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {δ : ℝ} (h0 : 0 < δ) :
    MemLp (fun x : ℝ ↦ damp f δ x) 2 := by
  have hπ := Real.pi_pos
  have hc : Continuous fun x : ℝ ↦ damp f δ x :=
    (differentiable_damp hf δ).continuous.comp Complex.continuous_ofReal
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have hs : Integrable fun x : ℝ ↦ 2 * M ^ 2 * (1 + (Real.pi * δ * x) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' (mul_pos hπ h0).ne').const_mul _
  refine hs.mono' (hc.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  set y : ℝ := Real.pi * δ * x with hy
  have hsinc : Real.sinc y ^ 2 * (1 + y ^ 2) ≤ 2 := by
    have h1 : Real.sinc y ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
    have h2 : (Real.sinc y * y) ^ 2 ≤ 1 := by
      by_cases hy0 : y = 0
      · simp [hy0]
      · rw [Real.sinc_of_ne_zero hy0, div_mul_cancel₀ _ hy0]
        exact Real.sin_sq_le_one y
    nlinarith
  have hn : ‖damp f δ x‖ ≤ M * |Real.sinc y| := by
    rw [damp, norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, csinc_ofReal,
      Complex.norm_real, Real.norm_eq_abs, ← hy]
    exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
  have hpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖damp f δ x‖ ^ 2 * (1 + y ^ 2) ≤ (M * |Real.sinc y|) ^ 2 * (1 + y ^ 2) := by gcongr
    _ = M ^ 2 * (Real.sinc y ^ 2 * (1 + y ^ 2)) := by rw [mul_pow, sq_abs]; ring
    _ ≤ M ^ 2 * 2 := by gcongr
    _ = 2 * M ^ 2 := by ring

/-- `damp f δ → f` pointwise as `δ → 0`. -/
private lemma tendsto_damp {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    Tendsto (fun δ ↦ damp f δ z) (𝓝 0) (𝓝 (f z)) := by
  have hc : Continuous fun δ : ℝ ↦ damp f δ z := by
    unfold damp
    have h1 := hf.continuous
    have h2 := differentiable_csinc.continuous
    fun_prop
  have h := hc.tendsto 0
  simpa [damp, csinc_zero] using h

/-- The derivatives of `damp f δ` tend to `f'` as `δ → 0`. -/
private lemma tendsto_deriv_damp {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    Tendsto (fun δ ↦ deriv (damp f δ) z) (𝓝 0) (𝓝 (deriv f z)) := by
  have hd : ∀ δ : ℝ, deriv (damp f δ) z =
      deriv f (((1 - δ : ℝ) : ℂ) * z) * ((1 - δ : ℝ) : ℂ) *
          csinc (((Real.pi * δ : ℝ) : ℂ) * z) +
        f (((1 - δ : ℝ) : ℂ) * z) *
          (deriv csinc (((Real.pi * δ : ℝ) : ℂ) * z) * ((Real.pi * δ : ℝ) : ℂ)) := by
    intro δ
    have h1 : ∀ c : ℂ, HasDerivAt (fun w : ℂ ↦ c * w) c z := fun c ↦ by
      simpa using (hasDerivAt_id z).const_mul c
    exact (((hf _).hasDerivAt.comp z (h1 _)).mul
      ((differentiable_csinc _).hasDerivAt.comp z (h1 _))).deriv
  have hc : Continuous fun δ : ℝ ↦ deriv (damp f δ) z := by
    simp_rw [hd]
    have h1 := hf.continuous
    have h2 := differentiable_csinc.continuous
    have h3 : Continuous (deriv f) :=
      continuousOn_univ.mp (hf.differentiableOn.deriv isOpen_univ).continuousOn
    have h4 : Continuous (deriv csinc) :=
      continuousOn_univ.mp (differentiable_csinc.differentiableOn.deriv isOpen_univ).continuousOn
    fun_prop
  have h := hc.tendsto 0
  rw [hd 0] at h
  simpa [csinc_zero] using h

/-! ### Riesz's weights -/

/-- The absolute value of a coefficient of Boas's series. -/
private lemma norm_boasCoeff (θ : ℝ) (n : ℤ) :
    ‖((-(-1) ^ n * Real.pi * Real.sin θ ^ 2 / (θ - Real.pi * n) ^ 2 : ℝ) : ℂ)‖ =
      Real.pi * Real.sin θ ^ 2 / (θ - Real.pi * n) ^ 2 := by
  rw [Complex.norm_real, norm_div, norm_mul, norm_mul, norm_neg, norm_zpow,
    norm_neg, norm_one, one_zpow, one_mul, Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]

/-- The coefficients of Riesz's formula are those of Boas's series at `θ = π / 2`, shifted. -/
private lemma boasCoeff_pi_div_two (m : ℤ) :
    -(-1) ^ (m + 1) * Real.pi * Real.sin (Real.pi / 2) ^ 2 /
        (Real.pi / 2 - Real.pi * ((m + 1 : ℤ) : ℝ)) ^ 2 =
      4 / Real.pi * (-1) ^ m / (2 * m + 1) ^ 2 := by
  have _hπ := Real.pi_pos
  have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by
    have : (2 * m + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have h2 : Real.pi / 2 - Real.pi * ((m + 1 : ℤ) : ℝ) = -(Real.pi * (2 * m + 1) / 2) := by
    push_cast; ring
  rw [h2, Real.sin_pi_div_two, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  field_simp
  ring

/-- The absolute values of the weights of Riesz's formula for the type `π`. -/
private lemma hasSum_norm_rieszWeight_pi :
    HasSum (fun m : ℤ ↦ ‖((4 / Real.pi * (-1) ^ m / (2 * m + 1) ^ 2 : ℝ) : ℂ)‖) Real.pi := by
  have hπ := Real.pi_pos
  have h := (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr
    (hasSum_boas_weight (θ := Real.pi / 2) (by positivity) (by linarith))
  refine h.congr_fun fun m ↦ ?_
  simp only [Function.comp_apply, Equiv.coe_addRight]
  rw [← boasCoeff_pi_div_two, norm_boasCoeff]

/-- `|f' sin θ - π f cos θ| ≤ π M` on `ℝ`, for `f` of type at most `π` bounded on `ℝ` by `M`. -/
private lemma norm_deriv_mul_sin_sub_le_pi {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ht : IsExpTypeLE Real.pi f) {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (x : ℝ) :
    ‖_root_.deriv f x * Real.sin θ - Real.pi * f x * Real.cos θ‖ ≤ Real.pi * M := by
  have hlim : Tendsto (fun δ ↦ ‖deriv (damp f δ) x * Real.sin θ -
      Real.pi * damp f δ x * Real.cos θ‖) (𝓝[>] 0)
      (𝓝 ‖_root_.deriv f x * Real.sin θ - Real.pi * f x * Real.cos θ‖) :=
    ((((tendsto_deriv_damp hf x).mul_const _).sub
      (((tendsto_damp hf x).const_mul _).mul_const _)).norm).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with δ hδ
  have h := (isExpTypeLE_damp ht hδ.1 hδ.2).hasSum_boas_of_memLp_two (differentiable_damp hf δ)
    (memLp_damp hf hM hδ.1) h0 h1 x
  have hs := (hasSum_boas_weight h0 h1).mul_right M
  rw [← h.tsum_eq]
  refine tsum_of_norm_bounded hs fun n ↦ ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _) |>.trans
    (mul_le_mul_of_nonneg_left (norm_damp_le hM _ _) (by positivity))
  exact norm_boasCoeff θ n

/-- Riesz's formula for the type `π`. -/
private theorem hasSum_riesz_pi (hf : Differentiable ℂ f) (ht : IsExpTypeLE Real.pi f)
    {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) :
    HasSum (fun n : ℤ ↦ ((4 / Real.pi * (-1) ^ n / (2 * n + 1) ^ 2 : ℝ) : ℂ) *
      f ((x + n + 1 / 2 : ℝ) : ℂ)) (_root_.deriv f x) := by
  have hπ := Real.pi_pos
  set c : ℤ → ℝ := fun n ↦ 4 / Real.pi * (-1) ^ n / (2 * n + 1) ^ 2
  have hpoint : ∀ m : ℤ, (x + ((m + 1 : ℤ) : ℝ) - Real.pi / 2 / Real.pi : ℝ) =
      x + m + 1 / 2 := by
    intro m
    push_cast
    field_simp
    ring
  have key : ∀ g : ℂ → ℂ, Differentiable ℂ g → IsExpTypeLE Real.pi g →
      MemLp (fun x : ℝ ↦ g x) 2 →
      HasSum (fun m : ℤ ↦ (c m : ℂ) * g ((x + m + 1 / 2 : ℝ) : ℂ)) (_root_.deriv g x) := by
    intro g hg htg hL
    have h := htg.hasSum_boas_of_memLp_two hg hL (θ := Real.pi / 2) (by positivity)
      (by linarith) x
    rw [Real.cos_pi_div_two] at h
    simp only [Complex.ofReal_zero, mul_zero, sub_zero] at h
    have h' := (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr h
    rw [Real.sin_pi_div_two, Complex.ofReal_one, mul_one] at h'
    refine h'.congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, Equiv.coe_addRight, hpoint]
    simp only [c]
    rw [← boasCoeff_pi_div_two m, Real.sin_pi_div_two]
  have hsum : Summable fun m : ℤ ↦ ‖(c m : ℂ)‖ * M :=
    hasSum_norm_rieszWeight_pi.summable.mul_right M
  have hle : ∀ (m : ℤ) (w : ℂ), ‖w‖ ≤ M → ‖(c m : ℂ) * w‖ ≤ ‖(c m : ℂ)‖ * M :=
    fun m w hw ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  have hsf : Summable fun m : ℤ ↦ (c m : ℂ) * f ((x + m + 1 / 2 : ℝ) : ℂ) :=
    hsum.of_norm_bounded fun m ↦ hle m _ (hM _)
  have hlim : Tendsto (fun δ ↦ ∑' m : ℤ, (c m : ℂ) * damp f δ ((x + m + 1 / 2 : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (∑' m : ℤ, (c m : ℂ) * f ((x + m + 1 / 2 : ℝ) : ℂ))) :=
    tendsto_tsum_of_dominated_convergence hsum
      (fun m ↦ ((tendsto_damp hf _).const_mul _).mono_left nhdsWithin_le_nhds)
      (Filter.Eventually.of_forall fun δ m ↦ hle m _ (norm_damp_le hM _ _))
  have hlim' : Tendsto (fun δ ↦ ∑' m : ℤ, (c m : ℂ) * damp f δ ((x + m + 1 / 2 : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (_root_.deriv f x)) := by
    refine ((tendsto_deriv_damp hf x).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with δ hδ
    exact ((key _ (differentiable_damp hf δ) (isExpTypeLE_damp ht hδ.1 hδ.2)
      (memLp_damp hf hM hδ.1)).tsum_eq).symm
  rw [← tendsto_nhds_unique hlim hlim']
  exact hsf.hasSum

/-! ### Type zero and rescaling -/

/-- An entire function of exponential type `0` that is bounded on the real line is constant. -/
theorem IsExpTypeLE.apply_eq_apply_of_type_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} (ht : IsExpTypeLE 0 f) (hf : Differentiable ℂ f) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z w : ℂ) : f z = f w := by
  refine hf.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨M, ?_⟩) z w
  rintro _ ⟨y, rfl⟩
  simpa using ht.norm_le_mul_exp_abs_im hf hM y

/-- The rescaling `z ↦ f (π z / t)` has type at most `π`. -/
private lemma isExpTypeLE_rescale {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (ht : IsExpTypeLE t f) (h0 : 0 < t) :
    IsExpTypeLE Real.pi fun z ↦ f ((Real.pi / t : ℝ) * z) := by
  have h := ht.comp_const_mul ((Real.pi / t : ℝ) : ℂ)
  rwa [Complex.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne'] at h

/-- The derivative of the rescaled function. -/
private lemma deriv_rescale (f : ℂ → ℂ) (h0 : 0 < t) (x : ℝ) :
    _root_.deriv (fun z ↦ f ((Real.pi / t : ℝ) * z)) ((t * x / Real.pi : ℝ) : ℂ) =
      (Real.pi / t : ℝ) * _root_.deriv f x := by
  have _hπ := Real.pi_pos
  have e : ((Real.pi / t : ℝ) : ℂ) * ((t * x / Real.pi : ℝ) : ℂ) = x := by
    rw [← ofReal_mul]; congr 1; field_simp
  rw [_root_.deriv_comp_mul_left, smul_eq_mul, e]

/-! ### The formulas for the type `t` -/

/-- The weights of Riesz's formula add up to the type: `∑_{n ∈ ℤ} 4 t / (π² (2n+1)²) = t`. -/
theorem hasSum_riesz_weight (t : ℝ) :
    HasSum (fun n : ℤ ↦ 4 * t / (Real.pi ^ 2 * (2 * n + 1) ^ 2)) t := by
  have hπ := Real.pi_pos
  have h := hasSum_norm_rieszWeight_pi.mul_left (t / Real.pi)
  rw [div_mul_cancel₀ t hπ.ne'] at h
  refine h.congr_fun fun m ↦ ?_
  have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by
    have : (2 * m + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  rw [Complex.norm_real, norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, mul_one,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg _)]
  field_simp

/-- **M. Riesz's interpolation formula**: for an entire function `f` of exponential type at most
`t` bounded on the real line,
`f' x = ∑_{n ∈ ℤ} (4 t (-1)^n / (π² (2n+1)²)) f (x + π (2n+1) / (2t))`.
For `t = 0` both sides vanish. -/
theorem IsExpTypeLE.hasSum_riesz_interpolation (ht : IsExpTypeLE t f) (hf : Differentiable ℂ f)
    (h0 : 0 ≤ t) {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) :
    HasSum (fun n : ℤ ↦ ((4 * t * (-1) ^ n / (Real.pi ^ 2 * (2 * n + 1) ^ 2) : ℝ) : ℂ) *
      f ((x + Real.pi * (2 * n + 1) / (2 * t) : ℝ) : ℂ)) (_root_.deriv f x) := by
  have hπ := Real.pi_pos
  rcases h0.eq_or_lt with rfl | h0
  · have hc : f = fun _ ↦ f 0 := funext fun z ↦ ht.apply_eq_apply_of_type_zero hf hM z 0
    have hd : _root_.deriv f x = 0 := by rw [hc, _root_.deriv_const]
    simp [hd, hasSum_zero]
  have h := hasSum_riesz_pi (f := fun z ↦ f ((Real.pi / t : ℝ) * z))
    (hf.comp (differentiable_id.const_mul _)) (isExpTypeLE_rescale ht h0) (M := M)
    (fun y ↦ by simpa only [← ofReal_mul] using hM (Real.pi / t * y)) (t * x / Real.pi)
  rw [deriv_rescale f h0] at h
  have h' := h.mul_left ((t / Real.pi : ℝ) : ℂ)
  have e : ((t / Real.pi : ℝ) : ℂ) * (((Real.pi / t : ℝ) : ℂ) * _root_.deriv f x) =
      _root_.deriv f x := by
    rw [← mul_assoc, ← ofReal_mul, div_mul_div_cancel₀ hπ.ne', div_self h0.ne', ofReal_one,
      one_mul]
  rw [e] at h'
  refine h'.congr_fun fun n ↦ ?_
  have ep : Real.pi / t * (t * x / Real.pi + n + 1 / 2) =
      x + Real.pi * (2 * n + 1) / (2 * t) := by
    field_simp
    ring
  have ec : t / Real.pi * (4 / Real.pi * (-1) ^ n / (2 * n + 1) ^ 2) =
      4 * t * (-1) ^ n / (Real.pi ^ 2 * (2 * n + 1) ^ 2) := by
    field_simp
  rw [← ofReal_mul (Real.pi / t), ep, ← mul_assoc, ← ofReal_mul, ec]

/-- The case `0 < θ < π` of `IsExpTypeLE.norm_deriv_mul_sin_sub_le`. -/
private theorem norm_deriv_mul_sin_sub_le_of_mem_Ioo (ht : IsExpTypeLE t f)
    (hf : Differentiable ℂ f) (h0 : 0 ≤ t) {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < Real.pi) (x : ℝ) :
    ‖_root_.deriv f x * Real.sin θ - t * f x * Real.cos θ‖ ≤ t * M := by
  have hπ := Real.pi_pos
  rcases h0.eq_or_lt with rfl | h0
  · have hc : f = fun _ ↦ f 0 := funext fun z ↦ ht.apply_eq_apply_of_type_zero hf hM z 0
    have hd : _root_.deriv f x = 0 := by rw [hc, _root_.deriv_const]
    simp [hd]
  have h := norm_deriv_mul_sin_sub_le_pi (f := fun z ↦ f ((Real.pi / t : ℝ) * z))
    (hf.comp (differentiable_id.const_mul _)) (isExpTypeLE_rescale ht h0) (M := M)
    (fun y ↦ by simpa only [← ofReal_mul] using hM (Real.pi / t * y)) hθ hθ'
    (t * x / Real.pi)
  have ep : Real.pi / t * (t * x / Real.pi) = x := by field_simp
  rw [deriv_rescale f h0, ← ofReal_mul (Real.pi / t), ep] at h
  have e : ((Real.pi / t : ℝ) : ℂ) * _root_.deriv f x * Real.sin θ - Real.pi * f x * Real.cos θ =
      ((Real.pi / t : ℝ) : ℂ) * (_root_.deriv f x * Real.sin θ - t * f x * Real.cos θ) := by
    have e1 : ((Real.pi / t : ℝ) : ℂ) * t = Real.pi := by
      rw [← ofReal_mul, div_mul_cancel₀ _ h0.ne']
    linear_combination (f x * (Real.cos θ : ℂ)) * e1
  rw [e, norm_mul, Complex.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ h0] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) hπ
  ring

/-- **Boas's form of Bernstein's inequality**: for an entire function `f` of exponential type at
most `t`, `t ≥ 0`, with `‖f‖ ≤ M` on the real line, `‖f' x sin θ - t f x cos θ‖ ≤ t M` for all real
`θ` and `x`. -/
theorem IsExpTypeLE.norm_deriv_mul_sin_sub_le (ht : IsExpTypeLE t f) (hf : Differentiable ℂ f)
    (h0 : 0 ≤ t) {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (θ x : ℝ) :
    ‖_root_.deriv f x * Real.sin θ - t * f x * Real.cos θ‖ ≤ t * M := by
  set F : ℝ → ℝ := fun θ ↦ ‖_root_.deriv f x * Real.sin θ - t * f x * Real.cos θ‖ with hF
  have hc : Continuous F := by fun_prop
  have hper : Function.Periodic F Real.pi := fun θ ↦ by
    simp only [hF, Real.sin_add_pi, Real.cos_add_pi]
    rw [← norm_neg]; congr 1; push_cast; ring
  have hI : ∀ s ∈ Icc 0 Real.pi, F s ≤ t * M := by
    rw [← closure_Ioo Real.pi_pos.ne]
    exact (isClosed_le hc continuous_const).closure_subset_iff.2 fun s hs ↦
      norm_deriv_mul_sin_sub_le_of_mem_Ioo ht hf h0 hM hs.1 hs.2 x
  obtain ⟨s, hs, hsθ⟩ := hper.exists_mem_Ico₀ Real.pi_pos θ
  change F θ ≤ _
  rw [hsθ]
  exact hI s (Ico_subset_Icc_self hs)

end AnalysisToolkit
