/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.Involution.Basic
public import TauCeti.Analysis.Complex.NegLogOneSubNormSq
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# The differential of the involutions of the unit ball

## Main results

* `fderiv_ballInvolution_zero`: `Dφ_a(0) = -M_a`.
* `norm_ballMetricRootInv_fderiv_ballInvolution`: `φ_a` is an isometry of the invariant metric
  `‖M_z⁻¹ v‖`.
* `exists_fderiv_ballInvolution_ballMetricRoot`: `Dφ_a(z) M_z = M_{φ_a z} U` with `U` unitary.
* `norm_ballMetricRootInv_apply_sq_eq_re_leviForm`: the invariant metric is the Levi form of
  `-log (1 - ‖z‖²)`.
* `abs_det_fderiv_ballInvolution`: the real Jacobian of `φ_a` in dimension `n` is
  `((1 - ‖φ_a z‖²) / (1 - ‖z‖²))^(n+1)`, and
  `abs_det_fderiv_ballInvolution_eq_div_norm_one_sub_inner` in terms of `a` and `z`.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

public section

open Metric Set Filter
open scoped Topology

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {a x y z : E}

/-- `Dφ_a(0) = -M_a`. -/
theorem fderiv_ballInvolution_zero (a : E) :
    fderiv ℂ (ballInvolution a) 0 = -ballMetricRoot a := by
  have h1 : HasFDerivAt (fun w : E ↦ (1 - inner ℂ a w)⁻¹)
      (fderiv ℂ (fun w : E ↦ (1 - inner ℂ a w)⁻¹) 0) 0 :=
    ((((innerSL ℂ a).differentiableAt).const_sub 1).inv (by simp)).hasFDerivAt
  have h2 := (h1.smul (ballMetricRoot a).hasFDerivAt).const_sub a
  refine h2.fderiv.trans ?_
  ext1 v
  simp

/-- The invariant metric `‖M_x⁻¹ v‖²` of the ball is the Levi form of `-log (1 - ‖z‖²)`, the
metric `TauCeti.leviForm_neg_log_one_sub_norm_sq_apply`. -/
theorem norm_ballMetricRootInv_apply_sq_eq_re_leviForm (hx : ‖x‖ < 1) (v : E) :
    ‖ballMetricRootInv x v‖ ^ 2 =
      (TauCeti.leviForm (fun z : E ↦ -Real.log (1 - ‖z‖ ^ 2)) x v v).re := by
  have h : inner ℂ v x * inner ℂ x v = ((‖inner ℂ x v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm v x, mul_comm, Complex.mul_conj']
    push_cast; rfl
  have hv : inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have h1 : 1 - (‖x‖ : ℂ) ^ 2 = ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_ballMetricRootInv_apply_sq hx, TauCeti.leviForm_neg_log_one_sub_norm_sq_apply hx, h, hv,
    h1, ← Complex.ofReal_pow (1 - ‖x‖ ^ 2), ← Complex.ofReal_div, ← Complex.ofReal_div,
    ← Complex.ofReal_add, Complex.ofReal_re]

/-- `‖M_x⁻¹ (y - x)‖ = |1 - ⟨y, x⟩| ‖φ_x y‖ / (1 - ‖x‖²)` in the ball. -/
private theorem norm_ballMetricRootInv_sub (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖ballMetricRootInv x (y - x)‖ =
      ‖1 - inner ℂ x y‖ * ‖ballInvolution x y‖ / (1 - ‖x‖ ^ 2) := by
  have ht : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h0 : ‖1 - inner ℂ x y‖ ≠ 0 := norm_ne_zero_iff.2 (one_sub_inner_ne_zero hx hy.le)
  have h1 : ‖1 - inner ℂ x y‖ ^ 2 * ‖ballInvolution x y‖ ^ 2 =
      ‖1 - inner ℂ x y‖ ^ 2 - (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
    have h2 := one_sub_norm_sq_ballInvolution hx.le (one_sub_inner_ne_zero hx hy.le)
    rw [eq_div_iff (pow_ne_zero 2 h0)] at h2
    linear_combination -h2
  obtain ⟨h, rfl⟩ : ∃ h, y = x + h := ⟨y - x, by abel⟩
  have hD : 1 - inner ℂ x (x + h) = ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) - inner ℂ x h := by
    have hxx : inner ℂ x x = (‖x‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K x
    rw [inner_add_right, hxx]
    push_cast
    ring
  have hxy : 1 - ‖x + h‖ ^ 2 = (1 - ‖x‖ ^ 2) - 2 * (inner ℂ x h).re - ‖h‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex]
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), add_sub_cancel_left,
    norm_ballMetricRootInv_apply_sq hx, div_pow, mul_pow, h1, hD, hxy]
  rw [Complex.sq_norm (((1 - ‖x‖ ^ 2 : ℝ) : ℂ) - _), Complex.normSq_sub, Complex.normSq_ofReal,
    ← Complex.sq_norm]
  simp only [Complex.re_ofReal_mul, Complex.conj_re]
  field_simp
  ring

private theorem norm_ballMetricRootInv_sub_invariant (ha : ‖a‖ < 1) (hz : ‖z‖ < 1)
    (hy : ‖y‖ < 1) :
    ‖ballMetricRootInv (ballInvolution a z) (ballInvolution a y - ballInvolution a z)‖ *
        (1 - ‖ballInvolution a z‖ ^ 2) /
          ‖1 - inner ℂ (ballInvolution a z) (ballInvolution a y)‖ =
      ‖ballMetricRootInv z (y - z)‖ * (1 - ‖z‖ ^ 2) / ‖1 - inner ℂ z y‖ := by
  have key : ∀ {p q : E}, ‖p‖ < 1 → ‖q‖ < 1 →
      ‖ballMetricRootInv p (q - p)‖ * (1 - ‖p‖ ^ 2) / ‖1 - inner ℂ p q‖ =
        ‖ballInvolution p q‖ := by
    intro p q hp hq
    have h0 : ‖1 - inner ℂ p q‖ ≠ 0 := norm_ne_zero_iff.2 (one_sub_inner_ne_zero hp hq.le)
    have ht : 1 - ‖p‖ ^ 2 ≠ 0 := by
      have : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
      exact this.ne'
    rw [norm_ballMetricRootInv_sub hp hq, div_mul_cancel₀ _ ht, mul_div_cancel_left₀ _ h0]
  rw [key (norm_ballInvolution_lt_one ha hz) (norm_ballInvolution_lt_one ha hy), key hz hy,
    norm_ballInvolution_invariant ha hz hy]

/-- The differential of an involution is an isometry of the invariant metric:
`‖M_{φ_a z}⁻¹ Dφ_a(z) v‖ = ‖M_z⁻¹ v‖` for `a`, `z` in the ball. -/
theorem norm_ballMetricRootInv_fderiv_ballInvolution (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (v : E) :
    ‖ballMetricRootInv (ballInvolution a z) (fderiv ℂ (ballInvolution a) z v)‖ =
      ‖ballMetricRootInv z v‖ := by
  set x := ballInvolution a z with hx
  set L := fderiv ℂ (ballInvolution a) z
  have hxm : ‖x‖ < 1 := norm_ballInvolution_lt_one ha hz
  have hline : HasDerivAt (fun τ : ℂ ↦ z + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
  have hφ : HasDerivAt (fun τ : ℂ ↦ ballInvolution a (z + τ • v)) (L v) 0 := by
    have hf : HasFDerivAt (ballInvolution a) L (z + (0 : ℂ) • v) := by
      rw [zero_smul, add_zero]
      exact (differentiableAt_ballInvolution (one_sub_inner_ne_zero ha hz.le)).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (l := ballInvolution a) (f := fun τ : ℂ ↦ z + τ • v)
      0 hf hline
  have hD : ∀ {p : E} {g : ℂ → E}, ‖p‖ < 1 → Tendsto g (𝓝[≠] 0) (𝓝 p) →
      Tendsto (fun τ ↦ ‖1 - inner ℂ p (g τ)‖) (𝓝[≠] 0) (𝓝 (1 - ‖p‖ ^ 2)) := by
    intro p g hp hg
    have h : Continuous fun q : E ↦ ‖1 - inner ℂ p q‖ := by fun_prop
    have h' := (h.tendsto p).comp hg
    have hpp : inner ℂ p p = (‖p‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K p
    have ht : 0 ≤ 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
    rwa [hpp, show 1 - (‖p‖ : ℂ) ^ 2 = ((1 - ‖p‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg ht] at h'
  have hg1 : Tendsto (fun τ : ℂ ↦ z + τ • v) (𝓝[≠] 0) (𝓝 z) := by
    simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hg2 : Tendsto (fun τ : ℂ ↦ ballInvolution a (z + τ • v)) (𝓝[≠] 0) (𝓝 x) := by
    simpa [hx] using hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun τ : ℂ ↦ τ⁻¹ • (ballInvolution a (z + τ • v) - x))
      (𝓝[≠] 0) (𝓝 (L v)) := by
    simpa [hx] using hφ.tendsto_slope_zero
  have ht (p : E) (hp : ‖p‖ < 1) : 1 - ‖p‖ ^ 2 ≠ 0 := by
    have : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
    exact this.ne'
  have hL1 := ((((ballMetricRootInv x).continuous.tendsto _).comp hslope).norm.mul_const
    (1 - ‖x‖ ^ 2)).div (hD hxm hg2) (ht x hxm)
  have hR := (tendsto_const_nhds (x := ‖ballMetricRootInv z v‖ * (1 - ‖z‖ ^ 2))).div
    (hD hz hg1) (ht z hz)
  have heq : ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      ‖ballMetricRootInv x (τ⁻¹ • (ballInvolution a (z + τ • v) - x))‖ * (1 - ‖x‖ ^ 2) /
          ‖1 - inner ℂ x (ballInvolution a (z + τ • v))‖ =
        ‖ballMetricRootInv z v‖ * (1 - ‖z‖ ^ 2) / ‖1 - inner ℂ z (z + τ • v)‖ := by
    have hmem : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ‖z + τ • v‖ < 1 := hg1.norm.eventually_lt_const hz
    filter_upwards [hmem, self_mem_nhdsWithin] with τ hτ hτ0
    have h := norm_ballMetricRootInv_sub_invariant ha hz hτ
    rw [add_sub_cancel_left, ← hx, map_smul, norm_smul] at h
    have hτ' : ‖τ‖ ≠ 0 := norm_ne_zero_iff.2 hτ0
    rw [map_smul, norm_smul, norm_inv, mul_assoc, mul_div_assoc, h, mul_assoc,
      mul_div_assoc, inv_mul_cancel_left₀ hτ']
  have h := tendsto_nhds_unique (hL1.congr' heq) hR
  rwa [mul_div_cancel_right₀ _ (ht x hxm), mul_div_cancel_right₀ _ (ht z hz)] at h

/-- The differential of `φ_a` at `φ_a z` is a left inverse of the one at `z`. -/
private theorem fderiv_ballInvolution_fderiv (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (v : E) :
    fderiv ℂ (ballInvolution a) (ballInvolution a z) (fderiv ℂ (ballInvolution a) z v) = v := by
  have h1 := (differentiableAt_ballInvolution
    (one_sub_inner_ne_zero ha (norm_ballInvolution_lt_one ha hz).le)).hasFDerivAt
  have h2 := (differentiableAt_ballInvolution (one_sub_inner_ne_zero ha hz.le)).hasFDerivAt
  have h3 : HasFDerivAt (fun w ↦ ballInvolution a (ballInvolution a w))
      (ContinuousLinearMap.id ℂ E) z := by
    refine (hasFDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
    exact ballInvolution_ballInvolution ha (mem_ball_zero_iff.1 hw).le
  exact DFunLike.congr_fun ((h1.comp z h2).unique h3) v

/-- `Dφ_a(z) M_z = M_{φ_a z} U` with a unitary `U`, for `a`, `z` in the ball. -/
theorem exists_fderiv_ballInvolution_ballMetricRoot (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ∃ U : E ≃ₗᵢ[ℂ] E, ∀ v, fderiv ℂ (ballInvolution a) z (ballMetricRoot z v) =
      ballMetricRoot (ballInvolution a z) (U v) := by
  have hx := norm_ballInvolution_lt_one ha hz
  let U : E →ₗᵢ[ℂ] E :=
    { toLinearMap := (ballMetricRootInv (ballInvolution a z) ∘L
        fderiv ℂ (ballInvolution a) z ∘L ballMetricRoot z).toLinearMap
      norm_map' := fun v ↦ by
        simp [norm_ballMetricRootInv_fderiv_ballInvolution ha hz,
          ballMetricRootInv_ballMetricRoot hz] }
  have hU : Function.Surjective U := fun w ↦ by
    refine ⟨ballMetricRootInv z (fderiv ℂ (ballInvolution a) (ballInvolution a z)
      (ballMetricRoot (ballInvolution a z) w)), ?_⟩
    have h := fderiv_ballInvolution_fderiv ha hx (ballMetricRoot (ballInvolution a z) w)
    rw [ballInvolution_ballInvolution ha hz.le] at h
    change ballMetricRootInv _ (fderiv ℂ (ballInvolution a) z (ballMetricRoot z
      (ballMetricRootInv z _))) = w -- the definition of `U`
    rw [ballMetricRoot_ballMetricRootInv hz, h, ballMetricRootInv_ballMetricRoot hx]
  refine ⟨LinearIsometryEquiv.ofSurjective U hU, fun v ↦ ?_⟩
  exact (ballMetricRoot_ballMetricRootInv hx _).symm

/-- **The Jacobian of an involution.** The real determinant of `Dφ_a(z)`, in complex dimension `n`,
has absolute value `((1 - ‖φ_a z‖²) / (1 - ‖z‖²))^(n+1)`. -/
theorem abs_det_fderiv_ballInvolution [FiniteDimensional ℂ E] (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    |((fderiv ℂ (ballInvolution a) z).toLinearMap.restrictScalars ℝ).det| =
      ((1 - ‖ballInvolution a z‖ ^ 2) / (1 - ‖z‖ ^ 2)) ^ (Module.finrank ℂ E + 1) := by
  have hpos (p : E) (hp : ‖p‖ < 1) : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have hx := norm_ballInvolution_lt_one ha hz
  obtain ⟨U, hU⟩ := exists_fderiv_ballInvolution_ballMetricRoot ha hz
  set L : E →ₗ[ℂ] E := (fderiv ℂ (ballInvolution a) z).toLinearMap
  have hcomp : L ∘ₗ (ballMetricRoot z).toLinearMap =
      (ballMetricRoot (ballInvolution a z)).toLinearMap ∘ₗ U.toLinearEquiv.toLinearMap :=
    LinearMap.ext hU
  have hUd : ‖U.toLinearEquiv.toLinearMap.det‖ = 1 := by
    rw [← LinearMap.normDet_eq_norm_det]
    exact U.toLinearIsometry.normDet_eq_one
  have h := congrArg (fun T : E →ₗ[ℂ] E ↦ ‖T.det‖) hcomp
  simp only [LinearMap.det_comp, det_ballMetricRoot, norm_mul,
    norm_pow, hUd, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  have h2 := congrArg (· ^ 2) h
  simp only [mul_pow, ← pow_mul, mul_comm (Module.finrank ℂ E + 1) 2] at h2
  simp only [pow_mul, Real.sq_sqrt (hpos z hz).le, Real.sq_sqrt (hpos _ hx).le] at h2
  rw [LinearMap.det_restrictScalars_eq_normSq, Complex.normSq_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _), div_pow, eq_div_iff (pow_ne_zero _ (hpos z hz).ne'), h2]

/-- The real Jacobian of `φ_a` in terms of `a` and `z`: in complex dimension `n`, the absolute
value of the real determinant of `Dφ_a(z)` is `((1 - ‖a‖²) / |1 - ⟨z, a⟩|²)^(n+1)`. -/
theorem abs_det_fderiv_ballInvolution_eq_div_norm_one_sub_inner [FiniteDimensional ℂ E]
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    |((fderiv ℂ (ballInvolution a) z).toLinearMap.restrictScalars ℝ).det| =
      ((1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2) ^ (Module.finrank ℂ E + 1) := by
  have : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
  rw [abs_det_fderiv_ballInvolution ha hz,
    one_sub_norm_sq_ballInvolution ha.le (one_sub_inner_ne_zero ha hz.le)]
  congr 1
  field_simp

end AnalysisToolkit
