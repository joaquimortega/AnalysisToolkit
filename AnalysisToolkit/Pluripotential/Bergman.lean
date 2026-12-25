/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Pluripotential.GoodWeight
public import AnalysisToolkit.Pluripotential.Mass
import TauCeti.Analysis.SpecialFunctions.Gaussian.Accretive.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Bergman measures of the good weights

Let `φ` be a good weight on `ℂⁿ`: smooth, plurisubharmonic and with
`(1 + ε) log (1 + |z|²) - C ≤ φ ≤ L log (1 + |z|²) + C`. Let `B_k` be the Bergman function of the
polynomials of degree at most `k` for the weight `k φ` and Lebesgue measure `dV`, and `N_k` their
dimension. The Bergman measures `N_k⁻¹ B_k dV` are compared with the Monge–Ampère measure of `φ` as
follows; the bounds that are uniform in `k` are in `Pluripotential.GoodWeight`.

* `IsGoodWeight.eventually_bergmanFun_le`: `limsup N_k⁻¹ B_k ≤ maDensity φ` at every point, by the
  second order Taylor expansion of `φ` and a Gaussian integral.
* `IsGoodWeight.eventually_le_integral_bergman`: since `∫ N_k⁻¹ B_k = 1` and `∫ maDensity φ ≤ Lⁿ`,
  this gives a lower bound for `∫ f N_k⁻¹ B_k` with the error `f_max (Lⁿ - 1)`.

**Provenance.** The second part of `Pluripotential/Bergman.lean` of MR4348905 (same author,
Apache-2.0). The hypothesis `0 ≤ L` of the last theorem and `0 < ε` of the local upper bound are
removed.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace AnalysisToolkit.Pluripotential

variable {n : ℕ}

variable {φ : Cn n → ℝ} {ε L : ℝ}

/-- The Gaussian integral of a positive definite Hermitian form:
`∫ exp (-∑ wᵢ w̄ⱼ Hᵢⱼ) = πⁿ / det H`. -/
theorem integral_exp_neg_hermitian {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef) :
    ∫ w : Cn n, Real.exp (-(∑ i, ∑ j, w i * starRingEnd ℂ (w j) * H i j).re) =
      Real.pi ^ n / H.det.re := by
  have hA : H.transpose.IsStrictlyAccretive := hH.transpose.isStrictlyAccretive
  have h := TauCeti.integral_cexp_neg_star_dotProduct_mulVec hA 0
  simp only [sub_zero, Matrix.det_transpose, Fintype.card_fin] at h
  have hform (x : Fin n → ℂ) :
      star x ⬝ᵥ H.transpose.mulVec x = ∑ i, ∑ j, x i * starRingEnd ℂ (x j) * H i j := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply,
      RCLike.star_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hreal (x : Fin n → ℂ) :
      (∑ i, ∑ j, x i * starRingEnd ℂ (x j) * H i j).im = 0 := by
    rw [← hform]
    exact (Complex.nonneg_iff.1 (hH.transpose.posSemidef.dotProduct_mulVec_nonneg x)).2.symm
  have hexp (x : Fin n → ℂ) : Complex.exp (-(star x ⬝ᵥ H.transpose.mulVec x)) =
      (Real.exp (-(∑ i, ∑ j, x i * starRingEnd ℂ (x j) * H i j).re) : ℂ) := by
    rw [hform, Complex.ofReal_exp, Complex.ofReal_neg]
    congr 2
    exact Complex.ext (by simp) (by simpa using hreal x)
  simp only [hexp] at h
  rw [integral_complex_ofReal] at h
  have hdet : (H.det.re : ℂ) = H.det :=
    Complex.ext (by simp) (by simpa using (Complex.pos_iff.1 hH.det_pos).2)
  rw [← hdet, ← div_eq_mul_inv, ← Complex.ofReal_pow, ← Complex.ofReal_div,
    Complex.ofReal_inj] at h
  rw [← h]
  exact (PiLp.volume_preserving_symm_measurableEquiv_toLp fun _ : Fin n ↦ ℂ).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm.measurableEmbedding
    fun x ↦ Real.exp (-(∑ i, ∑ j, x i * starRingEnd ℂ (x j) * H i j).re)

/-- The second order Taylor bound at a point. -/
private lemma exists_taylor_two {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (z : Cn n) {η : ℝ}
    (hη : 0 < η) : ∃ ρ > (0 : ℝ), ∀ w : Cn n, ‖w‖ < ρ →
      u (z + w) ≤ u z + fderiv ℝ u z w + fderiv ℝ (fderiv ℝ u) z w w / 2 + η * ‖w‖ ^ 2 := by
  set L := fderiv ℝ u z
  set B := fderiv ℝ (fderiv ℝ u) z with hB
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (WithTop.coe_le_coe.2 le_top)
  have hsymm : ∀ v w, B v w = B w v := fun v w ↦
    (hu.contDiffAt.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)).eq v w
  have h := ((hD.differentiable one_ne_zero).differentiableAt (x := z)).hasFDerivAt.isLittleO
  rw [← hB] at h
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 (h.def hη)
  refine ⟨ρ, hρ, fun w hw ↦ ?_⟩
  set f : Cn n → ℝ := fun v ↦ u (z + v) - L v - B v v / 2 with hf
  have hd (v : Cn n) : HasFDerivAt f (fderiv ℝ u (z + v) - L - B v) v := by
    have h1 : HasFDerivAt (fun v ↦ u (z + v)) (fderiv ℝ u (z + v)) v :=
      ((hu.differentiable (by simp)).differentiableAt.hasFDerivAt).comp v
        ((hasFDerivAt_id v).const_add z)
    have h2 : HasFDerivAt (fun v ↦ B v v) (2 • B v) v := by
      refine (B.hasFDerivAt.clm_apply (hasFDerivAt_id v)).congr_fderiv ?_
      ext x
      simp [hsymm x v, two_smul]
    have h3 := (h1.sub L.hasFDerivAt).sub (h2.mul_const (2 : ℝ)⁻¹)
    simp only [← div_eq_mul_inv] at h3
    refine h3.congr_fderiv ?_
    ext x
    simp
  have hbound (v : Cn n) (hv : v ∈ closedBall (0 : Cn n) ‖w‖) :
      ‖fderiv ℝ u (z + v) - L - B v‖ ≤ η * ‖w‖ := by
    rw [mem_closedBall_zero_iff] at hv
    have h1 := h (y := z + v) (by rw [dist_self_add_left]; exact hv.trans_lt hw)
    rw [add_sub_cancel_left] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hv hη.le)
  have hm := (convex_closedBall (0 : Cn n) ‖w‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun v _ ↦ (hd v).hasFDerivWithinAt) hbound (mem_closedBall_self (norm_nonneg w))
    (show w ∈ closedBall (0 : Cn n) ‖w‖ by simp)
  rw [sub_zero, Real.norm_eq_abs] at hm
  have h1 := (le_abs_self _).trans hm
  have h0 : f 0 = u z := by simp [hf]
  rw [h0, mul_assoc, ← sq] at h1
  simp only [hf] at h1
  linarith

/-- The holomorphic quadratic part of a real symmetric bilinear form: it is homogeneous of degree
two over `ℂ`. -/
private lemma quadratic_smul (B : Cn n →L[ℝ] Cn n →L[ℝ] ℝ) (hB : ∀ v w, B v w = B w v)
    (a : ℂ) (w : Cn n) :
    let Q : Cn n → ℂ := fun w ↦
      (((B w w - B (Complex.I • w) (Complex.I • w)) / 4 : ℝ) : ℂ) -
        Complex.I * ((B w (Complex.I • w) / 2 : ℝ) : ℂ)
    Q (a • w) = a ^ 2 * Q w := by
  intro Q
  have h1 : a • w = a.re • w + a.im • (Complex.I • w) := by
    conv_lhs => rw [← Complex.re_add_im a]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have h2 : Complex.I • (a • w) = a.re • (Complex.I • w) - a.im • w := by
    rw [h1, smul_add, smul_comm Complex.I a.re, smul_comm Complex.I a.im, smul_smul Complex.I,
      Complex.I_mul_I, neg_one_smul, smul_neg, ← sub_eq_add_neg]
  have h3 : a ^ 2 = ((a.re ^ 2 - a.im ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * a.re * a.im : ℝ) : ℂ) :=
    Complex.ext (by simp [sq]) (by simp [sq]; ring)
  have h4 : B (Complex.I • w) w = B w (Complex.I • w) := hB _ _
  simp only [Q, h2]
  rw [h1, h3]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, h4]
  apply Complex.ext <;>
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

/-- The real part of the Hermitian form `∑ H i j w i conj (w j)` of a matrix `H`. -/
private noncomputable def hermForm (H : Matrix (Fin n) (Fin n) ℂ) (w : Cn n) : ℝ :=
  (∑ i, ∑ j, w i * starRingEnd ℂ (w j) * H i j).re

/-- A Hermitian form is continuous. -/
private lemma continuous_hermForm (H : Matrix (Fin n) (Fin n) ℂ) : Continuous (hermForm H) := by
  refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ ?_)
  have h (i : Fin n) : Continuous fun w : Cn n ↦ w i :=
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  exact ((h i).mul (Complex.continuous_conj.comp (h j))).mul continuous_const

/-- A Hermitian form is homogeneous of degree two in the modulus. -/
private lemma hermForm_smul (H : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) (w : Cn n) :
    hermForm H (a • w) = ‖a‖ ^ 2 * hermForm H w := by
  have h : ∑ i, ∑ j, (a • w) i * starRingEnd ℂ ((a • w) j) * H i j =
      ((‖a‖ ^ 2 : ℝ) : ℂ) * ∑ i, ∑ j, w i * starRingEnd ℂ (w j) * H i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj', PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, map_mul]
    ring
  rw [hermForm, h, Complex.re_ofReal_mul, hermForm]

/-- Adding `η` times the identity to the matrix adds `η |w|²` to the form. -/
private lemma hermForm_add_smul_one (H : Matrix (Fin n) (Fin n) ℂ) (η : ℝ) (w : Cn n) :
    hermForm (H + (η : ℂ) • 1) w = hermForm H w + η * ‖w‖ ^ 2 := by
  have h2 : ∑ i, ∑ j, w i * starRingEnd ℂ (w j) * ((η : ℂ) • (1 : Matrix _ _ ℂ)) i j =
      ((η * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    have h3 (i : Fin n) :
        ∑ j, w i * starRingEnd ℂ (w j) * ((η : ℂ) • (1 : Matrix _ _ ℂ)) i j =
          (η : ℂ) * ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Complex.mul_conj', mul_comm, Complex.ofReal_pow]
    rw [Finset.sum_congr rfl fun i _ ↦ h3 i, ← Finset.mul_sum, ← Complex.ofReal_sum,
      ← EuclideanSpace.norm_sq_eq, ← Complex.ofReal_mul]
  simp only [hermForm, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  rw [h2, Complex.add_re, Complex.ofReal_re]

/-- The second order Taylor expansion of a smooth function, split into the real part of a
holomorphic polynomial of degree at most two and the Hermitian form of the complex Hessian, plus an
error `η |w|²`. -/
private lemma exists_taylor_hermForm {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (z : Cn n) {η : ℝ}
    (hη : 0 < η) : ∃ ρ > (0 : ℝ), ∃ (ℓ : Cn n →L[ℂ] ℂ) (Q : Cn n → ℂ), Continuous Q ∧
      (∀ (a : ℂ) w, Q (a • w) = a ^ 2 * Q w) ∧ ∀ w : Cn n, ‖w‖ < ρ →
        u (z + w) ≤ u z + ((ℓ w + Q w).re + hermForm (complexHessian u z + (η : ℂ) • 1) w) := by
  have hu2 : ContDiffAt ℝ 2 u z := hu.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨ρ, hρ, hTaylor⟩ := exists_taylor_two hu z hη
  set L := fderiv ℝ u z
  set B := fderiv ℝ (fderiv ℝ u) z
  have hBsymm : ∀ v w, B v w = B w v := fun v w ↦
    (hu.contDiffAt.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)).eq v w
  set Q : Cn n → ℂ := fun w ↦
    (((B w w - B (Complex.I • w) (Complex.I • w)) / 4 : ℝ) : ℂ) -
      Complex.I * ((B w (Complex.I • w) / 2 : ℝ) : ℂ) with hQ
  refine ⟨ρ, hρ, StrongDual.extendRCLike (𝕜 := ℂ) L, Q, by fun_prop,
    fun a w ↦ quadratic_smul B hBsymm a w, fun w hw ↦ ?_⟩
  have hℓre : (StrongDual.extendRCLike (𝕜 := ℂ) L w).re = L w := by
    simp [StrongDual.extendRCLike_apply]
  have h4 : hermForm (complexHessian u z) w =
      (B w w + B (Complex.I • w) (Complex.I • w)) / 4 := by
    rw [hermForm, sum_mul_complexHessian hu2 w, Complex.ofReal_re]
  have h5 : (Q w).re = (B w w - B (Complex.I • w) (Complex.I • w)) / 4 := by simp [hQ]
  rw [hermForm_add_smul_one, Complex.add_re, hℓre, h4, h5]
  have := hTaylor w hw
  linarith

/-- The Gaussian integral of a continuous function on a ball of positive radius is positive. -/
private lemma setIntegral_exp_neg_pos {Φ : Cn n → ℝ} (hΦ : Continuous Φ) {ρ : ℝ} (hρ : 0 < ρ)
    (k : ℕ) : 0 < ∫ w in ball (0 : Cn n) ρ, Real.exp (-(k * Φ w)) := by
  have hcont : Continuous fun w ↦ Real.exp (-(k * Φ w)) := by fun_prop
  refine (integral_pos_iff_support_of_nonneg (fun w ↦ (Real.exp_pos _).le)
    ((hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set
      ball_subset_closedBall)).2 ?_
  rw [Function.support_eq_univ fun w ↦ Real.exp_ne_zero _, Measure.restrict_apply_univ]
  exact measure_ball_pos volume 0 hρ

/-- The pointwise bound for a polynomial that follows from a bound
`φ (z + w) ≤ φ z + Re (ℓ w + Q w) + Φ w` near `z`, where `ℓ` is linear, `Q` is holomorphic of
degree two and `Φ` is invariant under rotations and homogeneous of degree two: apply the sub-mean
value property to `p (z + w) e^{-k (ℓ w + Q w) / 2}`. -/
private lemma sq_norm_polyEval_mul_exp_le {Φ : Cn n → ℝ} (hΦc : Continuous Φ)
    (hΦsmul : ∀ (a : ℂ) w, Φ (a • w) = ‖a‖ ^ 2 * Φ w) (ℓ : Cn n →L[ℂ] ℂ) {Q : Cn n → ℂ}
    (hQc : Continuous Q) (hQsmul : ∀ (a : ℂ) w, Q (a • w) = a ^ 2 * Q w) {ρ : ℝ} (hρ : 0 < ρ)
    {z : Cn n} (hTaylor : ∀ w : Cn n, ‖w‖ < ρ → φ (z + w) ≤ φ z + ((ℓ w + Q w).re + Φ w)) (k : ℕ)
    (p : MvPolynomial (Fin n) ℂ)
    (hfi : Integrable fun w ↦ ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w))) :
    ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ≤
      (∫ w in ball (0 : Cn n) ρ, Real.exp (-(k * Φ w)))⁻¹ *
        ∫ w, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) := by
  set F : Cn n → ℂ := fun w ↦
    polyEval p (z + w) * Complex.exp (-(k / 2 : ℂ) * (ℓ w + Q w)) with hF
  have hFsq (w : Cn n) :
      ‖F w‖ ^ 2 = ‖polyEval p (z + w)‖ ^ 2 * Real.exp (-(k * (ℓ w + Q w).re)) := by
    have h : (-(k / 2 : ℂ) * (ℓ w + Q w)).re = -(k * (ℓ w + Q w).re) / 2 := by
      have hc : (-(k / 2 : ℂ)) = ((-(k / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.re_ofReal_mul]
      ring
    rw [hF, norm_mul, mul_pow, Complex.norm_exp, h, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have hFc : Continuous F :=
    ((continuous_polyEval p).comp (by fun_prop)).mul (by fun_prop)
  have hFd (w : Cn n) : Differentiable ℂ fun ζ : ℂ ↦ F (ζ • w) := by
    simp only [hF, map_smul, hQsmul]
    exact (differentiable_polyEval_line p z w).fun_mul (by fun_prop)
  have hgc : Continuous fun w ↦ Real.exp (-(k * Φ w)) := by fun_prop
  have hmain := sq_norm_mul_setIntegral_le hFc hFd hgc (fun _ ↦ (Real.exp_pos _).le)
    (fun a ha w ↦ by rw [hΦsmul, ha, one_pow, one_mul]) ρ
  have hF0 : ‖F 0‖ ^ 2 = ‖polyEval p z‖ ^ 2 := by
    have hQ0 : Q 0 = 0 := by simpa using hQsmul 0 0
    rw [hFsq, hQ0]
    simp
  rw [hF0] at hmain
  set f : Cn n → ℝ := fun w ↦ ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) with hf
  have hfi' : Integrable fun w ↦ Real.exp (k * φ z) * f (z + w) :=
    (hfi.comp_add_left z).const_mul _
  have hbound : ∫ w in ball 0 ρ, ‖F w‖ ^ 2 * Real.exp (-(k * Φ w)) ≤
      Real.exp (k * φ z) * ∫ w, f w := by
    refine (setIntegral_mono_on (g := fun w ↦ Real.exp (k * φ z) * f (z + w))
      ((((hFc.norm.pow 2).mul hgc).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 ρ)).mono_set ball_subset_closedBall)
      hfi'.integrableOn measurableSet_ball fun w hw ↦ ?_).trans ?_
    · rw [Pi.mul_apply, Pi.pow_apply, hFsq, hf]
      beta_reduce
      rw [mul_left_comm (Real.exp (k * φ z)), mul_assoc, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
      have h3 := mul_le_mul_of_nonneg_left (hTaylor w (mem_ball_zero_iff.1 hw))
        (Nat.cast_nonneg (α := ℝ) k)
      linarith
    · refine (setIntegral_le_integral hfi' (.of_forall fun w ↦ ?_)).trans_eq ?_
      · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      · rw [integral_const_mul, integral_add_left_eq_self f z]
  have h := hmain.trans hbound
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div,
    div_mul_eq_mul_div, le_div_iff₀ (setIntegral_exp_neg_pos hΦc hρ k),
    mul_comm (integral volume f)]
  exact h

/-- Scaling of a Gaussian integral: `kⁿ ∫_{|w| < ρ} e^{-kΦ} → ∫ e^{-Φ}` if `Φ` is homogeneous of
degree two. -/
private lemma tendsto_pow_mul_setIntegral_exp_neg {Φ : Cn n → ℝ}
    (hΦsmul : ∀ (a : ℂ) w, Φ (a • w) = ‖a‖ ^ 2 * Φ w)
    (hgi : Integrable fun w : Cn n ↦ Real.exp (-Φ w)) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ n * ∫ w in ball (0 : Cn n) ρ, Real.exp (-(k * Φ w))) atTop
      (𝓝 (∫ w : Cn n, Real.exp (-Φ w))) := by
  have hr : Tendsto (fun k : ℕ ↦ Real.sqrt k * ρ) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hρ
  have h := (aecover_ball (μ := volume) (x := (0 : Cn n))
    hr).integral_tendsto_of_countably_generated hgi
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have h1 := Measure.setIntegral_comp_smul_of_pos volume (fun w : Cn n ↦ Real.exp (-Φ w))
    (ball 0 ρ) hs
  have h2 (w : Cn n) : Φ (Real.sqrt k • w) = k * Φ w := by
    rw [← Complex.coe_smul, hΦsmul, Complex.norm_of_nonneg hs.le, Real.sq_sqrt hk0.le]
  have h3 : Real.sqrt k ^ Module.finrank ℝ (Cn n) = (k : ℝ) ^ n := by
    rw [finrank_real_Cn, pow_mul, Real.sq_sqrt hk0.le]
  simp only [h2] at h1
  rw [h3, _root_.smul_ball hs.ne', smul_zero, Real.norm_of_nonneg hs.le, smul_eq_mul] at h1
  rw [h1, mul_inv_cancel_left₀ (pow_ne_zero _ hk0.ne')]

/-- **The local upper bound** (Berman): at every point `z` the normalized Bergman functions are
asymptotically at most the Monge–Ampère density of the weight: `N_k⁻¹ B_k z ≤ maDensity φ z + δ` for
large `k`, which depends on `z` and `δ` and not on the basis. -/
theorem IsGoodWeight.eventually_bergmanFun_le (hφ : IsGoodWeight φ ε L) (z : Cn n) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ k : ℕ in atTop, ∀ e, IsPolyONB volume φ k e →
      (Fintype.card (Idx n k) : ℝ)⁻¹ * bergmanFun φ k e z ≤ maDensity φ z + δ := by
  have hφc : ContDiff ℝ ∞ φ := hφ.isSmoothPsh.contDiff
  set H := complexHessian φ z
  set c : ℝ := n.factorial / Real.pi ^ n with hc
  have : 0 < c := by positivity
  -- the perturbation `η` of the Hessian
  obtain ⟨η, hη, hηδ⟩ : ∃ η > (0 : ℝ),
      c * (H + (η : ℂ) • 1).det.re < maDensity φ z + δ := by
    have hcont : Continuous fun η : ℝ ↦ c * (H + (η : ℂ) • 1).det.re :=
      continuous_const.mul (Complex.continuous_re.comp (Continuous.matrix_det (by fun_prop)))
    have h0 : c * (H + ((0 : ℝ) : ℂ) • 1).det.re < maDensity φ z + δ := by
      rw [Complex.ofReal_zero, zero_smul, add_zero]
      exact lt_add_of_pos_right _ hδ
    have h := (hcont.tendsto 0).eventually_lt_const h0
    obtain ⟨η, h1, h2⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    exact ⟨η, h2, h1⟩
  set Hη := H + (η : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hHηpos : Hη.PosDef :=
    Matrix.PosDef.posSemidef_add (hφ.isSmoothPsh.posSemidef z)
      (Matrix.PosDef.one.smul (by exact_mod_cast hη))
  have hΦc := continuous_hermForm Hη
  -- the Gaussian integral
  have hgauss : ∫ w : Cn n, Real.exp (-hermForm Hη w) = Real.pi ^ n / Hη.det.re :=
    integral_exp_neg_hermitian hHηpos
  have hdet : 0 < Hη.det.re := (Complex.pos_iff.1 hHηpos.det_pos).1
  have hgi : Integrable fun w : Cn n ↦ Real.exp (-hermForm Hη w) := by
    by_contra h
    rw [integral_undef h] at hgauss
    exact (div_pos (pow_pos Real.pi_pos n) hdet).ne hgauss
  -- the bound for the polynomials
  obtain ⟨ρ, hρ, ℓ, Q, hQc, hQsmul, hTaylor⟩ := exists_taylor_hermForm hφc z hη
  set J : ℕ → ℝ := fun k ↦ ∫ w in ball (0 : Cn n) ρ, Real.exp (-(k * hermForm Hη w))
  have hJ0 (k : ℕ) : 0 < J k := setIntegral_exp_neg_pos hΦc hρ k
  have hscale : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ n * J k) atTop (𝓝 (Real.pi ^ n / Hη.det.re)) :=
    hgauss ▸ tendsto_pow_mul_setIntegral_exp_neg (hermForm_smul Hη) hgi hρ
  -- conclusion
  have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ n / Fintype.card (Idx n k) * ((k : ℝ) ^ n * J k)⁻¹)
      atTop (𝓝 (c * Hη.det.re)) := by
    have h := (tendsto_pow_div_card_idx n).mul
      (hscale.inv₀ (div_pos (pow_pos Real.pi_pos n) hdet).ne')
    convert h using 2
    rw [hc, inv_div]
    ring
  filter_upwards [hlim.eventually_le_const hηδ, eventually_gt_atTop 0] with k h1 hk e he
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hN := cast_card_idx_pos n k
  have h3 : bergmanFun φ k e z ≤ (J k)⁻¹ :=
    he.bergmanFun_le fun p hp ↦
      sq_norm_polyEval_mul_exp_le hΦc (hermForm_smul Hη) ℓ hQc hQsmul hρ hTaylor k p
        (he.isAdmissible.integrable p hp)
  refine (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hN.le)).trans (le_of_eq_of_le ?_ h1)
  have := (hJ0 k).ne'
  field_simp

/-- The measure theory in `IsGoodWeight.eventually_le_integral_bergman`: functions `g k ≥ 0` of
integral one, dominated by an integrable function and asymptotically at most `h` at every point. -/
private lemma eventually_le_integral_mul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : ℕ → α → ℝ} {G h f : α → ℝ} {F I δ : ℝ} (hgi : ∀ᶠ k in atTop, Integrable (g k) ν)
    (h1 : ∀ᶠ k in atTop, ∫ z, g k z ∂ν = 1) (hG : Integrable G ν)
    (hdom : ∀ᶠ k in atTop, ∀ z, g k z ≤ G z) (hG0 : ∀ z, 0 ≤ G z) (hh : Integrable h ν)
    (hh0 : ∀ z, 0 ≤ h z) (hI : ∫ z, h z ∂ν ≤ I)
    (hlim : ∀ z, ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, g k z ≤ h z + ε)
    (hf : AEStronglyMeasurable f ν) (h0 : ∀ z, 0 ≤ f z) (hF : ∀ z, f z ≤ F) (hF0 : 0 ≤ F)
    (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∫ z, f z * h z ∂ν - F * (I - 1) - δ ≤ ∫ z, f z * g k z ∂ν := by
  have hpos : Tendsto (fun k ↦ F * ∫ z, max (g k z - h z) 0 ∂ν) atTop (𝓝 (F * 0)) := by
    refine Tendsto.const_mul F ?_
    have key : Tendsto (fun k ↦ ∫ z, max (g k z - h z) 0 ∂ν) atTop (𝓝 (∫ _, (0 : ℝ) ∂ν)) := ?_
    · simpa using key
    refine tendsto_integral_filter_of_dominated_convergence G ?_ ?_ hG ?_
    · filter_upwards [hgi] with k hk
      exact (hk.sub hh).pos_part.aestronglyMeasurable
    · filter_upwards [hdom] with k hk
      refine .of_forall fun z ↦ ?_
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [hk z, hh0 z]) (hG0 z)
    · refine .of_forall fun z ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      filter_upwards [hlim z (ε / 2) (half_pos hε)] with k hk
      rw [Real.dist_0_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_lt (by linarith) hε
  rw [mul_zero] at hpos
  have hb : ∀ᵐ z ∂ν, ‖f z‖ ≤ F := .of_forall fun z ↦ by rw [Real.norm_of_nonneg (h0 z)]; exact hF z
  filter_upwards [hgi, h1, hpos.eventually_lt_const hδ] with k hk hk1 hk2
  have hfg := hk.bdd_mul hf hb
  have hfh := hh.bdd_mul hf hb
  have hp : Integrable (fun z ↦ F * max (g k z - h z) 0) ν := (hk.sub hh).pos_part.const_mul F
  -- `F g - f g ≤ F h - f h + F (g - h)⁺`
  have h3 : ∫ z, (F * g k z - f z * g k z) ∂ν ≤
      ∫ z, (F * h z - f z * h z + F * max (g k z - h z) 0) ∂ν := by
    refine integral_mono ((hk.const_mul F).sub hfg) (((hh.const_mul F).sub hfh).add hp) fun z ↦ ?_
    beta_reduce
    have h4 := le_max_left (g k z - h z) 0
    have h5 := le_max_right (g k z - h z) 0
    nlinarith [mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 (hF z)), mul_nonneg (h0 z) h5]
  rw [integral_sub (hk.const_mul F) hfg,
    integral_add (f := fun z ↦ F * h z - f z * h z) ((hh.const_mul F).sub hfh) hp,
    integral_sub (hh.const_mul F) hfh, integral_const_mul, integral_const_mul, integral_const_mul,
    hk1] at h3
  have := mul_le_mul_of_nonneg_left hI hF0
  linarith

/-- **The Bergman measures of a good weight**: if `f` is continuous and `0 ≤ f ≤ F`, then for large
`k` the integral `N_k⁻¹ ∫ f B_k` is at least `∫ f maDensity φ - F (Lⁿ - 1) - δ`. The error
`F (Lⁿ - 1)` appears because the mass of the Monge–Ampère measure is at most `Lⁿ`. -/
theorem IsGoodWeight.eventually_le_integral_bergman (hφ : IsGoodWeight φ ε L) (hε : 0 < ε)
    {f : Cn n → ℝ} (hf : Continuous f) {F : ℝ} (h0 : ∀ z, 0 ≤ f z)
    (hF : ∀ z, f z ≤ F) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ e, IsPolyONB volume φ k e →
      (∫ z, f z * maDensity φ z) - F * (L ^ n - 1) - δ ≤
        (Fintype.card (Idx n k) : ℝ)⁻¹ * ∫ z, f z * bergmanFun φ k e z := by
  classical
  obtain ⟨G, hG, hGk⟩ := hφ.exists_majorant hε
  have had : ∀ᶠ k : ℕ in atTop, IsAdmissible volume φ k :=
    (eventually_add_one_le_mul n hε).mono fun k hk ↦ hφ.isAdmissible (by linarith)
  -- a basis for every admissible `k`
  let e₀ : (k : ℕ) → Idx n k → MvPolynomial (Fin n) ℂ := fun k ↦
    if h : IsAdmissible volume φ k then h.exists_isPolyONB.choose else 0
  have he₀ : ∀ k, IsAdmissible volume φ k → IsPolyONB volume φ k (e₀ k) := fun k h ↦ by
    simp only [e₀, dite_eq_left h]; exact h.exists_isPolyONB.choose_spec
  have hN := cast_card_idx_pos n
  set g : ℕ → Cn n → ℝ := fun k z ↦ (Fintype.card (Idx n k) : ℝ)⁻¹ * bergmanFun φ k (e₀ k) z
  have hg0 : ∀ k z, 0 ≤ g k z := fun k z ↦
    mul_nonneg (inv_nonneg.2 (hN k).le) (bergmanFun_nonneg _ _ _ _)
  have hdom : ∀ᶠ k in atTop, ∀ z, g k z ≤ G z := by
    filter_upwards [hGk, had] with k h1 h2 using h1 _ (he₀ k h2)
  obtain ⟨k₁, hk₁⟩ := hdom.exists
  have hm : Integrable (maDensity φ) ∧ ∫ z, maDensity φ z ≤ L ^ n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using hφ.isSmoothPsh.integral_maDensity_le (le_max_right L 0)
        (hφ.upper.mono (le_max_left L 0))
    · exact hφ.isSmoothPsh.integral_maDensity_le (by linarith [hφ.one_add_le hn]) hφ.upper
  have key := eventually_le_integral_mul (ν := volume) (g := g) (G := G) (h := maDensity φ)
    (f := f) (F := F) (I := L ^ n) (δ := δ) ?_ ?_ hG hdom (fun z ↦ (hg0 k₁ z).trans (hk₁ z)) hm.1
    hφ.isSmoothPsh.maDensity_nonneg hm.2 ?_ hf.aestronglyMeasurable h0 hF
    ((h0 0).trans (hF 0)) hδ
  · filter_upwards [key, had] with k hk h2 e he
    refine hk.trans_eq ?_
    rw [← integral_const_mul, he.bergmanFun_eq (he₀ k h2)]
    exact integral_congr_ae (.of_forall fun z ↦ by simp only [g]; ring)
  · filter_upwards [had] with k h2 using (he₀ k h2).integral_bergmanFun.1.const_mul _
  · filter_upwards [had] with k h2
    simp only [g]
    rw [integral_const_mul, (he₀ k h2).integral_bergmanFun.2, inv_mul_cancel₀ (hN k).ne']
  · intro z δ' hδ'
    filter_upwards [hφ.eventually_bergmanFun_le z hδ', had] with k h1 h2 using h1 _ (he₀ k h2)

end AnalysisToolkit.Pluripotential
