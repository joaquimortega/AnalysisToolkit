/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Pluripotential.Envelope
public import AnalysisToolkit.Pluripotential.Gram
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Good weights: uniform bounds of the Bergman functions

Let `φ` be a good weight on `ℂⁿ`: smooth, plurisubharmonic and with
`(1 + ε) log (1 + |z|²) - C ≤ φ ≤ L log (1 + |z|²) + C`. Let `B_k` be the Bergman function of the
polynomials of degree at most `k` for the weight `k φ` and Lebesgue measure, and `N_k` their
dimension.

* `IsGoodWeight.isAdmissible`: the basis exists if `n < k ε`.
* `IsGoodWeight.exists_sq_norm_le`: `|p|² e^{-kφ} ≤ C kⁿ ∫ |p|² e^{-kφ}` on compact sets, by the
  sub-mean value property on balls of radius `k ^ (-1/2)`.
* `IsGoodWeight.exists_majorant`: the functions `N_k⁻¹ B_k` have a common integrable majorant.

**Provenance.** The first part of `Pluripotential/Bergman.lean` of MR4348905 (same author,
Apache-2.0). The condition on `k` is `n < k ε` instead of `n + 1 ≤ k ε`,
`sq_norm_mul_setIntegral_le` was the private lemma `sq_norm_mul_le_integral`, and
`IsGoodWeight.one_add_le` is new.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace AnalysisToolkit.Pluripotential

variable {n : ℕ}

variable {φ : Cn n → ℝ} {ε L : ℝ}

/-- The real dimension of `ℂⁿ` is `2n`. -/
theorem finrank_real_Cn : Module.finrank ℝ (Cn n) = 2 * n := by
  rw [finrank_real_of_complex, finrank_euclideanSpace_fin]

/-- The function `exp (a - b log (1 + |z|²))` is integrable on `ℂⁿ` if `b > n`. -/
theorem integrable_exp_sub_mul_logWeight (a : ℝ) {b : ℝ} (hb : (n : ℝ) < b) :
    Integrable fun z : Cn n ↦ Real.exp (a - b * logWeight z) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Cn n) (μ := volume) (r := 2 * b)
    (by rw [finrank_real_Cn]; push_cast; linarith)
  refine (h.const_mul (Real.exp a)).congr (.of_forall fun z ↦ ?_)
  beta_reduce
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, logWeight]
  congr 1
  ring

/-- If `n < k ε` then `k ≠ 0`. -/
private lemma ne_zero_of_lt_mul {n k : ℕ} {ε : ℝ} (hk : (n : ℝ) < k * ε) : k ≠ 0 := by
  rintro rfl
  rw [Nat.cast_zero, zero_mul] at hk
  linarith [n.cast_nonneg (α := ℝ)]

/-- For `ε > 0` the condition `n + 1 ≤ k ε` holds for all large `k`. -/
theorem eventually_add_one_le_mul (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (n + 1 : ℝ) ≤ k * ε :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const hε).eventually_ge_atTop _

/-- The Bergman function of a finite family of polynomials is continuous if the weight is. -/
theorem continuous_bergmanFun {φ : Cn n → ℝ} (hφ : Continuous φ) (k : ℕ)
    (e : Idx n k → MvPolynomial (Fin n) ℂ) : Continuous (bergmanFun φ k e) := by
  unfold bergmanFun
  exact (continuous_finsetSum _ fun i _ ↦ (continuous_polyEval (e i)).norm.pow 2).mul
    (by fun_prop)

/-- A polynomial grows at most like `(1 + ‖z‖²) ^ (deg / 2)`, with the constant given by a bound on
the unit ball. -/
private lemma sq_norm_polyEval_le_of_ball {p : MvPolynomial (Fin n) ℂ} {k : ℕ}
    (hp : p.totalDegree ≤ k) (hk : k ≠ 0) {M : ℝ} (hM : 0 < M)
    (h : ∀ z ∈ closedBall (0 : Cn n) 1, ‖polyEval p z‖ ^ 2 ≤ M) (z : Cn n) :
    ‖polyEval p z‖ ^ 2 ≤ M * Real.exp (k * logWeight z) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hB : Real.exp (k * (Real.log M / k)) = M := by
    rw [mul_div_cancel₀ _ hk', Real.exp_log hM]
  refine (sq_norm_polyEval_le hp (a := 0) (r := 1) (B := Real.log M / k) one_pos
    (fun w hw ↦ (h w hw).trans_eq hB.symm) z).trans ?_
  rw [mul_add, Real.exp_add, hB, sub_zero, div_one]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))) hM.le
  have h2 : max 1 ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ 2 := by
    rcases max_cases 1 ‖z‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg ‖z‖]
  calc 2 * Real.log (max 1 ‖z‖) = Real.log (max 1 ‖z‖ ^ 2) := by
        rw [Real.log_pow]; norm_num
    _ ≤ logWeight z := Real.log_le_log (by positivity) h2

/-- For `n ≥ 1` the bounds of a good weight are compatible only if `1 + ε ≤ L`. -/
theorem IsGoodWeight.one_add_le (hφ : IsGoodWeight φ ε L) (hn : n ≠ 0) : 1 + ε ≤ L := by
  obtain ⟨C, hC⟩ := hφ.lower
  obtain ⟨D, hD⟩ := hφ.upper
  by_contra! h
  obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  set A := Real.exp ((C + D + 1) / (1 + ε - L)) with hA
  set z : Cn n := EuclideanSpace.single i (A : ℂ)
  have hz : ‖z‖ = A := by
    rw [PiLp.norm_single, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 := (hC z).trans (hD z)
  have h2 : (C + D + 1) / (1 + ε - L) ≤ logWeight z := by
    rw [logWeight, hz, Real.le_log_iff_exp_le (by positivity), ← hA]
    nlinarith [sq_nonneg (A - 1)]
  rw [div_le_iff₀ (by linarith)] at h2
  linarith

/-- For a good weight `φ`, and `n < k ε`, the pair of Lebesgue measure and `φ` is admissible: the
polynomials of degree at most `k` are square integrable for `e^{-kφ} dV`. -/
theorem IsGoodWeight.isAdmissible (hφ : IsGoodWeight φ ε L) {k : ℕ} (hk : (n : ℝ) < k * ε) :
    IsAdmissible volume φ k := by
  have hk0 := ne_zero_of_lt_mul hk
  obtain ⟨C, hC⟩ := hφ.lower
  have hcont (p : MvPolynomial (Fin n) ℂ) :
      Continuous fun z ↦ ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) := by
    have := hφ.isSmoothPsh.contDiff.continuous
    exact ((continuous_polyEval p).norm.pow 2).mul (by fun_prop)
  have hint : ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k →
      Integrable (fun z ↦ ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z))) := by
    intro p hp
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Cn n) 1).exists_bound_of_continuousOn
      ((continuous_polyEval p).norm.pow 2).continuousOn
    have hM' : ∀ z ∈ closedBall (0 : Cn n) 1, ‖polyEval p z‖ ^ 2 ≤ max M 1 := fun z hz ↦
      ((Real.le_norm_self _).trans (hM z hz)).trans (le_max_left _ _)
    have hg := (integrable_exp_sub_mul_logWeight (n := n) (k * C) (b := k * ε)
      hk).const_mul (max M 1)
    refine hg.mono' (hcont p).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := sq_norm_polyEval_le_of_ball hp hk0 (by positivity) hM' z
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (hC z) (Nat.cast_nonneg (α := ℝ) k)
    linarith
  refine ⟨hint, fun p hp h0 ↦ ?_⟩
  rw [integral_pos_iff_support_of_nonneg (fun z ↦ by positivity) (hint p hp)]
  refine (hcont p).isOpen_support.measure_pos volume ?_
  obtain ⟨x, hx⟩ : ∃ x : Fin n → ℂ, MvPolynomial.eval x p ≠ 0 := by
    by_contra! h
    exact h0 (MvPolynomial.funext fun x ↦ by rw [h x, map_zero])
  refine ⟨WithLp.toLp 2 x, mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hx))
    (Real.exp_ne_zero _)⟩

/-- A polynomial is holomorphic on every complex line. -/
theorem differentiable_polyEval_line (p : MvPolynomial (Fin n) ℂ) (z w : Cn n) :
    Differentiable ℂ fun ζ : ℂ ↦ polyEval p (z + ζ • w) := by
  obtain ⟨q, -, hq⟩ := exists_polynomial_line le_rfl (p := p) z w
  simp only [← hq]
  exact q.differentiable

/-- The integral of `f g` over a centred ball does not change under a rotation which preserves
`g`. -/
private lemma setIntegral_ball_comp_smul {f g : Cn n → ℝ} {c : ℂ} (hc : ‖c‖ = 1)
    (hg : ∀ w, g (c • w) = g w) (ρ : ℝ) :
    ∫ w in ball 0 ρ, f (c • w) * g w = ∫ w in ball 0 ρ, f w * g w := by
  have h0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
  let A : Cn n ≃ₗᵢ[ℝ] Cn n :=
    { (LinearEquiv.smulOfNeZero ℂ (Cn n) c h0).restrictScalars ℝ with
      norm_map' := fun w ↦ by
        -- the underlying map is `w ↦ c • w`
        change ‖c • w‖ = ‖w‖
        rw [norm_smul, hc, one_mul] }
  have hA (w : Cn n) : A w = c • w := rfl
  have hpre : A ⁻¹' ball 0 ρ = ball 0 ρ := by
    ext w
    simp
  have h := A.measurePreserving.setIntegral_preimage_emb
    A.toHomeomorph.measurableEmbedding (fun w ↦ f w * g w) (ball 0 ρ)
  rw [hpre] at h
  simpa only [hA, hg] using h

/-- The sub-mean value property of `|F|²` on the ball of radius `ρ` and centre `0`, integrated
against a weight `g ≥ 0` which is invariant under the rotations `w ↦ e^{iθ} w`:
`|F 0|² ∫ g ≤ ∫ |F|² g`, for `F` continuous on `ℂⁿ` and holomorphic on the complex lines through
`0`. -/
theorem sq_norm_mul_setIntegral_le {F : Cn n → ℂ} (hF : Continuous F)
    (hd : ∀ w, Differentiable ℂ fun ζ : ℂ ↦ F (ζ • w)) {g : Cn n → ℝ} (hg : Continuous g)
    (hg0 : ∀ w, 0 ≤ g w) (hinv : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ w, g (ζ • w) = g w) (ρ : ℝ) :
    ‖F 0‖ ^ 2 * ∫ w in ball 0 ρ, g w ≤ ∫ w in ball 0 ρ, ‖F w‖ ^ 2 * g w := by
  set I := ∫ w in ball 0 ρ, ‖F w‖ ^ 2 * g w
  set c : ℝ → ℂ := fun θ ↦ Complex.exp (θ * Complex.I) with hc
  have hc1 (θ : ℝ) : ‖c θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hcc : Continuous c := by fun_prop
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hball {f : Cn n → ℝ} (hf : Continuous f) : IntegrableOn f (ball 0 ρ) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set
      ball_subset_closedBall
  -- the integral does not change under the rotations
  have hrot (θ : ℝ) : ∫ w in ball 0 ρ, ‖F (c θ • w)‖ ^ 2 * g w = I :=
    setIntegral_ball_comp_smul (f := fun w ↦ ‖F w‖ ^ 2) (hc1 θ) (hinv _ (hc1 θ)) ρ
  -- the sub-mean value property on a circle
  have hsub (w : Cn n) : ‖F 0‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F (c θ • w)‖ ^ 2 := by
    have h := (((hd w).pow 2).diffContOnCl (s := ball 0 |1|)).circleAverage
    rw [Real.circleAverage_def] at h
    have h' := congrArg norm h
    simp only [circleMap_zero, Complex.ofReal_one, one_mul, Pi.pow_apply, zero_smul,
      norm_smul, norm_inv, Real.norm_of_nonneg hπ, norm_pow] at h'
    rw [← h']
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hπ)
    refine (intervalIntegral.norm_integral_le_integral_norm hπ).trans_eq ?_
    simp only [norm_pow, hc]
  have hjoint : Continuous fun q : ℝ × Cn n ↦ ‖F (c q.1 • q.2)‖ ^ 2 * g q.2 := by fun_prop
  have h1 : ∫ w in ball 0 ρ, ‖F 0‖ ^ 2 * g w ≤ ∫ w in ball 0 ρ,
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F (c θ • w)‖ ^ 2 * g w := by
    refine setIntegral_mono_on (hball (by fun_prop)) (hball ?_) measurableSet_ball fun w _ ↦ ?_
    · refine continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
      exact hjoint.comp continuous_swap
    · rw [intervalIntegral.integral_mul_const, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hsub w) (hg0 w)
  have hswap : ∫ w in ball 0 ρ, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F (c θ • w)‖ ^ 2 * g w =
      ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ w in ball 0 ρ, ‖F (c θ • w)‖ ^ 2 * g w := by
    refine (MeasureTheory.intervalIntegral_integral_swap ?_).symm
    rw [uIoc_of_le hπ, Measure.prod_restrict]
    exact (hjoint.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall (0 : Cn n) ρ))).mono_set
      (prod_mono Ioc_subset_Icc_self ball_subset_closedBall)
  rw [integral_const_mul, integral_const_mul, hswap] at h1
  simp only [hrot, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  rwa [inv_mul_cancel_left₀ (by positivity)] at h1

/-- A smooth function lies below its linear part plus `M |w|²`, uniformly on the compact sets and
for `|w| ≤ 1`. -/
private lemma exists_le_add_fderiv_add_sq {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) {S : Set (Cn n)}
    (hS : IsCompact S) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ S, ∀ w : Cn n, ‖w‖ ≤ 1 →
      u (z + w) ≤ u z + fderiv ℝ u z w + M * ‖w‖ ^ 2 := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (WithTop.coe_le_coe.2 le_top)
  obtain ⟨M, hM⟩ := (hS.cthickening (r := 1)).exists_bound_of_continuousOn
    (hD.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z hz w hw ↦ ?_⟩
  have hsub : closedBall z 1 ⊆ cthickening 1 S := closedBall_subset_cthickening hz 1
  have hzm : z ∈ closedBall z 1 := mem_closedBall_self zero_le_one
  have hDlip (x : Cn n) (hx : x ∈ closedBall z 1) :
      ‖fderiv ℝ u x - fderiv ℝ u z‖ ≤ max M 0 * ‖x - z‖ :=
    (convex_closedBall z 1).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ (hD.differentiable one_ne_zero).differentiableAt)
      (fun y hy ↦ (hM y (hsub hy)).trans (le_max_left _ _)) hzm hx
  have hsub' : closedBall z ‖w‖ ⊆ closedBall z 1 := closedBall_subset_closedBall hw
  have h := (convex_closedBall z ‖w‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x ↦ u x - fderiv ℝ u z x) (f' := fun x ↦ fderiv ℝ u x - fderiv ℝ u z)
    (C := max M 0 * ‖w‖) (x := z) (y := z + w)
    (fun x _ ↦ (((hu.differentiable (by simp)).differentiableAt.hasFDerivAt).sub
      (fderiv ℝ u z).hasFDerivAt).hasFDerivWithinAt)
    (fun x hx ↦ (hDlip x (hsub' hx)).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_iff_norm.1 hx) (le_max_right _ _)))
    (mem_closedBall_self (norm_nonneg w)) (by simp)
  rw [add_sub_cancel_left, map_add, Real.norm_eq_abs] at h
  have h1 := (le_abs_self _).trans h
  rw [mul_assoc, ← sq] at h1
  linarith

/-- The volume of a ball of `ℂⁿ`. -/
private lemma measureReal_ball_Cn {r : ℝ} (hr : 0 < r) :
    volume.real (ball (0 : Cn n) r) = (r ^ 2) ^ n * volume.real (ball (0 : Cn n) 1) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume 0 hr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), finrank_real_Cn, pow_mul]

/-- The unit ball of `ℂⁿ` has positive volume. -/
private lemma measureReal_ball_one_pos : 0 < volume.real (ball (0 : Cn n) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

/-- The polynomial `p`, translated to `z` and multiplied by the holomorphic exponential which
removes the linear part `λ` of the weight. -/
private lemma exists_twisted_polyEval (p : MvPolynomial (Fin n) ℂ) (z : Cn n) (lam : Cn n →L[ℝ] ℝ)
    (k : ℕ) : ∃ F : Cn n → ℂ, Continuous F ∧ (∀ w, Differentiable ℂ fun ζ : ℂ ↦ F (ζ • w)) ∧
      ∀ w, ‖F w‖ ^ 2 = ‖polyEval p (z + w)‖ ^ 2 * Real.exp (-(k * lam w)) := by
  set ℓ : Cn n →L[ℂ] ℂ := StrongDual.extendRCLike (𝕜 := ℂ) lam with hℓ
  have hℓre (w : Cn n) : (ℓ w).re = lam w := by
    simp [hℓ, StrongDual.extendRCLike_apply]
  set F : Cn n → ℂ := fun w ↦ polyEval p (z + w) * Complex.exp (-(k / 2 : ℂ) * ℓ w) with hF
  refine ⟨F, ((continuous_polyEval p).comp (by fun_prop)).mul (by fun_prop), fun w ↦ ?_,
    fun w ↦ ?_⟩
  · simp only [hF, map_smul]
    exact (differentiable_polyEval_line p z w).fun_mul (by fun_prop)
  have h : (-(k / 2 : ℂ) * ℓ w).re = -(k * lam w) / 2 := by
    have hc : (-(k / 2 : ℂ)) = ((-(k / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.re_ofReal_mul, hℓre]
    ring
  rw [hF, norm_mul, mul_pow, Complex.norm_exp, h, ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- A bound on a ball by a multiple of a translate of an integrable function `f ≥ 0` bounds the
integral on the ball. -/
private lemma setIntegral_le_exp_mul_integral {F : Cn n → ℂ} {f : Cn n → ℝ} {z : Cn n} {E r : ℝ}
    (hF : Continuous F) (hfi : Integrable f) (h0 : ∀ w, 0 ≤ E * f w)
    (h : ∀ w ∈ ball (0 : Cn n) r, ‖F w‖ ^ 2 ≤ E * f (z + w)) :
    ∫ w in ball 0 r, ‖F w‖ ^ 2 ≤ E * ∫ w, f w := by
  have hfi' : Integrable fun w ↦ E * f (z + w) := (hfi.comp_add_left z).const_mul E
  refine (setIntegral_mono_on (g := fun w ↦ E * f (z + w))
    ((hF.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r) |>.mono_set ball_subset_closedBall)
    hfi'.integrableOn measurableSet_ball h).trans ?_
  refine (setIntegral_le_integral hfi' (.of_forall fun w ↦ h0 (z + w))).trans_eq ?_
  rw [integral_const_mul, integral_add_left_eq_self f z]

/-- The local upper bound for the polynomials, uniform on a compact set `S`: `|p|² e^{-kφ} ≤ C kⁿ ∫
|p|² e^{-kφ}` on `S` if `deg p ≤ k` and `n < k ε`. The constant `C` depends on `φ` and `S`, and not
on `k` and `p`. The proof is the sub-mean value property in a ball of radius `k ^ (-1/2)`. -/
theorem IsGoodWeight.exists_sq_norm_le (hφ : IsGoodWeight φ ε L) {S : Set (Cn n)}
    (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (n : ℝ) < k * ε → ∀ p : MvPolynomial (Fin n) ℂ,
      p.totalDegree ≤ k → ∀ z ∈ S, ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ≤
        C * (k : ℝ) ^ n * ∫ w, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) := by
  have hφc : ContDiff ℝ ∞ φ := hφ.isSmoothPsh.contDiff
  obtain ⟨M, hM0, hM⟩ := exists_le_add_fderiv_add_sq hφc hS
  set V : ℝ := volume.real (ball (0 : Cn n) 1)
  have hV0 : 0 < V := measureReal_ball_one_pos
  refine ⟨Real.exp M / V, by positivity, fun k hk p hp z hz ↦ ?_⟩
  have hk0 := ne_zero_of_lt_mul hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
  set r : ℝ := (Real.sqrt k)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hk1)
  have hr2 : r ^ 2 = (k : ℝ)⁻¹ := by rw [hr, inv_pow, Real.sq_sqrt (by positivity)]
  have hTaylor (w : Cn n) (hw : ‖w‖ ≤ r) : φ (z + w) ≤ φ z + fderiv ℝ φ z w + M * r ^ 2 :=
    (hM z hz w (hw.trans hr1)).trans (by gcongr)
  obtain ⟨F, hFc, hFd, hFsq⟩ := exists_twisted_polyEval p z (fderiv ℝ φ z) k
  have hmain := sq_norm_mul_setIntegral_le hFc hFd (g := fun _ ↦ 1) continuous_const
    (fun _ ↦ zero_le_one) (fun _ _ _ ↦ rfl) r
  simp only [mul_one, setIntegral_const, smul_eq_mul] at hmain
  have hF0 : ‖F 0‖ ^ 2 = ‖polyEval p z‖ ^ 2 := by rw [hFsq]; simp
  have hvol : volume.real (ball (0 : Cn n) r) = (k : ℝ)⁻¹ ^ n * V :=
    hr2 ▸ measureReal_ball_Cn hr0
  rw [hF0, hvol] at hmain
  set f : Cn n → ℝ := fun w ↦ ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) with hf
  have hfi : Integrable f := (hφ.isAdmissible hk).integrable p hp
  set E : ℝ := Real.exp M * Real.exp (k * φ z) with hE
  have hbound : ∫ w in ball 0 r, ‖F w‖ ^ 2 ≤ E * ∫ w, f w := by
    refine setIntegral_le_exp_mul_integral (z := z) hFc hfi (fun w ↦ by positivity) fun w hw ↦ ?_
    rw [hFsq, hE, hf]
    beta_reduce
    rw [mul_comm (Real.exp M * _), mul_assoc, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left (hTaylor w (mem_ball_zero_iff.1 hw).le)
      (Nat.cast_nonneg (α := ℝ) k)
    have h2 : (k : ℝ) * (M * r ^ 2) = M := by
      rw [hr2, mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]
    linarith
  have h := hmain.trans hbound
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  rw [inv_pow] at h
  have h' := mul_le_mul_of_nonneg_left h (div_nonneg hkn.le hV0.le)
  have h1 : (k : ℝ) ^ n / V * (‖polyEval p z‖ ^ 2 * (((k : ℝ) ^ n)⁻¹ * V)) =
      ‖polyEval p z‖ ^ 2 := by
    field_simp
  rw [h1] at h'
  refine h'.trans_eq ?_
  rw [hE]
  ring

/-- The decay of the Bergman function of a good weight at infinity, from the bound on the unit ball:
`B_k ≤ C₁ kⁿ e^{k (M + C - ε log (1 + |z|²))}`, where `φ ≤ M` on the unit ball and
`(1 + ε) log (1 + |z|²) - C ≤ φ`. -/
private lemma bergmanFun_le_exp_logWeight {k : ℕ} {e : Idx n k → MvPolynomial (Fin n) ℂ}
    (he : IsPolyONB volume φ k e) (hk0 : k ≠ 0) {C C₁ M : ℝ}
    (hC : ∀ z, (1 + ε) * logWeight z - C ≤ φ z) (hM : ∀ w ∈ closedBall (0 : Cn n) 1, φ w ≤ M)
    (hC₁0 : 0 < C₁) (hC₁ : ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k →
      ∀ w ∈ closedBall (0 : Cn n) 1, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) ≤
        C₁ * (k : ℝ) ^ n * ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * φ x))) (z : Cn n) :
    bergmanFun φ k e z ≤ C₁ * (k : ℝ) ^ n * Real.exp (k * (M + C - ε * logWeight z)) := by
  have hk0' : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)
  refine he.bergmanFun_le fun p hp ↦ ?_
  set I := ∫ w, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) with hI
  rcases eq_or_ne p 0 with rfl | hp0
  · have h0 : polyEval (0 : MvPolynomial (Fin n) ℂ) z = 0 := by simp [polyEval]
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul]
    refine mul_nonneg (by positivity) (integral_nonneg fun w ↦ ?_)
    exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hI0 : 0 < I := he.isAdmissible.pos p hp hp0
  have hball : ∀ w ∈ closedBall (0 : Cn n) 1,
      ‖polyEval p w‖ ^ 2 ≤ C₁ * (k : ℝ) ^ n * I * Real.exp (k * M) := fun w hw ↦ by
    have h := hC₁ p hp w hw
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (hM w hw) (Nat.cast_nonneg k))) (by positivity))
  have h2 := sq_norm_polyEval_le_of_ball hp hk0 (by positivity) hball z
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
  have h3 : Real.exp (k * M) * Real.exp (k * logWeight z) * Real.exp (-(k * φ z)) ≤
      Real.exp (k * (M + C - ε * logWeight z)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 := mul_le_mul_of_nonneg_left (hC z) hk0'.le
    linarith
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left h3
    (by positivity : 0 ≤ C₁ * (k : ℝ) ^ n * I)).trans_eq ?_)
  · ring
  · ring

/-- The Bergman function is at most `kⁿ` times a function independent of `k ≥ k₀`: a constant on
the ball of radius `e^{(M + C)/ε}` and the decay at infinity outside. -/
private lemma bergmanFun_le_pow_mul_indicator_add {k k₀ : ℕ}
    {e : Idx n k → MvPolynomial (Fin n) ℂ} (he : IsPolyONB volume φ k e) (hk0 : k ≠ 0)
    (hkk : k₀ ≤ k) {C C₁ C₂ M : ℝ} (hD0 : 0 ≤ M + C) (hε : 0 < ε)
    (hC : ∀ z, (1 + ε) * logWeight z - C ≤ φ z) (hM : ∀ w ∈ closedBall (0 : Cn n) 1, φ w ≤ M)
    (hC₁0 : 0 < C₁) (hC₁ : ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k →
      ∀ w ∈ closedBall (0 : Cn n) 1, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) ≤
        C₁ * (k : ℝ) ^ n * ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * φ x)))
    (hC₂0 : 0 < C₂) (hC₂ : ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k →
      ∀ w ∈ closedBall (0 : Cn n) (Real.exp ((M + C) / ε)),
        ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) ≤
          C₂ * (k : ℝ) ^ n * ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * φ x))) (z : Cn n) :
    bergmanFun φ k e z ≤ (k : ℝ) ^ n *
      ((closedBall (0 : Cn n) (Real.exp ((M + C) / ε))).indicator (fun _ ↦ C₂) z +
        C₁ * Real.exp (k₀ * (M + C - ε * logWeight z))) := by
  set D : ℝ := M + C
  set R : ℝ := Real.exp (D / ε)
  have hkn : (0 : ℝ) < (k : ℝ) ^ n :=
    pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)) n
  by_cases hz : z ∈ closedBall (0 : Cn n) R
  · have h1 : bergmanFun φ k e z ≤ C₂ * (k : ℝ) ^ n :=
      he.bergmanFun_le fun p hp ↦ hC₂ p hp z hz
    refine h1.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hkn.le
    rw [indicator_of_mem hz]
    exact le_add_of_nonneg_right (by positivity)
  have hDz : D - ε * logWeight z ≤ 0 := by
    rw [mem_closedBall_zero_iff, not_le] at hz
    have h1 : Real.exp (D / ε) ≤ 1 + ‖z‖ ^ 2 := by
      have h2 : (1 : ℝ) ≤ R := Real.one_le_exp (div_nonneg hD0 hε.le)
      nlinarith
    have h3 : D / ε ≤ logWeight z := (Real.le_log_iff_exp_le (by positivity)).2 h1
    rw [div_le_iff₀ hε] at h3
    linarith
  refine (bergmanFun_le_exp_logWeight he hk0 hC hM hC₁0 hC₁ z).trans ?_
  rw [mul_comm C₁, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hkn.le
  refine le_add_of_nonneg_of_le (indicator_nonneg (fun _ _ ↦ hC₂0.le) z)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁0.le)
  exact mul_le_mul_of_nonpos_right (by exact_mod_cast hkk) hDz

/-- The normalized Bergman functions `N_k⁻¹ B_k` of a good weight have a common integrable majorant
`G`, for all large `k`. -/
theorem IsGoodWeight.exists_majorant (hφ : IsGoodWeight φ ε L) (hε : 0 < ε) :
    ∃ G : Cn n → ℝ, Integrable G ∧
      ∀ᶠ k : ℕ in atTop, ∀ e, IsPolyONB volume φ k e →
        ∀ z, (Fintype.card (Idx n k) : ℝ)⁻¹ * bergmanFun φ k e z ≤ G z := by
  obtain ⟨C, hC⟩ := hφ.lower
  have hφc : Continuous φ := hφ.isSmoothPsh.contDiff.continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Cn n) 1).exists_bound_of_continuousOn
    hφc.continuousOn
  set D : ℝ := M + C
  have hMz (z : Cn n) (hz : z ∈ closedBall (0 : Cn n) 1) : φ z ≤ M :=
    (Real.le_norm_self _).trans (hM z hz)
  have hD0 : 0 ≤ D := by
    have h1 := hC 0
    have h2 := hMz 0 (mem_closedBall_self zero_le_one)
    have h3 : logWeight (0 : Cn n) = 0 := by simp [logWeight]
    rw [h3, mul_zero] at h1
    linarith
  obtain ⟨C₁, hC₁0, hC₁⟩ := hφ.exists_sq_norm_le (isCompact_closedBall (0 : Cn n) 1)
  set R : ℝ := Real.exp (D / ε)
  obtain ⟨C₂, hC₂0, hC₂⟩ := hφ.exists_sq_norm_le (isCompact_closedBall (0 : Cn n) R)
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge ((n + 2 : ℝ) / ε)
  have hk₀ε : (n + 2 : ℝ) ≤ k₀ * ε := (div_le_iff₀ hε).1 hk₀
  set A : ℝ := n.factorial + 1
  have : 0 < A := by positivity
  set G₁ : Cn n → ℝ := (closedBall (0 : Cn n) R).indicator fun _ ↦ C₂
  set G₂ : Cn n → ℝ := fun z ↦ C₁ * Real.exp (k₀ * (D - ε * logWeight z))
  have hG₁0 (z : Cn n) : 0 ≤ G₁ z := indicator_nonneg (fun _ _ ↦ hC₂0.le) z
  have hG₂0 (z : Cn n) : 0 ≤ G₂ z := by positivity
  have hG₁i : Integrable G₁ :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hG₂i : Integrable G₂ := by
    refine ((integrable_exp_sub_mul_logWeight (n := n) (k₀ * D) (b := k₀ * ε)
      (by linarith)).const_mul C₁).congr (.of_forall fun z ↦ ?_)
    simp only [G₂]
    ring_nf
  refine ⟨fun z ↦ A * (G₁ z + G₂ z), (hG₁i.add hG₂i).const_mul A, ?_⟩
  have hev : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ n / Fintype.card (Idx n k) ≤ A :=
    (tendsto_pow_div_card_idx n).eventually_le_const (lt_add_one _)
  filter_upwards [hev, eventually_ge_atTop k₀, eventually_ge_atTop 1] with k hkA hkk hk1 e he z
  have hk0 : k ≠ 0 := by omega
  have hkε : (n : ℝ) < k * ε := by
    have : (k₀ : ℝ) * ε ≤ k * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hkk) hε.le
    linarith
  have hN := cast_card_idx_pos n k
  have : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  suffices h : bergmanFun φ k e z ≤ (k : ℝ) ^ n * (G₁ z + G₂ z) by
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hN.le)).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right hkA (add_nonneg (hG₁0 z) (hG₂0 z))
  exact bergmanFun_le_pow_mul_indicator_add he hk0 hkk hD0 hε hC hMz hC₁0 (hC₁ k hkε)
    hC₂0 (fun p hp ↦ hC₂ k hkε p hp) z

end AnalysisToolkit.Pluripotential
