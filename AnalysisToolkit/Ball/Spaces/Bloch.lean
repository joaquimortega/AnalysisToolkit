/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.Involution.Basic
import AnalysisToolkit.Ball.Involution.Differential

/-!
# The Bloch space of the unit ball

`E` is a complex inner product space, in the applications `ℂⁿ`.

## Main definitions

* `AnalysisToolkit.Ball.blochSeminorm f = sup_{‖z‖ < 1} ‖Df(z) M_z‖`, the supremum of the invariant
  derivative, with `M_z = ballMetricRoot z`.
* `AnalysisToolkit.Ball.MemBloch f`: `f` is holomorphic in the ball and `blochSeminorm f < ∞`.

## Main results

* `blochSeminorm_comp_ballInvolution`: the seminorm is invariant under the involutions.
* `ofReal_mul_eNorm_fderiv_le_blochSeminorm`: `(1 - ‖z‖²) ‖Df(z)‖ ≤ blochSeminorm f`.
* `blochSeminorm_eq_zero_iff`: it vanishes exactly on the constants.
* `blochSeminorm_le_of_norm_le`, `memBloch_of_norm_le`: bounded holomorphic functions are in the
  Bloch space, and `‖f‖ ≤ K` gives `blochSeminorm f ≤ K`.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

@[expose] public noncomputable section

open Metric Set Filter
open scoped ENNReal Topology

namespace AnalysisToolkit.Ball

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {f g : E → F} {a z : E}

/-- The Bloch seminorm `sup_{‖z‖ < 1} ‖Df(z) M_z‖` of the ball. It is meant for holomorphic
functions: the derivative of a function that is not differentiable at a point is `0` there. -/
def blochSeminorm (f : E → F) : ℝ≥0∞ :=
  ⨆ z ∈ ball (0 : E) 1, ‖fderiv ℂ f z ∘L ballMetricRoot z‖ₑ

/-- `f` belongs to the Bloch space of the ball: it is holomorphic in the ball and its Bloch seminorm
is finite. -/
structure MemBloch (f : E → F) : Prop where
  /-- The function is holomorphic in the ball. -/
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  /-- The Bloch seminorm is finite. -/
  blochSeminorm_lt_top : blochSeminorm f < ∞

/-- The invariant derivative at a point of the ball is at most the Bloch seminorm. -/
theorem eNorm_fderiv_comp_ballMetricRoot_le (f : E → F) (hz : ‖z‖ < 1) :
    ‖fderiv ℂ f z ∘L ballMetricRoot z‖ₑ ≤ blochSeminorm f :=
  le_iSup₂ (f := fun z (_ : z ∈ ball (0 : E) 1) ↦ ‖fderiv ℂ f z ∘L ballMetricRoot z‖ₑ) z
    (mem_ball_zero_iff.2 hz)

/-- The Bloch seminorm depends only on the values in the ball. -/
theorem blochSeminorm_congr (h : EqOn f g (ball 0 1)) : blochSeminorm f = blochSeminorm g := by
  refine biSup_congr fun z hz ↦ ?_
  rw [(h.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).fderiv_eq]

/-- The Bloch seminorm of a constant is `0`. -/
@[simp]
theorem blochSeminorm_const (c : F) : blochSeminorm (fun _ : E ↦ c) = 0 := by
  simp [blochSeminorm, ← ofReal_norm]

/-- The Bloch seminorm of `0` is `0`. -/
@[simp]
theorem blochSeminorm_zero : blochSeminorm (0 : E → F) = 0 :=
  blochSeminorm_const 0

/-- Constants are in the Bloch space. -/
theorem memBloch_const (c : F) : MemBloch fun _ : E ↦ c :=
  ⟨differentiableOn_const c, by simp⟩

/-- `blochSeminorm (-f) = blochSeminorm f`. -/
@[simp]
theorem blochSeminorm_neg (f : E → F) : blochSeminorm (fun z ↦ -f z) = blochSeminorm f := by
  refine biSup_congr fun z _ ↦ ?_
  rw [fderiv_fun_neg, ContinuousLinearMap.neg_comp, eNorm_neg]

/-- `blochSeminorm (c f) = |c| blochSeminorm f`, for every `f`. -/
theorem blochSeminorm_const_smul (c : ℂ) (f : E → F) :
    blochSeminorm (fun z ↦ c • f z) = ‖c‖ₑ * blochSeminorm f := by
  simp_rw [blochSeminorm, ENNReal.mul_iSup]
  refine biSup_congr fun z _ ↦ ?_
  have h : fderiv ℂ (fun w ↦ c • f w) z = c • fderiv ℂ f z :=
    congrFun (fderiv_const_smul_field c) z
  rw [h, ContinuousLinearMap.smul_comp, eNorm_smul]

/-- The triangle inequality of the Bloch seminorm. -/
theorem blochSeminorm_add_le (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) :
    blochSeminorm (fun z ↦ f z + g z) ≤ blochSeminorm f + blochSeminorm g := by
  refine iSup₂_le fun z hz ↦ ?_
  have hz' := mem_ball_zero_iff.1 hz
  rw [fderiv_fun_add (hf.differentiableAt (isOpen_ball.mem_nhds hz))
    (hg.differentiableAt (isOpen_ball.mem_nhds hz)), ContinuousLinearMap.add_comp]
  exact (eNorm_add_le _ _).trans (add_le_add (eNorm_fderiv_comp_ballMetricRoot_le f hz')
    (eNorm_fderiv_comp_ballMetricRoot_le g hz'))

/-- Membership in the Bloch space depends only on the values in the ball. -/
theorem MemBloch.congr (hf : MemBloch f) (h : EqOn f g (ball 0 1)) : MemBloch g :=
  ⟨hf.differentiableOn.congr h.symm, blochSeminorm_congr h ▸ hf.blochSeminorm_lt_top⟩

/-- The Bloch space is closed under negation. -/
theorem MemBloch.neg (hf : MemBloch f) : MemBloch fun z ↦ -f z :=
  ⟨hf.differentiableOn.neg, (blochSeminorm_neg f).symm ▸ hf.blochSeminorm_lt_top⟩

/-- The sum of two Bloch functions is a Bloch function. -/
theorem MemBloch.add (hf : MemBloch f) (hg : MemBloch g) : MemBloch fun z ↦ f z + g z :=
  ⟨hf.differentiableOn.add hg.differentiableOn,
    (blochSeminorm_add_le hf.differentiableOn hg.differentiableOn).trans_lt
      (ENNReal.add_lt_top.2 ⟨hf.blochSeminorm_lt_top, hg.blochSeminorm_lt_top⟩)⟩

/-- The Bloch space is closed under differences. -/
theorem MemBloch.sub (hf : MemBloch f) (hg : MemBloch g) : MemBloch fun z ↦ f z - g z := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- A multiple of a Bloch function is a Bloch function. -/
theorem MemBloch.const_smul (hf : MemBloch f) (c : ℂ) : MemBloch fun z ↦ c • f z :=
  ⟨hf.differentiableOn.const_smul c, by
    rw [blochSeminorm_const_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top hf.blochSeminorm_lt_top⟩

/-- The involution `φ_a`, `‖a‖ < 1`, is differentiable at the points of the ball. -/
private theorem differentiableAt_involution (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (ballInvolution a) z :=
  (differentiableOn_ballInvolution ha).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))

/-- If `f ∘ φ_a` is differentiable at `z`, then `f` is differentiable at `φ_a z`. -/
private theorem differentiableAt_of_comp_involution (ha : ‖a‖ < 1) (hz : ‖z‖ < 1)
    (h : DifferentiableAt ℂ (fun w ↦ f (ballInvolution a w)) z) :
    DifferentiableAt ℂ f (ballInvolution a z) := by
  have hx := norm_ballInvolution_lt_one ha hz
  have h1 : DifferentiableAt ℂ (fun w ↦ f (ballInvolution a (ballInvolution a w)))
      (ballInvolution a z) := by
    refine DifferentiableAt.comp (ballInvolution a z)
      (g := fun w ↦ f (ballInvolution a w)) ?_ (differentiableAt_involution ha hx)
    rwa [ballInvolution_ballInvolution ha hz.le]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with w hw
  rw [ballInvolution_ballInvolution ha (mem_ball_zero_iff.1 hw).le]

/-- `blochSeminorm (f ∘ φ_a) ≤ blochSeminorm f`. -/
private theorem blochSeminorm_comp_le (f : E → F) (ha : ‖a‖ < 1) :
    blochSeminorm (fun w ↦ f (ballInvolution a w)) ≤ blochSeminorm f := by
  refine iSup₂_le fun z hz ↦ ?_
  have hz' := mem_ball_zero_iff.1 hz
  have hx := norm_ballInvolution_lt_one ha hz'
  by_cases hfx : DifferentiableAt ℂ f (ballInvolution a z)
  swap
  · have h : ¬ DifferentiableAt ℂ (fun w ↦ f (ballInvolution a w)) z := fun h ↦
      hfx (differentiableAt_of_comp_involution ha hz' h)
    rw [fderiv_zero_of_not_differentiableAt h, ContinuousLinearMap.zero_comp, ← ofReal_norm,
      norm_zero, ENNReal.ofReal_zero]
    exact zero_le
  obtain ⟨U, hU⟩ := exists_fderiv_ballInvolution_ballMetricRoot ha hz'
  have h : fderiv ℂ (fun w ↦ f (ballInvolution a w)) z ∘L ballMetricRoot z =
      (fderiv ℂ f (ballInvolution a z) ∘L ballMetricRoot (ballInvolution a z)) ∘L
        U.toContinuousLinearEquiv.toContinuousLinearMap := by
    have h5 : HasFDerivAt (fun w ↦ f (ballInvolution a w))
        (fderiv ℂ f (ballInvolution a z) ∘L fderiv ℂ (ballInvolution a) z) z :=
      hfx.hasFDerivAt.comp z (differentiableAt_involution ha hz').hasFDerivAt
    rw [h5.fderiv]
    ext1 v
    simp [hU]
  rw [h]
  refine le_trans ?_ (eNorm_fderiv_comp_ballMetricRoot_le f hx)
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    fun v ↦ ?_)
  -- the value of the composition is the value at `U v`
  change ‖(fderiv ℂ f (ballInvolution a z) ∘L ballMetricRoot (ballInvolution a z)) (U v)‖ ≤ _
  refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
  rw [U.norm_map]

/-- **The Bloch seminorm is invariant under the involutions** of the ball, for every `f`. -/
theorem blochSeminorm_comp_ballInvolution (ha : ‖a‖ < 1) (f : E → F) :
    blochSeminorm (fun w ↦ f (ballInvolution a w)) = blochSeminorm f := by
  refine le_antisymm (blochSeminorm_comp_le f ha) ?_
  refine le_of_eq_of_le (blochSeminorm_congr fun w hw ↦ ?_)
    (blochSeminorm_comp_le (fun w ↦ f (ballInvolution a w)) ha)
  rw [ballInvolution_ballInvolution ha (mem_ball_zero_iff.1 hw).le]

/-- `(1 - ‖z‖²) ‖Df(z)‖ ≤ blochSeminorm f` in the ball. -/
theorem ofReal_mul_eNorm_fderiv_le_blochSeminorm (f : E → F) (hz : ‖z‖ < 1) :
    ENNReal.ofReal (1 - ‖z‖ ^ 2) * ‖fderiv ℂ f z‖ₑ ≤ blochSeminorm f := by
  have ht : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  refine le_trans ?_ (eNorm_fderiv_comp_ballMetricRoot_le f hz)
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul ht.le]
  refine ENNReal.ofReal_le_ofReal ?_
  set L := fderiv ℂ f z ∘L ballMetricRoot z with hL
  rw [mul_comm, ← le_div_iff₀ ht]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h1 : ‖ballMetricRootInv z v‖ ≤ ‖v‖ / (1 - ‖z‖ ^ 2) := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    have h2 : ‖inner ℂ z v‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm z v) 2
    rw [norm_ballMetricRootInv_apply_sq hz, div_pow, div_add_div _ _ ht.ne' (pow_ne_zero 2 ht.ne'),
      div_le_div_iff₀ (mul_pos ht (pow_pos ht 2)) (pow_pos ht 2)]
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_pos ht 3).le
    nlinarith
  have h4 : fderiv ℂ f z v = L (ballMetricRootInv z v) := by
    rw [hL, ContinuousLinearMap.comp_apply, ballMetricRoot_ballMetricRootInv hz]
  rw [h4, div_mul_eq_mul_div, mul_div_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))

/-- The Bloch seminorm of a holomorphic function is `0` exactly if it is constant on the ball. -/
theorem blochSeminorm_eq_zero_iff (hf : DifferentiableOn ℂ f (ball 0 1)) :
    blochSeminorm f = 0 ↔ ∀ z ∈ ball (0 : E) 1, f z = f 0 := by
  refine ⟨fun h z hz ↦ ?_, fun h ↦ ?_⟩
  · have h0 : ∀ w ∈ ball (0 : E) 1, fderivWithin ℂ f (ball 0 1) w = 0 := fun w hw ↦ by
      have hw' := mem_ball_zero_iff.1 hw
      have h1 := ofReal_mul_eNorm_fderiv_le_blochSeminorm f hw'
      have ht : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      rw [h, nonpos_iff_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero, ← ofReal_norm,
        ENNReal.ofReal_eq_zero, norm_le_zero_iff] at h1
      rw [fderivWithin_of_isOpen isOpen_ball hw]
      exact h1.resolve_left ht.not_ge
    exact (convex_ball (0 : E) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) hf h0 hz
      (mem_ball_self one_pos)
  · rw [blochSeminorm_congr (g := fun _ ↦ f 0) h, blochSeminorm_const]

/-- The Cauchy estimate of the derivative at the origin of the ball. -/
private theorem norm_fderiv_zero_le (hg : DifferentiableOn ℂ g (ball 0 1)) {K : ℝ}
    (hK : ∀ z ∈ ball (0 : E) 1, ‖g z‖ ≤ K) : ‖fderiv ℂ g 0‖ ≤ K := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (mem_ball_self one_pos))
  refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmaps : MapsTo (fun w : ℂ ↦ w • v) (ball 0 ‖v‖⁻¹) (ball (0 : E) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_smul]
    exact (mul_lt_mul_of_pos_right hw hv0).trans_eq (inv_mul_cancel₀ hv0.ne')
  have hd : DifferentiableOn ℂ (fun w : ℂ ↦ g (w • v)) (ball 0 ‖v‖⁻¹) :=
    hg.comp (by fun_prop : Differentiable ℂ fun w : ℂ ↦ w • v).differentiableOn hmaps
  have hderiv : deriv (fun w : ℂ ↦ g (w • v)) 0 = fderiv ℂ g 0 v := by
    have h1 : HasFDerivAt g (fderiv ℂ g 0) ((0 : ℂ) • v) := by
      rw [zero_smul]
      exact (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasFDerivAt
    have h2 : HasDerivAt (fun w : ℂ ↦ w • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    exact (HasFDerivAt.comp_hasDerivAt (l := g) (f := fun w : ℂ ↦ w • v) 0 h1 h2).deriv
  rw [← hderiv]
  -- the estimate on the circles of radius `r < 1 / ‖v‖`
  have hr : ∀ᶠ r : ℝ in 𝓝[<] ‖v‖⁻¹, ‖deriv (fun w : ℂ ↦ g (w • v)) 0‖ ≤ K / r := by
    filter_upwards [Ioo_mem_nhdsLT (inv_pos.2 hv0)] with r hr
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr.1
      ⟨hd.mono (ball_subset_ball hr.2.le), hd.continuousOn.mono
        (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr.2))⟩ fun w hw ↦
      hK _ (hmaps ((sphere_subset_closedBall.trans (closedBall_subset_ball hr.2)) hw))
  have hlim : Tendsto (fun r : ℝ ↦ K / r) (𝓝[<] ‖v‖⁻¹) (𝓝 (K / ‖v‖⁻¹)) :=
    (tendsto_const_nhds.div tendsto_id (inv_pos.2 hv0).ne').mono_left nhdsWithin_le_nhds
  exact (ge_of_tendsto hlim hr).trans_eq (by rw [div_inv_eq_mul])

/-- A holomorphic function with `‖f‖ ≤ K` in the ball has Bloch seminorm at most `K`. The constant
cannot be improved: `f(z) = z` in the disc has `K = 1` and seminorm `1`. -/
theorem blochSeminorm_le_of_norm_le (hf : DifferentiableOn ℂ f (ball 0 1)) {K : ℝ}
    (hK : ∀ z ∈ ball (0 : E) 1, ‖f z‖ ≤ K) : blochSeminorm f ≤ ENNReal.ofReal K := by
  refine iSup₂_le fun z hz ↦ ?_
  have hz' := mem_ball_zero_iff.1 hz
  have h2 := norm_fderiv_zero_le (DifferentiableOn.comp_ballInvolution hf hz')
    fun w hw ↦ hK _ (mapsTo_ballInvolution hz' hw)
  have hfz : DifferentiableAt ℂ f (ballInvolution z 0) := by
    rw [ballInvolution_zero_right]
    exact hf.differentiableAt (isOpen_ball.mem_nhds hz)
  have h3 : fderiv ℂ (fun w ↦ f (ballInvolution z w)) 0 =
      -(fderiv ℂ f z ∘L ballMetricRoot z) := by
    have h4 := (differentiableAt_involution hz' (z := 0) (by simp)).hasFDerivAt
    rw [fderiv_ballInvolution_zero] at h4
    have h5 : HasFDerivAt (fun w ↦ f (ballInvolution z w))
        (fderiv ℂ f (ballInvolution z 0) ∘L (-ballMetricRoot z)) 0 :=
      hfz.hasFDerivAt.comp (0 : E) h4
    rw [h5.fderiv, ballInvolution_zero_right, ContinuousLinearMap.comp_neg]
  rw [h3, norm_neg] at h2
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h2

/-- A bounded holomorphic function of the ball is a Bloch function. -/
theorem memBloch_of_norm_le (hf : DifferentiableOn ℂ f (ball 0 1)) {K : ℝ}
    (hK : ∀ z ∈ ball (0 : E) 1, ‖f z‖ ≤ K) : MemBloch f :=
  ⟨hf, (blochSeminorm_le_of_norm_le hf hK).trans_lt ENNReal.ofReal_lt_top⟩

end AnalysisToolkit.Ball
