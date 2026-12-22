/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Integrals over the unit circle and polynomials off the circle

The modules of `AnalysisToolkit.CirclePolynomials` write integral norms on the unit circle with
Mathlib's `Real.circleAverage f 0 1`, that is, with respect to the **normalized** arc length
`dθ / 2π`. This file relates this form to the other usual ones.

## Main results

* `circleAverage_zero_one_eq_integral_circleExp`: `(2π)⁻¹ ∫₀^{2π} f(e^{iθ}) dθ`.
* `integral_circle_eq_circleAverage`: the integral for a Haar probability measure of `Circle`.
* `eLpNorm_comp_toCircle_eq_circleAverage`: the `L^p` seminorm on `AddCircle`.
* `circleAverage_comp_circle_mul`: invariance under rotations.
* `continuous_norm_rpow_sub_two_mul`, `mul_conj_norm_rpow_sub_two_mul`: the dual function
  `|z| ^ (p - 2) z` of `L^p`.
* `exists_trigPoly_norm_sub_le`: density of the trigonometric polynomials, for functions on the
  circle (a form of Mathlib's `AddCircle.span_fourier_closure_eq_top`).
* `norm_eval_le_of_forall_circle`, `norm_eval_le_mul_pow_of_forall_circle`,
  `norm_eval_le_mul_div_pow_of_forall_sphere`: bounds for a polynomial inside and outside a disc
  from a bound on its boundary.

For the integral over `AddCircle T` with its normalized Haar measure use Tau Ceti's
`AddCircle.integral_haarAddCircle_comp_toCircle`.

**Provenance.** `MarcinkiewiczZygmund/Basic.lean` of MR2312468 (same author, Apache-2.0); the
bridges between the forms of the integral are new.
-/

public section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Real Topology

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Forms of the integral over the circle -/

/-- `circleMap 0 r θ` in terms of `Circle.exp`. -/
theorem circleMap_zero_eq_mul_circleExp (r θ : ℝ) : circleMap 0 r θ = r * (Circle.exp θ : ℂ) := by
  rw [circleMap_zero, Circle.coe_exp]

/-- The circle average on the unit circle as `(2π)⁻¹ ∫₀^{2π} f(e^{iθ}) dθ`. -/
theorem circleAverage_zero_one_eq_integral_circleExp (f : ℂ → E) :
    Real.circleAverage f 0 1 = (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, f (Circle.exp θ) := by
  simp only [Real.circleAverage_def, circleMap_zero_eq_mul_circleExp, Complex.ofReal_one, one_mul]

/-- The integral for a Haar probability measure of `Circle` is the circle average on the unit
circle. -/
theorem integral_circle_eq_circleAverage (μ : Measure Circle) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] (f : ℂ → E) :
    ∫ z : Circle, f z ∂μ = Real.circleAverage f 0 1 := by
  set e : UnitAddCircle ≃ᵐ Circle :=
    (AddCircle.homeomorphCircle one_ne_zero).toMeasurableEquiv
  have heq (t : UnitAddCircle) : e t = AddCircle.toCircle t :=
    AddCircle.homeomorphCircle_apply one_ne_zero t
  set ν : Measure Circle := volume.map e
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply e.measurable .univ, preimage_univ, UnitAddCircle.measure_univ]⟩
  have : ν.IsMulLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    have h : (g * ·) ∘ e = e ∘ (e.symm g + ·) := by
      funext t
      simp only [Function.comp_apply, heq (e.symm g + t), AddCircle.toCircle_add,
        ← heq (e.symm g), e.apply_symm_apply, ← heq t]
    rw [Measure.map_map (measurable_const_mul g) e.measurable, h,
      ← Measure.map_map e.measurable (measurable_const_add _), map_add_left_eq_self]
  have hνμ : ν = μ := by
    have h := Measure.isMulLeftInvariant_eq_smul ν μ
    have h1 := congrArg (fun m : Measure Circle ↦ m univ) h
    simp only [smul_apply, measure_univ] at h1
    rw [ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    have h2 : ν.haarScalarFactor μ = 1 := by exact_mod_cast h1.symm
    exact h.trans (by rw [h2, one_smul])
  have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) f 0 1
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul] at h
  simp only [Complex.ofReal_one, one_mul, add_zero] at h
  rw [← hνμ, integral_map_equiv, ← h]
  simp only [heq]

/-- The `L^p` seminorm of a continuous function of the circle, on `AddCircle T` with its normalized
Haar measure, in terms of the circle average. -/
theorem eLpNorm_comp_toCircle_eq_circleAverage {F : Type*} [NormedAddCommGroup F]
    {T : ℝ} [Fact (0 < T)] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {f : ℂ → F}
    (hf : ContinuousOn f (sphere 0 1)) :
    eLpNorm (fun t : AddCircle T ↦ f (AddCircle.toCircle t)) p AddCircle.haarAddCircle =
      ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖f z‖ ^ p.toReal) 0 1 ^ p.toReal⁻¹) := by
  have hc : Continuous fun t : AddCircle T ↦ f (AddCircle.toCircle t) :=
    hf.comp_continuous (continuous_subtypeVal.comp AddCircle.continuous_toCircle) fun t ↦ by simp
  have hm : MemLp (fun t : AddCircle T ↦ f (AddCircle.toCircle t)) p AddCircle.haarAddCircle :=
    hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := T)
    (fun z ↦ ‖f z‖ ^ p.toReal) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at h
  rw [hm.eLpNorm_eq_integral_rpow_norm hp0 hp, h]

/-- Circle averages on the unit circle are invariant under rotations. -/
theorem circleAverage_comp_circle_mul (f : ℂ → E) (w : Circle) :
    Real.circleAverage (fun z ↦ f (w * z)) 0 1 = Real.circleAverage f 0 1 := by
  rw [Real.circleAverage_eq_integral_add (f := f) (Complex.arg w), Real.circleAverage_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [circleMap_zero_eq_mul_circleExp, Complex.ofReal_one, one_mul, add_comm θ,
    Circle.exp_add, Circle.exp_arg, Circle.coe_mul]

/-! ## The dual function of `z` for the exponent `p` -/

variable {p : ℝ}

/-- The map `z ↦ |z| ^ (p - 2) z` is continuous for `p > 1`. -/
theorem continuous_norm_rpow_sub_two_mul (hp : 1 < p) :
    Continuous fun x : ℂ ↦ ((‖x‖ ^ (p - 2) : ℝ) : ℂ) * x := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have hb : ∀ y : ℂ, ‖((‖y‖ ^ (p - 2) : ℝ) : ℂ) * y‖ ≤ ‖y‖ ^ (p - 1) := by
      intro y
      rcases eq_or_ne y 0 with rfl | hy
      · simp [Real.rpow_nonneg]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_add_one (norm_ne_zero_iff.2 hy)]
      exact le_of_eq (by ring_nf)
    have ht : Tendsto (fun y : ℂ ↦ ‖y‖ ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have := (continuous_norm (E := ℂ)).rpow_const (p := p - 1) fun _ ↦ Or.inr (by linarith)
      simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using this.tendsto 0
    simpa [ContinuousAt] using squeeze_zero_norm hb ht
  · exact (Complex.continuous_ofReal.continuousAt.comp
      (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 hx)))).mul
      continuousAt_id

/-- The modulus of `|z| ^ (p - 2) z` is `|z| ^ (p - 1)`, `p ≠ 1`. -/
theorem norm_norm_rpow_sub_two_mul {p : ℝ} (hp : p ≠ 1) (x : ℂ) :
    ‖((‖x‖ ^ (p - 2) : ℝ) : ℂ) * x‖ = ‖x‖ ^ (p - 1) := by
  rcases eq_or_ne x 0 with h | h
  · simp [h, Real.zero_rpow (sub_ne_zero.2 hp)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← Real.rpow_add_one (norm_ne_zero_iff.2 h)]
  ring_nf

/-- The pairing of `z` with `|z| ^ (p - 2) z` is `|z| ^ p`, `p ≠ 0`. For vectors of an inner product
space this is `TauCeti.inner_ofReal_rpow_sub_two_smul`. -/
theorem mul_conj_norm_rpow_sub_two_mul {p : ℝ} (hp : p ≠ 0) (x : ℂ) :
    x * (starRingEnd ℂ) (((‖x‖ ^ (p - 2) : ℝ) : ℂ) * x) = ((‖x‖ ^ p : ℝ) : ℂ) := by
  have : ‖x‖ ^ p = ‖x‖ ^ (p - 2) * ‖x‖ ^ 2 := by
    rcases eq_or_ne x 0 with h | h
    · simp [h, Real.zero_rpow hp]
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add (norm_pos_iff.2 h)]
    norm_num
  rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj', this]
  push_cast
  ring

/-! ## Trigonometric polynomials -/

/-- A function continuous on the circle is a uniform limit of trigonometric polynomials
(Weierstrass). -/
theorem exists_trigPoly_norm_sub_le {g : ℂ → ℂ} (hg : ContinuousOn g (sphere 0 1)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℤ → ℂ), ∀ z : Circle,
      ‖g z - ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k * (z : ℂ) ^ k‖ ≤ ε := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  set e : AddCircle (2 * π) ≃ₜ Circle := AddCircle.homeomorphCircle' with he
  have hcont : Continuous fun x ↦ g (e x) :=
    hg.comp_continuous (continuous_subtypeVal.comp e.continuous) fun x ↦ by simp
  set G : C(AddCircle (2 * π), ℂ) := ⟨_, hcont⟩ with hG
  have hmem : G ∈ closure (Submodule.span ℂ (range (@AddCircle.fourier (2 * π))) : Set _) := by
    rw [← Submodule.topologicalClosure_coe, AddCircle.span_fourier_closure_eq_top]
    trivial
  obtain ⟨f, hf, hd⟩ := Metric.mem_closure_iff.1 hmem ε hε
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  set N := l.support.sup Int.natAbs
  have hsub : l.support ⊆ Finset.Icc (-(N : ℤ)) N := fun k hk ↦ by
    have : k.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hk
    rw [Finset.mem_Icc]
    omega
  refine ⟨N, l, fun z ↦ ?_⟩
  have hz : AddCircle.toCircle (e.symm z) = z := by
    have h (x : AddCircle (2 * π)) : e x = AddCircle.toCircle x := by
      rw [he]
      induction x using QuotientAddGroup.induction_on with
      | H t =>
        rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul]
        rfl
    rw [← h, e.apply_symm_apply]
  have hfz : f (e.symm z) = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, l k * (z : ℂ) ^ k := by
    rw [← hl, Finsupp.sum_of_support_subset l hsub (fun k a ↦ a • AddCircle.fourier k)
      (fun _ _ ↦ zero_smul _ _),
      sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, smul_eq_mul, AddCircle.fourier_apply, AddCircle.toCircle_zsmul,
      hz, Circle.coe_zpow]
  have h := (ContinuousMap.dist_apply_le_dist (f := G) (g := f) (e.symm z)).trans hd.le
  rwa [dist_eq_norm, hfz, hG, ContinuousMap.coe_mk, e.apply_symm_apply] at h

/-! ## Polynomials off the circle -/

/-- A polynomial is continuous on the circle, as a function of the angle. -/
theorem continuous_eval_circleExp (q : ℂ[X]) :
    Continuous fun θ : ℝ ↦ q.eval (Circle.exp θ : ℂ) :=
  q.continuous.comp (continuous_subtypeVal.comp Circle.exp.continuous)

/-- The maximum principle: a bound for a polynomial on the circle holds in the closed disc. -/
theorem norm_eval_le_of_forall_circle {q : ℂ[X]} {M : ℝ} (hq : ∀ w : Circle, ‖q.eval (w : ℂ)‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖q.eval z‖ ≤ M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) isBounded_ball
    q.differentiable.diffContOnCl (fun w hw ↦ ?_) ?_
  · rw [frontier_ball _ one_ne_zero] at hw
    exact hq ⟨w, hw⟩
  · rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]

/-- The value of `q` in terms of the reflected polynomial `z ^ n q(1 / z)`. -/
theorem eval_eq_eval_reflect_mul_pow {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) {x : ℂ}
    (hx : x ≠ 0) : q.eval x = (q.reflect n).eval x⁻¹ * x ^ n := by
  have := invertibleOfNonzero hx
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) x n q hq
  rwa [invOf_eq_inv, eval₂_id, eval₂_id, eq_comm] at h

/-- On the circle the reflected polynomial has the modulus of `q` at the conjugate point. -/
theorem norm_eval_reflect_inv {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) (z : Circle) :
    ‖(q.reflect n).eval ((z : ℂ)⁻¹)‖ = ‖q.eval (z : ℂ)‖ := by
  rw [eval_eq_eval_reflect_mul_pow hq z.coe_ne_zero, norm_mul, norm_pow, Circle.norm_coe, one_pow,
    mul_one]

/-- A polynomial of degree at most `n`, bounded by `M` on the circle, is bounded by `M |z| ^ n`
outside the disc. -/
theorem norm_eval_le_mul_pow_of_forall_circle {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) {M : ℝ}
    (hM : ∀ w : Circle, ‖q.eval (w : ℂ)‖ ≤ M) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖q.eval z‖ ≤ M * ‖z‖ ^ n := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hz)
  have hcirc (w : Circle) : ‖(q.reflect n).eval (w : ℂ)‖ ≤ M := by
    have h := norm_eval_reflect_inv hq w⁻¹
    rw [Circle.coe_inv, inv_inv] at h
    exact h.trans_le (by rw [← Circle.coe_inv]; exact hM w⁻¹)
  rw [eval_eq_eval_reflect_mul_pow hq hz0, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right (norm_eval_le_of_forall_circle hcirc ?_) (by positivity)
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ hz

/-- A polynomial of degree at most `n`, bounded by `M` on the circle of radius `r`, is bounded by
`M (|z| / r) ^ n` outside that disc. -/
theorem norm_eval_le_mul_div_pow_of_forall_sphere {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n)
    {M r : ℝ} (hr : 0 < r) (hM : ∀ w ∈ sphere (0 : ℂ) r, ‖q.eval w‖ ≤ M) {z : ℂ} (hz : r ≤ ‖z‖) :
    ‖q.eval z‖ ≤ M * (‖z‖ / r) ^ n := by
  have hd : (q.comp (C (r : ℂ) * X)).natDegree ≤ n := by
    refine natDegree_comp_le.trans ((Nat.mul_le_mul_left _
      ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans ?_)
    simpa using hq
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have h := norm_eval_le_mul_pow_of_forall_circle hd (M := M)
    (fun w ↦ by simpa using hM (r * w) (by simp [abs_of_pos hr])) (z := z / r)
    (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, one_le_div hr]; exact hz)
  simpa [mul_div_cancel₀ _ hrc, abs_of_pos hr] using h

end AnalysisToolkit
