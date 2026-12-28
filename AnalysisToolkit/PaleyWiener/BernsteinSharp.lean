/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.PaleyWiener.PlancherelPolyaBounds
public import AnalysisToolkit.PaleyWiener.RieszInterpolation

/-!
# The inequalities of Bernstein and of Duffin and Schaeffer, with the sharp constants

`f` is an entire function of exponential type at most `t`, `t ≥ 0`, bounded on the real line.

* `IsExpTypeLE.norm_deriv_le_mul`: **Bernstein**: if `‖f‖ ≤ M` on `ℝ`, then `‖f'‖ ≤ t M` on `ℝ`
  (values in any complex normed space).
* `norm_deriv_le_mul_of_mem_paleyWienerLp_top`: the same in Bernstein's space `PW_t^∞`.
* `IsExpTypeLE.eLpNorm_deriv_le_type_mul`: `‖f'‖_p ≤ t ‖f‖_p` for `1 ≤ p ≤ ∞`;
  `eLpNorm_deriv_le_type_mul_of_mem_paleyWienerLp` in `PW_t^p`. This has the sharp constant;
  `eLpNorm_deriv_le_of_mem_paleyWienerLp` also covers `p < 1`.
* `IsExpTypeLE.sq_norm_deriv_add_sq_le`: **Duffin–Schaeffer**: `f'² + t² f² ≤ t² M²` for `f` real
  on `ℝ`.
* `IsExpTypeLE.norm_mul_cos_le_norm`: near a point `ξ` where `|f|` attains its maximum,
  `‖f ξ‖ cos (t (x - ξ)) ≤ ‖f x‖` for `t |x - ξ| ≤ π / 2`.

**Provenance.** `PointEvaluation/Variation/Bernstein.lean` of MR4802989, same author, Apache-2.0,
for the type `π`; here any `t ≥ 0`. The vector-valued and the `L^p` statements are new.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

namespace AnalysisToolkit

variable {f : ℂ → ℂ} {t : ℝ}

/-! ### Bernstein's inequality -/

/-- **Bernstein's inequality** with the sharp constant: an entire function of exponential type at
most `t` with `‖f‖ ≤ M` on the real line has `‖f'‖ ≤ t M` there. -/
theorem IsExpTypeLE.norm_deriv_le_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (ht : IsExpTypeLE t f) (hf : Differentiable ℂ f) (h0 : 0 ≤ t) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) : ‖_root_.deriv f x‖ ≤ t * M := by
  obtain ⟨φ, hφ, hφx⟩ := exists_dual_vector'' ℂ (_root_.deriv f x)
  have hg : Differentiable ℂ fun z ↦ φ (f z) := φ.differentiable.comp hf
  have htg : IsExpTypeLE t fun z ↦ φ (f z) := fun ε hε ↦ by
    obtain ⟨C, hC⟩ := ht ε hε
    exact ⟨C, fun z ↦ (φ.le_of_opNorm_le hφ (f z)).trans (by rw [one_mul]; exact hC z)⟩
  have h := htg.norm_deriv_mul_sin_sub_le hg h0 (M := M)
    (fun y ↦ (φ.le_of_opNorm_le hφ _).trans (by rw [one_mul]; exact hM y))
    (Real.pi / 2) x
  have hd : _root_.deriv (fun z ↦ φ (f z)) x = φ (_root_.deriv f x) :=
    (φ.hasFDerivAt.comp_hasDerivAt _ (hf _).hasDerivAt).deriv
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two, hd, hφx] at h
  simpa using h

/-- **Bernstein's inequality** in Bernstein's space `PW_t^∞`. -/
theorem norm_deriv_le_mul_of_mem_paleyWienerLp_top (h0 : 0 ≤ t) (hf : f ∈ paleyWienerLp t ∞)
    {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) : ‖_root_.deriv f x‖ ≤ t * M :=
  hf.2.1.norm_deriv_le_mul hf.1 h0 hM x

/-- **Bernstein's inequality in `L^p`**, `1 ≤ p ≤ ∞`, with the sharp constant, for an entire
function of exponential type at most `t` bounded on the real line. -/
theorem IsExpTypeLE.eLpNorm_deriv_le_type_mul (ht : IsExpTypeLE t f) (hf : Differentiable ℂ f)
    (h0 : 0 ≤ t) {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x : ℝ ↦ _root_.deriv f x) p ≤
      ENNReal.ofReal t * eLpNorm (fun x : ℝ ↦ f x) p := by
  have _hπ := Real.pi_pos
  have hcf : Continuous fun x : ℝ ↦ f x := hf.continuous.comp continuous_ofReal
  have hcf' : Continuous fun x : ℝ ↦ _root_.deriv f x :=
    (hf.contDiff.continuous_deriv le_top).comp continuous_ofReal
  set w : ℤ → ℝ := fun n ↦ 4 * t / (Real.pi ^ 2 * (2 * n + 1) ^ 2)
  have hw0 (n : ℤ) : 0 ≤ w n := by positivity
  set c : ℤ → ℂ := fun n ↦
    ((4 * t * (-1) ^ n / (Real.pi ^ 2 * (2 * n + 1) ^ 2) : ℝ) : ℂ)
  have hcw (n : ℤ) : ‖c n‖ = w n := by
    simp only [c, w]
    rw [Complex.norm_real, norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, mul_one,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  set g : ℤ → ℝ → ℂ := fun n x ↦ c n * f ((x + Real.pi * (2 * n + 1) / (2 * t) : ℝ) : ℂ)
  have hg (n : ℤ) : Continuous (g n) :=
    continuous_const.mul (hcf.comp (continuous_id.add continuous_const))
  have hgn (n : ℤ) : eLpNorm (g n) p ≤ ENNReal.ofReal (w n) * eLpNorm (fun x : ℝ ↦ f x) p := by
    have e : g n = c n • ((fun x : ℝ ↦ f x) ∘ fun x ↦ x + Real.pi * (2 * n + 1) / (2 * t)) := rfl
    rw [e, eLpNorm_const_smul, eLpNorm_comp_measurePreserving hcf.aestronglyMeasurable
      (measurePreserving_add_right volume _), ← ofReal_norm, hcw]
  have hsum (s : Finset ℤ) : eLpNorm (∑ n ∈ s, g n) p ≤
      ENNReal.ofReal t * eLpNorm (fun x : ℝ ↦ f x) p := by
    refine (eLpNorm_sum_le hp).trans ((Finset.sum_le_sum fun n _ ↦ hgn n).trans ?_)
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hw0 n]
    gcongr
    exact sum_le_hasSum s (fun n _ ↦ hw0 n) (hasSum_riesz_weight t)
  have hlim (x : ℝ) : Tendsto (fun s : Finset ℤ ↦ (∑ n ∈ s, g n) x) atTop
      (𝓝 (_root_.deriv f x)) := by
    simp only [Finset.sum_apply]
    exact ht.hasSum_riesz_interpolation hf h0 hM x
  obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter (Finset ℤ))
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun k ↦ ∑ n ∈ u k, g n)
    (fun k ↦ by
      rw [Finset.sum_fn]
      exact (continuous_finsetSum (u k) fun n _ ↦ hg n).aestronglyMeasurable)
    _ hcf'.aestronglyMeasurable (.of_forall fun x ↦ (hlim x).comp hu)).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ hsum (u k))

/-- **Bernstein's inequality in `PW_t^p`**, `1 ≤ p ≤ ∞`, with the sharp constant:
`‖f'‖_p ≤ t ‖f‖_p`. -/
theorem eLpNorm_deriv_le_type_mul_of_mem_paleyWienerLp {p : ℝ≥0∞} (hf : f ∈ paleyWienerLp t p)
    (hp : 1 ≤ p) :
    eLpNorm (fun x : ℝ ↦ _root_.deriv f x) p ≤
      ENNReal.ofReal t * eLpNorm (fun x : ℝ ↦ f x) p := by
  rcases lt_or_ge t 0 with h0 | h0
  · have : f = 0 := hf.2.1.eq_zero_of_neg hf.1 h0
    subst this
    have : _root_.deriv (0 : ℂ → ℂ) = 0 := by ext; simp
    simp [this]
  obtain ⟨M, hM⟩ := (mem_paleyWienerLp_top_iff.1 (paleyWienerLp_le_top t p hf)).2.2
  exact hf.2.1.eLpNorm_deriv_le_type_mul hf.1 h0 hM hp

/-! ### The inequality of Duffin and Schaeffer -/

/-- An entire function which is real on `ℝ` has a real derivative there. -/
private theorem im_deriv_eq_zero_of_real (hf : Differentiable ℂ f) (hr : ∀ x : ℝ, (f x).im = 0)
    (x : ℝ) : (_root_.deriv f x).im = 0 := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (f y).im) (_root_.deriv f x).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf x).hasDerivAt.comp_ofReal
  have h2 : (fun y : ℝ ↦ (f y).im) = fun _ ↦ 0 := funext hr
  rw [h2] at h1
  exact h1.unique (hasDerivAt_const x 0)

/-- **The inequality of Duffin and Schaeffer**: `f'² + t² f² ≤ t² M²` on `ℝ`, for `f` of
exponential type at most `t`, real on `ℝ` and bounded there by `M`. -/
theorem IsExpTypeLE.sq_norm_deriv_add_sq_le (ht : IsExpTypeLE t f) (hf : Differentiable ℂ f)
    (h0 : 0 ≤ t) (hr : ∀ x : ℝ, (f x).im = 0) {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) :
    ‖_root_.deriv f x‖ ^ 2 + t ^ 2 * ‖f x‖ ^ 2 ≤ t ^ 2 * M ^ 2 := by
  have := Real.pi_pos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hdr := im_deriv_eq_zero_of_real hf hr x
  set a : ℝ := (_root_.deriv f x).re with ha
  set v : ℝ := (f x).re with hv
  have ea : _root_.deriv f x = (a : ℂ) := Complex.ext (by simp [ha]) (by simp [hdr])
  have ev : f x = (v : ℂ) := Complex.ext (by simp [hv]) (by simp [hr x])
  have hvM : |v| ≤ M := by
    have h := hM x
    rwa [ev, Complex.norm_real] at h
  rw [ea, ev, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  by_cases ha0 : a = 0
  · rw [ha0]
    have : v ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM0])
    nlinarith [sq_nonneg t]
  · set b : ℝ := -(t * v) with hb
    -- the angle `θ`: the argument of `± (b + a i)`
    obtain ⟨w, hwim, hw⟩ : ∃ w : ℂ, 0 < w.im ∧
        ((w.re = b ∧ w.im = a) ∨ (w.re = -b ∧ w.im = -a)) := by
      rcases lt_or_gt_of_ne ha0 with h | h
      · exact ⟨⟨-b, -a⟩, neg_pos.mpr h, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨⟨b, a⟩, h, Or.inl ⟨rfl, rfl⟩⟩
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hwim
    have hR : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set θ : ℝ := w.arg
    have hsin : Real.sin θ = w.im / ‖w‖ := Complex.sin_arg w
    have hcos : Real.cos θ = w.re / ‖w‖ := Complex.cos_arg hw0
    have hsq : ‖w‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
    have habs : |a * Real.sin θ - t * v * Real.cos θ| = ‖w‖ := by
      have e : a * Real.sin θ - t * v * Real.cos θ = a * Real.sin θ + b * Real.cos θ := by
        rw [hb]; ring
      rw [e, hsin, hcos]
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : a * (w.im / ‖w‖) + b * (w.re / ‖w‖) = ‖w‖ := by
          rw [h1, h2]; field_simp; linarith
        rw [this, abs_of_nonneg hR.le]
      · have : a * (w.im / ‖w‖) + b * (w.re / ‖w‖) = -‖w‖ := by
          rw [h1, h2]; field_simp; linarith
        rw [this, abs_neg, abs_of_nonneg hR.le]
    have key := ht.norm_deriv_mul_sin_sub_le hf h0 hM θ x
    rw [ea, ev, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, habs] at key
    have h2 := pow_le_pow_left₀ hR.le key 2
    rw [hsq, hb] at h2
    nlinarith [h2]

/-! ### Near a maximum -/

/-- The comparison of `h` with a cosine for a bound `M' > M`, where `arccos (h / M')` is smooth. -/
private lemma mul_cos_arccos_add_le {h h' : ℝ → ℝ} {M t : ℝ} (h0 : 0 < M) (ht : 0 ≤ t)
    (hder : ∀ s, HasDerivAt h (h' s) s) (habs : ∀ s, |h s| ≤ M)
    (hDS : ∀ s, h' s ^ 2 ≤ t ^ 2 * (M ^ 2 - h s ^ 2)) (h00 : h 0 = M) {u : ℝ}
    (hu0 : 0 ≤ u) (hu : t * u ≤ Real.pi / 2) {M' : ℝ} (hM' : M < M') :
    M' * Real.cos (Real.arccos (M / M') + t * u) ≤ h u := by
  have := Real.pi_pos
  have hM'0 : 0 < M' := h0.trans hM'
  have hlt : ∀ s, |h s / M'| < 1 := fun s ↦ by
    rw [abs_div, abs_of_pos hM'0, div_lt_one hM'0]
    exact (habs s).trans_lt hM'
  set ϑ : ℝ → ℝ := fun s ↦ Real.arccos (h s / M') with hϑ
  have hϑd : ∀ s, HasDerivAt ϑ
      (-(1 / Real.sqrt (1 - (h s / M') ^ 2)) * (h' s / M')) s := fun s ↦ by
    have h2 := abs_lt.mp (hlt s)
    exact HasDerivAt.comp (h₂ := Real.arccos) (h := fun s ↦ h s / M') s
      (Real.hasDerivAt_arccos h2.1.ne' h2.2.ne) ((hder s).div_const M')
  have hϑ' : ∀ s, ‖-(1 / Real.sqrt (1 - (h s / M') ^ 2)) * (h' s / M')‖ ≤ t := by
    intro s
    have h2 : 0 < 1 - (h s / M') ^ 2 := by
      have := (sq_lt_one_iff_abs_lt_one (h s / M')).mpr (hlt s)
      linarith
    have h3 : |h' s / M'| ≤ t * Real.sqrt (1 - (h s / M') ^ 2) := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt h2.le, div_pow, div_pow, div_le_iff₀ (by positivity)]
      have h4 : t ^ 2 * (1 - h s ^ 2 / M' ^ 2) * M' ^ 2 =
          t ^ 2 * (M' ^ 2 - h s ^ 2) := by field_simp
      rw [h4]
      refine (hDS s).trans ?_
      gcongr
    have h5 := Real.sqrt_pos.mpr h2
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
      one_div_mul_eq_div, div_le_iff₀ h5]
    exact h3
  have hmv := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hϑd s).hasDerivWithinAt) (fun s _ ↦ hϑ' s) (mem_univ 0) (mem_univ u)
  rw [sub_zero, Real.norm_of_nonneg hu0, Real.norm_eq_abs] at hmv
  have hϑ0 : ϑ 0 = Real.arccos (M / M') := by simp only [hϑ, h00]
  have h6 : ϑ u ≤ Real.arccos (M / M') + t * u := by
    have := (le_abs_self _).trans hmv
    linarith
  have h7 : Real.arccos (M / M') + t * u ≤ Real.pi := by
    have h8 : Real.arccos (M / M') ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr (by positivity)
    linarith
  have h10 := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) h7 h6
  have h11 := abs_lt.mp (hlt u)
  rw [Real.cos_arccos h11.1.le h11.2.le, le_div_iff₀ hM'0] at h10
  linarith

/-- A real function with `|h| ≤ M`, `h'² ≤ t² (M² - h²)` and `h 0 = M` satisfies
`h u ≥ M cos (t u)` for `0 ≤ t u ≤ π / 2`: the function `arccos (h / M')` has slope at most `t`. -/
private lemma mul_cos_le_of_sq_deriv_add_sq_le {h h' : ℝ → ℝ} {M t : ℝ} (h0 : 0 < M) (ht : 0 ≤ t)
    (hder : ∀ s, HasDerivAt h (h' s) s) (habs : ∀ s, |h s| ≤ M)
    (hDS : ∀ s, h' s ^ 2 ≤ t ^ 2 * (M ^ 2 - h s ^ 2)) (h00 : h 0 = M) {u : ℝ}
    (hu0 : 0 ≤ u) (hu : t * u ≤ Real.pi / 2) : M * Real.cos (t * u) ≤ h u := by
  have := Real.pi_pos
  have hbound (M' : ℝ) (hM' : M < M') : M' * Real.cos (Real.arccos (M / M') + t * u) ≤ h u :=
    mul_cos_arccos_add_le h0 ht hder habs hDS h00 hu0 hu hM'
  have hlim : Tendsto (fun M' ↦ M' * Real.cos (Real.arccos (M / M') + t * u)) (𝓝[>] M)
      (𝓝 (M * Real.cos (t * u))) := by
    have hc : ContinuousAt (fun M' ↦ M' * Real.cos (Real.arccos (M / M') + t * u)) M := by
      have h1 : ContinuousAt (fun M' : ℝ ↦ M / M') M :=
        continuousAt_const.div continuousAt_id h0.ne'
      exact continuousAt_id.mul (Real.continuous_cos.continuousAt.comp
        ((Real.continuous_arccos.continuousAt.comp h1).add continuousAt_const))
    have h2 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi M))
    rwa [div_self h0.ne', Real.arccos_one, zero_add] at h2
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall hbound)

/-- The inequality of Duffin and Schaeffer for `s ↦ σ f(ξ + e s)` with signs `σ`, `e`. -/
private theorem sq_deriv_line_le (ht : IsExpTypeLE t f) (hf : Differentiable ℂ f) (h0t : 0 ≤ t)
    (hr : ∀ x : ℝ, (f x).im = 0) {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {σ e : ℝ} (hσ : |σ| = 1)
    (he : |e| = 1) (ξ s : ℝ) :
    (σ * ((_root_.deriv f ((ξ + e * s : ℝ) : ℂ)).re * e)) ^ 2 ≤
      t ^ 2 * (M ^ 2 - (σ * (f ((ξ + e * s : ℝ) : ℂ)).re) ^ 2) := by
  have key := IsExpTypeLE.sq_norm_deriv_add_sq_le ht hf h0t hr hM (ξ + e * s)
  have h1 : (_root_.deriv f ((ξ + e * s : ℝ) : ℂ)).re ^ 2 ≤
      ‖_root_.deriv f ((ξ + e * s : ℝ) : ℂ)‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have he2 : e ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
  have hfr : f ((ξ + e * s : ℝ) : ℂ) = ((f ((ξ + e * s : ℝ) : ℂ)).re : ℂ) :=
    Complex.ext (by simp) (by simpa using hr (ξ + e * s))
  have hn : ‖f ((ξ + e * s : ℝ) : ℂ)‖ ^ 2 = (f ((ξ + e * s : ℝ) : ℂ)).re ^ 2 := by
    conv_lhs => rw [hfr]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hn] at key
  simp only [mul_pow, hσ2, he2, one_mul, mul_one]
  nlinarith

/-- The case of `IsExpTypeLE.norm_mul_cos_le_norm` where `f` is real on `ℝ`. -/
private theorem norm_mul_cos_le_norm_of_real (ht : IsExpTypeLE t f) (hf : Differentiable ℂ f)
    (h0t : 0 ≤ t) (hr : ∀ x : ℝ, (f x).im = 0) {ξ : ℝ} (hξ : ∀ x : ℝ, ‖f x‖ ≤ ‖f ξ‖) {x : ℝ}
    (hx : t * |x - ξ| ≤ Real.pi / 2) : ‖f ξ‖ * Real.cos (t * (x - ξ)) ≤ ‖f x‖ := by
  have _hπ := Real.pi_pos
  set M : ℝ := ‖f ξ‖ with hMdef
  rcases eq_or_lt_of_le (norm_nonneg (f ξ)) with h0 | h0
  · rw [hMdef, ← h0, zero_mul]
    exact norm_nonneg _
  rw [← hMdef] at h0
  have hre : ∀ y : ℝ, f y = ((f y).re : ℂ) := fun y ↦
    Complex.ext (by simp) (by simp [hr y])
  have hnorm : ∀ y : ℝ, ‖f y‖ = |(f y).re| := fun y ↦ by
    conv_lhs => rw [hre y]
    rw [Complex.norm_real, Real.norm_eq_abs]
  -- the two signs
  obtain ⟨σ, hσ, hσξ⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * (f ξ).re = M := by
    rcases le_total 0 (f ξ).re with h | h
    · exact ⟨1, abs_one, by rw [hMdef, hnorm, abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [hMdef, hnorm, abs_of_nonpos h, neg_one_mul]⟩
  obtain ⟨e, he, heu⟩ : ∃ e : ℝ, |e| = 1 ∧ x = ξ + e * |x - ξ| := by
    rcases le_total 0 (x - ξ) with h | h
    · exact ⟨1, abs_one, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
  set u := |x - ξ|
  have hu0 : 0 ≤ u := abs_nonneg _
  have hcos : Real.cos (t * (x - ξ)) = Real.cos (t * u) := by
    rw [← Real.cos_abs, abs_mul, abs_of_nonneg h0t]
  set h : ℝ → ℝ := fun s ↦ σ * (f ((ξ + e * s : ℝ) : ℂ)).re with hh
  set h' : ℝ → ℝ := fun s ↦ σ * ((_root_.deriv f ((ξ + e * s : ℝ) : ℂ)).re * e)
  have hder : ∀ s, HasDerivAt h (h' s) s := by
    intro s
    have h1 : HasDerivAt (fun y : ℝ ↦ (f y).re) (_root_.deriv f ((ξ + e * s : ℝ) : ℂ)).re
        (ξ + e * s) :=
      (hf _).hasDerivAt.real_of_complex
    have h2 : HasDerivAt (fun s : ℝ ↦ ξ + e * s) e s := by
      simpa using ((hasDerivAt_id s).const_mul e).const_add ξ
    exact (h1.comp s h2).const_mul σ
  have habs : ∀ s, |h s| ≤ M := fun s ↦ by
    rw [hh]
    simp only [abs_mul, hσ, one_mul]
    rw [← hnorm]
    exact hξ _
  have hDS : ∀ s, h' s ^ 2 ≤ t ^ 2 * (M ^ 2 - h s ^ 2) := fun s ↦
    sq_deriv_line_le ht hf h0t hr hξ hσ he ξ s
  have h00 : h 0 = M := by simp [hh, hσξ]
  have hfin : M * Real.cos (t * u) ≤ h u :=
    mul_cos_le_of_sq_deriv_add_sq_le h0 h0t hder habs hDS h00 hu0 hx
  rw [hcos]
  refine hfin.trans ((le_abs_self _).trans ?_)
  have h12 : h u = σ * (f x).re := by
    rw [hh]; simp only [← heu]
  rw [h12, abs_mul, hσ, one_mul, hnorm]

/-- **Near a maximum** (Hörmander): if `f` is an entire function of exponential type at most `t`,
`t ≥ 0`, and `‖f‖` attains its maximum on `ℝ` at `ξ`, then `‖f ξ‖ cos (t (x - ξ)) ≤ ‖f x‖` for
real `x` with `t |x - ξ| ≤ π / 2`. -/
theorem IsExpTypeLE.norm_mul_cos_le_norm (ht : IsExpTypeLE t f) (hf : Differentiable ℂ f)
    (h0t : 0 ≤ t) {ξ : ℝ} (hξ : ∀ x : ℝ, ‖f x‖ ≤ ‖f ξ‖) {x : ℝ}
    (hx : t * |x - ξ| ≤ Real.pi / 2) : ‖f ξ‖ * Real.cos (t * (x - ξ)) ≤ ‖f x‖ := by
  -- rotate `f` so that `f ξ ≥ 0` and apply the real case to the real part
  obtain ⟨u, hu, hfu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u * f ξ = ‖f ξ‖ := by
    refine ⟨Complex.exp (-(f ξ).arg * I), ?_, ?_⟩
    · rw [← Complex.ofReal_neg]; exact norm_exp_ofReal_mul_I _
    · conv_lhs => rw [← norm_mul_exp_arg_mul_I (f ξ)]
      rw [mul_left_comm, ← Complex.exp_add]
      simp
  set g₀ : ℂ → ℂ := fun z ↦ u * f z with hg₀
  have h1 : IsExpTypeLE t g₀ := by simpa [Pi.smul_def] using ht.const_smul u
  have h1d : Differentiable ℂ g₀ := hf.const_mul u
  have h2 := h1.conj_conj
  have h2d : Differentiable ℂ fun z ↦ conj (g₀ (conj z)) := by
    intro z
    have := (h1d (conj z)).conj_conj
    rw [Complex.conj_conj] at this
    exact this
  set g : ℂ → ℂ := (1 / 2 : ℂ) • (g₀ + fun z ↦ conj (g₀ (conj z))) with hg
  have hgt : IsExpTypeLE t g := (h1.add h2).const_smul _
  have hgd : Differentiable ℂ g := (h1d.add h2d).const_smul _
  have hgr : ∀ y : ℝ, g y = ((g₀ y).re : ℂ) := fun y ↦ by
    simp only [hg, Pi.smul_apply, Pi.add_apply, Complex.conj_ofReal, smul_eq_mul]
    rw [Complex.add_conj]; push_cast; ring
  have hng : ∀ y : ℝ, ‖g y‖ ≤ ‖f y‖ := fun y ↦ by
    rw [hgr, Complex.norm_real]
    refine (Complex.abs_re_le_norm _).trans ?_
    simp [hg₀, hu]
  have hgξ : ‖g ξ‖ = ‖f ξ‖ := by
    rw [hgr, hg₀]; simp only [hfu]; simp
  have := norm_mul_cos_le_norm_of_real hgt hgd h0t (fun y ↦ by rw [hgr]; simp)
    (ξ := ξ) (fun y ↦ (hng y).trans ((hξ y).trans hgξ.ge)) hx
  rw [hgξ] at this
  exact this.trans (hng x)

end AnalysisToolkit
