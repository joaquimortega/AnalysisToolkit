/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.PoissonSzego.Formula

/-!
# The Poisson–Szegő kernel is an approximate identity on the sphere

`σ` is Tau Ceti's uniform probability measure `uniformSphereMeasure` of the unit sphere of `ℂⁿ`.

## Main results

* `lintegral_lintegral_poissonSzegoKernel_smul`: `∫∫ P(r ζ, w) F(w) dσ(w) dσ(ζ) = ∫ F dσ`.
* `tendsto_lintegral_poissonSzegoKernel_sub`: for `u ∈ L¹(σ)` with values in a Banach space, the
  integrals `∫ P(r ζ, w) u(w) dσ(w)` tend to `u(ζ)` in `L¹(σ)` as `r → 1⁻`.
* `tendstoUniformly_integral_poissonSzegoKernel_smul`: for `u` continuous they tend uniformly.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

public section

open MeasureTheory Metric Set Filter TauCeti.Probability
open scoped ENNReal Topology

namespace AnalysisToolkit

variable {n : ℕ} {G : Type*} [NormedAddCommGroup G]

private theorem norm_smul_sphere {r : ℝ} (hr : 0 ≤ r)
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ‖r • (ζ : EuclideanSpace ℂ (Fin n))‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr, norm_eq_of_mem_sphere, mul_one]

/-- Away from the diagonal the kernel `P(r ζ, w)` is small. -/
private theorem poissonSzegoKernel_smul_le {r δ : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    {ζ w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1}
    (h : δ ≤ ‖1 - inner ℂ (ζ : EuclideanSpace ℂ (Fin n)) w‖) :
    poissonSzegoKernel (r • (ζ : EuclideanSpace ℂ (Fin n))) w ≤
      (1 - r ^ 2) ^ n / (δ / 2) ^ (2 * n) := by
  set c := inner ℂ (ζ : EuclideanSpace ℂ (Fin n)) (w : EuclideanSpace ℂ (Fin n))
  have h1 : ‖c‖ ≤ 1 := (norm_inner_le_norm _ _).trans_eq (by simp)
  have h2 : ‖1 - c‖ ≤ 2 * ‖1 - (r : ℂ) * c‖ := by
    have h3 : ‖(r : ℂ) * c‖ ≤ r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact mul_le_of_le_one_right hr.1.le h1
    have h4 : 1 - r ≤ ‖1 - (r : ℂ) * c‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * c)
      rw [norm_one] at this
      linarith
    have h5 : ‖(r : ℂ) * c - c‖ ≤ 1 - r := by
      rw [show (r : ℂ) * c - c = -(((1 - r : ℝ) : ℂ) * c) by push_cast; ring, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.2])]
      exact mul_le_of_le_one_right (by linarith [hr.2]) h1
    have h6 := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) ((r : ℂ) * c) c
    linarith
  have h3 : inner ℂ (r • (ζ : EuclideanSpace ℂ (Fin n))) (w : EuclideanSpace ℂ (Fin n)) =
      (r : ℂ) * c := by
    rw [← Complex.coe_smul r (ζ : EuclideanSpace ℂ (Fin n)), inner_smul_left, Complex.conj_ofReal]
  have h6 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  rw [poissonSzegoKernel, norm_smul_sphere hr.1.le, h3]
  exact div_le_div_of_nonneg_left (pow_nonneg h6 _) (pow_pos (by positivity) _)
    (pow_le_pow_left₀ (by positivity) (by linarith) _)

variable [NormedSpace ℝ G] [CompleteSpace G]

/-- The estimate of `P[u](r ζ) - u(ζ)` from the oscillation of `u` near `ζ`. -/
private theorem norm_poisson_sub_le (hn : 1 ≤ n) {r δ θ M : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) (hθ : 0 ≤ θ) {u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → G}
    (hu : Continuous u) (hM : ∀ ζ, ‖u ζ‖ ≤ M) (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hclose : ∀ w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖1 - inner ℂ (ζ : EuclideanSpace ℂ (Fin n)) w‖ < δ → ‖u w - u ζ‖ ≤ θ) :
    ‖(∫ w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        poissonSzegoKernel (r • (ζ : EuclideanSpace ℂ (Fin n))) w • u w
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) - u ζ‖ ≤
      θ + 2 * M * ((1 - r ^ 2) ^ n / (δ / 2) ^ (2 * n)) := by
  set σ := uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hx : ‖r • (ζ : EuclideanSpace ℂ (Fin n))‖ < 1 := by
    rw [norm_smul_sphere hr.1.le]; exact hr.2
  set x := r • (ζ : EuclideanSpace ℂ (Fin n)) with hxdef
  set S : ℝ := (1 - r ^ 2) ^ n / (δ / 2) ^ (2 * n) with hS
  have hS0 : 0 ≤ S := by
    have : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    positivity
  have hui : Integrable u σ := hu.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hP : Integrable (fun w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      poissonSzegoKernel x w) σ :=
    (continuous_poissonSzegoKernel_sphere hx).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : (∫ w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, poissonSzegoKernel x w • u w ∂σ)
      - u ζ = ∫ w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        poissonSzegoKernel x w • (u w - u ζ) ∂σ := by
    simp_rw [smul_sub]
    rw [integral_sub (integrable_poissonSzegoKernel_smul hx hui) (hP.smul_const _),
      integral_smul_const, integral_poissonSzegoKernel hn hx, one_smul]
  have h2 (w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      ‖poissonSzegoKernel x w • (u w - u ζ)‖ ≤ θ * poissonSzegoKernel x w + 2 * M * S := by
    have hP0 := poissonSzegoKernel_nonneg hx.le (w : EuclideanSpace ℂ (Fin n))
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ζ)
    rw [norm_smul, Real.norm_of_nonneg hP0]
    rcases lt_or_ge ‖1 - inner ℂ (ζ : EuclideanSpace ℂ (Fin n)) w‖ δ with h | h
    · have := mul_le_mul_of_nonneg_left (hclose w h) hP0
      have : 0 ≤ 2 * M * S := by positivity
      linarith
    have h3 : ‖u w - u ζ‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith [hM w, hM ζ])
    have h4 := mul_le_mul (poissonSzegoKernel_smul_le hr hδ h) h3 (norm_nonneg _) hS0
    rw [← hxdef, ← hS, mul_comm S] at h4
    have := mul_nonneg hθ hP0
    linarith
  have h3 : Integrable (fun w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      θ * poissonSzegoKernel x w + 2 * M * S) σ := (hP.const_mul _).add (integrable_const _)
  rw [h1]
  refine (norm_integral_le_of_norm_le h3 (.of_forall h2)).trans (le_of_eq ?_)
  rw [integral_add (hP.const_mul _) (integrable_const _), integral_const_mul,
    integral_poissonSzegoKernel hn hx, integral_const, probReal_univ, one_smul, mul_one]

/-- Uniform convergence for a continuous function. -/
private theorem eventually_norm_poisson_sub_le (hn : 1 ≤ n)
    {u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → G} (hu : Continuous u) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖(∫ w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        poissonSzegoKernel (r • (ζ : EuclideanSpace ℂ (Fin n))) w • u w
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) - u ζ‖ ≤ η := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  have hM' (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) : ‖u ζ‖ ≤ M := hM ζ (mem_univ _)
  obtain ⟨ε, hε, hε'⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hu) (η / 2) (half_pos hη)
  set δ : ℝ := ε ^ 2 / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hclose (ζ w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
      (h : ‖1 - inner ℂ (ζ : EuclideanSpace ℂ (Fin n)) w‖ < δ) : ‖u w - u ζ‖ ≤ η / 2 := by
    rw [← dist_eq_norm]
    refine (hε' ?_).le
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
    -- `‖ζ - w‖² = 2 Re (1 - ⟨w, ζ⟩) ≤ 2 δ < ε²`
    have h1 : ‖(ζ : EuclideanSpace ℂ (Fin n)) - w‖ ^ 2 =
        2 * (1 - inner ℂ (ζ : EuclideanSpace ℂ (Fin n)) w).re := by
      rw [norm_sub_sq (𝕜 := ℂ), norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
      simp only [RCLike.re_to_complex, Complex.sub_re, Complex.one_re]
      ring
    have h2 := Complex.re_le_norm (1 - inner ℂ (ζ : EuclideanSpace ℂ (Fin n)) w)
    refine (sq_lt_sq₀ (norm_nonneg _) hε.le).1 ?_
    rw [h1]
    have := pow_pos hε 2
    linarith
  have hlim : Tendsto (fun r : ℝ ↦ 2 * M * ((1 - r ^ 2) ^ n / (δ / 2) ^ (2 * n)))
      (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun r : ℝ ↦ 2 * M * ((1 - r ^ 2) ^ n / (δ / 2) ^ (2 * n))) (𝓝 1)
        (𝓝 (2 * M * ((1 - (1 : ℝ) ^ 2) ^ n / (δ / 2) ^ (2 * n)))) :=
      (by fun_prop : Continuous fun r : ℝ ↦
        2 * M * ((1 - r ^ 2) ^ n / (δ / 2) ^ (2 * n))).tendsto 1
    rw [one_pow, sub_self, zero_pow (by omega), zero_div, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually_le_const (half_pos hη), Ioo_mem_nhdsLT (zero_lt_one' ℝ)]
    with r hr1 hr ζ
  refine (norm_poisson_sub_le hn hr hδ0 (half_pos hη).le hu hM' ζ (hclose ζ)).trans ?_
  linarith

private theorem lintegral_lintegral_poissonSzegoKernel_smul_of_pos (hn : 1 ≤ n) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1)
    {F : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ≥0∞}
    (hF : AEMeasurable F (uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) :
    ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ∫⁻ w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          ENNReal.ofReal (poissonSzegoKernel (r • (ζ : EuclideanSpace ℂ (Fin n))) w) * F w
            ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∫⁻ w, F w ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  set σ := uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmem (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      ‖r • (ζ : EuclideanSpace ℂ (Fin n))‖ < 1 := by
    rw [norm_smul_sphere hr.1]; exact hr.2
  have h2 (w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ENNReal.ofReal (poissonSzegoKernel (r • (ζ : EuclideanSpace ℂ (Fin n))) w) ∂σ = 1 := by
    have h (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
        poissonSzegoKernel (r • (ζ : EuclideanSpace ℂ (Fin n))) w =
          poissonSzegoKernel (r • (w : EuclideanSpace ℂ (Fin n))) ζ :=
      poissonSzegoKernel_smul_comm r (by simp)
    simp_rw [h]
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((continuous_poissonSzegoKernel_sphere (hmem w)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (.of_forall fun _ ↦ poissonSzegoKernel_nonneg (hmem w).le _),
      integral_poissonSzegoKernel hn (hmem w), ENNReal.ofReal_one]
  have hm : Measurable fun p : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ×
      sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ENNReal.ofReal (poissonSzegoKernel (r • (p.1 : EuclideanSpace ℂ (Fin n))) p.2) :=
    (measurable_poissonSzegoKernel.comp (by fun_prop : Measurable fun p :
      sphere (0 : EuclideanSpace ℂ (Fin n)) 1 × sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        (r • (p.1 : EuclideanSpace ℂ (Fin n)),
          (p.2 : EuclideanSpace ℂ (Fin n))))).ennreal_ofReal
  refine (lintegral_lintegral_swap (hm.aemeasurable.mul hF.comp_snd)).trans
    (lintegral_congr fun w ↦ ?_)
  have h4 := hm.comp (measurable_id.prodMk (measurable_const (a := w)))
  rw [lintegral_mul_const, h2, one_mul]
  exact h4

/-- The sphere of `ℂ⁰` is empty. -/
private theorem isEmpty_sphere_zero : IsEmpty (sphere (0 : EuclideanSpace ℂ (Fin 0)) 1) := by
  rw [isEmpty_coe_sort]
  exact sphere_eq_empty_of_subsingleton one_ne_zero

/-- `∫∫ P(r ζ, w) F(w) dσ(w) dσ(ζ) = ∫ F dσ` for a nonnegative function `F` on the sphere and
`0 ≤ r < 1`. -/
theorem lintegral_lintegral_poissonSzegoKernel_smul {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    {F : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ≥0∞}
    (hF : AEMeasurable F (uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) :
    ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ∫⁻ w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          ENNReal.ofReal (poissonSzegoKernel (r • (ζ : EuclideanSpace ℂ (Fin n))) w) * F w
            ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∫⁻ w, F w ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := isEmpty_sphere_zero
    rw [lintegral_of_isEmpty, lintegral_of_isEmpty]
  · exact lintegral_lintegral_poissonSzegoKernel_smul_of_pos hn hr hF

omit [CompleteSpace G] in
/-- The Poisson–Szegő integrals on the sphere of radius `r` contract `L¹(σ)`. -/
private theorem lintegral_enorm_poisson_le {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → G}
    (hu : AEStronglyMeasurable u (uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) :
    ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖∫ w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          poissonSzegoKernel (r • (ζ : EuclideanSpace ℂ (Fin n))) w • u w
            ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))‖ₑ
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) ≤
      ∫⁻ w, ‖u w‖ₑ ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  refine (lintegral_mono fun ζ ↦ ?_).trans_eq
    (lintegral_lintegral_poissonSzegoKernel_smul (Ioo_subset_Ico_self hr) hu.eNorm)
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w ↦ le_of_eq ?_)
  rw [eNorm_smul, Real.eNorm_of_nonneg (poissonSzegoKernel_nonneg
    (by rw [norm_smul_sphere hr.1.le]; exact hr.2.le) _)]

omit [CompleteSpace G] in
/-- The Poisson–Szegő integral on the sphere of radius `r` is measurable in the point. -/
private theorem aestronglyMeasurable_poisson (r : ℝ)
    {u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → G}
    (hu : AEStronglyMeasurable u (uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) :
    AEStronglyMeasurable (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ∫ w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        poissonSzegoKernel (r • (ζ : EuclideanSpace ℂ (Fin n))) w • u w
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  -- the kernel is named `k`, so that the unifier does not unfold it
  obtain ⟨k, hk⟩ : ∃ k : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 →
      sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ,
      k = fun (ζ w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) ↦
        poissonSzegoKernel (r • (ζ : EuclideanSpace ℂ (Fin n))) (w : EuclideanSpace ℂ (Fin n)) :=
    ⟨_, rfl⟩
  have hm : Measurable (Function.uncurry k) := by
    rw [hk]
    unfold Function.uncurry poissonSzegoKernel
    fun_prop
  have h (ζ w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      poissonSzegoKernel (r • (ζ : EuclideanSpace ℂ (Fin n))) w = k ζ w := by rw [hk]
  simp only [h]
  clear hk h
  exact (hm.aestronglyMeasurable.smul hu.comp_snd).integral_prod_right'

private theorem tendsto_lintegral_poissonSzegoKernel_sub_of_pos (hn : 1 ≤ n)
    {u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → G}
    (hu : Integrable u (uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) :
    Tendsto (fun r : ℝ ↦ ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖(∫ w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          poissonSzegoKernel (r • (ζ : EuclideanSpace ℂ (Fin n))) w • u w
            ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) - u ζ‖ₑ
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))
      (𝓝[<] 1) (𝓝 0) := by
  set σ := uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  obtain ⟨θ, hθ0, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ ENNReal.ofReal (3 * θ) ≤ η := by
    obtain ⟨t, ht0, ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη
    refine ⟨t / 3, div_pos (by exact_mod_cast ht0) three_pos, ?_⟩
    rw [mul_div_cancel₀ _ three_ne_zero, ENNReal.ofReal_coe_nnreal]
    exact ht.le
  obtain ⟨g, hg, hgi⟩ := hu.exists_boundedContinuous_lintegral_sub_le
    (ε := ENNReal.ofReal θ) (ENNReal.ofReal_pos.2 hθ0).ne'
  filter_upwards [eventually_norm_poisson_sub_le hn g.continuous hθ0,
    Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr hrI
  set Q : (sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → G) →
      sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → G := fun v ζ ↦
    ∫ w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      poissonSzegoKernel (r • (ζ : EuclideanSpace ℂ (Fin n))) w • v w ∂σ with hQ
  have hsub := (hu.sub hgi).aestronglyMeasurable
  have hQsub (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) : Q u ζ - u ζ =
      Q (u - ⇑g) ζ + (Q g ζ - g ζ) + (g ζ - u ζ) := by
    have hx : ‖r • (ζ : EuclideanSpace ℂ (Fin n))‖ < 1 := by
      rw [norm_smul_sphere hrI.1.le]; exact hrI.2
    have h1 : Q (u - ⇑g) ζ = Q u ζ - Q g ζ := by
      simp only [hQ, Pi.sub_apply, smul_sub]
      exact integral_sub (integrable_poissonSzegoKernel_smul hx hu)
        (integrable_poissonSzegoKernel_smul hx hgi)
    rw [h1]; abel
  have hm1 : AEStronglyMeasurable (Q (u - ⇑g)) σ := aestronglyMeasurable_poisson r hsub
  have hm2 : AEStronglyMeasurable (fun ζ ↦ Q g ζ - g ζ) σ :=
    (aestronglyMeasurable_poisson r hgi.aestronglyMeasurable).sub hgi.aestronglyMeasurable
  have h1 : ∫⁻ ζ, ‖Q (u - ⇑g) ζ‖ₑ ∂σ ≤ ENNReal.ofReal θ :=
    (lintegral_enorm_poisson_le hrI hsub).trans hg
  have h2 : ∫⁻ ζ, ‖Q g ζ - g ζ‖ₑ ∂σ ≤ ENNReal.ofReal θ := by
    refine (lintegral_mono fun ζ ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hr ζ)
  have h3 : ∫⁻ ζ, ‖g ζ - u ζ‖ₑ ∂σ ≤ ENNReal.ofReal θ := by
    refine le_of_eq_of_le (lintegral_congr fun ζ ↦ ?_) hg
    exact eNorm_sub_rev _ _
  -- the integrand of the statement is that of `Q u - u`
  change ∫⁻ ζ, ‖Q u ζ - u ζ‖ₑ ∂σ ≤ η; refine le_trans ?_ hθ
  rw [show 3 * θ = θ + θ + θ by ring, ENNReal.ofReal_add (by positivity) hθ0.le,
    ENNReal.ofReal_add hθ0.le hθ0.le]
  calc ∫⁻ ζ, ‖Q u ζ - u ζ‖ₑ ∂σ
      ≤ ∫⁻ ζ, ‖Q (u - ⇑g) ζ‖ₑ + ‖Q g ζ - g ζ‖ₑ + ‖g ζ - u ζ‖ₑ ∂σ :=
        lintegral_mono fun ζ ↦ (hQsub ζ ▸ eNorm_add₃_le)
    _ = (∫⁻ ζ, ‖Q (u - ⇑g) ζ‖ₑ ∂σ) + (∫⁻ ζ, ‖Q g ζ - g ζ‖ₑ ∂σ) + ∫⁻ ζ, ‖g ζ - u ζ‖ₑ ∂σ := by
        rw [lintegral_add_left' (f := fun ζ ↦ ‖Q (u - ⇑g) ζ‖ₑ + ‖Q g ζ - g ζ‖ₑ)
          (hm1.eNorm.add hm2.eNorm), lintegral_add_left' hm1.eNorm]
    _ ≤ _ := add_le_add (add_le_add h1 h2) h3

/-- **Approximate identity.** For `u ∈ L¹(σ)`,
`∫ ‖∫ P(r ζ, w) u(w) dσ(w) - u(ζ)‖ dσ(ζ) → 0` as `r → 1⁻`. -/
theorem tendsto_lintegral_poissonSzegoKernel_sub
    {u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → G}
    (hu : Integrable u (uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) :
    Tendsto (fun r : ℝ ↦ ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖(∫ w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          poissonSzegoKernel (r • (ζ : EuclideanSpace ℂ (Fin n))) w • u w
            ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) - u ζ‖ₑ
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))
      (𝓝[<] 1) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := isEmpty_sphere_zero
    simp only [lintegral_of_isEmpty]
    exact tendsto_const_nhds
  · exact tendsto_lintegral_poissonSzegoKernel_sub_of_pos hn hu

/-- **Uniform convergence to the boundary values.** For `u` continuous on the sphere,
`∫ P(r ζ, w) u(w) dσ(w) → u(ζ)` uniformly in `ζ` as `r → 1⁻`. -/
theorem tendstoUniformly_integral_poissonSzegoKernel_smul
    {u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → G} (hu : Continuous u) :
    TendstoUniformly (fun (r : ℝ) (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) ↦
      ∫ w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        poissonSzegoKernel (r • (ζ : EuclideanSpace ℂ (Fin n))) w • u w
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) u (𝓝[<] 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := isEmpty_sphere_zero
    exact fun _ _ ↦ .of_forall fun _ ζ ↦ isEmptyElim ζ
  refine Metric.tendstoUniformly_iff.2 fun η hη ↦ ?_
  filter_upwards [eventually_norm_poisson_sub_le hn hu (half_pos hη)] with r hr ζ
  rw [dist_comm, dist_eq_norm]
  exact (hr ζ).trans_lt (half_lt_self hη)

end AnalysisToolkit
