/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Ball.Expansion.Sphere
import AnalysisToolkit.Disc.Hardy.Basic
import AnalysisToolkit.Ball.Sphere.Slices

/-!
# Hardy spaces of the unit ball of `ℂⁿ`

`σ` is Tau Ceti's uniform probability measure `uniformSphereMeasure` of the unit sphere.

## Main definitions

* `AnalysisToolkit.Ball.hardyNorm p f = sup_{0 < r < 1} ‖f(r ·)‖_{L^p(σ)}`, `p ∈ [0, ∞]`.
* `AnalysisToolkit.Ball.MemHardy p f`: `f` is holomorphic in the ball and `hardyNorm p f < ∞`.

## Main results

* the norm of constants, multiplication by constants and by bounded functions, sums, dependence
  only on the values in the ball, comparison of the exponents;
* `hardyNorm_top`: for `p = ∞` the norm is the supremum in the ball, `n ≥ 1`;
* `eNorm_apply_zero_le_hardyNorm`: `‖f(0)‖ ≤ ‖f‖_{H^p}`, `p ≠ 0`;
* `hardyNorm_two_sq_eq_tsum`: `‖f‖²_{H²} = ∑ ∫ ‖f_j‖² dσ`, with the homogeneous parts `f_j`, for
  values in a Hilbert space.

**Provenance.** New. General references: W. Rudin, *Function Theory in the Unit Ball of `ℂⁿ`*,
1980; K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, 2005.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter TauCeti.Probability AddCircle
open scoped ENNReal Topology

namespace AnalysisToolkit.Ball

variable {n : ℕ} {p q : ℝ≥0∞} {F : Type*} [NormedAddCommGroup F]
  {f g : EuclideanSpace ℂ (Fin n) → F}

/-- The norm (a quasi-norm if `p < 1`) of the Hardy space `H^p` of the unit ball of `ℂⁿ`: the
supremum over `0 < r < 1` of the `L^p(σ)` norms of `ζ ↦ f(r ζ)`, `σ` the uniform probability
measure of the sphere.

For `p = ∞`, `n ≥ 1` and `f` continuous in the ball it is the supremum of `‖f‖` (`hardyNorm_top`).
For `p = 0` the norm of a function continuous in the ball is `0`. For `n = 0` the sphere is empty
and the norm is `0`. The norm is meant for holomorphic functions: for others it can vanish although
`f ≠ 0`, as for the indicator function of `{0}`. -/
def hardyNorm (p : ℝ≥0∞) (f : EuclideanSpace ℂ (Fin n) → F) : ℝ≥0∞ :=
  ⨆ r ∈ Ioo (0 : ℝ) 1, eLpNorm
    (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f (r • (ζ : EuclideanSpace ℂ (Fin n)))) p
    (uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))

/-- `f` belongs to the Hardy space `H^p` of the ball: it is holomorphic in the ball and its Hardy
norm is finite. -/
structure MemHardy [NormedSpace ℂ F] (p : ℝ≥0∞) (f : EuclideanSpace ℂ (Fin n) → F) : Prop where
  /-- The function is holomorphic in the ball. -/
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  /-- The Hardy norm is finite. -/
  hardyNorm_lt_top : hardyNorm p f < ∞

private theorem smul_mem_ball {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    r • (ζ : EuclideanSpace ℂ (Fin n)) ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le, norm_eq_of_mem_sphere, mul_one]
  exact hr.2

private theorem aestronglyMeasurable_sphere (hf : ContinuousOn f (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : AEStronglyMeasurable
      (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f (r • (ζ : EuclideanSpace ℂ (Fin n))))
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) :=
  (hf.comp_continuous (by fun_prop) (smul_mem_ball hr)).aestronglyMeasurable

/-- The `L^p` norm on the sphere of radius `r`, `0 < r < 1`, is at most the Hardy norm. -/
theorem eLpNorm_sphere_le_hardyNorm (p : ℝ≥0∞) (f : EuclideanSpace ℂ (Fin n) → F) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    eLpNorm (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        f (r • (ζ : EuclideanSpace ℂ (Fin n)))) p
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) ≤ hardyNorm p f :=
  le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) ↦ eLpNorm
    (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f (r • (ζ : EuclideanSpace ℂ (Fin n)))) p
    (uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) r hr

/-- The Hardy norm depends only on the values in the ball. -/
theorem hardyNorm_congr (h : EqOn f g (ball 0 1)) (p : ℝ≥0∞) : hardyNorm p f = hardyNorm p g := by
  refine biSup_congr fun r hr ↦ ?_
  exact congrArg (eLpNorm · p _) (funext fun ζ ↦ h (smul_mem_ball hr ζ))

/-- The Hardy norm of `0` is `0`. -/
@[simp]
theorem hardyNorm_zero : hardyNorm p (0 : EuclideanSpace ℂ (Fin n) → F) = 0 := by
  have h (μ : Measure (sphere (0 : EuclideanSpace ℂ (Fin n)) 1)) :
      eLpNorm (fun _ ↦ (0 : F)) p μ = 0 := eLpNorm_fun_zero
  simp [hardyNorm, h]

/-- `‖-f‖_{H^p} = ‖f‖_{H^p}`. -/
@[simp]
theorem hardyNorm_neg (f : EuclideanSpace ℂ (Fin n) → F) (p : ℝ≥0∞) :
    hardyNorm p (fun z ↦ -f z) = hardyNorm p f :=
  biSup_congr fun _ _ ↦ eLpNorm_neg ..

/-- For `p = 0` the Hardy norm of a function continuous in the ball is `0`. -/
theorem hardyNorm_exponent_zero (hf : ContinuousOn f (ball 0 1)) : hardyNorm 0 f = 0 := by
  simp only [hardyNorm, ENNReal.iSup_eq_zero]
  exact fun r hr ↦ eLpNorm_exponent_zero (aestronglyMeasurable_sphere hf hr)

/-- The Hardy norm of a constant is at most its norm. -/
theorem hardyNorm_const_le (c : F) (p : ℝ≥0∞) :
    hardyNorm (n := n) p (fun _ ↦ c) ≤ ‖c‖ₑ := by
  refine iSup₂_le fun r _ ↦ ?_
  rcases eq_or_ne p 0 with rfl | hp
  · rw [eLpNorm_exponent_zero aestronglyMeasurable_const]
    exact zero_le
  set σ := uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
  have h : σ univ ≤ 1 := by
    rcases subsingleton_or_nontrivial (EuclideanSpace ℂ (Fin n)) <;> simp [σ]
  rcases eq_zero_or_neZero σ with h0 | h0
  · simp [h0]
  rw [eLpNorm_const c hp (NeZero.ne σ)]
  exact mul_le_of_le_one_right' (ENNReal.rpow_le_one h (by positivity))

/-- The Hardy norm of a constant is its norm, `n ≥ 1` and `p ≠ 0`. -/
theorem hardyNorm_const (hn : 1 ≤ n) (hp : p ≠ 0) (c : F) :
    hardyNorm (n := n) p (fun _ ↦ c) = ‖c‖ₑ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm (hardyNorm_const_le c p) ?_
  refine le_trans (le_of_eq ?_) (eLpNorm_sphere_le_hardyNorm p _ (r := 1 / 2)
    (by norm_num))
  rw [eLpNorm_const c hp (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow,
    mul_one]

/-- Constants are in every Hardy space. -/
theorem memHardy_const [NormedSpace ℂ F] (c : F) (p : ℝ≥0∞) :
    MemHardy (n := n) p fun _ ↦ c :=
  ⟨differentiableOn_const c, (hardyNorm_const_le c p).trans_lt eNorm_lt_top⟩

/-- `‖c f‖_{H^p} = |c| ‖f‖_{H^p}`. -/
theorem hardyNorm_const_smul [NormedSpace ℂ F] (c : ℂ) (f : EuclideanSpace ℂ (Fin n) → F)
    (p : ℝ≥0∞) :
    hardyNorm p (fun z ↦ c • f z) = ‖c‖ₑ * hardyNorm p f := by
  simp_rw [hardyNorm, ENNReal.mul_iSup]
  exact biSup_congr fun r _ ↦ eLpNorm_const_smul c
    (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f (r • (ζ : EuclideanSpace ℂ (Fin n))))
    p _

/-- The triangle inequality of the Hardy norm, `p ≥ 1`. -/
theorem hardyNorm_add_le (hp : 1 ≤ p) (f g : EuclideanSpace ℂ (Fin n) → F) :
    hardyNorm p (fun z ↦ f z + g z) ≤ hardyNorm p f + hardyNorm p g :=
  iSup₂_le fun _ hr ↦ (eLpNorm_add_le hp).trans
    (add_le_add (eLpNorm_sphere_le_hardyNorm p f hr) (eLpNorm_sphere_le_hardyNorm p g hr))

/-- The quasi-triangle inequality of the Hardy norm, for every `p`. -/
theorem hardyNorm_add_le_LpAddConst (p : ℝ≥0∞) (f g : EuclideanSpace ℂ (Fin n) → F) :
    hardyNorm p (fun z ↦ f z + g z) ≤ ENNReal.LpAddConst p * (hardyNorm p f + hardyNorm p g) :=
  iSup₂_le fun _ hr ↦ (eLpNorm_add_le' p).trans (mul_le_mul_right
    (add_le_add (eLpNorm_sphere_le_hardyNorm p f hr) (eLpNorm_sphere_le_hardyNorm p g hr)) _)

/-- Membership in `H^p` depends only on the values in the ball. -/
theorem MemHardy.congr [NormedSpace ℂ F] (hf : MemHardy p f) (h : EqOn f g (ball 0 1)) :
    MemHardy p g :=
  ⟨hf.differentiableOn.congr h.symm, hardyNorm_congr h p ▸ hf.hardyNorm_lt_top⟩

/-- `H^p` is closed under negation. -/
theorem MemHardy.neg [NormedSpace ℂ F] (hf : MemHardy p f) : MemHardy p (fun z ↦ -f z) :=
  ⟨hf.differentiableOn.neg, (hardyNorm_neg f p).symm ▸ hf.hardyNorm_lt_top⟩

/-- `H^p` is closed under sums, for every `p`. -/
theorem MemHardy.add [NormedSpace ℂ F] (hf : MemHardy p f) (hg : MemHardy p g) :
    MemHardy p (fun z ↦ f z + g z) :=
  ⟨hf.differentiableOn.add hg.differentiableOn, (hardyNorm_add_le_LpAddConst p f g).trans_lt
    (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p)
      (ENNReal.add_lt_top.2 ⟨hf.hardyNorm_lt_top, hg.hardyNorm_lt_top⟩))⟩

/-- `H^p` is closed under differences. -/
theorem MemHardy.sub [NormedSpace ℂ F] (hf : MemHardy p f) (hg : MemHardy p g) :
    MemHardy p (fun z ↦ f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- A multiple of a function of `H^p` is in `H^p`. -/
theorem MemHardy.const_smul [NormedSpace ℂ F] (hf : MemHardy p f) (c : ℂ) :
    MemHardy p (fun z ↦ c • f z) :=
  ⟨hf.differentiableOn.const_smul c, by
    rw [hardyNorm_const_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hf.hardyNorm_lt_top⟩

/-- `‖f‖_{H^p} ≤ ‖f‖_{H^q}` for `p ≤ q`. -/
theorem hardyNorm_mono_exponent (hpq : p ≤ q) (f : EuclideanSpace ℂ (Fin n) → F) :
    hardyNorm p f ≤ hardyNorm q f := by
  refine iSup₂_le fun r hr ↦ le_trans ?_ (eLpNorm_sphere_le_hardyNorm q f hr)
  rcases subsingleton_or_nontrivial (EuclideanSpace ℂ (Fin n)) with h | h
  · have : uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 0 := by
      have : IsEmpty (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) := by
        rw [isEmpty_coe_sort]; exact sphere_eq_empty_of_subsingleton one_ne_zero
      exact Measure.eq_zero_of_isEmpty _
    simp
  exact eLpNorm_le_eLpNorm_of_exponent_le hpq

/-- `H^q ⊆ H^p` for `p ≤ q`. -/
theorem MemHardy.mono_exponent [NormedSpace ℂ F] (hf : MemHardy q f) (hpq : p ≤ q) :
    MemHardy p f :=
  ⟨hf.differentiableOn, (hardyNorm_mono_exponent hpq f).trans_lt hf.hardyNorm_lt_top⟩

/-! ### Bounded functions and the exponent `∞` -/

/-- A function continuous in the ball with `‖f‖ ≤ M` there has `‖f‖_{H^p} ≤ M`, for every `p`. -/
theorem hardyNorm_le_of_norm_le (hf : ContinuousOn f (ball 0 1)) {M : ℝ}
    (hM : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1, ‖f z‖ ≤ M) (p : ℝ≥0∞) :
    hardyNorm p f ≤ ENNReal.ofReal M := by
  refine iSup₂_le fun r hr ↦ ?_
  rcases eq_or_ne p 0 with rfl | _
  · rw [eLpNorm_exponent_zero (aestronglyMeasurable_sphere hf hr)]
    exact zero_le
  set σ := uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
  have h : σ univ ≤ 1 := by
    rcases subsingleton_or_nontrivial (EuclideanSpace ℂ (Fin n)) <;> simp [σ]
  refine (eLpNorm_le_of_ae_bound (aestronglyMeasurable_sphere hf hr)
    (.of_forall fun ζ ↦ hM _ (smul_mem_ball hr ζ))).trans ?_
  exact mul_le_of_le_one_left' (ENNReal.rpow_le_one h (by positivity))

/-- A bounded holomorphic function of the ball belongs to every Hardy space. -/
theorem memHardy_of_norm_le [NormedSpace ℂ F] (hf : DifferentiableOn ℂ f (ball 0 1)) {M : ℝ}
    (hM : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1, ‖f z‖ ≤ M) (p : ℝ≥0∞) : MemHardy p f :=
  ⟨hf, (hardyNorm_le_of_norm_le hf.continuousOn hM p).trans_lt ENNReal.ofReal_lt_top⟩

/-- A function holomorphic in the ball and continuous on the closed ball belongs to every Hardy
space. -/
theorem memHardy_of_diffContOnCl [NormedSpace ℂ F] (hf : DiffContOnCl ℂ f (ball 0 1))
    (p : ℝ≥0∞) : MemHardy p f := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 1
    ).exists_bound_of_continuousOn hf.continuousOn_ball
  exact memHardy_of_norm_le hf.differentiableOn (fun z hz ↦ hM z (ball_subset_closedBall hz)) p

/-- The `L^∞` norm on a sphere of radius `r`, `0 < r < 1`, bounds the value at every point of
that sphere, for a continuous function. -/
private theorem eNorm_le_eLpNorm_top_sphere (hf : ContinuousOn f (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ‖f (r • (ζ : EuclideanSpace ℂ (Fin n)))‖ₑ ≤ eLpNorm
      (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f (r • (ζ : EuclideanSpace ℂ (Fin n))))
      ∞ (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) :=
    ⟨⟨ζ, 0, ne_zero_of_mem_unit_sphere ζ⟩⟩
  have hc : Continuous fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      f (r • (ζ : EuclideanSpace ℂ (Fin n))) :=
    hf.comp_continuous (by fun_prop) (smul_mem_ball hr)
  rw [eLpNorm_exponent_top hc.aestronglyMeasurable, eLpNormEssSup]
  by_contra hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between (not_le.1 hlt)
  set u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ≥0∞ :=
    fun ζ ↦ ‖f (r • (ζ : EuclideanSpace ℂ (Fin n)))‖ₑ
  have h1 := ae_lt_of_essSup_lt hc1
  have h2 : IsOpen {ζ | c < u ζ} := isOpen_lt continuous_const hc.eNorm
  have h3 := h2.measure_pos (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) ⟨ζ, hc2⟩
  exact h3.ne' (measure_mono_null (fun ζ (hζ : c < u ζ) ↦ not_lt.2 hζ.le) (ae_iff.1 h1))

/-- **For `p = ∞`** and `n ≥ 1` the Hardy norm of a function continuous in the ball is the supremum
of `‖f‖` in the ball. -/
theorem hardyNorm_top (hn : 1 ≤ n) (hf : ContinuousOn f (ball 0 1)) :
    hardyNorm ∞ f = ⨆ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1, ‖f z‖ₑ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) ?_
  · rw [eLpNorm_exponent_top (aestronglyMeasurable_sphere hf hr)]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun ζ ↦
      le_biSup (fun z ↦ ‖f z‖ₑ) (smul_mem_ball hr ζ))
  have key : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1, z ≠ 0 →
      ‖f z‖ₑ ≤ hardyNorm ∞ f := fun z hz hz0 ↦ by
    have hr : ‖z‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz⟩
    let ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := ⟨‖z‖⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.1.ne']⟩
    have h : ‖z‖ • (ζ : EuclideanSpace ℂ (Fin n)) = z := by
      rw [smul_smul, mul_inv_cancel₀ hr.1.ne', one_smul]
    have := eNorm_le_eLpNorm_top_sphere hf hr ζ
    rw [h] at this
    exact this.trans (eLpNorm_sphere_le_hardyNorm ∞ f hr)
  refine iSup₂_le fun z hz ↦ ?_
  rcases eq_or_ne z 0 with rfl | hz0
  · have : (𝓝[≠] (0 : EuclideanSpace ℂ (Fin n))).NeBot := Module.punctured_nhds_neBot ℂ _ 0
    have hc : Tendsto (fun z ↦ ‖f z‖ₑ) (𝓝[≠] 0) (𝓝 ‖f 0‖ₑ) :=
      (hf.continuousAt (isOpen_ball.mem_nhds hz)).eNorm.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hc ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)]
      with w hw hw1 using key w hw1 hw
  · exact key z hz hz0

/-- `H^∞` consists of the bounded holomorphic functions of the ball. -/
theorem memHardy_top_iff [NormedSpace ℂ F] :
    MemHardy ∞ f ↔ DifferentiableOn ℂ f (ball 0 1) ∧
      ∃ M : ℝ, ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1, ‖f z‖ ≤ M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun h ↦ ⟨h.differentiableOn, ‖f 0‖, fun z _ ↦ by rw [Subsingleton.elim z 0]⟩,
      fun ⟨h, M, hM⟩ ↦ memHardy_of_norm_le h hM ∞⟩
  refine ⟨fun h ↦ ⟨h.differentiableOn, (hardyNorm ∞ f).toReal, fun z hz ↦ ?_⟩,
    fun ⟨h, M, hM⟩ ↦ memHardy_of_norm_le h hM ∞⟩
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono h.hardyNorm_lt_top.ne ((le_biSup (fun z ↦ ‖f z‖ₑ) hz).trans_eq
    (hardyNorm_top hn h.differentiableOn.continuousOn).symm)

/-- `‖g f‖_{H^p} ≤ ‖g‖_{H^∞} ‖f‖_{H^p}` for `g` continuous in the ball. -/
theorem hardyNorm_smul_le [NormedSpace ℂ F] {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : ContinuousOn g (ball 0 1)) (f : EuclideanSpace ℂ (Fin n) → F) (p : ℝ≥0∞) :
    hardyNorm p (fun z ↦ g z • f z) ≤ hardyNorm ∞ g * hardyNorm p f := by
  refine iSup₂_le fun r hr ↦ ?_
  exact (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (p := p)
    (f := fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      f (r • (ζ : EuclideanSpace ℂ (Fin n)))) (aestronglyMeasurable_sphere hg hr)).trans
    (mul_le_mul' (eLpNorm_sphere_le_hardyNorm ∞ g hr) (eLpNorm_sphere_le_hardyNorm p f hr))

/-- The product of a function of `H^p` with a scalar function of `H^∞` belongs to `H^p`. -/
theorem MemHardy.smul [NormedSpace ℂ F] {g : EuclideanSpace ℂ (Fin n) → ℂ} (hf : MemHardy p f)
    (hg : MemHardy ∞ g) : MemHardy p (fun z ↦ g z • f z) :=
  ⟨hg.differentiableOn.smul hf.differentiableOn,
    (hardyNorm_smul_le hg.differentiableOn.continuousOn f p).trans_lt
      (ENNReal.mul_lt_top hg.hardyNorm_lt_top hf.hardyNorm_lt_top)⟩

/-! ### The value at the origin -/

/-- The inequality `‖h(0)‖^q ≤ ∫ ‖h(r e^{2πit} ζ)‖^q dt` on a complex line. -/
private theorem eNorm_apply_zero_rpow_le_circle [NormedSpace ℂ F]
    {h : EuclideanSpace ℂ (Fin n) → F} (hh : DifferentiableOn ℂ h (ball 0 1)) {q : ℝ}
    (hq : 0 < q) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ‖h 0‖ₑ ^ q ≤ ∫⁻ t : UnitAddCircle,
      ‖h ((r * toCircle t : ℂ) • (ζ : EuclideanSpace ℂ (Fin n)))‖ₑ ^ q ∂haarAddCircle := by
  obtain ⟨φ, hφ, hφ0⟩ := exists_dual_vector'' ℂ (h 0)
  have hd : DifferentiableOn ℂ (fun w : ℂ ↦ φ (h (w • (ζ : EuclideanSpace ℂ (Fin n)))))
      (ball 0 1) := φ.differentiable.comp_differentiableOn (hh.comp
    (by fun_prop : Differentiable ℂ fun w : ℂ ↦
      w • (ζ : EuclideanSpace ℂ (Fin n))).differentiableOn fun w hw ↦ by
        rw [mem_ball_zero_iff] at hw ⊢
        rwa [norm_smul, norm_eq_of_mem_sphere, mul_one])
  have h2 := monotoneOn_lintegral_eNorm_rpow_circle hq hd (left_mem_Ico.2 one_pos)
    (Ioo_subset_Ico_self hr) hr.1.le
  simp only [Complex.ofReal_zero, zero_mul, zero_smul, lintegral_const, measure_univ, mul_one,
    hφ0] at h2
  refine le_trans (le_of_eq ?_) (h2.trans (lintegral_mono fun t ↦
    ENNReal.rpow_le_rpow ?_ hq.le))
  · rw [← ofReal_norm, ← ofReal_norm]; simp
  · rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((φ.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hφ))

/-- **The sub-mean value property on the spheres**: `‖h(0)‖^q ≤ ∫ ‖h(r ζ)‖^q dσ` for `h`
holomorphic in the ball of `ℂⁿ`, `n ≥ 1`, `q > 0` and `0 < r < 1`. -/
theorem _root_.AnalysisToolkit.eNorm_apply_zero_rpow_le_lintegral_sphere [NormedSpace ℂ F]
    (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q) {h : EuclideanSpace ℂ (Fin n) → F}
    (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ‖h 0‖ₑ ^ q ≤ ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖h (r • (ζ : EuclideanSpace ℂ (Fin n)))‖ₑ ^ q
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set σ := uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
  classical
  -- a Borel function with the values of `‖h‖^q` in the ball
  set g : EuclideanSpace ℂ (Fin n) → ℝ≥0∞ := (ball 0 1).piecewise (fun z ↦ ‖h z‖ₑ ^ q) 0
  have hg : Measurable g :=
    (ENNReal.continuous_rpow_const.comp_continuousOn
      (continuous_eNorm.comp_continuousOn hh.continuousOn)).measurable_piecewise
      continuousOn_const measurableSet_ball
  have hgh (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ < 1) : g z = ‖h z‖ₑ ^ q :=
    piecewise_eq_of_mem _ _ _ (mem_ball_zero_iff.2 hz)
  have hnorm (c : Circle) (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      ‖r • ((c : ℂ) • (ζ : EuclideanSpace ℂ (Fin n)))‖ < 1 := by
    rw [norm_smul, norm_smul, Circle.norm_coe, norm_eq_of_mem_sphere, one_mul, mul_one,
      Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have h1 (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      g (r • (ζ : EuclideanSpace ℂ (Fin n))) = ‖h (r • (ζ : EuclideanSpace ℂ (Fin n)))‖ₑ ^ q :=
    hgh _ (by simpa using hnorm 1 ζ)
  calc ‖h 0‖ₑ ^ q = ∫⁻ _ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ‖h 0‖ₑ ^ q ∂σ := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ∫⁻ t : UnitAddCircle,
          g (r • ((toCircle t : ℂ) • (ζ : EuclideanSpace ℂ (Fin n)))) ∂haarAddCircle ∂σ := by
        refine lintegral_mono fun ζ ↦ (eNorm_apply_zero_rpow_le_circle hh hq hr ζ).trans_eq
          (lintegral_congr fun t ↦ ?_)
        rw [hgh _ (hnorm _ ζ), mul_smul, Complex.coe_smul]
    _ = ∫⁻ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          g (r • (ζ : EuclideanSpace ℂ (Fin n))) ∂σ :=
        lintegral_uniformSphereMeasure_slices (u := fun z ↦ g (r • z))
          (hg.comp (measurable_const_smul r))
    _ = _ := lintegral_congr h1

/-- `‖f(0)‖ ≤ ‖f‖_{H^p}` for `f` holomorphic in the ball, `n ≥ 1` and `p ≠ 0`. -/
theorem eNorm_apply_zero_le_hardyNorm [NormedSpace ℂ F] (hn : 1 ≤ n) (hp : p ≠ 0)
    (hf : DifferentiableOn ℂ f (ball 0 1)) : ‖f 0‖ₑ ≤ hardyNorm p f := by
  wlog hp1 : p ≠ ∞ generalizing p
  · rw [not_not] at hp1
    exact (this one_ne_zero ENNReal.one_ne_top).trans
      (hardyNorm_mono_exponent (hp1 ▸ le_top) f)
  have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hp' := ENNReal.toReal_pos hp hp1
  refine le_trans ?_ (eLpNorm_sphere_le_hardyNorm p f hr)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp1
      (aestronglyMeasurable_sphere hf.continuousOn hr),
    show 1 / p.toReal = p.toReal⁻¹ from one_div _, ENNReal.le_rpow_inv_iff hp']
  exact eNorm_apply_zero_rpow_le_lintegral_sphere hn hp' hf hr

private theorem eLpNorm_two_sq {H : Type*} [NormedAddCommGroup H] {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {u : X → H} (hu : Continuous u) :
    eLpNorm u 2 μ ^ 2 = ENNReal.ofReal (∫ x, ‖u x‖ ^ 2 ∂μ) := by
  have h : eLpNorm u 2 μ ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ := by
    have := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := u) (p := 2) two_ne_zero
    simpa using this (hu.stronglyMeasurable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable
  have hi : Integrable (fun x ↦ ‖u x‖ ^ 2) μ :=
    (hu.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [h, ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ sq_nonneg _)]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem iSup_sq {ι : Sort*} (a : ι → ℝ≥0∞) : (⨆ i, a i) ^ 2 = ⨆ i, a i ^ 2 := by
  have h := (ENNReal.orderIsoRpow 2 two_pos).map_iSup a
  simpa only [ENNReal.orderIsoRpow_apply, ENNReal.rpow_two] using h

/-- **The norm of `H²` by the homogeneous expansion**: for `f` holomorphic in the ball with values
in a Hilbert space, `‖f‖²_{H²} = ∑_j ∫ ‖f_j‖² dσ`. -/
theorem hardyNorm_two_sq_eq_tsum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {f : EuclideanSpace ℂ (Fin n) → H}
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    hardyNorm 2 f ^ 2 = ∑' j, ENNReal.ofReal
      (∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖homogeneousPart f j (ζ : EuclideanSpace ℂ (Fin n))‖ ^ 2
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  set σ := uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
  set A : ℕ → ℝ := fun j ↦ ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
    ‖homogeneousPart f j (ζ : EuclideanSpace ℂ (Fin n))‖ ^ 2 ∂σ
  have hA (j : ℕ) : 0 ≤ A j := integral_nonneg fun _ ↦ sq_nonneg _
  have key (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      eLpNorm (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          f (r • (ζ : EuclideanSpace ℂ (Fin n)))) 2 σ ^ 2 =
        ∑' j, ENNReal.ofReal (r ^ (2 * j) * A j) := by
    have h := hasSum_integral_norm_sq_sphere hf hr.1.le hr.2
    rw [eLpNorm_two_sq σ (u := fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        f (r • (ζ : EuclideanSpace ℂ (Fin n))))
      (hf.continuousOn.comp_continuous (by fun_prop) (smul_mem_ball hr)), ← h.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (pow_nonneg hr.1.le _) (hA j))
        h.summable]
  simp_rw [hardyNorm, iSup_sq]
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) (ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_)
  · rw [key r hr]
    exact tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left (hA j) (pow_le_one₀ hr.1.le hr.2.le))
  have hlim : Tendsto (fun r : ℝ ↦ ∑ j ∈ Finset.range N, ENNReal.ofReal (r ^ (2 * j) * A j))
      (𝓝[<] 1) (𝓝 (∑ j ∈ Finset.range N, ENNReal.ofReal (A j))) := by
    refine tendsto_finsetSum _ fun j _ ↦ ENNReal.tendsto_ofReal ?_
    have : Tendsto (fun r : ℝ ↦ r ^ (2 * j) * A j) (𝓝 1) (𝓝 (1 ^ (2 * j) * A j)) :=
      Continuous.tendsto (by fun_prop) _
    rw [one_pow, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  refine (sum_le_tsum _).trans ((key r hr).symm.trans_le ?_)
  exact le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) ↦ eLpNorm
    (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f (r • (ζ : EuclideanSpace ℂ (Fin n))))
    2 σ ^ 2) r hr

end AnalysisToolkit.Ball
