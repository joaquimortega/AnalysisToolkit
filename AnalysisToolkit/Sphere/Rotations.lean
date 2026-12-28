/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Chordal
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Rotations of the sphere in the plane, and the invariant measure

## Main definitions

* `chordalRotation a b z = (a z + b) / (-b̄ z + ā)`, for `|a|² + |b|² = 1`: a rotation of the sphere
  read in the plane. At the pole `-b̄ z + ā = 0` it takes the junk value `0`, so the isometry
  statements exclude that point (a null set).

## Main results

* `chordalDist_chordalRotation`: the rotations are isometries.
* `exists_chordalRotation_eq_zero`, `exists_chordalRotation_eq`: transitivity.
* `measurePreserving_chordalRotation`: `chordalMeasure` is invariant.
* `lintegral_comp_chordalDist_sq`: `chordalDist z w ²` is uniformly distributed on `[0, 1]`.
* `isProbabilityMeasure_chordalMeasure` (instance), `chordalMeasure_chordalBall`: the disc of
  radius `ρ ∈ [0, 1]` has measure `ρ²`.
* `integral_norm_chordalCoh_pow`: `∫ |chordalCoh z w|^(2a) = 1 / (a + 1)`.
* `chordalRotation_exchange`: the maps `z ↦ (λ - z) / (1 + λ̄ z)` are rotations.

The map `z ↦ e^(iθ) z` is `chordalRotation (e^(iθ/2)) 0`.

**Provenance.** `SamplingPolynomials/Chordal.lean` of MR3887776 (same author, Apache-2.0); names
changed (`mobius` there); added `chordalRotation_exchange` and the closed disc.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate

namespace AnalysisToolkit

/-- `1 + |z|²` is positive. -/
private lemma one_add_pos (z : ℂ) : 0 < 1 + ‖z‖ ^ 2 := by positivity

/-- `√(1 + |z|²)` is positive. -/
private lemma sqrt_one_add_pos (z : ℂ) : 0 < √(1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (one_add_pos z)

/-- `√(1 + |z|²)`, as a complex number, is not zero. -/
private lemma sqrt_ne (z : ℂ) : ((√(1 + ‖z‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (sqrt_one_add_pos z).ne'

/-- `√(1 + |z|²)² = 1 + z z̄`. -/
private lemma sqrt_one_add_mul_self (z : ℂ) :
    ((√(1 + ‖z‖ ^ 2) : ℝ) : ℂ) * (√(1 + ‖z‖ ^ 2) : ℝ) = 1 + z * conj z := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (one_add_pos z).le, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-! ## Rotations of the sphere  -/

/-- The transformation `T(z) = (a z + b) / (-b̄ z + ā)`. -/
@[expose] noncomputable def chordalRotation (a b z : ℂ) : ℂ := (a * z + b) / (-conj b * z + conj a)

/-- The factor by which `chordalRotation a b`, `|a|² + |b|² = 1`, changes `1 + |z|²`. -/
theorem one_add_norm_chordalRotation_sq {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) {z : ℂ}
    (hz : -conj b * z + conj a ≠ 0) :
    1 + ‖chordalRotation a b z‖ ^ 2 = (1 + ‖z‖ ^ 2) / ‖-conj b * z + conj a‖ ^ 2 := by
  have h0 : ‖-conj b * z + conj a‖ ^ 2 ≠ 0 := by simpa using hz
  rw [chordalRotation, norm_div, div_pow, eq_div_iff h0, add_mul, div_mul_cancel₀ _ h0]
  have : ‖-conj b * z + conj a‖ ^ 2 + ‖a * z + b‖ ^ 2 =
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re,
      Complex.neg_im]
    ring
  rw [one_mul, this, h, one_mul]

/-- The relation `‖a‖² + ‖b‖² = 1` written with conjugates. -/
private lemma mul_conj_add {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    a * conj a + b * conj b = 1 := by
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  exact_mod_cast h

/-- The difference of two values of `chordalRotation a b`, `|a|² + |b|² = 1`. -/
theorem chordalRotation_sub_chordalRotation {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) {z w : ℂ}
    (hz : -conj b * z + conj a ≠ 0) (hw : -conj b * w + conj a ≠ 0) :
    chordalRotation a b z - chordalRotation a b w =
      (z - w) / ((-conj b * z + conj a) * (-conj b * w + conj a)) := by
  rw [chordalRotation, chordalRotation, div_sub_div _ _ hz hw]
  congr 1
  linear_combination (z - w) * mul_conj_add h

/-- `chordalRotation a b`, `|a|² + |b|² = 1`, preserves the chordal distance of two points that are
not its pole. -/
theorem chordalDist_chordalRotation {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) {z w : ℂ}
    (hz : -conj b * z + conj a ≠ 0) (hw : -conj b * w + conj a ≠ 0) :
    chordalDist (chordalRotation a b z) (chordalRotation a b w) = chordalDist z w := by
  have h1 : 0 < ‖-conj b * z + conj a‖ := norm_pos_iff.2 hz
  have h2 : 0 < ‖-conj b * w + conj a‖ := norm_pos_iff.2 hw
  have := sqrt_one_add_pos z
  have := sqrt_one_add_pos w
  rw [chordalDist, chordalDist, one_add_norm_chordalRotation_sq h hz,
    one_add_norm_chordalRotation_sq h hw,
    chordalRotation_sub_chordalRotation h hz hw, Real.sqrt_div (one_add_pos z).le,
      Real.sqrt_div (one_add_pos w).le,
    Real.sqrt_sq h1.le, Real.sqrt_sq h2.le, norm_div, norm_mul]
  generalize ‖-conj b * z + conj a‖ = p at h1 ⊢
  generalize ‖-conj b * w + conj a‖ = q at h2 ⊢
  field_simp

/-- Every point is sent to `0` by a rotation. -/
theorem exists_chordalRotation_eq_zero (w : ℂ) :
    ∃ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧ -conj b * w + conj a ≠ 0 ∧ chordalRotation a b w = 0 := by
  have h1 := sqrt_ne w
  have h2 := sqrt_one_add_mul_self w
  have h3 := sqrt_one_add_pos w
  refine ⟨((√(1 + ‖w‖ ^ 2) : ℝ) : ℂ)⁻¹, -w / (√(1 + ‖w‖ ^ 2) : ℝ), ?_, ?_, ?_⟩
  · rw [norm_inv, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg h3.le, inv_pow,
      div_pow, Real.sq_sqrt (one_add_pos w).le, inv_eq_one_div, ← add_div,
      div_self (one_add_pos w).ne']
  · have : -conj (-w / ((√(1 + ‖w‖ ^ 2) : ℝ) : ℂ)) * w + conj ((√(1 + ‖w‖ ^ 2) : ℝ) : ℂ)⁻¹ =
        (√(1 + ‖w‖ ^ 2) : ℝ) := by
      simp only [map_div₀, map_neg, map_inv₀, Complex.conj_ofReal]
      field_simp
      rw [sq, h2]
      ring
    rwa [this]
  · rw [chordalRotation, div_eq_zero_iff]
    left
    field_simp
    ring

/-- The rotations act transitively: every point `z` is sent to any point `w` by a rotation whose
pole is not `z`. -/
theorem exists_chordalRotation_eq (z w : ℂ) : ∃ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧
    -conj b * z + conj a ≠ 0 ∧ chordalRotation a b z = w := by
  obtain ⟨a1, b1, h1, hz, h1z⟩ := exists_chordalRotation_eq_zero z
  obtain ⟨a2, b2, h2, hw, h2w⟩ := exists_chordalRotation_eq_zero w
  have e1 : a1 * z + b1 = 0 := (div_eq_zero_iff.1 h1z).resolve_right hz
  have e2 : a2 * w + b2 = 0 := (div_eq_zero_iff.1 h2w).resolve_right hw
  have ha2 : a2 ≠ 0 := by
    rintro rfl
    have : b2 = 0 := by simpa using e2
    simp [this] at h2
  have k1 := mul_conj_add h1
  have k2 := mul_conj_add h2
  have hd : -conj (conj a2 * b1 - b2 * conj a1) * z + conj (conj a2 * a1 + b2 * conj b1) =
      a2 * (-conj b1 * z + conj a1) := by
    simp only [map_sub, map_add, map_mul, Complex.conj_conj]
    linear_combination conj b2 * e1
  refine ⟨conj a2 * a1 + b2 * conj b1, conj a2 * b1 - b2 * conj a1, ?_, ?_, ?_⟩
  · have : (((‖conj a2 * a1 + b2 * conj b1‖ ^ 2 + ‖conj a2 * b1 - b2 * conj a1‖ ^ 2 : ℝ)) : ℂ)
        = 1 := by
      push_cast
      rw [← Complex.mul_conj', ← Complex.mul_conj']
      simp only [map_sub, map_add, map_mul, Complex.conj_conj]
      linear_combination (a2 * conj a2 + b2 * conj b2) * k1 + k2
    exact_mod_cast this
  · rw [hd]
    exact mul_ne_zero ha2 hz
  · rw [chordalRotation, hd, div_eq_iff (mul_ne_zero ha2 hz)]
    linear_combination conj a2 * e1 - (-conj b1 * z + conj a1) * e2

/-- The density of `chordalMeasure` is measurable. -/
private lemma measurable_density :
    Measurable fun z : ℂ ↦ ENNReal.ofReal (1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)) := by fun_prop

/-- A nontrivial equation `p z + q = 0` has a null set of solutions. -/
private lemma volume_zero_line {p q : ℂ} (h : p ≠ 0 ∨ q ≠ 0) :
    volume {z : ℂ | p * z + q = 0} = 0 := by
  refine Set.Subsingleton.measure_zero (fun z hz w hw ↦ ?_) _
  simp only [mem_ofPred_eq] at hz hw
  have h1 : p * (z - w) = 0 := by linear_combination hz - hw
  rcases mul_eq_zero.1 h1 with hp | hp
  · rw [hp, zero_mul, zero_add] at hz
    exact absurd hz (h.resolve_left (not_not.2 hp))
  · exact sub_eq_zero.1 hp

/-- The coefficients of a rotation do not both vanish. -/
private lemma ne_or_ne {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : b ≠ 0 ∨ a ≠ 0 := by
  by_contra! h0
  simp [h0.1, h0.2] at h

/-- `chordalRotation a b` is measurable. -/
theorem measurable_chordalRotation (a b : ℂ) : Measurable (chordalRotation a b) := by
  unfold chordalRotation
  fun_prop

/-- The image of the domain of a chordal rotation misses only a null set. -/
private lemma volume_compl_image_chordalRotation {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    volume (chordalRotation a b '' {z | -conj b * z + conj a ≠ 0})ᶜ = 0 := by
  have hab := mul_conj_add h
  set U : Set ℂ := {z | -conj b * z + conj a ≠ 0} with hU
  refine measure_mono_null (t := {w | conj b * w + a = 0}) (fun w hw ↦ ?_)
    (volume_zero_line (by simpa using ne_or_ne h))
  by_contra h0
  refine hw ⟨(conj a * w - b) / (conj b * w + a), ?_, ?_⟩
  · have : -conj b * ((conj a * w - b) / (conj b * w + a)) + conj a = 1 / (conj b * w + a) := by
      rw [eq_div_iff h0, add_mul, mul_assoc, div_mul_cancel₀ _ h0]
      linear_combination hab
    rw [hU, mem_ofPred_eq, this]
    exact one_div_ne_zero h0
  · have : -conj b * ((conj a * w - b) / (conj b * w + a)) + conj a = 1 / (conj b * w + a) := by
      rw [eq_div_iff h0, add_mul, mul_assoc, div_mul_cancel₀ _ h0]
      linear_combination hab
    rw [chordalRotation, this, div_div_eq_mul_div, div_one, add_mul, mul_assoc,
      div_mul_cancel₀ _ h0]
    linear_combination w * hab

/-- `chordalRotation a b`, `|a|² + |b|² = 1`, preserves `chordalMeasure`. -/
theorem measurePreserving_chordalRotation {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    MeasurePreserving (chordalRotation a b) chordalMeasure chordalMeasure := by
  have hab := mul_conj_add h
  refine ⟨measurable_chordalRotation a b, Measure.ext_of_lintegral _ fun g hg ↦ ?_⟩
  rw [lintegral_map hg (measurable_chordalRotation a b), chordalMeasure,
    lintegral_withDensity_eq_lintegral_mul _ measurable_density
      (g := fun z ↦ g (chordalRotation a b z)) (hg.comp (measurable_chordalRotation a b)),
    lintegral_withDensity_eq_lintegral_mul _ measurable_density hg]
  set U : Set ℂ := {z | -conj b * z + conj a ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hd : ∀ z ∈ U, HasDerivAt (chordalRotation a b) (1 / (-conj b * z + conj a) ^ 2) z :=
    fun z hz ↦ by
    have h1 : HasDerivAt (fun z ↦ a * z + b) a z := by
      simpa using ((hasDerivAt_id z).const_mul a).add_const b
    have h2 : HasDerivAt (fun z ↦ -conj b * z + conj a) (-conj b) z := by
      simpa using ((hasDerivAt_id z).const_mul (-conj b)).add_const (conj a)
    have h3 : a * (-conj b * z + conj a) - (a * z + b) * -conj b = 1 := by
      linear_combination hab
    have h4 := h1.div h2 hz
    rwa [h3] at h4
  have hinj : InjOn (chordalRotation a b) U := fun z hz w hw hzw ↦ by
    have h1 := chordalRotation_sub_chordalRotation h hz hw
    rw [hzw, sub_self, eq_comm, div_eq_zero_iff, or_iff_left (mul_ne_zero hz hw)] at h1
    exact sub_eq_zero.1 h1
  have hUc : volume Uᶜ = 0 := by
    have : Uᶜ = {z | -conj b * z + conj a = 0} := by ext z; simp [hU]
    rw [this]
    exact volume_zero_line (by simpa using ne_or_ne h)
  have hTU : volume (chordalRotation a b '' U)ᶜ = 0 := volume_compl_image_chordalRotation h
  have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hUo.measurableSet
    (fun z hz ↦ ((hd z hz).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) hinj
    (fun w ↦ ENNReal.ofReal (1 / (Real.pi * (1 + ‖w‖ ^ 2) ^ 2)) * g w)
  rw [setLIntegral_congr (ae_eq_univ.2 hTU), setLIntegral_univ] at key
  refine Eq.trans ?_ key.symm
  rw [← setLIntegral_univ, ← setLIntegral_congr (ae_eq_univ.2 hUc)]
  refine setLIntegral_congr_fun hUo.measurableSet fun z hz ↦ ?_
  have hz' : 0 < ‖-conj b * z + conj a‖ := norm_pos_iff.2 hz
  simp only [Pi.mul_apply]
  rw [(hd z hz).differentiableAt.det_complexToReal_fderiv, (hd z hz).deriv, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _), one_add_norm_chordalRotation_sq h hz,
      abs_of_nonneg (sq_nonneg _),
    norm_div, norm_one, norm_pow]
  congr 2
  generalize ‖-conj b * z + conj a‖ = p at hz' ⊢
  have := one_add_pos z
  field_simp

/-- If `|a|² + |b|² = 1`, almost every point is not the pole of `chordalRotation a b`. -/
theorem ae_ne_pole_chordalRotation {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ∀ᵐ z ∂chordalMeasure, -conj b * z + conj a ≠ 0 := by
  refine (withDensity_absolutelyContinuous _ _).ae_le (ae_iff.2 ?_)
  simpa using volume_zero_line (p := -conj b) (q := conj a) (by simpa using ne_or_ne h)

/-- The invariance formula: the integral of `φ (chordalDist z w)` with respect to
`chordalMeasure` in `z` is the same for `w` and for `0`. -/
theorem lintegral_comp_chordalDist {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (w : ℂ) :
    ∫⁻ z, φ (chordalDist z w) ∂chordalMeasure = ∫⁻ z, φ (chordalDist z 0) ∂chordalMeasure := by
  obtain ⟨a, b, h, hw, h0⟩ := exists_chordalRotation_eq_zero w
  have hc : Measurable fun z : ℂ ↦ chordalDist z 0 :=
    (continuous_chordalDist.comp (continuous_id.prodMk continuous_const)).measurable
  rw [← (measurePreserving_chordalRotation h).lintegral_comp (f :=
    fun z ↦ φ (chordalDist z 0)) (hφ.comp hc)]
  refine lintegral_congr_ae ((ae_ne_pole_chordalRotation h).mono fun z hz ↦ ?_)
  dsimp only
  rw [← chordalDist_chordalRotation h hz hw, h0]

/-! ## Integrals -/

/-- `chordalDist z w ²` is uniformly distributed on `[0, 1]` when `z` has the law
`chordalMeasure`. -/
theorem lintegral_comp_chordalDist_sq {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (w : ℂ) :
    ∫⁻ z, φ (chordalDist z w ^ 2) ∂chordalMeasure = ∫⁻ t in Ioo (0 : ℝ) 1, φ t := by
  rw [lintegral_comp_chordalDist (φ := fun t ↦ φ (t ^ 2)) (by fun_prop) w, chordalMeasure]
  simp only [chordalDist_sq_eq, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, mul_one]
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_density (by fun_prop)]
  simp only [Pi.mul_apply]
  rw [TauCeti.lintegral_fun_norm_addHaar
    (f := fun r ↦ ENNReal.ofReal (1 / (Real.pi * (1 + r ^ 2) ^ 2)) * φ (r ^ 2 / (1 + r ^ 2)))
    (by fun_prop)]
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ ↦ r ^ 2 / (1 + r ^ 2))
      (2 * r / (1 + r ^ 2) ^ 2) (Ioi 0) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    have h2 := h1.div (h1.const_add 1) (by positivity : (1 : ℝ) + r ^ 2 ≠ 0)
    convert h2.hasDerivWithinAt using 1
    ring
  have hinj : InjOn (fun r : ℝ ↦ r ^ 2 / (1 + r ^ 2)) (Ioi 0) := fun r hr s hs hrs ↦ by
    simp only [mem_Ioi] at hr hs
    dsimp only at hrs
    rw [div_eq_div_iff (by positivity) (by positivity)] at hrs
    exact (pow_left_inj₀ hr.le hs.le two_ne_zero).1 (by linarith)
  have himg : (fun r : ℝ ↦ r ^ 2 / (1 + r ^ 2)) '' Ioi 0 = Ioo 0 1 := by
    ext t
    simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
    · rintro ⟨h0, h1⟩
      have h2 : 0 < 1 - t := by linarith
      refine ⟨√(t / (1 - t)), Real.sqrt_pos.2 (div_pos h0 h2), ?_⟩
      rw [Real.sq_sqrt (div_pos h0 h2).le]
      field_simp
      ring
  have key := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj φ
  rw [himg] at key
  rw [key, Complex.volume_ball, Complex.finrank_real_complex, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr' : (0 : ℝ) < r := hr
  have := Real.pi_pos
  have hc : ((2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal 1 ^ 2 * (NNReal.pi : ℝ≥0∞)) =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [ENNReal.ofReal_mul (by norm_num), ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    simp
  rw [hc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity)]
  congr 2
  simp only [Nat.add_one_sub_one, pow_one]
  field_simp

/-- `chordalMeasure` is a probability measure. -/
instance isProbabilityMeasure_chordalMeasure : IsProbabilityMeasure chordalMeasure := by
  refine ⟨?_⟩
  have h := lintegral_comp_chordalDist_sq (φ := fun _ ↦ 1) measurable_const 0
  simpa using h

/-- `chordalMeasure (chordalBall z ρ) = ρ²` for `ρ ∈ [0, 1]`. -/
theorem chordalMeasure_chordalBall (z : ℂ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    chordalMeasure (chordalBall z ρ) = ENNReal.ofReal (ρ ^ 2) := by
  have h := lintegral_comp_chordalDist_sq (φ := (Iio (ρ ^ 2)).indicator 1)
    (measurable_one.indicator measurableSet_Iio) z
  have h2 : ∀ w, (Iio (ρ ^ 2)).indicator (1 : ℝ → ℝ≥0∞) (chordalDist w z ^ 2) =
      (chordalBall z ρ).indicator 1 w := fun w ↦ by
    have : chordalDist w z ^ 2 ∈ Iio (ρ ^ 2) ↔ w ∈ chordalBall z ρ :=
      pow_lt_pow_iff_left₀ (chordalDist_nonneg _ _) h0 two_ne_zero
    by_cases hw : w ∈ chordalBall z ρ
    · rw [indicator_of_mem hw, indicator_of_mem (this.2 hw)]; rfl
    · rw [indicator_of_notMem hw, indicator_of_notMem (mt this.1 hw)]
  simp only [h2] at h
  rw [lintegral_indicator_one (measurableSet_chordalBall z ρ)] at h
  have h3 : ρ ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  rw [h, lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
  have : Iio (ρ ^ 2) ∩ Ioo 0 1 = Ioo 0 (ρ ^ 2) := by
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans_le h3⟩⟩
  rw [this, Real.volume_Ioo, sub_zero]

/-- The closed disc of chordal radius `ρ ∈ [0, 1]` has measure `ρ²` too. -/
theorem chordalMeasure_setOf_chordalDist_le (z : ℂ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    chordalMeasure {w | chordalDist w z ≤ ρ} = ENNReal.ofReal (ρ ^ 2) := by
  have hm : MeasurableSet {w | chordalDist w z ≤ ρ} :=
    measurableSet_le (continuous_chordalDist.comp
      (continuous_id.prodMk continuous_const)).measurable measurable_const
  have h := lintegral_comp_chordalDist_sq (φ := (Iic (ρ ^ 2)).indicator 1)
    (measurable_one.indicator measurableSet_Iic) z
  have h2 : ∀ w, (Iic (ρ ^ 2)).indicator (1 : ℝ → ℝ≥0∞) (chordalDist w z ^ 2) =
      {w | chordalDist w z ≤ ρ}.indicator 1 w := fun w ↦ by
    have : chordalDist w z ^ 2 ∈ Iic (ρ ^ 2) ↔ w ∈ {w | chordalDist w z ≤ ρ} :=
      pow_le_pow_iff_left₀ (chordalDist_nonneg _ _) h0 two_ne_zero
    by_cases hw : w ∈ {w | chordalDist w z ≤ ρ}
    · rw [indicator_of_mem hw, indicator_of_mem (this.2 hw)]; rfl
    · rw [indicator_of_notMem hw, indicator_of_notMem (mt this.1 hw)]
  simp only [h2] at h
  rw [lintegral_indicator_one hm] at h
  have h3 : ρ ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  rw [h, lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    ← Measure.restrict_apply measurableSet_Iic, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    Measure.restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic, min_eq_right h3,
    Real.volume_Ioc, sub_zero]

/-- The Bochner form of `lintegral_comp_chordalDist_sq`, for a continuous `φ ≥ 0`. -/
theorem integral_comp_chordalDist_sq {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : ∀ t ∈ Icc 0 1, 0 ≤ φ t)
    (w : ℂ) : ∫ z, φ (chordalDist z w ^ 2) ∂chordalMeasure = ∫ t in (0 : ℝ)..1, φ t := by
  have hc : Continuous fun z : ℂ ↦ chordalDist z w :=
    continuous_chordalDist.comp (continuous_id.prodMk continuous_const)
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun z ↦ h0 _ ⟨sq_nonneg _, pow_le_one₀ (chordalDist_nonneg _ _)
        (chordalDist_le_one _ _)⟩)
      (by fun_prop),
    lintegral_comp_chordalDist_sq (φ := fun t ↦ ENNReal.ofReal (φ t)) (by fun_prop) w,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_eq_lintegral_of_nonneg_ae _ (by fun_prop)]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ h0 t (Ioo_subset_Icc_self ht)

/-- `∫₀¹ (1 - t)^a dt = 1 / (a + 1)`. -/
private lemma integral_one_sub_pow (a : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ a = 1 / ((a : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ a) 1]
  simp

/-- `∫ |chordalCoh z w|^(2a) dchordalMeasure(z) = 1 / (a + 1)`. -/
theorem integral_norm_chordalCoh_pow (a : ℕ) (w : ℂ) :
    ∫ z, ‖chordalCoh z w‖ ^ (2 * a) ∂chordalMeasure = 1 / (a + 1) := by
  simp only [pow_mul, norm_chordalCoh_sq]
  rw [integral_comp_chordalDist_sq (φ := fun t ↦ (1 - t) ^ a) (by fun_prop)
    (fun t ht ↦ pow_nonneg (by linarith [ht.2]) _), integral_one_sub_pow]

/-- The integral of `|chordalCoh z w|^(2a) * chordalDist z w ²` with respect to `chordalMeasure`
in `z` is `1 / ((a + 1) (a + 2))`. -/
theorem integral_norm_chordalCoh_pow_mul_chordalDist_sq (a : ℕ) (w : ℂ) :
    ∫ z, ‖chordalCoh z w‖ ^ (2 * a) * chordalDist z w ^ 2 ∂chordalMeasure = 1 / ((a + 1) * (a + 2))
      := by
  simp only [pow_mul, norm_chordalCoh_sq]
  rw [integral_comp_chordalDist_sq (φ := fun t ↦ (1 - t) ^ a * t) (by fun_prop)
    (fun t ht ↦ mul_nonneg (pow_nonneg (by linarith [ht.2]) _) ht.1)]
  have h : ∀ t : ℝ, (1 - t) ^ a * t = (1 - t) ^ a - (1 - t) ^ (a + 1) := fun t ↦ by ring
  simp only [h]
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_one_sub_pow,
    integral_one_sub_pow]
  push_cast
  field_simp
  ring


/-- The involution `z ↦ (c - z) / (1 + c̄ z)`, which exchanges `0` and `c`, is the rotation with
`a = i / √(1 + |c|²)` and `b = -i c / √(1 + |c|²)`. -/
theorem chordalRotation_exchange (c z : ℂ) :
    chordalRotation (Complex.I / (√(1 + ‖c‖ ^ 2) : ℝ)) (-Complex.I * c / (√(1 + ‖c‖ ^ 2) : ℝ)) z =
      (c - z) / (1 + conj c * z) := by
  have h := sqrt_ne c
  have h1 : Complex.I / (√(1 + ‖c‖ ^ 2) : ℝ) * z + -Complex.I * c / (√(1 + ‖c‖ ^ 2) : ℝ) =
      -(Complex.I / (√(1 + ‖c‖ ^ 2) : ℝ)) * (c - z) := by ring
  have h2 : -conj (-Complex.I * c / (√(1 + ‖c‖ ^ 2) : ℝ)) * z +
      conj (Complex.I / (√(1 + ‖c‖ ^ 2) : ℝ)) =
      -(Complex.I / (√(1 + ‖c‖ ^ 2) : ℝ)) * (1 + conj c * z) := by
    simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [chordalRotation, h1, h2,
    mul_div_mul_left _ _ (neg_ne_zero.2 (div_ne_zero Complex.I_ne_zero h))]

/-- The coefficients of `chordalRotation_exchange` are those of a rotation. -/
theorem norm_sq_add_norm_sq_exchange (c : ℂ) :
    ‖Complex.I / (√(1 + ‖c‖ ^ 2) : ℝ)‖ ^ 2 + ‖-Complex.I * c / (√(1 + ‖c‖ ^ 2) : ℝ)‖ ^ 2 = 1 := by
  rw [norm_div, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (sqrt_one_add_pos c).le, div_pow, div_pow, one_pow,
    Real.sq_sqrt (one_add_pos c).le, ← add_div, div_self (one_add_pos c).ne']

end AnalysisToolkit
