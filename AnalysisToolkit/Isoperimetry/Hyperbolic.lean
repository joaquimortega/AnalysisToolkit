/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

import TauCeti.Topology.VectorBundle.Riemannian.Basic
public import AnalysisToolkit.Isoperimetry.OfThickening
public import AnalysisToolkit.Isoperimetry.Polarization
public import AnalysisToolkit.Isoperimetry.HyperbolicArea
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# The isoperimetric inequality of the hyperbolic plane

`4π |A| + |A|² ≤ |∂A|²` for the open, relatively compact sets `A ≠ ∅` of the hyperbolic plane (the
upper half-plane with the Poincaré metric, of curvature `-1`) with smooth boundary. The reflections
in geodesics preserve the area, so discs have the smallest neighbourhoods
(`measure_thickening_ball_le`), and the inequality follows from the growth of the area of a disc.

## Main results

* `isoperimetricInequality_upperHalfPlane`: the inequality, for any Riemannian structure on the
  upper half-plane with the Poincaré metric, and for `volume` of `UpperHalfPlane`. The statement
  uses Mathlib and the definitions of this library only.
* `isoperimetricInequality_upperHalfPlane_poincare`: the same for the Poincaré metric of Tau Ceti.
* `isRegularProfile_upperHalfPlane`: the profile `4πx + x²` is regular on `(0, ∞)`.

**Provenance.** MR4929479, `Monotonicity/Isoperimetric/Hyperbolic.lean`. Changes: the measure is
`volume`; the regularity of the profile is a separate statement.
-/

public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace AnalysisToolkit.Isoperimetry

open RiemannianManifold

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

open UpperHalfPlane in
/-- The hyperbolic plane is doubling at small scales. -/
private theorem isUnifLocDoublingMeasure_upperHalfPlane :
    IsUnifLocDoublingMeasure (volume : Measure UpperHalfPlane) := by
  set C : ℝ := (3 + 4 * Real.sinh (1 / 2) ^ 2) ^ 2 with hC
  have hball : ∀ (x : UpperHalfPlane) (t : ℝ), 0 ≤ t → volume (Metric.ball x t) =
      ENNReal.ofReal (4 * Real.pi * Real.sinh (t / 2) ^ 2) := by
    intro x t ht
    have h := Real.cosh_two_mul (t / 2)
    rw [mul_div_cancel₀ t two_ne_zero, Real.cosh_sq] at h
    rw [← riemannianVolume_eq_volume, riemannianVolume_upperHalfPlane_ball x ht, h]
    ring_nf
  refine isUnifLocDoublingMeasure_of_ball_three_mul C.toNNReal fun ε hε x ↦ ?_
  have hε0 := hε.1
  rw [hball x _ (by positivity), hball x _ hε0.le, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal C (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have ha : 0 ≤ Real.sinh (ε / 2) := Real.sinh_nonneg_iff.2 (by positivity)
  have hle : Real.sinh (ε / 2) ≤ Real.sinh (1 / 2) :=
    Real.sinh_le_sinh.2 (by linarith [hε.2])
  have h3 : Real.sinh (3 * ε / 2) ≤ (3 + 4 * Real.sinh (1 / 2) ^ 2) * Real.sinh (ε / 2) := by
    rw [mul_div_assoc, Real.sinh_three_mul]
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hle 2) ha
    nlinarith
  have h4 := pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 (by positivity)) h3 2
  rw [mul_pow, ← hC] at h4
  nlinarith [Real.pi_pos]

/-- The inversion `z ↦ 1 / conj z` in the unit circle, as an element of `GL(2, ℝ)`. -/
private noncomputable def inversion : GL (Fin 2) ℝ :=
  UpperHalfPlane.J * Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S

/-- The inversion is the reflection `z ↦ -conj z` composed with `z ↦ -1 / z`. -/
private theorem inversion_smul (z : UpperHalfPlane) :
    inversion • z = UpperHalfPlane.J • ModularGroup.S • z := by
  rw [inversion, mul_smul, MulAction.compHom_smul_def]

/-- The formula for the inversion. -/
private theorem coe_inversion_smul (z : UpperHalfPlane) :
    ((inversion • z : UpperHalfPlane) : ℂ) = (starRingEnd ℂ z)⁻¹ := by
  rw [inversion_smul, UpperHalfPlane.coe_J_smul, UpperHalfPlane.modular_S_smul]
  change -starRingEnd ℂ (-(z : ℂ))⁻¹ = _
  rw [map_inv₀, map_neg, inv_neg, neg_neg]

/-- The inversion is an involution. -/
private theorem inversion_smul_inversion_smul (z : UpperHalfPlane) :
    inversion • inversion • z = z := by
  apply UpperHalfPlane.coe_injective
  rw [coe_inversion_smul, coe_inversion_smul, map_inv₀, Complex.conj_conj, inv_inv]

/-- The imaginary part of the inversion of `z`. -/
private theorem im_inversion_smul (z : UpperHalfPlane) :
    (inversion • z).im = z.im / ‖(z : ℂ)‖ ^ 2 := by
  rw [← UpperHalfPlane.coe_im, coe_inversion_smul, Complex.inv_im, Complex.conj_im, neg_neg,
    Complex.normSq_conj, Complex.normSq_eq_norm_sq, UpperHalfPlane.coe_im]

/-- The inversion inverts the modulus. -/
private theorem norm_coe_inversion_smul (z : UpperHalfPlane) :
    ‖((inversion • z : UpperHalfPlane) : ℂ)‖ = ‖(z : ℂ)‖⁻¹ := by
  rw [coe_inversion_smul, norm_inv, Complex.norm_conj]

/-- The inversion is a hyperbolic isometry. -/
private theorem isometry_inversion_smul :
    Isometry (inversion • · : UpperHalfPlane → UpperHalfPlane) := by
  simp only [inversion_smul]
  exact TauCeti.UpperHalfPlane.isometry_J_smul.comp (isometry_smul UpperHalfPlane ModularGroup.S)

/-- Two points of the closed half-disc are nearer to each other than to their mirror images. -/
private theorem dist_le_dist_inversion_smul (a b : UpperHalfPlane) (ha : ‖(a : ℂ)‖ ≤ 1)
    (hb : ‖(b : ℂ)‖ ≤ 1) : dist a b ≤ dist a (inversion • b) := by
  have hb0 : 0 < ‖(b : ℂ)‖ := norm_pos_iff.2 b.ne_zero
  have key : ‖(a : ℂ) - b‖ ≤ ‖(a : ℂ) - (inversion • b : UpperHalfPlane)‖ * ‖(b : ℂ)‖ := by
    have h1 : ‖(a : ℂ) - (inversion • b : UpperHalfPlane)‖ * ‖(b : ℂ)‖ =
        ‖(a : ℂ) * starRingEnd ℂ b - 1‖ := by
      have hb' : starRingEnd ℂ (b : ℂ) ≠ 0 := (map_ne_zero _).2 b.ne_zero
      rw [← Complex.norm_conj (b : ℂ), ← norm_mul, coe_inversion_smul, sub_mul,
        inv_mul_cancel₀ hb']
    rw [h1, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    have h2 : Complex.normSq ((a : ℂ) * starRingEnd ℂ b - 1) - Complex.normSq ((a : ℂ) - b) =
        (1 - Complex.normSq a) * (1 - Complex.normSq b) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
      ring
    have h3 : ∀ c : ℂ, ‖c‖ ≤ 1 → 0 ≤ 1 - Complex.normSq c := fun c hc ↦ by
      rw [Complex.normSq_eq_norm_sq, sub_nonneg]
      exact pow_le_one₀ (norm_nonneg _) hc
    linarith [mul_nonneg (h3 _ ha) (h3 _ hb)]
  have hcosh : Real.cosh (dist a b) ≤ Real.cosh (dist a (inversion • b)) := by
    have := a.im_pos
    have := b.im_pos
    rw [UpperHalfPlane.cosh_dist, UpperHalfPlane.cosh_dist, im_inversion_smul, dist_eq_norm,
      dist_eq_norm]
    have h4 : ‖(a : ℂ) - (inversion • b : UpperHalfPlane)‖ ^ 2 /
        (2 * a.im * (b.im / ‖(b : ℂ)‖ ^ 2)) =
        (‖(a : ℂ) - (inversion • b : UpperHalfPlane)‖ * ‖(b : ℂ)‖) ^ 2 / (2 * a.im * b.im) := by
      field_simp
    rw [h4]
    gcongr
  rwa [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at hcosh

/-- Any two points of the hyperbolic plane are exchanged by a reflection. -/
private theorem exists_isReflection_upperHalfPlane (x y : UpperHalfPlane) (hxy : x ≠ y) :
    ∃ σ s, IsReflection (volume : Measure UpperHalfPlane) σ s ∧ σ x = y ∧ 0 < s x := by
  obtain ⟨g, hx, hy⟩ := TauCeti.UpperHalfPlane.exists_geodesicLine_zero_eq_and_dist_eq x y
  have hd : 0 < dist x y := dist_pos.2 hxy
  set d := dist x y
  induction g using QuotientGroup.induction_on with | _ g =>
  set a : ℝ := Real.exp (d / 2) with ha
  have ha0 : 0 < a := Real.exp_pos _
  let D : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, 0; 0, 1]
    (by simp [Matrix.det_fin_two_of, ha0.ne'])
  have hD : ∀ z : UpperHalfPlane, D • z = (⟨a, ha0⟩ : {t : ℝ // 0 < t}) • z := by
    intro z
    have hdet : 0 < D.det.val := by simpa [D, Matrix.det_fin_two_of] using ha0
    apply UpperHalfPlane.coe_injective
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet, UpperHalfPlane.coe_pos_real_smul]
    simp [D, UpperHalfPlane.num, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  set h : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ g * D with hh
  have hiso : Isometry (h • · : UpperHalfPlane → UpperHalfPlane) := by
    have h1 : (h • · : UpperHalfPlane → UpperHalfPlane) =
        (g • ·) ∘ ((⟨a, ha0⟩ : {t : ℝ // 0 < t}) • ·) := by
      funext z
      simp only [hh, mul_smul, hD, Function.comp_apply, MulAction.compHom_smul_def]
    rw [h1]
    exact (isometry_smul UpperHalfPlane g).comp (UpperHalfPlane.isometry_pos_mul _)
  have hiso' : Isometry (h⁻¹ • · : UpperHalfPlane → UpperHalfPlane) :=
    Isometry.of_dist_eq fun z w ↦ by
      have := hiso.dist_eq (h⁻¹ • z) (h⁻¹ • w)
      simpa only [smul_inv_smul] using this.symm
  set p : UpperHalfPlane := UpperHalfPlane.mk ⟨0, a⁻¹⟩ (inv_pos.2 ha0) with hp
  have hpc : (p : ℂ) = (a⁻¹ : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [hp]
  have hpx : h • p = x := by
    have h1 : D • p = UpperHalfPlane.I := by
      apply UpperHalfPlane.coe_injective
      rw [hD, UpperHalfPlane.coe_pos_real_smul, hpc, Complex.real_smul, ← mul_assoc,
        ← Complex.ofReal_mul, mul_inv_cancel₀ ha0.ne', Complex.ofReal_one, one_mul,
        UpperHalfPlane.coe_I]
    rw [hh, mul_smul, h1, ← hx, TauCeti.UpperHalfPlane.geodesicLine_zero]
    rfl
  have hpy : h • inversion • p = y := by
    have h1 : D • inversion • p =
        UpperHalfPlane.mk ⟨0, Real.exp d⟩ (Real.exp_pos d) := by
      apply UpperHalfPlane.coe_injective
      have h2 : ((inversion • p : UpperHalfPlane) : ℂ) = a * Complex.I := by
        rw [coe_inversion_smul, hpc, map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        rw [mul_inv, inv_inv, inv_neg, Complex.inv_I, neg_neg]
      have h3 : a * a = Real.exp d := by rw [ha, ← Real.exp_add, add_halves]
      rw [hD, UpperHalfPlane.coe_pos_real_smul, h2, Complex.real_smul, ← mul_assoc,
        ← Complex.ofReal_mul, h3]
      apply Complex.ext <;> simp [Complex.exp_ofReal_re]
    rw [hh, mul_smul, h1, ← hy, TauCeti.UpperHalfPlane.geodesicLine_def]
    rfl
  set σ : UpperHalfPlane → UpperHalfPlane := fun z ↦ h • inversion • h⁻¹ • z with hσ
  set s : UpperHalfPlane → ℝ := fun z ↦
    (1 - ‖((h⁻¹ • z : UpperHalfPlane) : ℂ)‖ ^ 2) /
      (1 + ‖((h⁻¹ • z : UpperHalfPlane) : ℂ)‖ ^ 2) with hs
  have hs0 : ∀ z, 0 ≤ s z → ‖((h⁻¹ • z : UpperHalfPlane) : ℂ)‖ ≤ 1 := by
    intro z hz
    have h1 := (div_nonneg_iff.1 hz).resolve_right fun h2 ↦ by
      nlinarith [h2.2, sq_nonneg ‖((h⁻¹ • z : UpperHalfPlane) : ℂ)‖]
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith [h1.1])
  refine ⟨σ, s, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hiso.comp (isometry_inversion_smul.comp hiso')
  · intro z
    simp only [hσ, inv_smul_smul, inversion_smul_inversion_smul, smul_inv_smul]
  · exact (measurePreserving_smul h volume).comp
      ((measurePreserving_smul inversion volume).comp (measurePreserving_smul h⁻¹ volume))
  · have hc : Continuous fun z ↦ ‖((h⁻¹ • z : UpperHalfPlane) : ℂ)‖ :=
      (UpperHalfPlane.continuous_coe.comp hiso'.continuous).norm
    exact (continuous_const.sub (hc.pow 2)).div (continuous_const.add (hc.pow 2))
      fun z ↦ by positivity
  · intro z
    have h0 : 0 < ‖((h⁻¹ • z : UpperHalfPlane) : ℂ)‖ := norm_pos_iff.2 (UpperHalfPlane.ne_zero _)
    simp only [hs, hσ, inv_smul_smul, norm_coe_inversion_smul]
    field_simp
    ring
  · intro z w hz hw
    have h1 : dist z (σ w) = dist (h⁻¹ • z) (inversion • h⁻¹ • w) := by
      rw [← hiso'.dist_eq z (σ w)]
      simp only [hσ, inv_smul_smul]
    rw [h1, ← hiso'.dist_eq z w]
    exact dist_le_dist_inversion_smul _ _ (hs0 z hz) (hs0 w hw)
  · simp only [hσ, ← hpx, inv_smul_smul, hpy]
  · have h1 : ‖(p : ℂ)‖ < 1 := by
      rw [hpc, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (inv_pos.2 ha0).le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.2 (by positivity))
    simp only [hs, ← hpx, inv_smul_smul]
    have : ‖(p : ℂ)‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero
    exact div_pos (by linarith) (by positivity)

/-- The neighbourhood of a hyperbolic disc contains the disc with the sum of the radii. -/
private theorem ball_add_subset_thickening (o : UpperHalfPlane) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) : Metric.ball o (r + ε) ⊆ Metric.thickening ε (Metric.ball o r) := by
  refine ball_add_subset_thickening_of_segments hr hε fun x _ t ht ↦ ?_
  obtain ⟨g, ho, hgx⟩ := TauCeti.UpperHalfPlane.exists_geodesicLine_zero_eq_and_dist_eq o x
  refine ⟨TauCeti.UpperHalfPlane.geodesicLine g t, ?_, ?_⟩
  · have h := TauCeti.UpperHalfPlane.dist_geodesicLine g 0 t
    rw [ho, zero_sub, abs_neg, abs_of_nonneg ht.1] at h
    exact h.le
  · have h := TauCeti.UpperHalfPlane.dist_geodesicLine g t (dist o x)
    rw [hgx, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at h
    exact h.le

/-- `4πx + x²` is a regular profile on `(0, ∞)`; the total area of the hyperbolic plane is infinite
(`volume_univ_upperHalfPlane`). -/
theorem isRegularProfile_upperHalfPlane :
    IsRegularProfile ⊤ fun x ↦ 4 * Real.pi * x + x ^ 2 := by
  refine ⟨by fun_prop, fun x hx ↦ ?_, fun h ↦ absurd rfl h⟩
  have := hx.1
  positivity

/-- The isoperimetric inequality of the hyperbolic plane, for the Poincaré metric of Tau Ceti. -/
theorem isoperimetricInequality_upperHalfPlane_poincare :
    IsoperimetricInequality 𝓘(ℝ, ℂ) (volume : Measure UpperHalfPlane)
      fun x ↦ 4 * Real.pi * x + x ^ 2 := by
  have hvol : riemannianVolume 𝓘(ℝ, ℂ) UpperHalfPlane = volume :=
    UpperHalfPlane.riemannianVolume_eq_volume
  have : (volume : Measure UpperHalfPlane).IsOpenPosMeasure := by
    rw [← hvol]
    infer_instance
  have := isUnifLocDoublingMeasure_upperHalfPlane
  have hball : ∀ t : ℝ, 0 ≤ t → volume (Metric.ball UpperHalfPlane.I t) =
      ENNReal.ofReal (2 * Real.pi * (Real.cosh t - 1)) := fun t ht ↦ by
    rw [← hvol, riemannianVolume_upperHalfPlane_ball _ ht]
  rw [← hvol]
  refine IsoperimetricInequality.of_thickening (v := fun r ↦ 2 * Real.pi * (Real.cosh r - 1))
    (v' := fun r ↦ 2 * Real.pi * Real.sinh r) (R := ⊤)
    (fun x hx ↦ ?_) (fun r _ ↦ ?_) (fun r hr ↦ ?_) ?_
  · have hx0 : 0 < x := hx.1
    set y : ℝ := 1 + x / (2 * Real.pi) with hy
    have hy1 : 1 < y := lt_add_of_pos_right _ (by positivity)
    refine ⟨Real.arcosh y, ⟨Real.arcosh_pos hy1, ENNReal.ofReal_lt_top⟩, ?_⟩
    rw [Real.cosh_arcosh hy1.le, hy, add_sub_cancel_left, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  · exact (((Real.hasDerivAt_cosh r).sub_const 1).const_mul (2 * Real.pi))
  · have hr0 : 0 < r := hr.1
    have : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.2 hr0.le
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sinh_sq]
    ring
  · intro A hA r hr hAr
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hr0 : 0 < r := hr.1
    rw [thickening_ofRiemannianMetric, hvol]
    rw [hvol, ← hball r hr0.le] at hAr
    have h := measure_thickening_ball_le exists_isReflection_upperHalfPlane hA
      UpperHalfPlane.I hAr.ge ε
    rw [← hball _ (add_pos hr0 hε).le]
    exact (measure_mono (ball_add_subset_thickening _ hr0 hε)).trans h

/-- The derivative of the inclusion of the upper half-plane in `ℂ` is the identity. -/
private theorem mvfderiv_upperHalfPlane_coe (z : UpperHalfPlane) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mvfderiv 𝓘(ℝ, ℂ) UpperHalfPlane.coe z v = tangentSpaceCastModel 𝓘(ℝ, ℂ) z v := by
  have h : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) UpperHalfPlane.coe z (ContinuousLinearMap.id ℝ ℂ) := by
    refine ⟨UpperHalfPlane.continuous_coe.continuousAt, ?_⟩
    refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓘(ℝ, ℂ)) z] with w hw
      exact (extChartAt 𝓘(ℝ, ℂ) z).right_inv hw
    · exact (extChartAt 𝓘(ℝ, ℂ) z).right_inv (mem_extChartAt_target z)
  rw [mvfderiv, h.mfderiv]
  rfl

/-- **The isoperimetric inequality of the hyperbolic plane**: `|∂A|² ≥ 4π |A| + |A|²`. The
Riemannian structure `g` is that of the upper half-plane, `⟪v, w⟫ = ⟪dι(v), dι(w)⟫ / (Im z)²` for
the inclusion `ι` in `ℂ`.

The assumption that the upper half-plane is a real `C¹` manifold always holds: it follows from the
instance `TauCeti.UpperHalfPlane.instIsManifoldReal`. It is there so that the statement can be read
with Mathlib alone, which only has the complex structure. -/
theorem isoperimetricInequality_upperHalfPlane (_ : IsManifold 𝓘(ℝ, ℂ) 1 UpperHalfPlane)
    (g : RiemannianBundle fun z : UpperHalfPlane ↦ TangentSpace 𝓘(ℝ, ℂ) z)
    (_ : IsContinuousRiemannianBundle ℂ fun z : UpperHalfPlane ↦ TangentSpace 𝓘(ℝ, ℂ) z)
    (hg : ∀ (z : UpperHalfPlane) (v w : TangentSpace 𝓘(ℝ, ℂ) z),
      inner ℝ v w = inner ℝ (mvfderiv 𝓘(ℝ, ℂ) UpperHalfPlane.coe z v)
        (mvfderiv 𝓘(ℝ, ℂ) UpperHalfPlane.coe z w) / z.im ^ 2) :
    IsoperimetricInequality 𝓘(ℝ, ℂ) (volume : Measure UpperHalfPlane)
      fun x ↦ 4 * Real.pi * x + x ^ 2 := by
  obtain rfl : g = UpperHalfPlane.instRiemannianBundle :=
    Bundle.RiemannianBundle.ext fun z v w ↦ (hg z v w).trans <| by
      rw [mvfderiv_upperHalfPlane_coe, mvfderiv_upperHalfPlane_coe]
      exact (UpperHalfPlane.inner_tangentSpace z v w).symm
  exact isoperimetricInequality_upperHalfPlane_poincare

end AnalysisToolkit.Isoperimetry
