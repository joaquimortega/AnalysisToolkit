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

/-- The inversion is a reflection of the hyperbolic plane, whose mirror is the unit circle. -/
private theorem isReflection_inversion :
    IsReflection (volume : Measure UpperHalfPlane) (inversion • ·)
      fun z ↦ (1 - ‖(z : ℂ)‖ ^ 2) / (1 + ‖(z : ℂ)‖ ^ 2) := by
  have hs0 : ∀ z : UpperHalfPlane, 0 ≤ (1 - ‖(z : ℂ)‖ ^ 2) / (1 + ‖(z : ℂ)‖ ^ 2) →
      ‖(z : ℂ)‖ ≤ 1 := by
    intro z hz
    have h1 := (div_nonneg_iff.1 hz).resolve_right fun h2 ↦ by
      nlinarith [h2.2, sq_nonneg ‖(z : ℂ)‖]
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith [h1.1])
  refine ⟨isometry_smul _ inversion, inversion_smul_inversion_smul,
    measurePreserving_smul inversion volume, ?_, fun z ↦ ?_,
    fun z w hz hw ↦ dist_le_dist_inversion_smul _ _ (hs0 z hz) (hs0 w hw)⟩
  · have hc : Continuous fun z : UpperHalfPlane ↦ ‖(z : ℂ)‖ := UpperHalfPlane.continuous_coe.norm
    exact (continuous_const.sub (hc.pow 2)).div (continuous_const.add (hc.pow 2))
      fun z ↦ by positivity
  · have h0 : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.ne_zero
    simp only [norm_coe_inversion_smul]
    field_simp
    ring

/-- The conjugate of a reflection by an isometry of a group action that preserves the measure is a
reflection. -/
private theorem isReflection_smul_conj {G X : Type*} [Group G] [MetricSpace X]
    [MeasurableSpace X] [MulAction G X] [IsIsometricSMul G X] {m : Measure X} {σ : X → X}
    {s : X → ℝ} (hσ : IsReflection m σ s) (g : G) (hg : MeasurePreserving (g • · : X → X) m m)
    (hg' : MeasurePreserving (g⁻¹ • · : X → X) m m) :
    IsReflection m (fun z ↦ g • σ (g⁻¹ • z)) fun z ↦ s (g⁻¹ • z) where
  isometry := (isometry_smul X g).comp (hσ.isometry.comp (isometry_smul X g⁻¹))
  involutive z := by simp only [inv_smul_smul, hσ.involutive _, smul_inv_smul]
  measurePreserving := hg.comp (hσ.measurePreserving.comp hg')
  continuous := hσ.continuous.comp (isometry_smul X g⁻¹).continuous
  apply_reflection z := by simp only [inv_smul_smul, hσ.apply_reflection]
  dist_le z w hz hw := by
    have h : dist z (g • σ (g⁻¹ • w)) = dist (g⁻¹ • z) (σ (g⁻¹ • w)) := by
      rw [← (isometry_smul X g⁻¹).dist_eq z, inv_smul_smul]
    rw [h, ← (isometry_smul X g⁻¹).dist_eq z w]
    exact hσ.dist_le _ _ hz hw

/-- Any two points of the hyperbolic plane are the images, by one isometry, of a point and of its
mirror image in the unit circle. -/
private theorem exists_smul_eq_and_smul_inversion_smul_eq (x y : UpperHalfPlane) (hxy : x ≠ y) :
    ∃ (h : GL (Fin 2) ℝ) (p : UpperHalfPlane), h • p = x ∧ h • inversion • p = y := by
  obtain ⟨g, hx, hy⟩ := TauCeti.UpperHalfPlane.exists_geodesicLine_zero_eq_and_dist_eq x y
  have hd : 0 < dist x y := dist_pos.2 hxy
  set d := dist x y
  induction g using QuotientGroup.induction_on with | _ g =>
  -- `g` carries the imaginary axis to the geodesic from `x` to `y`, and `D` is the dilation by
  -- `exp (d / 2)`, which centres the segment on the unit circle.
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
  set p : UpperHalfPlane := UpperHalfPlane.mk ⟨0, a⁻¹⟩ (inv_pos.2 ha0) with hp
  have hpc : (p : ℂ) = (a⁻¹ : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [hp]
  refine ⟨Matrix.SpecialLinearGroup.mapGL ℝ g * D, p, ?_, ?_⟩
  · have h1 : D • p = UpperHalfPlane.I := by
      apply UpperHalfPlane.coe_injective
      rw [hD, UpperHalfPlane.coe_pos_real_smul, hpc, Complex.real_smul, ← mul_assoc,
        ← Complex.ofReal_mul, mul_inv_cancel₀ ha0.ne', Complex.ofReal_one, one_mul,
        UpperHalfPlane.coe_I]
    rw [mul_smul, h1, ← hx, TauCeti.UpperHalfPlane.geodesicLine_zero]
    rfl
  · have h1 : D • inversion • p =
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
    rw [mul_smul, h1, ← hy, TauCeti.UpperHalfPlane.geodesicLine_def]
    rfl

/-- Any two points of the hyperbolic plane are exchanged by a reflection. -/
private theorem exists_isReflection_upperHalfPlane (x y : UpperHalfPlane) (hxy : x ≠ y) :
    ∃ σ s, IsReflection (volume : Measure UpperHalfPlane) σ s ∧ σ x = y := by
  obtain ⟨h, p, hpx, hpy⟩ := exists_smul_eq_and_smul_inversion_smul_eq x y hxy
  refine ⟨_, _, isReflection_smul_conj isReflection_inversion h (measurePreserving_smul h volume)
    (measurePreserving_smul h⁻¹ volume), ?_⟩
  simp only [← hpx, inv_smul_smul, hpy]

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
  · intro A _ r hr hAr
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hr0 : 0 < r := hr.1
    rw [thickening_ofRiemannianMetric, hvol]
    rw [hvol, ← hball r hr0.le] at hAr
    have h := measure_thickening_ball_le exists_isReflection_upperHalfPlane A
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
