/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Chordal
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical coordinates in the unit sphere of `ℝ³`

## Main definitions

* `sphPt φ θ`: the point with longitude `φ` and colatitude `θ`,
  `(sin θ cos φ, sin θ sin φ, cos θ)`.

## Main results

* `lintegral_toSphere_sphPt`: `∫ g dσ = ∫_{-π}^{π} ∫_0^π g(φ, θ) sin θ dθ dφ` for the area
  `σ = volume.toSphere` (total mass `4π`).

**Provenance.** `BetaEnsembles/Sphere/Coordinates.lean` of MR3831027 (same author, Apache-2.0),
copied there from the formalization of MR2726443.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace AnalysisToolkit

/-- The unit sphere of `ℝ³` (local notation). -/
local notation "Sphere2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The point of `𝕊²` with longitude `φ` and colatitude `θ`. -/
def sphPt (φ θ : ℝ) : Sphere2 :=
  ⟨!₂[Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    linear_combination (Real.sin θ) ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ⟩

/-- `sphPt` depends continuously on the two angles. -/
@[fun_prop]
theorem continuous_sphPt : Continuous fun p : ℝ × ℝ ↦ sphPt p.1 p.2 := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    fun_prop

/-- Integration in `ℝ³`, the third coordinate being integrated first. -/
private theorem lintegral_three {F : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ h : ℝ, ∫⁻ q : ℝ × ℝ, F !₂[q.1, q.2, h] := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm
  have h2 := (volume_preserving_finTwoArrow ℝ).symm
  have hF' : Measurable fun p : Fin 3 → ℝ ↦ F (WithLp.toLp 2 p) :=
    hF.comp (PiLp.continuous_toLp 2 _).measurable
  have h3 : Measurable fun x : ℝ × (Fin 2 → ℝ) ↦
      F (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm x)) :=
    hF'.comp (MeasurableEquiv.measurable _)
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp hF, ← h1.lintegral_comp hF',
    Measure.volume_eq_prod, lintegral_prod _ h3.aemeasurable]
  refine lintegral_congr fun h ↦ ?_
  rw [← h2.lintegral_comp (f := fun y ↦ F (WithLp.toLp 2
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm (h, y))))
    (h3.comp measurable_prodMk_left)]
  refine lintegral_congr fun q ↦ ?_
  have : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm
      (h, MeasurableEquiv.finTwoArrow.symm q) = ![q.1, q.2, h] := by
    ext i
    fin_cases i <;> rfl
  exact congrArg (fun p ↦ F (WithLp.toLp 2 p)) this

/-- Integration in the plane in polar coordinates, as an iterated integral. -/
private theorem lintegral_plane {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q = ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal s * f (s * Real.cos φ, s * Real.sin φ) := by
  rw [← lintegral_comp_polarCoord_symm f, polarCoord_target, Measure.volume_eq_prod,
    setLIntegral_prod_symm]
  · simp only [polarCoord_symm_apply, smul_eq_mul]
  · have : Measurable fun p : ℝ × ℝ ↦ f (polarCoord.symm p) :=
      hf.comp continuous_polarCoord_symm.measurable
    exact (measurable_fst.ennreal_ofReal.smul this).aemeasurable

/-- The half-plane `s > 0`, with the area element `s ds dh`, in polar coordinates. -/
private theorem lintegral_halfPlane {f : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ h : ℝ, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * f s h =
      ∫⁻ θ in Ioo 0 Real.pi, ∫⁻ R in Ioi (0 : ℝ),
        ENNReal.ofReal (R ^ 2) * f (R * Real.sin θ) (R * Real.cos θ) *
          ENNReal.ofReal (Real.sin θ) := by
  set G : ℝ × ℝ → ℝ≥0∞ := fun q ↦ (Ioi (0 : ℝ)).indicator
    (fun s ↦ ENNReal.ofReal s * f s q.1) q.2 with hG
  have hGm : Measurable G := by
    have : G = (Prod.snd ⁻¹' Ioi (0 : ℝ)).indicator
        fun q : ℝ × ℝ ↦ ENNReal.ofReal q.2 * f q.2 q.1 := by
      ext q; rfl
    rw [this]
    exact (measurable_snd.ennreal_ofReal.mul (hf.comp measurable_swap)).indicator
      (measurable_snd measurableSet_Ioi)
  have h1 : ∫⁻ h : ℝ, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * f s h = ∫⁻ q, G q := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hGm.aemeasurable]
    exact lintegral_congr fun h ↦ (lintegral_indicator measurableSet_Ioi _).symm
  rw [h1, lintegral_plane hGm, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun θ ↦ ?_
  by_cases hθ : θ ∈ Ioo 0 Real.pi
  · have hθ' : θ ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    rw [indicator_of_mem hθ, indicator_of_mem hθ']
    refine setLIntegral_congr_fun measurableSet_Ioi fun R (hR : 0 < R) ↦ ?_
    have hs : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
    have hm : R * Real.sin θ ∈ Ioi (0 : ℝ) := mul_pos hR hs
    simp only [hG, indicator_of_mem hm]
    rw [sq, ENNReal.ofReal_mul hR.le, ENNReal.ofReal_mul hR.le]
    ring
  · rw [indicator_of_notMem hθ]
    by_cases hθ' : θ ∈ Ioo (-Real.pi) Real.pi
    · rw [indicator_of_mem hθ']
      have hs : Real.sin θ ≤ 0 := by
        have h0 : θ ≤ 0 := not_lt.1 fun h ↦ hθ ⟨h, hθ'.2⟩
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 hθ'.1.le
      refine setLIntegral_eq_zero measurableSet_Ioi fun R (hR : 0 < R) ↦ ?_
      have hm : R * Real.sin θ ∉ Ioi (0 : ℝ) :=
        not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hR.le hs)
      simp only [hG, indicator_of_notMem hm, mul_zero, Pi.zero_apply]
    · rw [indicator_of_notMem hθ']

/-- Integration in `ℝ³` in spherical coordinates. -/
private theorem lintegral_eq_lintegral_sphPt {F : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ θ in Ioo 0 Real.pi,
      (∫⁻ R in Ioi (0 : ℝ),
        ENNReal.ofReal (R ^ 2) * F (R • (sphPt φ θ : EuclideanSpace ℝ (Fin 3)))) *
        ENNReal.ofReal (Real.sin θ) := by
  have hv : Measurable fun p : ℝ × ℝ × ℝ ↦ F !₂[p.2.1, p.2.2, p.1] :=
    hF.comp ((PiLp.continuous_toLp 2 _).comp (by fun_prop)).measurable
  have hw : Measurable fun p : ℝ × ℝ × ℝ ↦
      F !₂[p.2.2 * Real.cos p.1, p.2.2 * Real.sin p.1, p.2.1] :=
    hv.comp (f := fun p : ℝ × ℝ × ℝ ↦
      (p.2.1, p.2.2 * Real.cos p.1, p.2.2 * Real.sin p.1)) (by fun_prop)
  have hk : Measurable fun p : ℝ × ℝ × ℝ ↦
      ENNReal.ofReal p.2.2 * F !₂[p.2.2 * Real.cos p.1, p.2.2 * Real.sin p.1, p.2.1] :=
    (measurable_snd.comp measurable_snd).ennreal_ofReal.mul hw
  have hk' : Measurable fun p : ℝ × ℝ ↦ ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal s * F !₂[s * Real.cos p.1, s * Real.sin p.1, p.2] :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := fun q : (ℝ × ℝ) × ℝ ↦
        ENNReal.ofReal q.2 * F !₂[q.2 * Real.cos q.1.1, q.2 * Real.sin q.1.1, q.1.2])
      (hk.comp MeasurableEquiv.prodAssoc.measurable)
  have h1 : ∫⁻ x, F x = ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ h : ℝ, ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal s * F !₂[s * Real.cos φ, s * Real.sin φ, h] := by
    have h0 : ∀ h : ℝ, ∫⁻ q : ℝ × ℝ, F !₂[q.1, q.2, h] =
        ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal s * F !₂[s * Real.cos φ, s * Real.sin φ, h] :=
      fun h ↦ lintegral_plane (f := fun q : ℝ × ℝ ↦ F !₂[q.1, q.2, h])
        (hv.comp (f := fun q : ℝ × ℝ ↦ (h, q)) measurable_prodMk_left)
    have hsw : Measurable (Function.uncurry fun h φ : ℝ ↦ ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal s * F !₂[s * Real.cos φ, s * Real.sin φ, h]) :=
      hk'.comp (f := fun p : ℝ × ℝ ↦ (p.2, p.1)) measurable_swap
    simp only [lintegral_three hF, h0]
    exact lintegral_lintegral_swap hsw.aemeasurable
  rw [h1]
  refine lintegral_congr fun φ ↦ ?_
  have hf : Measurable (Function.uncurry fun s h : ℝ ↦
      F !₂[s * Real.cos φ, s * Real.sin φ, h]) :=
    hv.comp (f := fun p : ℝ × ℝ ↦ (p.2, p.1 * Real.cos φ, p.1 * Real.sin φ)) (by fun_prop)
  rw [lintegral_halfPlane hf]
  refine lintegral_congr fun θ ↦ ?_
  have hpt : ∀ R : ℝ, !₂[R * Real.sin θ * Real.cos φ, R * Real.sin θ * Real.sin φ,
      R * Real.cos θ] = R • (sphPt φ θ : EuclideanSpace ℝ (Fin 3)) := by
    intro R
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [sphPt, mul_assoc]
  simp only [hpt]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]

/-- The radial integral `∫₀¹ R² dR` is positive and finite. -/
private theorem lintegral_Ioo_sq_ne_zero_and_ne_top :
    ∫⁻ R in Ioo (0 : ℝ) 1, ENNReal.ofReal (R ^ 2) ≠ 0 ∧
      ∫⁻ R in Ioo (0 : ℝ) 1, ENNReal.ofReal (R ^ 2) ≠ ∞ := by
  set c : ℝ≥0∞ := ∫⁻ R in Ioo (0 : ℝ) 1, ENNReal.ofReal (R ^ 2)
  have hc0 : c ≠ 0 := by
    refine ((setLIntegral_pos_iff (by fun_prop)).2 ?_).ne'
    have : Function.support (fun R : ℝ ↦ ENNReal.ofReal (R ^ 2)) ∩ Ioo 0 1 = Ioo 0 1 :=
      inter_eq_right.2 fun R hR ↦ (ENNReal.ofReal_pos.2 (pow_pos hR.1 2)).ne'
    rw [this]
    simp
  have hctop : c ≠ ∞ := by
    refine (setLIntegral_lt_top_of_le_nnreal (by simp) ⟨1, fun R hR ↦ ?_⟩).ne
    rw [ENNReal.coe_one, ENNReal.ofReal_le_one]
    exact pow_le_one₀ hR.1.le hR.2.le
  exact ⟨hc0, hctop⟩

/-- **Integration in spherical coordinates**: `∫ g dσ = ∫_{-π}^{π} ∫_0^π g(φ, θ) sin θ dθ dφ`.
-/
theorem lintegral_toSphere_sphPt {g : Sphere2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, g u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ θ in Ioo 0 Real.pi,
        g (sphPt φ θ) * ENNReal.ofReal (Real.sin θ) := by
  set c : ℝ≥0∞ := ∫⁻ R in Ioo (0 : ℝ) 1, ENNReal.ofReal (R ^ 2)
  obtain ⟨hc0, hctop⟩ : c ≠ 0 ∧ c ≠ ∞ := lintegral_Ioo_sq_ne_zero_and_ne_top
  set G : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := Function.extend Subtype.val g 0
  have hGm : Measurable G :=
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).measurable_extend hg
      measurable_const
  set F : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
    (ball 0 1).indicator fun x ↦ G (‖x‖⁻¹ • x) with hF
  have hFm : Measurable F :=
    (hGm.comp (measurable_norm.inv.smul measurable_id)).indicator measurableSet_ball
  have hFr : ∀ (u : Sphere2) {R : ℝ}, 0 < R →
      F (R • (u : EuclideanSpace ℝ (Fin 3))) = (Iio 1).indicator (fun _ ↦ g u) R := by
    intro u R hR
    have hn : ‖R • (u : EuclideanSpace ℝ (Fin 3))‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hR.le, norm_eq_of_mem_sphere, mul_one]
    have hGu : G (u : EuclideanSpace ℝ (Fin 3)) = g u :=
      Subtype.val_injective.extend_apply _ _ _
    by_cases h1 : R < 1
    · rw [hF, indicator_of_mem (mem_ball_zero_iff.2 (hn.trans_lt h1)),
        indicator_of_mem (show R ∈ Iio 1 from h1), hn, inv_smul_smul₀ hR.ne', hGu]
    · rw [hF, indicator_of_notMem (fun h ↦ h1 (hn ▸ mem_ball_zero_iff.1 h)),
        indicator_of_notMem (show R ∉ Iio 1 from h1)]
  have hrad : ∀ u : Sphere2, ∫⁻ R in Ioi (0 : ℝ),
      ENNReal.ofReal (R ^ 2) * F (R • (u : EuclideanSpace ℝ (Fin 3))) = c * g u := by
    intro u
    have : ∫⁻ R in Ioi (0 : ℝ), ENNReal.ofReal (R ^ 2) * F (R • (u : EuclideanSpace ℝ (Fin 3))) =
        ∫⁻ R in Ioi (0 : ℝ), (Iio 1).indicator (fun R ↦ ENNReal.ofReal (R ^ 2) * g u) R := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun R (hR : 0 < R) ↦ ?_
      simp only [hFr u hR, indicator_apply, mul_ite, mul_zero]
    rw [this, setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio,
      lintegral_mul_const _ (by fun_prop)]
  have hA : ∫⁻ x, F x = c * ∫⁻ u, g u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume) hFm,
      ← lintegral_const_mul c hg]
    refine lintegral_congr fun u ↦ ?_
    rw [finrank_euclideanSpace_fin]
    exact hrad u
  have hB : ∫⁻ x, F x = c * ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ θ in Ioo 0 Real.pi,
      g (sphPt φ θ) * ENNReal.ofReal (Real.sin θ) := by
    rw [lintegral_eq_lintegral_sphPt hFm, ← lintegral_const_mul' c _ hctop]
    refine lintegral_congr fun φ ↦ ?_
    rw [← lintegral_const_mul' c _ hctop]
    exact lintegral_congr fun θ ↦ by rw [hrad, mul_assoc]
  exact (ENNReal.mul_right_inj hc0 hctop).1 (hA.symm.trans hB)

end AnalysisToolkit
