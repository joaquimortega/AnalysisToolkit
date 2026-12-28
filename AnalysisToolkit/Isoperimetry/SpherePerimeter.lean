/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.FinitePerimeter.Sphere.Defs
import AnalysisToolkit.FinitePerimeter.Sphere.Calculus
import AnalysisToolkit.FinitePerimeter.Sphere.Representation
import AnalysisToolkit.Isoperimetry.SphereRiesz
import AnalysisToolkit.Sphere.Euclidean.Caps
import AnalysisToolkit.Sphere.Euclidean.Surface
import AnalysisToolkit.Sphere.Euclidean.Zonal

/-!
# The isoperimetric inequality on the sphere `𝕊^d`

## Main results

* `spherePerimeter_sphericalCap_le`: among the measurable subsets of `𝕊^d` of a given measure, the
  geodesic balls have the least perimeter.
* `isSphereMollifier_indicator_sphericalCap`: an example of mollifiers.

The perimeter is the total variation of the indicator, `spherePerimeter`, so nothing is assumed on
the boundary of the set. The values for balls are in `AnalysisToolkit.Isoperimetry.SphereCap`.

The proof has two ingredients. The perimeter of `A` is, up to a constant, the limit as `ε → 0` of
the integrals of `|1_A(x) - 1_A(y)| / θ` against `c_ε θ 1_{θ ≤ ε}`, where `θ` is the geodesic
distance of `x` and `y` (`tendsto_sphereInteraction_one`). These integrals are
`2 c_ε (σ(A) σ(B_ε) - J_ε(A))`, where
`J_ε(A)` is the measure of the pairs of points of `A` at distance at most `ε`, and `J_ε` does not
decrease when `A` is replaced by a ball of the same measure, by Riesz's rearrangement inequality
(`lintegral_mul_mul_le_of_isSymmRearrangement`).

**Provenance.** New in this library. The two ingredients come from the formalizations of MR4805837
and MR4895872 (same author, Apache-2.0).
-/

public noncomputable section

open MeasureTheory Metric Set Filter Topology TauCeti.Probability
open scoped ENNReal ContDiff InnerProductSpace

namespace AnalysisToolkit

variable {d : ℕ}

/-! ### The mollifiers `c_ε θ 1_{θ ≤ ε}` -/

/-- The weight `θ 1_{θ ≤ ε}`. -/
private def truncWeight (ε θ : ℝ) : ℝ≥0∞ := (Iic ε).indicator ENNReal.ofReal θ

private lemma measurable_truncWeight (ε : ℝ) : Measurable (truncWeight ε) :=
  ENNReal.measurable_ofReal.indicator measurableSet_Iic

private lemma continuous_geoDist_left (y : Sph d) : Continuous fun x : Sph d ↦ geoDist x y := by
  simpa only [geoDist_comm] using continuous_geoDist y

/-- The mass of the weight does not depend on the centre. -/
private lemma lintegral_truncWeight_eq (hd : 1 ≤ d) (ε : ℝ) (y z : Sph d) :
    ∫⁻ x, truncWeight ε (geoDist x y) ∂normSphereMeasure d =
      ∫⁻ x, truncWeight ε (geoDist x z) ∂normSphereMeasure d := by
  simp only [geoDist_comm _ y, geoDist_comm _ z]
  rw [lintegral_geoDist hd y (measurable_truncWeight ε),
    lintegral_geoDist hd z (measurable_truncWeight ε)]

private lemma lintegral_truncWeight_pos (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) (y : Sph d) :
    ∫⁻ x, truncWeight ε (geoDist x y) ∂normSphereMeasure d ≠ 0 := by
  simp only [geoDist_comm _ y]
  rw [lintegral_geoDist hd y (measurable_truncWeight ε)]
  refine mul_ne_zero ?_ (ne_of_gt ?_)
  · simpa using div_pos (sphereArea_pos (d - 1)) (sphereArea_pos d)
  have hm : Measurable fun θ ↦ truncWeight ε θ * ENNReal.ofReal (Real.sin θ ^ (d - 1)) :=
    (measurable_truncWeight ε).mul (by fun_prop)
  rw [setLIntegral_pos_iff hm]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo 0 (min ε Real.pi)) fun θ hθ ↦ ?_)
  · simp [hε, Real.pi_pos]
  have h1 : θ < Real.pi := hθ.2.trans_le (min_le_right _ _)
  have h2 : θ ≤ ε := (hθ.2.trans_le (min_le_left _ _)).le
  refine ⟨mul_ne_zero ?_ ?_, hθ.1, h1⟩
  · simpa [truncWeight, h2] using hθ.1
  · simpa using pow_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 h1) _

private lemma lintegral_truncWeight_ne_top (ε : ℝ) (y : Sph d) :
    ∫⁻ x, truncWeight ε (geoDist x y) ∂normSphereMeasure d ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := Real.pi)) ?_
  calc _ ≤ ∫⁻ _ : Sph d, ENNReal.ofReal Real.pi ∂normSphereMeasure d := by
        refine lintegral_mono fun x ↦ (indicator_le_self _ _ _).trans ?_
        exact ENNReal.ofReal_le_ofReal (geoDist_le_pi x y)
    _ = _ := by simp

/-- The constant `c_ε`, the inverse of the mass of `θ 1_{θ ≤ ε}`. -/
private def truncConst (e : Sph d) (ε : ℝ) : ℝ≥0∞ :=
  (∫⁻ x, truncWeight ε (geoDist x e) ∂normSphereMeasure d)⁻¹

private lemma isSphereMollifier_trunc (hd : 1 ≤ d) (e : Sph d) :
    IsSphereMollifier d (𝓝[>] (0 : ℝ)) fun ε θ ↦ truncConst e ε * truncWeight ε θ where
  measurable ε := (measurable_truncWeight ε).const_mul _
  tendsto_lintegral y := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hm : Measurable fun x : Sph d ↦ truncWeight ε (geoDist x y) :=
      (measurable_truncWeight ε).comp (continuous_geoDist_left y).measurable
    rw [lintegral_const_mul _ hm, lintegral_truncWeight_eq hd ε y e, truncConst,
      ENNReal.inv_mul_cancel (lintegral_truncWeight_pos hd hε e) (lintegral_truncWeight_ne_top ε e)]
  tendsto_compl_cap y δ hδ := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hs : MeasurableSet {x : Sph d | δ ≤ geoDist x y} :=
      measurableSet_le measurable_const (continuous_geoDist_left y).measurable
    refine (setLIntegral_eq_zero hs fun x (hx : δ ≤ geoDist x y) ↦ ?_).symm
    have : ¬ geoDist x y ≤ ε := not_le.2 (hε.2.trans_le hx)
    simp [truncWeight, this]

/-- An example of mollifiers on `𝕊^d`: the indicators of the geodesic balls of radius `ε → 0`,
divided by the measure of the ball. The measure does not depend on the centre `e`. -/
theorem isSphereMollifier_indicator_sphericalCap (e : Sph d) :
    IsSphereMollifier d (𝓝[>] (0 : ℝ)) fun ε ↦
      (Iio ε).indicator fun _ ↦ (normSphereMeasure d (sphericalCap e ε))⁻¹ where
  measurable _ := measurable_const.indicator measurableSet_Iio
  tendsto_lintegral y := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h (x : Sph d) : (Iio ε).indicator (fun _ ↦ (normSphereMeasure d (sphericalCap e ε))⁻¹)
        (geoDist x y) = (sphericalCap y ε).indicator
          (fun _ ↦ (normSphereMeasure d (sphericalCap e ε))⁻¹) x := by
      simp [indicator, geoDist_comm x y, mem_sphericalCap]
    have h0 : normSphereMeasure d (sphericalCap e ε) ≠ 0 :=
      mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
        (sphereMeasure_sphericalCap_ne_zero e hε)
    simp only [h]
    rw [lintegral_indicator_const (isOpen_sphericalCap y ε).measurableSet,
      normSphereMeasure_sphericalCap_eq y e ε, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]
  tendsto_compl_cap y δ hδ := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hs : MeasurableSet {x : Sph d | δ ≤ geoDist x y} :=
      measurableSet_le measurable_const (continuous_geoDist_left y).measurable
    refine (setLIntegral_eq_zero hs fun x (hx : δ ≤ geoDist x y) ↦ ?_).symm
    exact indicator_of_notMem (not_lt.2 (hε.2.le.trans hx)) _

/-! ### The interaction of a set -/

/-- `∬ 1_A(x) 1_A(y) 1_{θ(x, y) ≤ ε}`. -/
private def pairMass (ε : ℝ) (A : Set (Sph d)) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, A.indicator 1 x * A.indicator 1 y * (Iic ε).indicator 1 (geoDist x y)
    ∂normSphereMeasure d ∂normSphereMeasure d

private lemma measurable_indicator_geoDist (ε : ℝ) :
    Measurable fun q : Sph d × Sph d ↦ (Iic ε).indicator (1 : ℝ → ℝ≥0∞) (geoDist q.1 q.2) := by
  exact (measurable_one.indicator measurableSet_Iic).comp
    SphereRotation.continuous_geoDist_prod.measurable

private lemma pairMass_ne_top (ε : ℝ) (A : Set (Sph d)) : pairMass ε A ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  calc pairMass ε A ≤ ∫⁻ _ : Sph d, ∫⁻ _ : Sph d, 1 ∂normSphereMeasure d ∂normSphereMeasure d := by
        refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_
        have h1 (s : Set (Sph d)) (z : Sph d) : s.indicator (1 : Sph d → ℝ≥0∞) z ≤ 1 :=
          indicator_le_self s 1 z
        have h2 (t : ℝ) : (Iic ε).indicator (1 : ℝ → ℝ≥0∞) t ≤ 1 := indicator_le_self _ 1 t
        simpa using mul_le_mul' (mul_le_mul' (h1 A x) (h1 A y)) (h2 (geoDist x y))
    _ = 1 := by simp

/-- `|1_A(x) - 1_A(y)| + 2·1_A(x) 1_A(y) = 1_A(x) + 1_A(y)`, integrated against a kernel. -/
private lemma lintegral_eNorm_indicator_sub_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {k : X → X → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) {A : Set X}
    (hA : MeasurableSet A) :
    ∫⁻ x, ∫⁻ y, ‖A.indicator (1 : X → ℝ) x - A.indicator 1 y‖ₑ * k x y ∂μ ∂μ +
        2 * ∫⁻ x, ∫⁻ y, A.indicator 1 x * A.indicator 1 y * k x y ∂μ ∂μ =
      ∫⁻ x, ∫⁻ y, (A.indicator 1 x + A.indicator 1 y) * k x y ∂μ ∂μ := by
  have hr : Measurable (A.indicator (1 : X → ℝ)) := measurable_one.indicator hA
  have hD : Measurable (Function.uncurry fun x y ↦
      ‖A.indicator (1 : X → ℝ) x - A.indicator 1 y‖ₑ * k x y) :=
    ((hr.comp measurable_fst).sub (hr.comp measurable_snd)).eNorm.mul hk
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_add_left hD.lintegral_prod_right]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_add_left hD.of_uncurry_left]
  refine lintegral_congr fun y ↦ ?_
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy, one_add_one_eq_two]

/-- If `∫ k x y dy = m` for every `x`, then `∬ (1_A(x) + 1_A(y)) k x y = 2 μ(A) m`. -/
private lemma lintegral_indicator_add_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {k : X → X → ℝ≥0∞} (hk : Measurable (Function.uncurry k))
    (hsymm : ∀ x y, k x y = k y x) {m : ℝ≥0∞} (hm : ∀ x, ∫⁻ y, k x y ∂μ = m) {A : Set X}
    (hA : MeasurableSet A) :
    ∫⁻ x, ∫⁻ y, (A.indicator 1 x + A.indicator 1 y) * k x y ∂μ ∂μ = 2 * (μ A * m) := by
  have ha : Measurable (A.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hA
  have hL : Measurable (Function.uncurry fun x y ↦ A.indicator (1 : X → ℝ≥0∞) x * k x y) :=
    (ha.comp measurable_fst).mul hk
  have hR : Measurable (Function.uncurry fun x y ↦ A.indicator (1 : X → ℝ≥0∞) y * k x y) :=
    (ha.comp measurable_snd).mul hk
  have h1 : ∫⁻ x, ∫⁻ y, A.indicator (1 : X → ℝ≥0∞) x * k x y ∂μ ∂μ = μ A * m := by
    have h (x : X) : ∫⁻ y, A.indicator (1 : X → ℝ≥0∞) x * k x y ∂μ = A.indicator 1 x * m := by
      rw [lintegral_const_mul _ hk.of_uncurry_left, hm]
    simp only [h]
    rw [lintegral_mul_const _ ha, lintegral_indicator_one hA]
  have h2 : ∫⁻ x, ∫⁻ y, A.indicator (1 : X → ℝ≥0∞) y * k x y ∂μ ∂μ = μ A * m := by
    rw [lintegral_lintegral_swap hR.aemeasurable, ← h1]
    exact lintegral_congr fun y ↦ lintegral_congr fun x ↦ by rw [hsymm]
  simp only [add_mul]
  rw [lintegral_congr fun x ↦ lintegral_add_left hL.of_uncurry_left _,
    lintegral_add_left hL.lintegral_prod_right, h1, h2, two_mul]

/-- `I_ε(1_A) = c_ε ∬ |1_A(x) - 1_A(y)| 1_{θ ≤ ε}`: the distance cancels. -/
private lemma sphereInteraction_indicator (e : Sph d) (ε : ℝ) {A : Set (Sph d)}
    (hA : MeasurableSet A) :
    sphereInteraction 1 (fun θ ↦ truncConst e ε * truncWeight ε θ) (A.indicator 1) =
      truncConst e ε * ∫⁻ x, ∫⁻ y, ‖A.indicator (1 : Sph d → ℝ) x - A.indicator 1 y‖ₑ *
        (Iic ε).indicator 1 (geoDist x y) ∂normSphereMeasure d ∂normSphereMeasure d := by
  have hr : Measurable (A.indicator (1 : Sph d → ℝ)) := measurable_one.indicator hA
  have hD : Measurable (Function.uncurry fun x y : Sph d ↦
      ‖A.indicator (1 : Sph d → ℝ) x - A.indicator 1 y‖ₑ *
        (Iic ε).indicator (1 : ℝ → ℝ≥0∞) (geoDist x y)) :=
    ((hr.comp measurable_fst).sub (hr.comp measurable_snd)).eNorm.mul
      (measurable_indicator_geoDist ε)
  rw [sphereInteraction, ← lintegral_const_mul _ hD.lintegral_prod_right]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_const_mul _ hD.of_uncurry_left]
  refine lintegral_congr fun y ↦ ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hpos : 0 < geoDist x y :=
    (geoDist_nonneg x y).lt_of_ne fun h ↦ hxy (geoDist_eq_zero_iff.1 h.symm)
  have h0 : ENNReal.ofReal (geoDist x y) ≠ 0 := by simpa using hpos
  by_cases h : geoDist x y ≤ ε
  · simp only [truncWeight, ENNReal.rpow_one, mem_Iic, h, indicator_of_mem, Pi.one_apply, mul_one]
    rw [mul_left_comm, ENNReal.div_mul_cancel h0 ENNReal.ofReal_ne_top]
  · simp [truncWeight, h]

/-- The interaction of `1_A` plus `2c_ε` times the mass of the pairs of `A` depends only on the
measure of `A`. -/
private lemma sphereInteraction_indicator_add (hd : 1 ≤ d) (e : Sph d) (ε : ℝ) {A : Set (Sph d)}
    (hA : MeasurableSet A) :
    sphereInteraction 1 (fun θ ↦ truncConst e ε * truncWeight ε θ) (A.indicator 1) +
        truncConst e ε * (2 * pairMass ε A) =
      truncConst e ε * (2 * (normSphereMeasure d A *
        ∫⁻ y, (Iic ε).indicator 1 (geoDist e y) ∂normSphereMeasure d)) := by
  have hk : Measurable (Function.uncurry fun x y : Sph d ↦
      (Iic ε).indicator (1 : ℝ → ℝ≥0∞) (geoDist x y)) := measurable_indicator_geoDist ε
  have hm : Measurable ((Iic ε).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Iic
  rw [sphereInteraction_indicator e ε hA, ← mul_add, pairMass,
    lintegral_eNorm_indicator_sub_add hk hA,
    lintegral_indicator_add_mul hk (fun x y ↦ by rw [geoDist_comm]) (fun x ↦ ?_) hA]
  rw [lintegral_geoDist hd x hm, lintegral_geoDist hd e hm]

/-- **Riesz's inequality** for the pairs of points at distance at most `ε`. -/
private lemma pairMass_le {A : Set (Sph d)} (hA : MeasurableSet A) (e : Sph d) {r : ℝ}
    (h : normSphereMeasure d (sphericalCap e r) = normSphereMeasure d A) {ε : ℝ}
    (hε : ε ∈ Icc 0 Real.pi) : pairMass ε A ≤ pairMass ε (sphericalCap e r) := by
  have hk (x y : Sph d) : (Iic ε).indicator (1 : ℝ → ℝ≥0∞) (geoDist x y) =
      (Iic (2 * Real.sin (ε / 2))).indicator 1 (dist x y) := by
    have hiff : geoDist x y ≤ ε ↔ dist x y ≤ 2 * Real.sin (ε / 2) := by
      have h0 := geoDist_nonneg x y
      have h1 := geoDist_le_pi x y
      rw [sphere_dist_eq_two_mul_sin, mul_le_mul_iff_right₀ two_pos,
        Real.strictMonoOn_sin.le_iff_le ⟨by linarith, by linarith⟩
          ⟨by linarith [hε.1, Real.pi_pos], by linarith [hε.2]⟩]
      constructor <;> intro h <;> linarith
    by_cases hx : geoDist x y ≤ ε
    · simp [hx, hiff.1 hx]
    · simp [hx, mt hiff.2 hx]
  have hr := isSymmRearrangement_indicator_sphericalCap h
  simp only [pairMass, hk]
  refine lintegral_mul_mul_le_of_isSymmRearrangement (measurable_one.indicator hA)
    (measurable_one.indicator hA) hr hr fun s _ t _ hst ↦ ?_
  by_cases ht : t ≤ 2 * Real.sin (ε / 2)
  · simp [ht, hst.trans ht]
  · simp [ht]

private lemma spherePerimeter_sphericalCap_le_of_measurableSet {A : Set (Sph d)}
    (hA : MeasurableSet A) (e : Sph d) {r : ℝ}
    (h : normSphereMeasure d (sphericalCap e r) = normSphereMeasure d A) :
    spherePerimeter (sphericalCap e r) ≤ spherePerimeter A := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [spherePerimeter, sphereTotalVariation_of_dim_zero]
  have hC : MeasurableSet (sphericalCap e r) := (isOpen_sphericalCap e r).measurableSet
  have hK : ENNReal.ofReal (bbmConst d 1) ≠ 0 := by
    simpa using bbmConst_pos hd (by norm_num : (-1 : ℝ) < 1)
  have hint {B : Set (Sph d)} (hB : MeasurableSet B) :
      Integrable (B.indicator (1 : Sph d → ℝ)) (normSphereMeasure d) :=
    (integrable_const 1).indicator hB
  have hϱ := isSphereMollifier_trunc hd e
  refine (ENNReal.mul_le_mul_iff_right hK ENNReal.ofReal_ne_top).1 ?_
  refine le_of_tendsto_of_tendsto (tendsto_sphereInteraction_one (hint hC) hϱ)
    (tendsto_sphereInteraction_one (hint hA) hϱ) ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
  have hc : truncConst e ε ≠ ⊤ := ENNReal.inv_ne_top.2 (lintegral_truncWeight_pos hd hε.1 e)
  have h1 := sphereInteraction_indicator_add hd e ε hC
  have h2 := sphereInteraction_indicator_add hd e ε hA
  rw [h, ← h2] at h1
  have hfin : truncConst e ε * (2 * pairMass ε (sphericalCap e r)) ≠ ⊤ :=
    ENNReal.mul_ne_top hc (ENNReal.mul_ne_top (by simp) (pairMass_ne_top _ _))
  refine (ENNReal.add_le_add_iff_right hfin).1 (h1.le.trans ?_)
  gcongr
  exact pairMass_le hA e h ⟨hε.1.le, hε.2.le⟩

/-- **The isoperimetric inequality on the sphere** `𝕊^d`: among the measurable sets of given measure
the geodesic balls have the smallest perimeter. For `d = 0` all the perimeters are zero. -/
theorem spherePerimeter_sphericalCap_le {A : Set (Sph d)}
    (hA : NullMeasurableSet A (normSphereMeasure d)) (e : Sph d) {r : ℝ}
    (h : normSphereMeasure d (sphericalCap e r) = normSphereMeasure d A) :
    spherePerimeter (sphericalCap e r) ≤ spherePerimeter A := by
  obtain ⟨B, -, hB, hBA⟩ := hA.exists_measurable_superset_ae_eq
  have hBA' := hBA
  rw [normSphereMeasure_eq_uniformSphereMeasure] at hBA'
  exact (spherePerimeter_sphericalCap_le_of_measurableSet hB e
    (h.trans (measure_congr hBA).symm)).trans_eq (spherePerimeter_congr_ae hBA')

end AnalysisToolkit
