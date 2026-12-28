/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.FinitePerimeter.Sphere.Regularization
import AnalysisToolkit.Sphere.Euclidean.Caps
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# The theorems of Bourgain–Brezis–Mironescu and of Dávila on the sphere

For radial mollifiers `ϱ i` on `𝕊^d` and an integrable `f`, the double integrals
`∬ |f x - f y|^p / θ(x, y)^p ϱ i (θ(x, y))`, with `θ` the geodesic distance, tend to
`K_{d,p} ∫ |∇f|^p` if `1 < p`, and to `K_{d,1}` times the total variation of `f` if `p = 1`.

## Main results

* `sphereInteraction_sphereRegularize_le`: the regularization does not increase the interaction.
* `sphereInteraction_le`, `sphereInteraction_one_le`: the upper bounds.
* `lintegral_sphereGrad_le_liminf_sphereInteraction`: the lower bound for a `C¹` function.
* `tendsto_sphereInteraction`, `tendsto_sphereInteraction_one`.

The upper bound is proved for `C¹` functions (Jensen's inequality along the great circles) and
passes to the regularizations; the lower bound for `C¹` functions follows from the uniform
continuity of the derivative along the great circles. The sphere `𝕊^0` has two points; there the
double integrals tend to `0`, and the constant and the energies are `0`.

**Provenance.** MR4805837, `LinearStatistics/NormRepresentationSphere.lean` (same author,
Apache-2.0).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Topology TauCeti.Probability
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace AnalysisToolkit

open SphereRotation

/-- The ambient space `ℝ^{d+1}` of `𝕊^d`. -/
local notation "Amb" d:max => EuclideanSpace ℝ (Fin (d + 1))

/-- The orthogonal group `O(d+1)`. -/
local notation "Rot" d:max => unitary (Amb d →L[ℝ] Amb d)

/-- The normalized Haar measure of `O(d+1)`. -/
local notation "haarRot" d:max => TauCeti.haarProb (Rot d)

variable {d : ℕ}

/-- The mass `(ω_{d-1}/ω_d) ∫₀^π ϱ(r) sin^{d-1}(r) dr` of a radial weight on `𝕊^d`. For `d ≥ 1` it
is the integral over the sphere of `ϱ` of the geodesic distance to a point
(`lintegral_geoDist_eq_sphereRadialMass`). For `d = 0`, where `d - 1 = 0` in `ℕ`, it is
`∫₀^π ϱ(r) dr`, which has no meaning for the two points of `𝕊^0`. -/
def sphereRadialMass (d : ℕ) (ϱ : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
    ∫⁻ r in Ioo 0 Real.pi, ϱ r * ENNReal.ofReal (Real.sin r ^ (d - 1))

/-- `sphereRadialMass d ϱ` is the integral of `ϱ (θ(x, y))` over the points `x` of `𝕊^d`, `d ≥ 1`,
where `θ` is the geodesic distance. -/
theorem lintegral_geoDist_eq_sphereRadialMass (hd : 1 ≤ d) (y : Sph d) {ϱ : ℝ → ℝ≥0∞}
    (hϱ : Measurable ϱ) :
    ∫⁻ x, ϱ (geoDist x y) ∂normSphereMeasure d = sphereRadialMass d ϱ := by
  simp only [geoDist_comm _ y]
  exact lintegral_geoDist hd y hϱ

/-! ### The interaction of the regularizations -/

private theorem sphereInteraction_congr {f g : Sph d → ℝ} (h : f =ᵐ[normSphereMeasure d] g)
    {p : ℝ} {ϱ : ℝ → ℝ≥0∞} : sphereInteraction p ϱ f = sphereInteraction p ϱ g := by
  unfold sphereInteraction
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hx, hy]

/-- Jensen's inequality for the difference of two values of a regularization. -/
private theorem eNorm_sphereRegularize_sub_rpow_le {g : Sph d → ℝ}
    (hg : Integrable g (normSphereMeasure d)) {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (x y : Sph d) :
    ‖sphereRegularize g n x - sphereRegularize g n y‖ₑ ^ p ≤
      ∫⁻ ν : Rot d, ‖g (ν⁻¹ • x) - g (ν⁻¹ • y)‖ₑ ^ p ∂rotationLaw d n := by
  have hi : ∀ x, Integrable (fun ν : Rot d ↦ g (ν⁻¹ • x)) (rotationLaw d n) := fun x ↦
    integrable_rotationLaw (integrable_inv_smul hg x) n
  have e : sphereRegularize g n x - sphereRegularize g n y =
      ∫ ν, (g (ν⁻¹ • x) - g (ν⁻¹ • y)) ∂rotationLaw d n := by
    rw [integral_sub (hi _) (hi _), sphereRegularize_eq, sphereRegularize_eq]
  rw [e]
  exact (TauCeti.enorm_integral_rpow_le_measure_univ_rpow_mul _ hp).trans_eq
    (by rw [measure_univ, ENNReal.one_rpow, one_mul])

/-- A double integral of differences with a weight invariant under rotations does not change when
the function is rotated. -/
private theorem lintegral_prod_eNorm_inv_smul_sub_rpow_mul {g : Sph d → ℝ} (hgm : Measurable g)
    (p : ℝ) {w : Sph d → Sph d → ℝ≥0∞} (hwm : Measurable fun q : Sph d × Sph d ↦ w q.1 q.2)
    (hwinv : ∀ (ν : Rot d) (x y : Sph d), w (ν • x) (ν • y) = w x y) (ν : Rot d) :
    ∫⁻ q, ‖g (ν⁻¹ • q.1) - g (ν⁻¹ • q.2)‖ₑ ^ p * w q.1 q.2
        ∂(normSphereMeasure d).prod (normSphereMeasure d) =
      ∫⁻ q, ‖g q.1 - g q.2‖ₑ ^ p * w q.1 q.2
        ∂(normSphereMeasure d).prod (normSphereMeasure d) := by
  have hbase : Measurable fun q : Sph d × Sph d ↦ ‖g q.1 - g q.2‖ₑ ^ p * w q.1 q.2 :=
    (((hgm.comp measurable_fst).sub (hgm.comp measurable_snd)).eNorm.pow_const p).mul hwm
  have h := ((measurePreserving_normSphereMeasure_unitary_smul (d := d) ν⁻¹).prod
    (measurePreserving_normSphereMeasure_unitary_smul (d := d) ν⁻¹)).lintegral_comp hbase
  refine Eq.trans (lintegral_congr fun q ↦ ?_) h
  simp only [Prod.map_fst, Prod.map_snd, hwinv]

/-- The regularization does not increase the double integral of the differences with a weight
invariant under rotations. -/
private theorem lintegral_prod_eNorm_sphereRegularize_sub_rpow_mul_le {g : Sph d → ℝ}
    (hgm : Measurable g) (hg : Integrable g (normSphereMeasure d)) {p : ℝ} (hp : 1 ≤ p)
    {w : Sph d → Sph d → ℝ≥0∞} (hwm : Measurable fun q : Sph d × Sph d ↦ w q.1 q.2)
    (hwinv : ∀ (ν : Rot d) (x y : Sph d), w (ν • x) (ν • y) = w x y) (n : ℕ) :
    ∫⁻ q, ‖sphereRegularize g n q.1 - sphereRegularize g n q.2‖ₑ ^ p * w q.1 q.2
        ∂(normSphereMeasure d).prod (normSphereMeasure d) ≤
      ∫⁻ q, ‖g q.1 - g q.2‖ₑ ^ p * w q.1 q.2
        ∂(normSphereMeasure d).prod (normSphereMeasure d) := by
  -- the integrand after a rotation
  set F : Rot d → Sph d × Sph d → ℝ≥0∞ := fun ν q ↦
    ‖g (ν⁻¹ • q.1) - g (ν⁻¹ • q.2)‖ₑ ^ p * w q.1 q.2 with hF
  have hFm : Measurable fun t : Rot d × (Sph d × Sph d) ↦ F t.1 t.2 := by
    have h1 : Measurable fun t : Rot d × (Sph d × Sph d) ↦ g (t.1⁻¹ • t.2.1) :=
      (measurable_inv_smul_comp hgm).comp (measurable_fst.prodMk measurable_snd.fst)
    have h2 : Measurable fun t : Rot d × (Sph d × Sph d) ↦ g (t.1⁻¹ • t.2.2) :=
      (measurable_inv_smul_comp hgm).comp (measurable_fst.prodMk measurable_snd.snd)
    exact ((h1.sub h2).eNorm.pow_const p).mul (hwm.comp measurable_snd)
  calc ∫⁻ q, ‖sphereRegularize g n q.1 - sphereRegularize g n q.2‖ₑ ^ p * w q.1 q.2
        ∂(normSphereMeasure d).prod (normSphereMeasure d)
      ≤ ∫⁻ q, ∫⁻ ν, F ν q ∂rotationLaw d n ∂(normSphereMeasure d).prod (normSphereMeasure d) := by
        refine lintegral_mono fun q ↦ ?_
        have hm : Measurable fun ν : Rot d ↦ ‖g (ν⁻¹ • q.1) - g (ν⁻¹ • q.2)‖ₑ ^ p :=
          ((((measurable_inv_smul_comp hgm).comp (measurable_id.prodMk measurable_const)).sub
            ((measurable_inv_smul_comp hgm).comp
              (measurable_id.prodMk measurable_const))).eNorm.pow_const p)
        simp only [hF]
        rw [lintegral_mul_const _ hm]
        gcongr
        exact eNorm_sphereRegularize_sub_rpow_le hg hp n q.1 q.2
    _ = ∫⁻ ν, ∫⁻ q, F ν q ∂(normSphereMeasure d).prod (normSphereMeasure d) ∂rotationLaw d n :=
        lintegral_lintegral_swap (hFm.comp measurable_swap).aemeasurable
    _ = ∫⁻ q, ‖g q.1 - g q.2‖ₑ ^ p * w q.1 q.2
          ∂(normSphereMeasure d).prod (normSphereMeasure d) := by
        simp only [hF, lintegral_prod_eNorm_inv_smul_sub_rpow_mul hgm p hwm hwinv, lintegral_const,
          measure_univ, mul_one]

/-- The regularization does not increase the interaction. -/
theorem sphereInteraction_sphereRegularize_le {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} (hp : 1 ≤ p) {ϱ : ℝ → ℝ≥0∞}
    (hϱ : Measurable ϱ) (n : ℕ) :
    sphereInteraction p ϱ (sphereRegularize f n) ≤ sphereInteraction p ϱ f := by
  obtain ⟨g, hgm, hfg⟩ : ∃ g : Sph d → ℝ, Measurable g ∧ f =ᵐ[normSphereMeasure d] g :=
    ⟨_, hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hf.aestronglyMeasurable.ae_eq_mk⟩
  have hg : Integrable g (normSphereMeasure d) := hf.congr hfg
  rw [sphereRegularize_congr hfg, sphereInteraction_congr hfg]
  unfold sphereInteraction
  set w : Sph d → Sph d → ℝ≥0∞ := fun x y ↦
    (ENNReal.ofReal (geoDist x y) ^ p)⁻¹ * ϱ (geoDist x y) with hw
  have hrw : ∀ (a : ℝ≥0∞) (x y : Sph d),
      a / ENNReal.ofReal (geoDist x y) ^ p * ϱ (geoDist x y) = a * w x y := fun a x y ↦ by
    rw [hw, div_eq_mul_inv, mul_assoc]
  simp only [hrw]
  have hgeo : Measurable fun q : Sph d × Sph d ↦ geoDist q.1 q.2 :=
    continuous_geoDist_prod.measurable
  have hwm : Measurable fun q : Sph d × Sph d ↦ w q.1 q.2 :=
    (hgeo.ennreal_ofReal.pow_const p).inv.mul (hϱ.comp hgeo)
  have hwinv : ∀ (ν : Rot d) (x y : Sph d), w (ν • x) (ν • y) = w x y := fun ν x y ↦ by
    have : geoDist (ν • x) (ν • y) = geoDist x y := by
      rw [← Unitary.linearIsometryEquiv_smul_unitSphere ν x,
        ← Unitary.linearIsometryEquiv_smul_unitSphere ν y, geoDist_smul]
    simp only [hw, this]
  have hbase : Measurable fun q : Sph d × Sph d ↦ ‖g q.1 - g q.2‖ₑ ^ p * w q.1 q.2 :=
    (((hgm.comp measurable_fst).sub (hgm.comp measurable_snd)).eNorm.pow_const p).mul hwm
  rw [lintegral_lintegral (f := fun x y ↦ ‖sphereRegularize g n x - sphereRegularize g n y‖ₑ ^ p *
      w x y), lintegral_lintegral (f := fun x y ↦ ‖g x - g y‖ₑ ^ p * w x y)
    hbase.aemeasurable]
  swap
  · have hc := (isSphereC1_sphereRegularize hg n).continuous
    exact ((((hc.comp continuous_fst).sub
      (hc.comp continuous_snd)).measurable.eNorm.pow_const p).mul hwm).aemeasurable
  exact lintegral_prod_eNorm_sphereRegularize_sub_rpow_mul_le hgm hg hp hwm hwinv n

/-- Lower semicontinuity of the interaction under almost everywhere convergence. -/
private theorem sphereInteraction_le_liminf_of_ae_tendsto {u : ℕ → Sph d → ℝ}
    (hu : ∀ k, Measurable (u k)) {g : Sph d → ℝ}
    (hae : ∀ᵐ x ∂normSphereMeasure d, Tendsto (fun k ↦ u k x) atTop (𝓝 (g x))) (p : ℝ)
    {ϱ : ℝ → ℝ≥0∞} (hϱ : Measurable ϱ) :
    sphereInteraction p ϱ g ≤ liminf (fun k ↦ sphereInteraction p ϱ (u k)) atTop := by
  have hgeo : Measurable fun q : Sph d × Sph d ↦ geoDist q.1 q.2 :=
    continuous_geoDist_prod.measurable
  set I : ℕ → Sph d → Sph d → ℝ≥0∞ := fun k x y ↦
    ‖u k x - u k y‖ₑ ^ p / ENNReal.ofReal (geoDist x y) ^ p * ϱ (geoDist x y) with hI
  have hIm : ∀ k, Measurable (Function.uncurry (I k)) := fun k ↦
    (((((hu k).comp measurable_fst).sub ((hu k).comp measurable_snd)).eNorm.pow_const p).div
      (hgeo.ennreal_ofReal.pow_const p)).mul (hϱ.comp hgeo)
  have hpt : sphereInteraction p ϱ g ≤
      ∫⁻ x, ∫⁻ y, liminf (fun k ↦ I k x y) atTop ∂normSphereMeasure d ∂normSphereMeasure d := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with x hx
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with y hy
    have hlim : Tendsto (fun k ↦ ‖u k x - u k y‖ₑ ^ p) atTop (𝓝 (‖g x - g y‖ₑ ^ p)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp (hx.sub hy).eNorm
    set c : ℝ≥0∞ := (ENNReal.ofReal (geoDist x y) ^ p)⁻¹ * ϱ (geoDist x y) with hc
    have hrw : ∀ a : ℝ≥0∞,
        a / ENNReal.ofReal (geoDist x y) ^ p * ϱ (geoDist x y) = a * c := fun a ↦ by
      rw [hc, div_eq_mul_inv, mul_assoc]
    simp only [hI, hrw]
    by_cases hb : ‖g x - g y‖ₑ ^ p = 0
    · rw [hb, zero_mul]
      exact zero_le
    exact (ENNReal.Tendsto.mul_const hlim (Or.inl hb)).liminf_eq.symm.le
  refine hpt.trans ?_
  have hin : ∀ x, ∫⁻ y, liminf (fun k ↦ I k x y) atTop ∂normSphereMeasure d ≤
      liminf (fun k ↦ ∫⁻ y, I k x y ∂normSphereMeasure d) atTop := fun x ↦
    lintegral_liminf_le fun k ↦ (hIm k).of_uncurry_left
  refine (lintegral_mono hin).trans ?_
  exact lintegral_liminf_le fun k ↦ (hIm k).lintegral_prod_right'

/-- If all the regularizations satisfy a bound for the interaction, the function satisfies it. -/
theorem sphereInteraction_le_of_sphereRegularize {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} {ϱ : ℝ → ℝ≥0∞}
    (hϱ : Measurable ϱ) {B : ℝ≥0∞} (hB : ∀ n, sphereInteraction p ϱ (sphereRegularize f n) ≤ B) :
    sphereInteraction p ϱ f ≤ B := by
  obtain ⟨g, hgm, hfg⟩ : ∃ g : Sph d → ℝ, Measurable g ∧ f =ᵐ[normSphereMeasure d] g :=
    ⟨_, hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hf.aestronglyMeasurable.ae_eq_mk⟩
  have hg : Integrable g (normSphereMeasure d) := hf.congr hfg
  have hreg := fun n ↦ isSphereC1_sphereRegularize hg n
  have hBg : ∀ n, sphereInteraction p ϱ (sphereRegularize g n) ≤ B := fun n ↦ by
    rw [← sphereRegularize_congr hfg]
    exact hB n
  rw [sphereInteraction_congr hfg]
  have h1 : Tendsto (fun n ↦ eLpNorm (sphereRegularize g n - g) 1 (normSphereMeasure d))
      atTop (𝓝 0) := by
    refine (tendsto_lintegral_sphereRegularize_sub hg).congr fun n ↦ ?_
    rw [eLpNorm_one_eq_lintegral_eNorm
      ((hreg n).continuous.aestronglyMeasurable.sub hgm.aestronglyMeasurable)]
    rfl
  obtain ⟨ns, -, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h1).exists_seq_tendsto_ae
  refine (sphereInteraction_le_liminf_of_ae_tendsto
    (fun k ↦ (hreg (ns k)).continuous.measurable) hae p hϱ).trans ?_
  exact liminf_le_of_le (h := fun b hb ↦ by
    obtain ⟨k, hk⟩ := (hb.and (Eventually.of_forall fun k ↦ hBg (ns k))).exists
    exact hk.1.trans hk.2)

/-! ### The average along the geodesics -/

/-- The derivative of `t ↦ f (g γ(t))`. -/
private def geodesicDeriv (f : Sph d → ℝ) (g : Rot d) (t : ℝ) : ℝ :=
  ⟪sphereGrad f (g • greatCirclePoint d t), (g : Amb d →L[ℝ] Amb d) (greatCircleTangent d t)⟫_ℝ

private theorem continuous_geodesicDeriv {f : Sph d → ℝ} (hf : IsSphereC1 f) :
    Continuous fun q : Rot d × ℝ ↦ geodesicDeriv f q.1 q.2 := by
  have h1 : Continuous fun q : Rot d × ℝ ↦ q.1 • greatCirclePoint d q.2 :=
    continuous_smul.comp (continuous_fst.prodMk
      ((continuous_greatCirclePoint d).comp continuous_snd))
  have h2 : Continuous fun q : Rot d × ℝ ↦ (q.1 : Amb d →L[ℝ] Amb d) (greatCircleTangent d q.2) :=
      by
    have hc : Continuous (greatCircleTangent d) := by
      unfold greatCircleTangent
      fun_prop
    exact (continuous_subtypeVal.comp continuous_fst).clm_apply (hc.comp continuous_snd)
  exact (hf.continuous_sphereGrad.comp h1).inner h2

private theorem integral_geodesicDeriv {f : Sph d → ℝ} (hf : IsSphereC1 f)
    (g : Rot d) (r : ℝ) :
    ∫ t in (0 : ℝ)..r, geodesicDeriv f g t =
      f (g • greatCirclePoint d r) - f (g • greatCirclePoint d 0) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ f (g • greatCirclePoint d s))
    (fun t _ ↦ hf.hasDerivAt_geodesic g t)
    (((continuous_geodesicDeriv hf).comp (Continuous.prodMk_right g)).intervalIntegrable _ _)

/-- The interaction as an average over the geodesics. -/
private theorem sphereInteraction_eq_haarRot (hd : 1 ≤ d) {f : Sph d → ℝ} (hf : Continuous f)
    (p : ℝ) {ϱ : ℝ → ℝ≥0∞} (hϱ : Measurable ϱ) :
    sphereInteraction p ϱ f =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
        ∫⁻ r in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin r ^ (d - 1)) *
          ((∫⁻ g, ‖f (g • greatCirclePoint d 0) - f (g • greatCirclePoint d r)‖ₑ ^ p ∂haarRot d) *
            (ENNReal.ofReal r ^ p)⁻¹ * ϱ r) := by
  have hgeo : Measurable fun q : Sph d × Sph d ↦ geoDist q.1 q.2 :=
    continuous_geoDist_prod.measurable
  have hF : Measurable (Function.uncurry fun x y : Sph d ↦
      ‖f x - f y‖ₑ ^ p / ENNReal.ofReal (geoDist x y) ^ p * ϱ (geoDist x y)) :=
    ((((hf.comp continuous_fst).sub (hf.comp continuous_snd)).measurable.eNorm.pow_const p).div
      (hgeo.ennreal_ofReal.pow_const p)).mul (hϱ.comp hgeo)
  rw [sphereInteraction, lintegral_lintegral_normSphereMeasure hd hF]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hdist (g : Rot d) : geoDist (g • greatCirclePoint d 0) (g • greatCirclePoint d r) = r := by
    have h : |(0 : ℝ) - r| = r := by rw [zero_sub, abs_neg, abs_of_pos hr.1]
    rw [geoDist_smul_greatCirclePoint hd g (h.le.trans hr.2.le), h]
  have hm : Measurable fun g : Rot d ↦
      ‖f (g • greatCirclePoint d 0) - f (g • greatCirclePoint d r)‖ₑ ^ p := by
    have h (s : ℝ) : Continuous fun g : Rot d ↦ f (g • greatCirclePoint d s) :=
      hf.comp (by fun_prop)
    exact ((h 0).sub (h r)).measurable.eNorm.pow_const p
  simp only [hdist, div_eq_mul_inv]
  rw [lintegral_mul_const _ (hm.mul_const _), lintegral_mul_const _ hm]

/-- Jensen's inequality along the geodesics. -/
private theorem lintegral_haarRot_sub_rpow_le (hd : 1 ≤ d) {f : Sph d → ℝ} (hf : IsSphereC1 f)
    {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr : 0 < r) :
    ∫⁻ g, ‖f (g • greatCirclePoint d 0) - f (g • greatCirclePoint d r)‖ₑ ^ p ∂haarRot d ≤
      ENNReal.ofReal r ^ p * (ENNReal.ofReal (bbmConst d p) *
        ∫⁻ x, ‖sphereGrad f x‖ₑ ^ p ∂normSphereMeasure d) := by
  set R := ENNReal.ofReal r with hR
  have hR0 : R ≠ 0 := by simpa [hR] using hr
  have hRt : R ≠ ⊤ := ENNReal.ofReal_ne_top
  set κ : Measure ℝ := R⁻¹ • volume.restrict (Ioc 0 r)
  have : IsProbabilityMeasure κ := ⟨by
    simp only [κ, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      smul_eq_mul, ← hR]
    exact ENNReal.inv_mul_cancel hR0 hRt⟩
  have hDm : Measurable fun q : Rot d × ℝ ↦ ‖geodesicDeriv f q.1 q.2‖ₑ ^ p :=
    (continuous_geodesicDeriv hf).measurable.eNorm.pow_const p
  -- Jensen for a fixed rotation
  have hJ (g : Rot d) : ‖f (g • greatCirclePoint d 0) - f (g • greatCirclePoint d r)‖ₑ ^ p ≤
      R ^ p * R⁻¹ * ∫⁻ t in Ioc 0 r, ‖geodesicDeriv f g t‖ₑ ^ p := by
    have h1 : ‖f (g • greatCirclePoint d 0) - f (g • greatCirclePoint d r)‖ₑ ≤
        R * ∫⁻ t, ‖geodesicDeriv f g t‖ₑ ∂κ := by
      rw [eNorm_sub_rev, ← integral_geodesicDeriv hf, intervalIntegral.integral_of_le hr.le]
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
      simp only [κ, lintegral_smul_measure, smul_eq_mul]
      rw [← mul_assoc, ENNReal.mul_inv_cancel hR0 hRt, one_mul]
    refine (ENNReal.rpow_le_rpow h1 (zero_le_one.trans hp)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hp), mul_assoc]
    gcongr
    refine (TauCeti.rpow_lintegral_le_measure_univ_rpow_mul hp).trans_eq ?_
    rw [measure_univ, ENNReal.one_rpow, one_mul]
    simp only [κ, lintegral_smul_measure, smul_eq_mul]
  -- the average over the rotations does not depend on the time
  have hflow (t : ℝ) : ∫⁻ g, ‖geodesicDeriv f g t‖ₑ ^ p ∂haarRot d =
      ENNReal.ofReal (bbmConst d p) * ∫⁻ x, ‖sphereGrad f x‖ₑ ^ p ∂normSphereMeasure d := by
    rw [← lintegral_haarRot_inner (zero_lt_one.trans_le hp)
      hf.continuous_sphereGrad.measurable (inner_sphereGrad_self f)]
    exact lintegral_haarRot_flow hd t 0
      (fun q ↦ ‖⟪sphereGrad f q.1, q.2.2⟫_ℝ‖ₑ ^ p)
  refine (lintegral_mono hJ).trans_eq ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hp) hRt) (ENNReal.inv_ne_top.2 hR0)),
    lintegral_lintegral_swap hDm.aemeasurable]
  simp only [hflow, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ← hR]
  rw [mul_assoc, mul_comm _ R, ← mul_assoc R⁻¹, ENNReal.inv_mul_cancel hR0 hRt, one_mul]

/-- The upper bound for a `C¹` function. -/
private theorem sphereInteraction_le_of_isSphereC1 (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : IsSphereC1 f) {p : ℝ} (hp : 1 ≤ p) {ϱ : ℝ → ℝ≥0∞} (hϱ : Measurable ϱ) :
    sphereInteraction p ϱ f ≤ ENNReal.ofReal (bbmConst d p) * sphereRadialMass d ϱ *
      ∫⁻ x, ‖sphereGrad f x‖ₑ ^ p ∂normSphereMeasure d := by
  set E := ∫⁻ x, ‖sphereGrad f x‖ₑ ^ p ∂normSphereMeasure d
  set K := ENNReal.ofReal (bbmConst d p)
  have hm : Measurable fun r ↦ ϱ r * ENNReal.ofReal (Real.sin r ^ (d - 1)) := by fun_prop
  have h : ∫⁻ r in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin r ^ (d - 1)) *
        ((∫⁻ g, ‖f (g • greatCirclePoint d 0) - f (g • greatCirclePoint d r)‖ₑ ^ p ∂haarRot d) *
          (ENNReal.ofReal r ^ p)⁻¹ * ϱ r) ≤
      ∫⁻ r in Ioo 0 Real.pi, (K * E) * (ϱ r * ENNReal.ofReal (Real.sin r ^ (d - 1))) := by
    refine setLIntegral_mono (hm.const_mul _) fun r hr ↦ ?_
    have hR0 : ENNReal.ofReal r ^ p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hr.1) ENNReal.ofReal_ne_top).ne'
    have hRt : ENNReal.ofReal r ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hp) ENNReal.ofReal_ne_top
    have h1 : (∫⁻ g, ‖f (g • greatCirclePoint d 0) - f (g • greatCirclePoint d r)‖ₑ ^ p ∂haarRot d)
        *
        (ENNReal.ofReal r ^ p)⁻¹ ≤ K * E := by
      refine (mul_le_mul_left (lintegral_haarRot_sub_rpow_le hd hf hp hr.1) _).trans_eq ?_
      rw [mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel hR0 hRt, one_mul]
    refine (mul_le_mul_right (mul_le_mul_left h1 _) _).trans_eq ?_
    ring
  rw [sphereInteraction_eq_haarRot hd hf.continuous p hϱ, sphereRadialMass]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [lintegral_const_mul _ hm]
  ring

/-- The upper bound: the interaction is at most `K_{d,p} Q(ϱ) ∫ |∇f|^p`, where `Q(ϱ)` is
`sphereRadialMass d ϱ`. The energy is `∞` if `f` is not integrable. -/
theorem sphereInteraction_le (hd : 1 ≤ d) (f : Sph d → ℝ) {p : ℝ} (hp : 1 ≤ p) {ϱ : ℝ → ℝ≥0∞}
    (hϱ : Measurable ϱ) :
    sphereInteraction p ϱ f ≤
      ENNReal.ofReal (bbmConst d p) * sphereRadialMass d ϱ * sphereGradEnergy p f := by
  by_cases hf : Integrable f (normSphereMeasure d)
  swap
  · have htop : sphereGradEnergy p f = ⊤ := iInf₂_eq_top.2 fun G hG ↦ (hf hG.integrable).elim
    rcases eq_or_ne (sphereRadialMass d ϱ) 0 with h0 | h0
    · -- a weight of mass zero gives the interaction zero
      refine le_of_eq_of_le (lintegral_eq_zero_of_ae_eq_zero (.of_forall fun x ↦
        lintegral_eq_zero_of_ae_eq_zero ?_)) zero_le
      have h := (lintegral_geoDist hd x hϱ).trans h0
      filter_upwards [(lintegral_eq_zero_iff (hϱ.comp (continuous_geoDist x).measurable)).1 h]
        with y (hy : ϱ (geoDist x y) = 0)
      simp [hy]
    · rw [htop, ENNReal.mul_top (mul_ne_zero
        (ENNReal.ofReal_pos.2 (bbmConst_pos hd (by linarith))).ne' h0)]
      exact le_top
  refine sphereInteraction_le_of_sphereRegularize hf hϱ fun n ↦ ?_
  refine (sphereInteraction_le_of_isSphereC1 hd (isSphereC1_sphereRegularize hf n) hp hϱ).trans ?_
  gcongr
  exact lintegral_sphereGrad_sphereRegularize_le f hp n

/-- The upper bound for `p = 1`: the interaction is at most `K_{d,1} Q(ϱ)` times the total
variation. -/
theorem sphereInteraction_one_le (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {ϱ : ℝ → ℝ≥0∞} (hϱ : Measurable ϱ) :
    sphereInteraction 1 ϱ f ≤
      ENNReal.ofReal (bbmConst d 1) * sphereRadialMass d ϱ * sphereTotalVariation f := by
  refine sphereInteraction_le_of_sphereRegularize hf hϱ fun n ↦ ?_
  refine (sphereInteraction_le_of_isSphereC1 hd (isSphereC1_sphereRegularize hf n) le_rfl
    hϱ).trans ?_
  gcongr
  simpa only [ENNReal.rpow_one] using
    lintegral_sphereGrad_sphereRegularize_le_sphereTotalVariation hf n

/-! ### The lower bound -/

/-- Uniform differentiability along all the geodesics at once. -/
private theorem exists_forall_le_abs_sub_geodesic {f : Sph d → ℝ}
    (hf : IsSphereC1 f) {η : ℝ} (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ ≤ Real.pi ∧ ∀ g : Rot d, ∀ r ∈ Ioo 0 δ,
      r * (|geodesicDeriv f g 0| - η) ≤ |f (g • greatCirclePoint d 0) - f (g • greatCirclePoint d
          r)| := by
  have hc := continuous_geodesicDeriv hf
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ g ∈ (univ : Set (Rot d)),
      |geodesicDeriv f g t - geodesicDeriv f g 0| < η := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun g _ ↦ ?_
    have h1 : Continuous fun q : ℝ × Rot d ↦
        |geodesicDeriv f q.2 q.1 - geodesicDeriv f q.2 0| :=
      ((hc.comp continuous_swap).sub
        (hc.comp (continuous_snd.prodMk continuous_const))).abs
    exact (h1.tendsto (0, g)).eventually_lt_const (by simpa using hη)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨min ε Real.pi, lt_min hε Real.pi_pos, min_le_right _ _, fun g r hr ↦ ?_⟩
  have hr0 : 0 < r := hr.1
  have hint : IntervalIntegrable (geodesicDeriv f g) volume 0 r :=
    (hc.comp (Continuous.prodMk_right g)).intervalIntegrable _ _
  have hle : ‖∫ t in (0 : ℝ)..r, (geodesicDeriv f g t - geodesicDeriv f g 0)‖ ≤
      η * |r - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le hr0.le] at ht
    refine (hball ?_ g (mem_univ g)).le
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans_lt (hr.2.trans_le (min_le_left _ _))
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
    integral_geodesicDeriv hf, intervalIntegral.integral_const, sub_zero, abs_of_pos hr0,
    smul_eq_mul, Real.norm_eq_abs] at hle
  have h2 := abs_sub_abs_le_abs_sub (r * geodesicDeriv f g 0)
    (f (g • greatCirclePoint d r) - f (g • greatCirclePoint d 0))
  rw [abs_mul, abs_of_pos hr0, abs_sub_comm (r * geodesicDeriv f g 0)] at h2
  rw [abs_sub_comm (f (g • greatCirclePoint d 0))]
  linarith

/-- The mass of `ϱ` in the cap of radius `δ` about a point. -/
private theorem setLIntegral_cap_eq (hd : 1 ≤ d) (y : Sph d) {ϱ : ℝ → ℝ≥0∞} (hϱ : Measurable ϱ)
    {δ : ℝ} (hδ : δ ≤ Real.pi) :
    ∫⁻ x in {x | δ ≤ geoDist x y}ᶜ, ϱ (geoDist x y) ∂normSphereMeasure d =
      ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
        ∫⁻ r in Ioo 0 δ, ϱ r * ENNReal.ofReal (Real.sin r ^ (d - 1)) := by
  have hgeo : Measurable fun x : Sph d ↦ geoDist x y :=
    (continuous_geoDist_prod.comp (Continuous.prodMk_left y)).measurable
  have hS : MeasurableSet {x : Sph d | δ ≤ geoDist x y} := hgeo measurableSet_Ici
  have h1 : ∫⁻ x in {x | δ ≤ geoDist x y}ᶜ, ϱ (geoDist x y) ∂normSphereMeasure d =
      ∫⁻ x, (Iio δ).indicator ϱ (geoDist x y) ∂normSphereMeasure d := by
    rw [← lintegral_indicator hS.compl]
    refine lintegral_congr fun x ↦ ?_
    by_cases h : δ ≤ geoDist x y <;> simp [indicator, h, ← not_le]
  have h2 : (fun r ↦ (Iio δ).indicator ϱ r * ENNReal.ofReal (Real.sin r ^ (d - 1))) =
      (Iio δ).indicator fun r ↦ ϱ r * ENNReal.ofReal (Real.sin r ^ (d - 1)) := by
    ext r
    exact (indicator_mul_left (Iio δ) ϱ fun r ↦ ENNReal.ofReal (Real.sin r ^ (d - 1))).symm
  simp only [geoDist_comm _ y] at h1 ⊢
  rw [h1, lintegral_geoDist hd y (hϱ.indicator measurableSet_Iio), h2,
    setLIntegral_indicator measurableSet_Iio, inter_comm, Ioo_inter_Iio, min_eq_right hδ]

/-- The mass of a mollifier concentrates in every cap. -/
private theorem tendsto_cap_mass (hd : 1 ≤ d) {ι : Type*} {l : Filter ι} {ϱ : ι → ℝ → ℝ≥0∞}
    (hϱ : IsSphereMollifier d l ϱ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    Tendsto (fun i ↦ ENNReal.ofReal (sphereArea (d - 1) / sphereArea d) *
      ∫⁻ r in Ioo 0 δ, ϱ i r * ENNReal.ofReal (Real.sin r ^ (d - 1))) l (𝓝 1) := by
  set y := greatCirclePoint d 0
  have hgeo : Measurable fun x : Sph d ↦ geoDist x y :=
    (continuous_geoDist_prod.comp (Continuous.prodMk_left y)).measurable
  have hS : MeasurableSet {x : Sph d | δ ≤ geoDist x y} := hgeo measurableSet_Ici
  have h0 := hϱ.tendsto_compl_cap y δ hδ
  have h := ENNReal.Tendsto.sub (hϱ.tendsto_lintegral y) h0 (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h
  refine h.congr' ?_
  filter_upwards [h0.eventually_lt_const zero_lt_one] with i hi
  rw [← setLIntegral_cap_eq hd y (hϱ.measurable i) hδπ, ← lintegral_add_compl _ hS]
  exact ENNReal.add_sub_cancel_left (ne_top_of_lt hi)

/-- The lower bound with a loss `η` in the derivative. -/
private theorem lintegral_sub_le_liminf_sphereInteraction (hd : 1 ≤ d) {f : Sph d → ℝ}
    (hf : IsSphereC1 f) {p : ℝ} (hp : 0 < p) {ι : Type*} {l : Filter ι} {ϱ : ι → ℝ → ℝ≥0∞}
    (hϱ : IsSphereMollifier d l ϱ) {η : ℝ} (hη : 0 < η) :
    ∫⁻ g, ENNReal.ofReal (|geodesicDeriv f g 0| - η) ^ p ∂haarRot d ≤
      liminf (fun i ↦ sphereInteraction p (ϱ i) f) l := by
  have hp0 : 0 ≤ p := hp.le
  obtain ⟨δ, hδ, hδπ, h⟩ := exists_forall_le_abs_sub_geodesic hf hη
  set c := ∫⁻ g, ENNReal.ofReal (|geodesicDeriv f g 0| - η) ^ p ∂haarRot d with hc
  set C := ENNReal.ofReal (sphereArea (d - 1) / sphereArea d)
  have hle (i : ι) : c * (C * ∫⁻ r in Ioo 0 δ, ϱ i r * ENNReal.ofReal (Real.sin r ^ (d - 1))) ≤
      sphereInteraction p (ϱ i) f := by
    have hm : Measurable fun r ↦ ϱ i r * ENNReal.ofReal (Real.sin r ^ (d - 1)) := by
      have := hϱ.measurable i
      fun_prop
    rw [sphereInteraction_eq_haarRot hd hf.continuous p (hϱ.measurable i), mul_left_comm,
      ← lintegral_const_mul _ hm]
    refine mul_le_mul_right ((setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_).trans
      (lintegral_mono_set (Ioo_subset_Ioo_right hδπ))) _
    have hr0 : 0 < r := hr.1
    have hR0 : ENNReal.ofReal r ^ p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hr0) ENNReal.ofReal_ne_top).ne'
    have hRt : ENNReal.ofReal r ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top
    have h1 : ENNReal.ofReal r ^ p * c ≤
        ∫⁻ g, ‖f (g • greatCirclePoint d 0) - f (g • greatCirclePoint d r)‖ₑ ^ p ∂haarRot d := by
      rw [hc, ← lintegral_const_mul' _ _ hRt]
      refine lintegral_mono fun g ↦ ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.ofReal_mul hr0.le,
        Real.eNorm_eq_ofReal_abs]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (h g r hr)) hp0
    have h2 : c ≤ (∫⁻ g, ‖f (g • greatCirclePoint d 0) - f (g • greatCirclePoint d r)‖ₑ ^ p
        ∂haarRot d) *
        (ENNReal.ofReal r ^ p)⁻¹ := by
      refine le_of_eq_of_le ?_ (mul_le_mul_left h1 _)
      rw [mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel hR0 hRt, one_mul]
    refine le_of_eq_of_le ?_ (mul_le_mul_right (mul_le_mul_left h2 _) _)
    ring
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hlim : Tendsto (fun i ↦ c *
      (C * ∫⁻ r in Ioo 0 δ, ϱ i r * ENNReal.ofReal (Real.sin r ^ (d - 1)))) l (𝓝 c) := by
    have h' := ENNReal.Tendsto.const_mul (a := c) (tendsto_cap_mass hd hϱ hδ hδπ)
      (Or.inl one_ne_zero)
    rwa [mul_one] at h'
  exact hlim.liminf_eq.symm.le.trans (liminf_le_liminf (Eventually.of_forall hle))

/-- The lower bound for a `C¹` function and `0 < p`. -/
theorem lintegral_sphereGrad_le_liminf_sphereInteraction {f : Sph d → ℝ} (hf : IsSphereC1 f)
    {p : ℝ} (hp : 0 < p) {ι : Type*} {l : Filter ι} {ϱ : ι → ℝ → ℝ≥0∞}
    (hϱ : IsSphereMollifier d l ϱ) :
    ENNReal.ofReal (bbmConst d p) * ∫⁻ x, ‖sphereGrad f x‖ₑ ^ p ∂normSphereMeasure d ≤
      liminf (fun i ↦ sphereInteraction p (ϱ i) f) l := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  refine (le_liminf_lintegral_haarRot_inner hp
    hf.continuous_sphereGrad.measurable (inner_sphereGrad_self f)).trans ?_
  refine liminf_le_of_le (h := fun b hb ↦ ?_)
  obtain ⟨η, hη, hη0⟩ := (hb.and self_mem_nhdsWithin).exists
  exact hη.trans (lintegral_sub_le_liminf_sphereInteraction hd hf hp hϱ hη0)

/-- The normalized measure of the two points of `𝕊^0`. -/
private theorem lintegral_normSphereMeasure_zero (e : Sph 0) (F : Sph 0 → ℝ≥0∞) :
    ∫⁻ x, F x ∂normSphereMeasure 0 = 1 / 2 * F e + 1 / 2 * F (-e) := by
  rw [normSphereMeasure_eq_uniformSphereMeasure,
    uniformSphereMeasure_eq_of_finrank_eq_one (by simp) e]
  simp [lintegral_add_measure, lintegral_smul_measure]

/-- On `𝕊^0` the interaction tends to zero along mollifiers. -/
private theorem tendsto_sphereInteraction_dim_zero (f : Sph 0 → ℝ) {p : ℝ} (hp : 0 < p)
    {ι : Type*} {l : Filter ι} {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsSphereMollifier 0 l ϱ) :
    Tendsto (fun i ↦ sphereInteraction p (ϱ i) f) l (𝓝 0) := by
  obtain ⟨e⟩ : Nonempty (Sph 0) := (normSphereMeasure 0).nonempty_of_neZero
  have hneg : geoDist (-e) e = Real.pi := by rw [geoDist_comm, geoDist_neg_self_right]
  -- the mass of `ϱ i` at the distance `π` tends to zero
  have h0 : Tendsto (fun i ↦ ϱ i Real.pi) l (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := 2) (hϱ.tendsto_compl_cap e Real.pi Real.pi_pos)
      (.inr (by simp))
    rw [mul_zero] at h
    refine h.congr fun i ↦ ?_
    have hm : MeasurableSet {x : Sph 0 | Real.pi ≤ geoDist x e} := by
      simp only [geoDist_comm _ e]
      exact measurableSet_le measurable_const (continuous_geoDist e).measurable
    rw [← lintegral_indicator hm, lintegral_normSphereMeasure_zero e]
    simp [indicator, hneg, Real.pi_pos.not_ge, ← mul_assoc, ENNReal.mul_inv_cancel]
  have h1 := ENNReal.Tendsto.const_mul (a := 1 / 2 * (‖f e - f (-e)‖ₑ ^ p /
    ENNReal.ofReal Real.pi ^ p)) h0 (.inr ?_)
  · rw [mul_zero] at h1
    refine h1.congr fun i ↦ ?_
    simp only [sphereInteraction, lintegral_normSphereMeasure_zero e, geoDist_self, sub_self,
      eNorm_zero, ENNReal.zero_rpow_of_pos hp, ENNReal.zero_div, zero_mul, mul_zero, zero_add,
      add_zero, hneg, geoDist_neg_self_right, eNorm_sub_rev (f (-e))]
    rw [← add_mul, ENNReal.div_add_div_same, one_add_one_eq_two,
      ENNReal.div_self (by simp) (by simp)]
    ring
  · refine ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top) ?_)
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 Real.pi_pos) ENNReal.ofReal_ne_top).ne'
/-- The two bounds give the norm representation. -/
private theorem tendsto_sphereInteraction_aux {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} (hp : 1 ≤ p) {ι : Type*} {l : Filter ι}
    {ϱ : ι → ℝ → ℝ≥0∞} (hϱ : IsSphereMollifier d l ϱ) {E : ℝ≥0∞}
    (hup : 1 ≤ d → ∀ i, sphereInteraction p (ϱ i) f ≤
      ENNReal.ofReal (bbmConst d p) * sphereRadialMass d (ϱ i) * E)
    (hE : E ≤ liminf (fun n ↦
      ∫⁻ x, ‖sphereGrad (sphereRegularize f n) x‖ₑ ^ p ∂normSphereMeasure d) atTop) :
    Tendsto (fun i ↦ sphereInteraction p (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst d p) * E)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using tendsto_sphereInteraction_dim_zero f (zero_lt_one.trans_le hp) hϱ
  set K := ENNReal.ofReal (bbmConst d p)
  have hK0 : K ≠ 0 := (ENNReal.ofReal_pos.2 (bbmConst_pos hd (by linarith))).ne'
  have hKt : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmass : Tendsto (fun i ↦ sphereRadialMass d (ϱ i)) l (𝓝 1) :=
    (hϱ.tendsto_lintegral (greatCirclePoint d 0)).congr fun i ↦
      lintegral_geoDist_eq_sphereRadialMass hd _ (hϱ.measurable i)
  have hU : Tendsto (fun i ↦ K * sphereRadialMass d (ϱ i) * E) l (𝓝 (K * E)) := by
    have h1 := ENNReal.Tendsto.const_mul (a := K) hmass (Or.inr hKt)
    rw [mul_one] at h1
    exact ENNReal.Tendsto.mul_const h1 (Or.inl hK0)
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · set L := liminf (fun i ↦ sphereInteraction p (ϱ i) f) l
    have hn (n : ℕ) :
        K * ∫⁻ x, ‖sphereGrad (sphereRegularize f n) x‖ₑ ^ p ∂normSphereMeasure d ≤ L := by
      refine (lintegral_sphereGrad_le_liminf_sphereInteraction (isSphereC1_sphereRegularize hf n)
        (zero_lt_one.trans_le hp) hϱ).trans
        (liminf_le_liminf (Eventually.of_forall fun i ↦ ?_))
      exact sphereInteraction_sphereRegularize_le hf hp (hϱ.measurable i) n
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hK0) (Or.inl hKt)]
    refine hE.trans (liminf_le_of_le (h := fun b hb ↦ ?_))
    obtain ⟨n, hbn⟩ := hb.exists
    refine hbn.trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hK0) (Or.inl hKt), mul_comm]
    exact hn n
  · exact (limsup_le_limsup (Eventually.of_forall (hup hd))).trans_eq hU.limsup_eq

variable {ι : Type*} {l : Filter ι} {ϱ : ι → ℝ → ℝ≥0∞}

/-- **Bourgain–Brezis–Mironescu** on the sphere, `1 < p < ∞`: the interaction tends to
`K_{d,p} ∫ |∇f|^p`; the limit is `∞` if `f` is not in `W^{1,p}`. -/
theorem tendsto_sphereInteraction {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) {p : ℝ} (hp : 1 < p)
    (hϱ : IsSphereMollifier d l ϱ) :
    Tendsto (fun i ↦ sphereInteraction p (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst d p) * sphereGradEnergy p f)) :=
  tendsto_sphereInteraction_aux hf hp.le hϱ
    (fun hd i ↦ sphereInteraction_le hd f hp.le (hϱ.measurable i))
    (sphereGradEnergy_le_liminf_sphereRegularize hf hp)

/-- **Dávila** on the sphere: for `p = 1` the interaction tends to `K_{d,1}` times the total
variation of `f`. -/
theorem tendsto_sphereInteraction_one {f : Sph d → ℝ}
    (hf : Integrable f (normSphereMeasure d)) (hϱ : IsSphereMollifier d l ϱ) :
    Tendsto (fun i ↦ sphereInteraction 1 (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst d 1) * sphereTotalVariation f)) := by
  refine tendsto_sphereInteraction_aux hf le_rfl hϱ
    (fun hd i ↦ sphereInteraction_one_le hd hf (hϱ.measurable i)) ?_
  simpa only [ENNReal.rpow_one] using sphereTotalVariation_le_liminf_sphereRegularize hf

/-- For `p = 1` and `f` with a weak gradient the limit is `K_{d,1} ∫ |∇f|`. -/
theorem tendsto_sphereInteraction_one_of_isSphereWeakGradient {f : Sph d → ℝ}
    {G : Sph d → Amb d} (hG : IsSphereWeakGradient f G) (hϱ : IsSphereMollifier d l ϱ) :
    Tendsto (fun i ↦ sphereInteraction 1 (ϱ i) f) l
      (𝓝 (ENNReal.ofReal (bbmConst d 1) * sphereGradEnergy 1 f)) := by
  have h : sphereTotalVariation f = sphereGradEnergy 1 f := by
    simp only [hG.sphereTotalVariation_eq, hG.sphereGradEnergy_eq, ENNReal.rpow_one]
  rw [← h]
  exact tendsto_sphereInteraction_one hG.integrable hϱ

end AnalysisToolkit
