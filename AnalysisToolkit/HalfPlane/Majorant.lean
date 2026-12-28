/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Density
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Function
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.PositiveHarmonic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Uniqueness
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
public import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Least harmonic majorants in the upper half-plane

For a bounded holomorphic function `g` in the upper half-plane, the least harmonic majorant of `|g|`
is the Poisson integral of the modulus of its boundary values. The harmonic majorants of `|g|` are
the functions `u` of Jones's interpolation formula
(`AnalysisToolkit.HalfPlane.Jones.Interpolation`); the least one gives the smallest constant
(`jonesConst_mono`).

## Main definitions

* `IsLeastHarmonicMajorantOn φ u Ω`: `u` is the least harmonic majorant of `φ` in `Ω`.

## Main results

* `integrable_and_integral_poissonKernel_mul_le`: `∫ P(z, t) v(t + iδ) dt ≤ v(z + iδ)` for `v ≥ 0`
  harmonic in the upper half-plane, where `P` is the Poisson kernel.
* `isLeastHarmonicMajorantOn_norm_of_bounded`,
  `isLeastHarmonicMajorantOn_norm_upperHalfPlaneBoundaryFun`: the theorem above, for given vertical
  boundary values and for the boundary function of Tau Ceti.
* `IsLeastHarmonicMajorantOn.eqOn`: the least harmonic majorant is unique.

**Provenance.** `InterpolationConstant/{Defs, Majorant}.lean` of MR2036925 (same author,
Apache-2.0). Change: the definition is for any function and any set.
-/

@[expose] public noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ENNReal Topology

namespace AnalysisToolkit

/-- `u` is the least harmonic majorant of `φ` in the set `Ω`: it is harmonic in a neighbourhood of
each point of `Ω`, `φ ≤ u` in `Ω`, and `u ≤ v` in `Ω` for every other harmonic majorant `v`. -/
structure IsLeastHarmonicMajorantOn (φ u : ℂ → ℝ) (Ω : Set ℂ) : Prop where
  /-- `u` is harmonic. -/
  harmonicOnNhd : HarmonicOnNhd u Ω
  /-- `u` majorizes `φ`. -/
  le : ∀ z ∈ Ω, φ z ≤ u z
  /-- `u` is below every harmonic majorant of `φ`. -/
  le_of_harmonicOnNhd : ∀ v : ℂ → ℝ, HarmonicOnNhd v Ω → (∀ z ∈ Ω, φ z ≤ v z) →
    ∀ z ∈ Ω, u z ≤ v z

/-- The least harmonic majorant is unique in `Ω`. -/
theorem IsLeastHarmonicMajorantOn.eqOn {φ u v : ℂ → ℝ} {Ω : Set ℂ}
    (hu : IsLeastHarmonicMajorantOn φ u Ω) (hv : IsLeastHarmonicMajorantOn φ v Ω) : EqOn u v Ω :=
  fun z hz ↦ le_antisymm (hu.le_of_harmonicOnNhd v hv.harmonicOnNhd hv.le z hz)
    (hv.le_of_harmonicOnNhd u hu.harmonicOnNhd hu.le z hz)

variable {z : ℂ} {δ : ℝ}

/-- The semigroup property of the Poisson kernel: `∫ P(z, t) P(t + iδ, s) dt = P(z + iδ, s)`. -/
private theorem lintegral_poissonKernel_mul_poissonKernel (hδ : 0 < δ) (s : ℝ)
    (hz : z ∈ upperHalfPlaneSet) :
    ∫⁻ t : ℝ, ENNReal.ofReal (upperHalfPlanePoissonKernel z t) *
        ENNReal.ofReal (upperHalfPlanePoissonKernel (t + δ * I) s) =
      ENNReal.ofReal (upperHalfPlanePoissonKernel (z + δ * I) s) := by
  set G : ℂ → ℂ := fun w ↦ (Real.pi : ℂ)⁻¹ * ((s : ℂ) - (w + δ * I))⁻¹ with hG_def
  have him : ∀ w : ℂ, ((s : ℂ) - (w + δ * I)).im = -(w.im + δ) := fun w ↦ by simp
  have hne : ∀ w : ℂ, 0 ≤ w.im → (s : ℂ) - (w + δ * I) ≠ 0 := fun w hw h ↦ by
    have := congrArg Complex.im h
    rw [him, zero_im] at this
    linarith
  have hG : ∀ w : ℂ, (G w).im = upperHalfPlanePoissonKernel (w + δ * I) s := fun w ↦ by
    rw [upperHalfPlanePoissonKernel_eq]
    simp only [hG_def]
    rw [← ofReal_inv, im_ofReal_mul, inv_im, him]
    simp [div_eq_mul_inv]
    ring
  have hd : DifferentiableOn ℂ G {w | 0 ≤ w.im} := fun w hw ↦
    (((show DifferentiableAt ℂ (fun w : ℂ ↦ (s : ℂ) - (w + δ * I)) w by fun_prop).fun_inv
      (hne w hw)).const_mul _).differentiableWithinAt
  have hnn : ∀ t : ℝ, 0 ≤ upperHalfPlanePoissonKernel (t + δ * I) s := fun t ↦
    upperHalfPlanePoissonKernel_nonneg (by simpa using hδ.le) s
  have hPz : ∀ t : ℝ, 0 ≤ upperHalfPlanePoissonKernel z t :=
    upperHalfPlanePoissonKernel_nonneg (le_of_lt hz)
  have key := im_eq_upperHalfPlanePoissonIntegral_withDensity_of_continuousOn (G := G)
    (S := Real.pi⁻¹ * δ⁻¹) (hd.mono fun w (hw : 0 < w.im) ↦ hw.le) hd.continuousOn
    (fun w hw ↦ by
      simp only [hG_def, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      gcongr
      have h1 := abs_im_le_norm ((s : ℂ) - (w + δ * I))
      have hw' : 0 < w.im := hw
      rw [him, abs_neg, abs_of_pos (by linarith)] at h1
      linarith)
    (fun x ↦ by rw [hG]; exact hnn x) hz
  simp only [hG] at key
  have hm : AEMeasurable fun t : ℝ ↦ upperHalfPlanePoissonKernel (t + δ * I) s :=
    (measurable_uncurry_upperHalfPlanePoissonKernel.comp
      (f := fun t : ℝ ↦ ((t : ℂ) + δ * I, s)) (by fun_prop)).aemeasurable
  rw [upperHalfPlanePoissonIntegral_def,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hm (.of_forall hnn)] at key
  simp only [smul_eq_mul] at key
  have hpos : 0 < upperHalfPlanePoissonKernel (z + δ * I) s :=
    upperHalfPlanePoissonKernel_pos (by simpa using add_pos (show 0 < z.im from hz) hδ) s
  have hint : Integrable fun t : ℝ ↦
      upperHalfPlanePoissonKernel (t + δ * I) s * upperHalfPlanePoissonKernel z t := by
    by_contra h
    rw [integral_undef h] at key
    exact hpos.ne' key
  rw [key, ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun t ↦ mul_nonneg (hnn t) (hPz t))]
  refine lintegral_congr fun t ↦ ?_
  rw [mul_comm, ENNReal.ofReal_mul (hnn t)]

/-- For `v(w) = c Im w + ∫ P(w, s) dν(s)`, the Poisson integral of `t ↦ v(t + iδ)` at `z` is
`cδ + ∫ P(z + iδ, s) dν(s)`. -/
private theorem lintegral_poissonKernel_mul_add_poissonIntegral {c : ℝ} (hc : 0 ≤ c)
    {ν : Measure ℝ} (hν : IsPoissonFinite ν) (hδ : 0 < δ) (hz : z ∈ upperHalfPlaneSet) :
    ∫⁻ t : ℝ, ENNReal.ofReal (upperHalfPlanePoissonKernel z t *
        (c * δ + upperHalfPlanePoissonIntegral ν (t + δ * I))) =
      ENNReal.ofReal (c * δ + upperHalfPlanePoissonIntegral ν (z + δ * I)) := by
  have := hν.isFiniteMeasureOnCompacts
  have hzim : 0 < z.im := hz
  have hP : ∀ t s : ℝ, 0 ≤ upperHalfPlanePoissonKernel (t + δ * I) s := fun t s ↦
    upperHalfPlanePoissonKernel_nonneg (by simpa using hδ.le) s
  have hPz : ∀ t : ℝ, 0 ≤ upperHalfPlanePoissonKernel z t :=
    upperHalfPlanePoissonKernel_nonneg hzim.le
  have hQ : ∀ s : ℝ, 0 ≤ upperHalfPlanePoissonKernel (z + δ * I) s :=
    upperHalfPlanePoissonKernel_nonneg (by simpa using (add_pos hzim hδ).le)
  have hmeas : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (upperHalfPlanePoissonKernel z q.1) *
      ENNReal.ofReal (upperHalfPlanePoissonKernel (q.1 + δ * I) q.2) := by
    refine ((measurable_upperHalfPlanePoissonKernel z).comp measurable_fst).ennreal_ofReal.mul
      (Measurable.ennreal_ofReal ?_)
    exact measurable_uncurry_upperHalfPlanePoissonKernel.comp
      (f := fun q : ℝ × ℝ ↦ ((q.1 : ℂ) + δ * I, q.2)) (by fun_prop)
  have hsplit : ∀ t : ℝ, ENNReal.ofReal (upperHalfPlanePoissonKernel z t *
        (c * δ + upperHalfPlanePoissonIntegral ν (t + δ * I))) =
      ENNReal.ofReal (c * δ) * ENNReal.ofReal (upperHalfPlanePoissonKernel z t) +
        ∫⁻ s, ENNReal.ofReal (upperHalfPlanePoissonKernel z t) *
          ENNReal.ofReal (upperHalfPlanePoissonKernel (t + δ * I) s) ∂ν := by
    intro t
    have hint := hν.integrable_upperHalfPlanePoissonKernel (t + δ * I)
    have hnn : 0 ≤ upperHalfPlanePoissonIntegral ν (t + δ * I) := by
      rw [upperHalfPlanePoissonIntegral_def]
      exact integral_nonneg (hP t)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall (hP t)),
      ← upperHalfPlanePoissonIntegral_def, ENNReal.ofReal_mul (hPz t),
      ENNReal.ofReal_add (mul_nonneg hc hδ.le) hnn, mul_add, mul_comm (ENNReal.ofReal (c * δ))]
  have hnnQ : 0 ≤ upperHalfPlanePoissonIntegral ν (z + δ * I) := by
    rw [upperHalfPlanePoissonIntegral_def]
    exact integral_nonneg hQ
  have hone : ∫⁻ t : ℝ, ENNReal.ofReal (upperHalfPlanePoissonKernel z t) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel z) (.of_forall hPz),
      integral_upperHalfPlanePoissonKernel hzim, ENNReal.ofReal_one]
  rw [lintegral_congr hsplit, lintegral_add_left
    ((measurable_upperHalfPlanePoissonKernel z).ennreal_ofReal.const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hone, mul_one,
    lintegral_lintegral_swap hmeas.aemeasurable,
    lintegral_congr fun s ↦ lintegral_poissonKernel_mul_poissonKernel hδ s hz,
    ← ofReal_integral_eq_lintegral_ofReal
      (hν.integrable_upperHalfPlanePoissonKernel (z + δ * I)) (.of_forall hQ),
    ← upperHalfPlanePoissonIntegral_def, ENNReal.ofReal_add (mul_nonneg hc hδ.le) hnnQ]

/-- A nonnegative harmonic function `v` in the upper half-plane dominates the Poisson integral of
its values on a horizontal line: `∫ P(z, t) v(t + iδ) dt ≤ v(z + iδ)`, and the integral
converges. -/
theorem integrable_and_integral_poissonKernel_mul_le {v : ℂ → ℝ}
    (hv : HarmonicOnNhd v upperHalfPlaneSet) (h0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ v z) (hδ : 0 < δ)
    (hz : 0 < z.im) :
    Integrable (fun t : ℝ ↦ upperHalfPlanePoissonKernel z t * v (t + δ * I)) ∧
      ∫ t : ℝ, upperHalfPlanePoissonKernel z t * v (t + δ * I) ≤ v (z + δ * I) := by
  obtain ⟨c, ν, hc, hν, hrep⟩ := exists_eq_mul_im_add_upperHalfPlanePoissonIntegral hv h0
  have hw : ∀ t : ℝ, (t : ℂ) + δ * I ∈ upperHalfPlaneSet := fun t ↦
    add_mul_I_mem_upperHalfPlaneSet t hδ
  have hzδ : z + δ * I ∈ upperHalfPlaneSet := by
    simpa [upperHalfPlaneSet] using add_pos hz hδ
  have hcont : Continuous fun t : ℝ ↦ v (t + δ * I) :=
    continuous_iff_continuousAt.2 fun t ↦
      (hv _ (hw t)).1.continuousAt.comp (f := fun t : ℝ ↦ (t : ℂ) + δ * I) (by fun_prop)
  have hm : AEStronglyMeasurable
      (fun t : ℝ ↦ upperHalfPlanePoissonKernel z t * v (t + δ * I)) :=
    ((measurable_upperHalfPlanePoissonKernel z).mul hcont.measurable).aestronglyMeasurable
  have h0' : ∀ t : ℝ, 0 ≤ upperHalfPlanePoissonKernel z t * v (t + δ * I) := fun t ↦
    mul_nonneg (upperHalfPlanePoissonKernel_nonneg hz.le t) (h0 _ (hw t))
  have hnnQ : 0 ≤ upperHalfPlanePoissonIntegral ν (z + δ * I) := by
    rw [upperHalfPlanePoissonIntegral_def]
    exact integral_nonneg (upperHalfPlanePoissonKernel_nonneg (le_of_lt hzδ))
  have htot : ∫⁻ t : ℝ, ENNReal.ofReal (upperHalfPlanePoissonKernel z t * v (t + δ * I)) =
      ENNReal.ofReal (c * δ + upperHalfPlanePoissonIntegral ν (z + δ * I)) := by
    rw [← lintegral_poissonKernel_mul_add_poissonIntegral hc hν hδ hz]
    refine lintegral_congr fun t ↦ ?_
    rw [hrep _ (hw t), show ((t : ℂ) + δ * I).im = δ by simp]
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm (.of_forall h0')).1
    (htot ▸ ENNReal.ofReal_ne_top), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0') hm, htot,
    ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hc hδ.le) hnnQ), hrep _ hzδ,
    show (z + δ * I).im = z.im + δ by simp]
  gcongr
  linarith

variable {g : ℂ → ℂ} {C : ℝ} {p : ℝ → ℝ}

/-- The vertical boundary values of the modulus of a bounded holomorphic function are the modulus of
its nontangential boundary function, almost everywhere. -/
private theorem ae_eq_norm_upperHalfPlaneBoundaryFun (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hC : ∀ z ∈ upperHalfPlaneSet, ‖g z‖ ≤ C)
    (hp : ∀ᵐ t : ℝ, Tendsto (fun y : ℝ ↦ ‖g (t + y * I)‖) (𝓝[>] 0) (𝓝 (p t))) :
    p =ᵐ[volume] fun t ↦ ‖upperHalfPlaneBoundaryFun g t‖ := by
  filter_upwards [hp, ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun hg hC] with t h1 h2
  exact tendsto_nhds_unique h1
    (tendsto_vertical_of_tendsto_nontangentialFilter one_pos (h2 1).norm)

/-- The Poisson integral of the vertical boundary values of `|g|` is at most any harmonic majorant
of `|g|`. -/
private theorem integral_poissonKernel_mul_le_of_harmonicOnNhd
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : ∀ z ∈ upperHalfPlaneSet, ‖g z‖ ≤ C)
    (hp : ∀ᵐ t : ℝ, Tendsto (fun y : ℝ ↦ ‖g (t + y * I)‖) (𝓝[>] 0) (𝓝 (p t))) {v : ℂ → ℝ}
    (hv : HarmonicOnNhd v upperHalfPlaneSet) (hgv : ∀ z ∈ upperHalfPlaneSet, ‖g z‖ ≤ v z)
    (hz : z ∈ upperHalfPlaneSet) : ∫ t : ℝ, upperHalfPlanePoissonKernel z t * p t ≤ v z := by
  set δ : ℕ → ℝ := fun n ↦ 1 / (n + 1)
  have hδ : ∀ n, 0 < δ n := fun n ↦ by positivity
  have hδ0 : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall hδ⟩
  have hw : ∀ n (t : ℝ), (t : ℂ) + δ n * I ∈ upperHalfPlaneSet := fun n t ↦
    add_mul_I_mem_upperHalfPlaneSet t (hδ n)
  have hPz : ∀ t : ℝ, 0 ≤ upperHalfPlanePoissonKernel z t :=
    upperHalfPlanePoissonKernel_nonneg (le_of_lt hz)
  have hPint := isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel z
  have hgcont : ∀ n, Continuous fun t : ℝ ↦ ‖g (t + δ n * I)‖ := fun n ↦
    (hg.continuousOn.comp_continuous (by fun_prop) (hw n)).norm
  have hgm : ∀ n, AEStronglyMeasurable
      (fun t : ℝ ↦ upperHalfPlanePoissonKernel z t * ‖g (t + δ n * I)‖) := fun n ↦
    ((measurable_upperHalfPlanePoissonKernel z).mul (hgcont n).measurable).aestronglyMeasurable
  have hbound : ∀ n (t : ℝ), ‖upperHalfPlanePoissonKernel z t * ‖g (t + δ n * I)‖‖ ≤
      upperHalfPlanePoissonKernel z t * C := fun n t ↦ by
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (hPz t)]
    exact mul_le_mul_of_nonneg_left (hC _ (hw n t)) (hPz t)
  have hlim : Tendsto (fun n ↦ ∫ t : ℝ, upperHalfPlanePoissonKernel z t * ‖g (t + δ n * I)‖)
      atTop (𝓝 (∫ t : ℝ, upperHalfPlanePoissonKernel z t * p t)) := by
    refine tendsto_integral_of_dominated_convergence _ hgm (hPint.mul_const C)
      (fun n ↦ .of_forall (hbound n)) ?_
    filter_upwards [hp] with t ht
    exact (ht.comp hδ0).const_mul _
  have hvlim : Tendsto (fun n ↦ v (z + δ n * I)) atTop (𝓝 (v z)) := by
    refine (hv z hz).1.continuousAt.tendsto.comp ?_
    have : Continuous fun y : ℝ ↦ z + y * I := by fun_prop
    have h := (this.tendsto 0).comp (hδ0.mono_right nhdsWithin_le_nhds)
    rwa [ofReal_zero, zero_mul, add_zero] at h
  refine le_of_tendsto_of_tendsto' hlim hvlim fun n ↦ ?_
  have hv0 : ∀ w ∈ upperHalfPlaneSet, 0 ≤ v w := fun w hw ↦ (norm_nonneg _).trans (hgv w hw)
  obtain ⟨hvi, hvle⟩ := integrable_and_integral_poissonKernel_mul_le hv hv0 (hδ n) hz
  exact (integral_mono ((hPint.mul_const C).mono' (hgm n) (.of_forall (hbound n))) hvi
    fun t ↦ mul_le_mul_of_nonneg_left (hgv _ (hw n t)) (hPz t)).trans hvle

/-- For a bounded holomorphic function `g` in the upper half-plane, the least harmonic majorant of
`|g|` is the Poisson integral of the vertical boundary values `p` of `|g|`. -/
theorem isLeastHarmonicMajorantOn_norm_of_bounded (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hC : ∀ z ∈ upperHalfPlaneSet, ‖g z‖ ≤ C)
    (hp : ∀ᵐ t : ℝ, Tendsto (fun y : ℝ ↦ ‖g (t + y * I)‖) (𝓝[>] 0) (𝓝 (p t))) :
    IsLeastHarmonicMajorantOn (fun z ↦ ‖g z‖)
      (fun z ↦ ∫ t : ℝ, upperHalfPlanePoissonKernel z t * p t) upperHalfPlaneSet := by
  have hpg := ae_eq_norm_upperHalfPlaneBoundaryFun hg hC hp
  refine ⟨?_, fun z hz ↦ ?_, fun v hv hgv z hz ↦
    integral_poissonKernel_mul_le_of_harmonicOnNhd hg hC hp hv hgv hz⟩
  · have hpm : AEMeasurable p :=
      (aestronglyMeasurable_upperHalfPlaneBoundaryFun hg hC).norm.aemeasurable.congr hpg.symm
    have hp0 : 0 ≤ᵐ[volume] p := by
      filter_upwards [hpg] with t ht
      simp [ht]
    have : (fun z ↦ ∫ t : ℝ, upperHalfPlanePoissonKernel z t * p t) =
        upperHalfPlanePoissonIntegral (volume.withDensity fun t ↦ ENNReal.ofReal (p t)) := by
      funext z
      rw [upperHalfPlanePoissonIntegral_def,
        TauCeti.MeasureTheory.integral_withDensity_ofReal hpm hp0]
      simp_rw [smul_eq_mul, mul_comm]
    rw [this]
    exact harmonicOnNhd_upperHalfPlanePoissonIntegral _
  · rw [eq_upperHalfPlanePoissonIntegralFun_upperHalfPlaneBoundaryFun hg hC hz,
      upperHalfPlanePoissonIntegralFun_def]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
    filter_upwards [hpg] with t ht
    rw [norm_smul, Real.norm_of_nonneg (upperHalfPlanePoissonKernel_nonneg (le_of_lt hz) t), ht]

/-- For a bounded holomorphic function `g` in the upper half-plane, the least harmonic majorant of
`|g|` is the Poisson integral of the modulus of its nontangential boundary function. -/
theorem isLeastHarmonicMajorantOn_norm_upperHalfPlaneBoundaryFun
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : ∀ z ∈ upperHalfPlaneSet, ‖g z‖ ≤ C) :
    IsLeastHarmonicMajorantOn (fun z ↦ ‖g z‖)
      (fun z ↦ ∫ t : ℝ, upperHalfPlanePoissonKernel z t * ‖upperHalfPlaneBoundaryFun g t‖)
      upperHalfPlaneSet := by
  refine isLeastHarmonicMajorantOn_norm_of_bounded hg hC ?_
  filter_upwards [ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun hg hC] with t ht
  exact tendsto_vertical_of_tendsto_nontangentialFilter one_pos (ht 1).norm

end AnalysisToolkit
