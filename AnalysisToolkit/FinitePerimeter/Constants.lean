/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Sphere.Euclidean.Polar
public import AnalysisToolkit.Sphere.Euclidean.Zonal
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# The constant of the norm representations

`K_{d,p} = Γ(d/2) Γ((p+1)/2) / (Γ((d+p)/2) √π)` is the mean of `|⟨e, ξ⟩|^p` over the unit sphere
of a Euclidean space of dimension `d`, for a unit vector `e`.

## Main definitions and results

* `bbmConst d p`: the constant `K_{d,p}`.
* `bbmConst_pos`, `bbmConst_zero_left`, `bbmConst_one_left`, `bbmConst_one`,
  `bbmConst_one_eq_sphereArea_div`, `bbmConst_two`, `bbmConst_two_one`: positivity and values.
* `lintegral_eNorm_inner_rpow`: `∫ |⟨v, ξ⟩|^p dσ(ξ) = K_{d,p} ‖v‖^p`, for the uniform probability
  measure `σ` of the sphere (`TauCeti.Probability.uniformSphereMeasure`). The case `p = 1` is
  `TauCeti.Probability.integral_abs_inner_uniformSphereMeasure`.

The formula is proved by computing the Gaussian integral `∫ |⟨v, h⟩|^p e^{-‖h‖²} dh` in two ways,
in coordinates and in polar coordinates.

**Provenance.** MR4805837, `LinearStatistics/{Defs, Constants}.lean` (same author, Apache-2.0); the
area of the sphere is no longer used.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TauCeti.Probability
open scoped ENNReal InnerProductSpace

namespace AnalysisToolkit

/-- The constant `K_{d,p} = Γ(d/2) Γ((p+1)/2) / (Γ((d+p)/2) √π)` of the norm representations. For
`p > -1` it is the mean of `|⟨e, ξ⟩|^p` over the unit sphere of `ℝ^d`
(`lintegral_eNorm_inner_rpow`); the name stands for Bourgain–Brezis–Mironescu. It is
`0` for `d = 0`, where the sphere is empty. -/
@[expose] def bbmConst (d : ℕ) (p : ℝ) : ℝ :=
  Real.Gamma ((d : ℝ) / 2) * Real.Gamma ((p + 1) / 2) /
    (Real.Gamma (((d : ℝ) + p) / 2) * √Real.pi)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `K_{0,p} = 0`: the sphere of a space of dimension `0` is empty. -/
@[simp]
theorem bbmConst_zero_left (p : ℝ) : bbmConst 0 p = 0 := by simp [bbmConst, Real.Gamma_zero]

/-- `K_{d,p} > 0` for `d ≥ 1`, `p > -1`. -/
theorem bbmConst_pos {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : -1 < p) : 0 < bbmConst d p := by
  have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have := Real.Gamma_pos_of_pos (s := (d : ℝ) / 2) (by linarith)
  have := Real.Gamma_pos_of_pos (s := (p + 1) / 2) (by linarith)
  have := Real.Gamma_pos_of_pos (s := ((d : ℝ) + p) / 2) (by linarith)
  unfold bbmConst
  positivity

/-- `K_{1,p} = 1` for `p > -1`: on the line there is no constant. -/
theorem bbmConst_one_left {p : ℝ} (hp : -1 < p) : bbmConst 1 p = 1 := by
  have := Real.Gamma_pos_of_pos (s := ((1 : ℝ) + p) / 2) (by linarith)
  have : 0 < √Real.pi := by positivity
  rw [bbmConst, Nat.cast_one, Real.Gamma_one_half_eq, add_comm p 1]
  field_simp

/-- `K_{d,2} = 1/d`; for `d = 0` both sides are `0`. -/
theorem bbmConst_two (d : ℕ) : bbmConst d 2 = 1 / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have : (0 : ℝ) < d := by exact_mod_cast hd
  have := Real.Gamma_pos_of_pos (s := (d : ℝ) / 2) (by positivity)
  have h3 : Real.Gamma ((2 + 1) / 2) = √Real.pi / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have h4 : Real.Gamma (((d : ℝ) + 2) / 2) = d / 2 * Real.Gamma ((d : ℝ) / 2) := by
    rw [show ((d : ℝ) + 2) / 2 = d / 2 + 1 by ring, Real.Gamma_add_one (by positivity)]
  have h5 : √Real.pi ≠ 0 := by positivity
  rw [bbmConst, h3, h4]
  field_simp

/-- `K_{d,1} = Γ(d/2) / (√π Γ((d+1)/2))`. This is the constant `TauCeti.Probability.sphereAbsMean d`
of the mean of `|⟨v, ξ⟩|` on the sphere. -/
theorem bbmConst_one (d : ℕ) :
    bbmConst d 1 = Real.Gamma ((d : ℝ) / 2) / (√Real.pi * Real.Gamma (((d : ℝ) + 1) / 2)) := by
  rw [bbmConst, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one, mul_one, mul_comm]

/-- `K_{d,1} = ω_d / (π ω_{d-1})` for `d ≥ 1`, where `ω_k` is the area of the unit sphere `𝕊^k` of
`ℝ^{k+1}` (`sphereArea k`). -/
theorem bbmConst_one_eq_sphereArea_div {d : ℕ} (hd : 1 ≤ d) :
    bbmConst d 1 = sphereArea d / (Real.pi * sphereArea (d - 1)) := by
  have h1 : (((d - 1 : ℕ) : ℝ) + 1) / 2 = (d : ℝ) / 2 := by
    rw [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]
  have : (0 : ℝ) < d := by exact_mod_cast hd
  have := Real.Gamma_pos_of_pos (s := (d : ℝ) / 2) (by positivity)
  have := Real.Gamma_pos_of_pos (s := ((d : ℝ) + 1) / 2) (by positivity)
  have h2 : Real.pi ^ (((d : ℝ) + 1) / 2) = Real.pi ^ ((d : ℝ) / 2) * √Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos, add_div]
  have h3 : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  rw [bbmConst_one, sphereArea, sphereArea, h1, h2]
  field_simp
  nlinarith [h3]

/-- `K_{2,1} = 2/π`. -/
theorem bbmConst_two_one : bbmConst 2 1 = 2 / Real.pi := by
  have h : Real.Gamma ((2 + 1) / 2) = √Real.pi / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have h5 : √Real.pi ≠ 0 := by positivity
  rw [bbmConst_one, Nat.cast_ofNat, h, show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one]
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le]

/-- The Gaussian moment `∫ |h₀|^p e^{-|h|²} dh` in coordinates. -/
private lemma integral_abs_rpow_mul_exp_neg_sq_norm (m : ℕ) {p : ℝ} (hp : -1 < p) :
    ∫ h : EuclideanSpace ℝ (Fin (m + 1)), |h 0| ^ p * Real.exp (-‖h‖ ^ 2) =
      Real.Gamma ((p + 1) / 2) * √Real.pi ^ m := by
  set φ : Fin (m + 1) → ℝ → ℝ :=
    Fin.cons (fun t ↦ |t| ^ p * Real.exp (-t ^ 2)) fun _ t ↦ Real.exp (-t ^ 2)
  have h0 : ∫ t : ℝ, |t| ^ p * Real.exp (-t ^ 2) = Real.Gamma ((p + 1) / 2) := by
    have h := integral_comp_abs (f := fun t : ℝ ↦ t ^ p * Real.exp (-t ^ (2 : ℝ)))
    simp only [Real.rpow_two, sq_abs] at h
    rw [h]
    have h' := integral_rpow_mul_exp_neg_rpow two_pos (q := p) hp
    simp only [Real.rpow_two] at h'
    rw [h']
    ring
  have h1 : ∫ t : ℝ, Real.exp (-t ^ 2) = √Real.pi := by
    simpa using integral_gaussian 1
  have hprod (x : Fin (m + 1) → ℝ) :
      |(WithLp.toLp 2 x) 0| ^ p * Real.exp (-‖WithLp.toLp 2 x‖ ^ 2) = ∏ i, φ i (x i) := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum,
      Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [φ, mul_assoc]
  rw [← (PiLp.volume_preserving_toLp (Fin (m + 1))).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  simp_rw [hprod]
  rw [integral_fintype_prod_volume_eq_prod, Fin.prod_univ_succ]
  simp [φ, h0, h1]

/-- The Gaussian moment `∫ |h|^p e^{-|h|²} dh`. -/
private lemma integral_norm_rpow_mul_exp_neg_sq_norm [Nontrivial E] {p : ℝ} (hp : -1 < p) :
    ∫ h : E, ‖h‖ ^ p * Real.exp (-‖h‖ ^ 2) =
      √Real.pi ^ Module.finrank ℝ E *
        Real.Gamma (((Module.finrank ℝ E : ℝ) + p) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  have hn : 0 < Module.finrank ℝ E := Module.finrank_pos
  have : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  have hrad : ∫ y in Ioi (0 : ℝ),
      y ^ (Module.finrank ℝ E - 1) • (y ^ p * Real.exp (-y ^ 2)) =
        1 / 2 * Real.Gamma (((Module.finrank ℝ E : ℝ) + p) / 2) := by
    have h := integral_rpow_mul_exp_neg_rpow two_pos
      (q := (Module.finrank ℝ E : ℝ) - 1 + p) (by
        have : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
        linarith)
    rw [show (Module.finrank ℝ E : ℝ) - 1 + p + 1 = Module.finrank ℝ E + p by ring] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    simp only [smul_eq_mul, Real.rpow_two]
    rw [Real.rpow_add hy, ← Nat.cast_pred hn, Real.rpow_natCast, mul_assoc]
  rw [integral_fun_norm_addHaar volume (fun r : ℝ ↦ r ^ p * Real.exp (-r ^ 2)), hrad,
    Measure.real, InnerProductSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by
      have := Real.Gamma_pos_of_pos (s := (Module.finrank ℝ E : ℝ) / 2 + 1) (by positivity)
      positivity), Real.Gamma_add_one (by positivity), nsmul_eq_mul, smul_eq_mul]
  have := Real.Gamma_pos_of_pos (s := (Module.finrank ℝ E : ℝ) / 2) (by positivity)
  field_simp

/-- The Gaussian moment `∫ |⟨u, h⟩|^p e^{-|h|²} dh` for a unit vector `u`. -/
private lemma integral_abs_inner_rpow_mul_exp_neg_sq_norm {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) {p : ℝ} (hp : -1 < p) {u : E} (hu : ‖u‖ = 1) :
    ∫ h : E, |⟪u, h⟫_ℝ| ^ p * Real.exp (-‖h‖ ^ 2) =
      Real.Gamma ((p + 1) / 2) * √Real.pi ^ m := by
  have hon : Orthonormal ℝ (({0} : Set (Fin (m + 1))).domRestrict fun _ ↦ u) :=
    ⟨fun _ ↦ hu, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp [hm])
  have hb0 : b 0 = u := hb 0 rfl
  -- the integral over `E`, in the coordinates of `b`
  rw [← integral_abs_rpow_mul_exp_neg_sq_norm m hp,
    ← b.measurePreserving_repr_symm.integral_comp
      b.repr.symm.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [LinearIsometryEquiv.norm_map, ← hb0, ← b.repr_apply_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- In polar coordinates, the direction of `h` can replace `h` in the Gaussian moment of
`|⟨u, h⟩|^p`, with the weight `|h|^p`. -/
private lemma lintegral_ofReal_rpow_mul_eNorm_inner_direction {p : ℝ} {u : E} (hu : ‖u‖ = 1)
    (hint : Integrable fun h : E ↦ |⟪u, h⟫_ℝ| ^ p * Real.exp (-‖h‖ ^ 2)) :
    ∫⁻ h : E, ENNReal.ofReal (‖h‖ ^ p * Real.exp (-‖h‖ ^ 2)) * ‖⟪u, ‖h‖⁻¹ • h⟫_ℝ‖ₑ ^ p =
      ENNReal.ofReal (∫ h : E, |⟪u, h⟫_ℝ| ^ p * Real.exp (-‖h‖ ^ 2)) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun h ↦ by positivity)]
  refine lintegral_congr_ae ?_
  -- for `p < 0` the points orthogonal to `u` have to be left out
  have hnull : ∀ᵐ h : E, ⟪u, h⟫_ℝ ≠ 0 := by
    have h := Measure.addHaar_submodule volume (LinearMap.ker (innerSL ℝ u : E →ₗ[ℝ] ℝ))
      fun h ↦ by
        simpa [hu] using (h ▸ Submodule.mem_top : u ∈ LinearMap.ker (innerSL ℝ u).toLinearMap)
    exact compl_mem_ae_iff.2 (by simpa using h)
  filter_upwards [hnull] with h hi
  have hh : h ≠ 0 := fun h0 ↦ hi (by rw [h0, inner_zero_right])
  have hh' : 0 < ‖h‖ := norm_pos_iff.2 hh
  have hi' : 0 < |⟪u, ‖h‖⁻¹ • h⟫_ℝ| := by
    rw [inner_smul_right]
    exact abs_pos.2 (mul_ne_zero (inv_ne_zero hh'.ne') hi)
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_pos hi',
    ← ENNReal.ofReal_mul (by positivity), inner_smul_right, abs_mul, abs_inv, abs_norm,
    Real.mul_rpow (by positivity) (abs_nonneg _), Real.inv_rpow hh'.le]
  congr 1
  have := (Real.rpow_pos_of_pos hh' p).ne'
  field_simp

/-- The mean of `|⟨u, ξ⟩|^p` for a unit vector `u`, computed with a Gaussian. -/
private lemma lintegral_eNorm_inner_rpow_unit [Nontrivial E] {p : ℝ} (hp : -1 < p) {u : E}
    (hu : ‖u‖ = 1) :
    ∫⁻ ξ : Metric.sphere (0 : E) 1, ‖⟪u, (ξ : E)⟫_ℝ‖ₑ ^ p ∂uniformSphereMeasure E =
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) := by
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank ℝ E = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  have hcoord := integral_abs_inner_rpow_mul_exp_neg_sq_norm hm hp hu
  have hint1 : Integrable fun h : E ↦ |⟪u, h⟫_ℝ| ^ p * Real.exp (-‖h‖ ^ 2) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hcoord]
    have := Real.Gamma_pos_of_pos (s := (p + 1) / 2) (by linarith)
    positivity
  have hn' : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have := Real.Gamma_pos_of_pos (s := (Module.finrank ℝ E : ℝ) / 2) (by positivity)
  have := Real.Gamma_pos_of_pos (s := ((Module.finrank ℝ E : ℝ) + p) / 2) (by linarith)
  have hint2 : Integrable fun h : E ↦ ‖h‖ ^ p * Real.exp (-‖h‖ ^ 2) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_norm_rpow_mul_exp_neg_sq_norm hp]
    positivity
  set g : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r ^ p * Real.exp (-r ^ 2))
  have hpol := lintegral_comp_norm_mul_comp_direction (E := E) (g := g) (by fun_prop)
    (F := fun x ↦ ‖⟪u, x⟫_ℝ‖ₑ ^ p) (by fun_prop)
  have hl : ∫⁻ h : E, g ‖h‖ * ‖⟪u, ‖h‖⁻¹ • h⟫_ℝ‖ₑ ^ p =
      ENNReal.ofReal (∫ h : E, |⟪u, h⟫_ℝ| ^ p * Real.exp (-‖h‖ ^ 2)) :=
    lintegral_ofReal_rpow_mul_eNorm_inner_direction hu hint1
  have hr : ∫⁻ h : E, g ‖h‖ = ENNReal.ofReal (∫ h : E, ‖h‖ ^ p * Real.exp (-‖h‖ ^ 2)) :=
    (ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun h ↦ by positivity)).symm
  rw [hl, hr, hcoord, integral_norm_rpow_mul_exp_neg_sq_norm hp] at hpol
  have hconst : Real.Gamma ((p + 1) / 2) * √Real.pi ^ m =
      (√Real.pi ^ Module.finrank ℝ E *
        Real.Gamma (((Module.finrank ℝ E : ℝ) + p) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) * bbmConst (Module.finrank ℝ E) p := by
    have : √Real.pi ≠ 0 := by positivity
    rw [bbmConst, show √Real.pi ^ Module.finrank ℝ E = √Real.pi ^ m * √Real.pi by
      rw [hm, pow_succ]]
    field_simp
  rw [hconst, ENNReal.ofReal_mul (by positivity)] at hpol
  exact ((ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top).1 hpol).symm

/-- `∫ |⟨v, ξ⟩|^p dσ(ξ) = K_{d,p} |v|^p` over the unit sphere of a space of dimension `d`, with the
normalized surface measure, for `p > -1`. In dimension `0` the sphere is empty and both sides are
`0`; in the other dimensions both sides are `∞` for `p < 0` and `v = 0`. -/
theorem lintegral_eNorm_inner_rpow {p : ℝ} (hp : -1 < p) (v : E) :
    ∫⁻ ξ : Metric.sphere (0 : E) 1, ‖⟪v, (ξ : E)⟫_ℝ‖ₑ ^ p ∂uniformSphereMeasure E =
      ENNReal.ofReal (bbmConst (Module.finrank ℝ E) p) * ‖v‖ₑ ^ p := by
  rcases subsingleton_or_nontrivial E with _ | _
  · have : IsEmpty (Metric.sphere (0 : E) 1) :=
      ⟨fun x ↦ by have := x.property; simp [Subsingleton.elim (x : E) 0] at this⟩
    simp [Module.finrank_zero_of_subsingleton]
  have hK := bbmConst_pos (Module.finrank_pos (R := ℝ) (M := E)) hp
  rcases eq_or_ne v 0 with rfl | hv
  · rcases lt_trichotomy p 0 with h0 | rfl | h0
    · simp [ENNReal.zero_rpow_of_neg h0, ENNReal.mul_top (ENNReal.ofReal_pos.2 hK).ne']
    · have := Real.Gamma_pos_of_pos (s := (Module.finrank ℝ E : ℝ) / 2)
        (by have : 0 < Module.finrank ℝ E := Module.finrank_pos
            positivity)
      have h1 : bbmConst (Module.finrank ℝ E) 0 = 1 := by
        rw [bbmConst, add_zero, zero_add, Real.Gamma_one_half_eq]
        field_simp
      simp [h1]
    · simp [ENNReal.zero_rpow_of_pos h0]
  set u := ‖v‖⁻¹ • v with huv
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hv
  have hvu : v = ‖v‖ • u := by
    rw [huv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
  have h (ξ : Metric.sphere (0 : E) 1) :
      ‖⟪v, (ξ : E)⟫_ℝ‖ₑ ^ p = ‖v‖ₑ ^ p * ‖⟪u, (ξ : E)⟫_ℝ‖ₑ ^ p := by
    conv_lhs => rw [hvu, real_inner_smul_left]
    rw [eNorm_mul, eNorm_norm, ENNReal.mul_rpow_of_ne_top (by simp) (by simp)]
  simp_rw [h]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_eNorm_inner_rpow_unit hp hu, mul_comm]

end AnalysisToolkit
