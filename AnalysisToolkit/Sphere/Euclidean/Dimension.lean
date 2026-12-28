/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Euclidean.Harmonics
import TauCeti.Analysis.MvPolynomial.Sphere

/-!
# The dimension of the space of polynomials on the sphere

`spherePolys d L` is finite dimensional, and its dimension `spherePolysDim d L` is
`(d + 2 L) / d * choose (d + L - 1) L`, comparable to `(L + 1) ^ d`, for `d ≥ 1`.

The space is the sum of the spaces of spherical harmonics of degree at most `L`, which are
orthogonal in `L²` of the sphere and whose dimensions are known in Tau Ceti.

## Main results

* `finrank_sphericalHarmonics`, `finrank_sphericalHarmonics_eq_choose`,
  `finrank_sphericalHarmonics_eq_choose_sub`, `integral_mul_star_eq_zero_of_mem_sphericalHarmonics`.
* `spherePolysDim_eq_sum`, `spherePolysDim_eq`, `exists_spherePolysDim_bounds`.
* `tendsto_spherePolysDim_div_pow`: `spherePolysDim d L / L ^ d → 2 / d!`;
  `tendsto_spherePolysDim_div`: the ratio of the dimensions for `m(L) / L → t`.

**Provenance.** `HarmonicEnsemble/Sphere/Dimension.lean` of MR3550366 (same author, Apache-2.0).
-/

public section

open MeasureTheory Set Filter Module
open scoped Topology

namespace AnalysisToolkit

variable {d : ℕ}

/-- `spherePolys d L` is finite dimensional. -/
instance finiteDimensional_spherePolys (d L : ℕ) : FiniteDimensional ℂ (spherePolys d L) := by
  unfold spherePolys
  infer_instance

/-- `spherePolysDim d L > 0`: the constants belong to `spherePolys d L`. -/
theorem spherePolysDim_pos (d L : ℕ) : 0 < spherePolysDim d L := by
  refine Submodule.one_le_finrank_iff.2 fun h ↦ ?_
  have h1 := h ▸ one_mem_spherePolys (d := d) L
  obtain ⟨u⟩ : Nonempty (Sph d) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  exact one_ne_zero (congrArg (fun Q : C(Sph d, ℂ) ↦ Q u) ((Submodule.mem_bot ℂ).1 h1))

/-- `spherePolysDim d L` is nondecreasing in `L`. -/
theorem spherePolysDim_mono (d : ℕ) : Monotone (spherePolysDim d) :=
  fun _ _ h ↦ Submodule.finrank_mono (spherePolys_mono h)

/-- `spherePolysDim d 0 = 1`. -/
theorem spherePolysDim_zero (d : ℕ) : spherePolysDim d 0 = 1 := by
  have h : spherePolys d 0 = Submodule.span ℂ {(1 : C(Sph d, ℂ))} := by
    ext Q
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hQ
      obtain ⟨c, hc⟩ := exists_eq_const_of_mem_spherePolys_zero hQ
      exact ⟨c, by ext u; simp [hc u]⟩
    · rintro ⟨c, rfl⟩
      exact Submodule.smul_mem _ c (one_mem_spherePolys 0)
  have h1 : (1 : C(Sph d, ℂ)) ≠ 0 := by
    intro h0
    obtain ⟨u⟩ : Nonempty (Sph d) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    simpa using congrArg (fun Q : C(Sph d, ℂ) ↦ Q u) h0
  rw [spherePolysDim, h, finrank_span_singleton h1]

/-- The dimension of `sphericalHarmonics d l` is that of the space of harmonic homogeneous
polynomials of degree `l` in `d + 1` variables: the restriction to the sphere is injective on them.
-/
theorem finrank_sphericalHarmonics (d l : ℕ) : finrank ℂ (sphericalHarmonics d l) =
    finrank ℂ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℂ l) := by
  rw [sphericalHarmonics_eq_range, MvPolynomial.finrank_range_harmonicSphereRestriction]

/-- `sphericalHarmonics d l ≤ spherePolys d l`. -/
theorem sphericalHarmonics_le_spherePolys (d l : ℕ) : sphericalHarmonics d l ≤ spherePolys d l := by
  rw [spherePolys_eq_iSup]
  exact le_iSup₂_of_le (f := fun j (_ : j ≤ l) ↦ sphericalHarmonics d j) l le_rfl le_rfl

/-- `sphericalHarmonics d l` is finite-dimensional. -/
instance finiteDimensional_sphericalHarmonics (d l : ℕ) :
    FiniteDimensional ℂ (sphericalHarmonics d l) :=
  Submodule.finiteDimensional_of_le (sphericalHarmonics_le_spherePolys d l)

/-- `sphericalHarmonics d l` is stable under complex conjugation. -/
theorem star_mem_sphericalHarmonics {l : ℕ} {Q : C(Sph d, ℂ)} (hQ : Q ∈ sphericalHarmonics d l) :
    star Q ∈ sphericalHarmonics d l := by
  rw [sphericalHarmonics_eq_map] at hQ ⊢
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 hQ
  refine Submodule.mem_map.2
    ⟨MvPolynomial.map (starRingEnd ℂ) q, ?_, restrictSphere_map_conj q⟩
  obtain ⟨hom, hlap⟩ := MvPolynomial.mem_harmonicSubmodule_iff.1 hq
  refine MvPolynomial.mem_harmonicSubmodule_iff.2 ⟨hom.map _, ?_⟩
  rw [MvPolynomial.laplacian_apply] at hlap ⊢
  simp only [MvPolynomial.pderiv_map, ← map_sum, hlap, map_zero]

/-- Spherical harmonics of different degrees are orthogonal in `L²` of the sphere, `d ≥ 1`. -/
theorem integral_mul_star_eq_zero_of_mem_sphericalHarmonics (hd : 1 ≤ d) {l m : ℕ} (hlm : l ≠ m)
    {P Q : C(Sph d, ℂ)} (hP : P ∈ sphericalHarmonics d l) (hQ : Q ∈ sphericalHarmonics d m) :
    ∫ u, P u * star (Q u) ∂(sphereMeasure d) = 0 := by
  have hQ' := star_mem_sphericalHarmonics hQ
  rw [sphericalHarmonics_eq_map] at hP hQ'
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hP
  obtain ⟨q, hq, hq2⟩ := Submodule.mem_map.1 hQ'
  rw [← integral_restrictSphere_mul_eq_zero hd hlm hp hq]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  have h : restrictSphere d q u = star (Q u) := congr($hq2 u)
  simp [map_mul, h]

/-- The spherical harmonics of degree `L + 1` are orthogonal to `spherePolys d L`. -/
private theorem spherePolys_inf_sphericalHarmonics (hd : 1 ≤ d) (L : ℕ) :
    spherePolys d L ⊓ sphericalHarmonics d (L + 1) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun Q hQ ↦ ?_
  obtain ⟨hQ1, hQ2⟩ := Submodule.mem_inf.1 hQ
  let φ : C(Sph d, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun P ↦ ∫ u, (P * star Q) u ∂(sphereMeasure d)
      map_add' := fun P R ↦ by
        rw [add_mul]
        exact integral_add (Continuous.integrable_of_compactSpace (map_continuous _))
          (Continuous.integrable_of_compactSpace (map_continuous _))
      map_smul' := fun c P ↦ by
        rw [smul_mul_assoc]
        exact integral_smul c _ }
  have hle : spherePolys d L ≤ LinearMap.ker φ := by
    rw [spherePolys_eq_iSup]
    refine iSup₂_le fun l hl P hP ↦ ?_
    have hR := star_mem_sphericalHarmonics hQ2
    rw [sphericalHarmonics_eq_map] at hP hR
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hP
    obtain ⟨r, hr, hrQ⟩ := Submodule.mem_map.1 hR
    have h := integral_restrictSphere_mul_eq_zero hd (show l ≠ L + 1 by omega) hp hr
    rw [map_mul] at h
    simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show star Q = restrictSphere d r from hrQ.symm]
    exact h
  have h0 : ∫ u, (Q * star Q) u ∂(sphereMeasure d) = 0 := hle hQ1
  have h1 : ∫ u, ‖Q u‖ ^ 2 ∂(sphereMeasure d) = 0 := by
    have : ∀ u, (Q * star Q) u = ((‖Q u‖ ^ 2 : ℝ) : ℂ) := fun u ↦ by
      push_cast
      exact Complex.mul_conj' (Q u)
    simp only [this] at h0
    exact Complex.ofReal_eq_zero.1 (integral_ofReal.symm.trans h0)
  have h2 : (fun u ↦ ‖Q u‖ ^ 2) =ᵐ[sphereMeasure d] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun u ↦ sq_nonneg _)
      (Continuous.integrable_of_compactSpace ((map_continuous Q).norm.pow 2))).1 h1
  have h3 : (fun u ↦ ‖Q u‖ ^ 2) = 0 :=
    (((map_continuous Q).norm.pow 2).ae_eq_iff_eq (sphereMeasure d) continuous_const).1 h2
  exact ContinuousMap.ext fun u ↦ by simpa using congrFun h3 u

/-- For `d ≥ 1`, `spherePolysDim d L` is the sum of the dimensions of the spaces of spherical
harmonics of degree at most `L`. -/
theorem spherePolysDim_eq_sum (hd : 1 ≤ d) (L : ℕ) :
    spherePolysDim d L = ∑ l ∈ Finset.range (L + 1), finrank ℂ (sphericalHarmonics d l) := by
  induction L with
  | zero =>
    have h : spherePolys d 0 = sphericalHarmonics d 0 := by
      rw [spherePolys_eq_iSup]
      simp
    rw [Finset.sum_range_one, spherePolysDim, h]
  | succ L ih =>
    have h : spherePolys d (L + 1) = spherePolys d L ⊔ sphericalHarmonics d (L + 1) := by
      rw [spherePolys_eq_iSup, spherePolys_eq_iSup, Nat.iSup_le_succ]
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (spherePolys d L) (sphericalHarmonics d (L
      + 1))
    rw [spherePolys_inf_sphericalHarmonics hd, finrank_bot, add_zero, ← h] at h2
    rw [Finset.sum_range_succ, ← ih, spherePolysDim, h2, spherePolysDim]

/-- `spherePolysDim d L = (d + 2L)/d · C(d + L - 1, L)`, for `d ≥ 1`. -/
theorem spherePolysDim_eq (hd : 1 ≤ d) (L : ℕ) :
    (spherePolysDim d L : ℝ) = (d + 2 * L) / d * ((d + L - 1).choose L : ℝ) := by
  have h := MvPolynomial.finrank_harmonicSubmodule_succ (K := ℂ) (m := d + 1) (by omega) L
  have h2 := MvPolynomial.finrank_harmonicSubmodule_mul (σ := Fin (d + 1 + 1)) (K := ℂ)
    (by rw [Fintype.card_fin]; omega) L
  rw [h] at h2
  have h3 : spherePolysDim d L = ∑ k ∈ Finset.range (L + 1),
      finrank ℂ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℂ k) := by
    rw [spherePolysDim_eq_sum hd]
    exact Finset.sum_congr rfl fun k _ ↦ finrank_sphericalHarmonics d k
  rw [← h3, Fintype.card_fin] at h2
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have e1 : e + 1 + 1 + 1 - 2 = e + 1 := by omega
  have e2 : L + (e + 1 + 1 + 1) - 3 = e + L := by omega
  have e3 : 2 * L + (e + 1 + 1 + 1) - 2 = 2 * L + (e + 1) := by omega
  have e4 : e + 1 + L - 1 = e + L := by omega
  rw [e1, e2, e3] at h2
  rw [e4]
  have h4 := Nat.add_choose_mul_factorial_mul_factorial e L
  have h5 : (e + L).choose L = (e + L).choose e := by
    rw [Nat.choose_symm_add]
  have h2' : (spherePolysDim (e + 1) L : ℝ) * ((e + 1).factorial * L.factorial) =
      (2 * L + (e + 1)) * (e + L).factorial := by exact_mod_cast h2
  have h4' : ((e + L).choose e : ℝ) * e.factorial * L.factorial = (e + L).factorial := by
    rw [← h5]; exact_mod_cast h4
  rw [← h5] at h4'
  rw [← h4', Nat.factorial_succ] at h2'
  push_cast at h2' ⊢
  field_simp
  have : (e.factorial * L.factorial : ℝ) ≠ 0 := by positivity
  apply mul_right_cancel₀ this
  linear_combination h2'

/-- `spherePolysDim d L` as a product, for `d = e + 1`. -/
private theorem spherePolysDim_succ_eq (e L : ℕ) : (spherePolysDim (e + 1) L : ℝ) =
    (e + 1 + 2 * L) / (e + 1) * ((∏ i ∈ Finset.range e, ((L : ℝ) + 1 + i)) / e.factorial) := by
  rw [spherePolysDim_eq (Nat.le_add_left 1 e)]
  have h : (L + 1).ascFactorial e = e.factorial * (e + L).choose L := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose, add_comm L e, Nat.choose_symm_add]
  rw [Nat.ascFactorial_eq_prod_range] at h
  have h' : ∏ i ∈ Finset.range e, ((L : ℝ) + 1 + i) = e.factorial * (e + L).choose L := by
    exact_mod_cast h
  rw [h', show e + 1 + L - 1 = e + L by omega, mul_div_cancel_left₀ _ (by positivity)]
  push_cast
  ring

/-- `spherePolysDim d L` is comparable to `(L + 1)^d`, for `d ≥ 1`. -/
theorem exists_spherePolysDim_bounds (hd : 1 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℕ,
    c * ((L : ℝ) + 1) ^ d ≤ spherePolysDim d L ∧ (spherePolysDim d L : ℝ) ≤ C * ((L :
      ℝ) + 1) ^ d := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  refine ⟨1 / ((e + 1) * e.factorial), 3 * (e + 1) ^ e / e.factorial, by positivity,
    by positivity, fun L ↦ ?_⟩
  rw [spherePolysDim_succ_eq]
  have hlo : ((L : ℝ) + 1) ^ e ≤ ∏ i ∈ Finset.range e, ((L : ℝ) + 1 + i) := by
    have : ∏ _i ∈ Finset.range e, ((L : ℝ) + 1) ≤ ∏ i ∈ Finset.range e, ((L : ℝ) + 1 + i) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        fun i _ ↦ le_add_of_nonneg_right (Nat.cast_nonneg i)
    simpa using this
  have hhi : ∏ i ∈ Finset.range e, ((L : ℝ) + 1 + i) ≤ (e + 1) ^ e * ((L : ℝ) + 1) ^ e := by
    have : ∏ i ∈ Finset.range e, ((L : ℝ) + 1 + i) ≤
        ∏ _i ∈ Finset.range e, ((e : ℝ) + 1) * ((L : ℝ) + 1) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ by
        have : (i : ℝ) ≤ e := by exact_mod_cast (Finset.mem_range.1 hi).le
        have : (0 : ℝ) ≤ e * L := by positivity
        linarith
    simpa [mul_pow] using this
  have h1 : ((L : ℝ) + 1) / (e + 1) ≤ (e + 1 + 2 * L) / (e + 1) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : (0 : ℝ) ≤ e := by positivity
    have : (0 : ℝ) ≤ L := by positivity
    linarith
  have h2 : ((e : ℝ) + 1 + 2 * L) / (e + 1) ≤ 3 * ((L : ℝ) + 1) := by
    rw [div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ e * L := by positivity
    have : (0 : ℝ) ≤ e := by positivity
    have : (0 : ℝ) ≤ L := by positivity
    linarith
  constructor
  · calc 1 / ((e + 1) * (e.factorial : ℝ)) * ((L : ℝ) + 1) ^ (e + 1)
        = ((L : ℝ) + 1) / (e + 1) * (((L : ℝ) + 1) ^ e / e.factorial) := by
          rw [pow_succ]; field_simp
      _ ≤ _ := by gcongr
  · calc (e + 1 + 2 * (L : ℝ)) / (e + 1) *
          ((∏ i ∈ Finset.range e, ((L : ℝ) + 1 + i)) / e.factorial)
        ≤ 3 * ((L : ℝ) + 1) * ((e + 1) ^ e * ((L : ℝ) + 1) ^ e / e.factorial) := by gcongr
      _ = _ := by rw [pow_succ]; ring

/-- `spherePolysDim d L / L^d → 2 / d!`, for `d ≥ 1`. -/
theorem tendsto_spherePolysDim_div_pow (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ ↦ (spherePolysDim d L : ℝ) / (L : ℝ) ^ d) atTop (𝓝 (2 / d.factorial)) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h0 : ∀ a : ℝ, Tendsto (fun L : ℕ ↦ a / (L : ℝ)) atTop (𝓝 0) :=
    fun a ↦ tendsto_const_div_atTop_nhds_zero_nat a
  have h1 : Tendsto (fun L : ℕ ↦ (((e : ℝ) + 1) / L + 2) / (e + 1)) atTop
      (𝓝 ((0 + 2) / (e + 1))) := ((h0 _).add_const 2).div_const _
  have h2 : Tendsto (fun L : ℕ ↦ ∏ i ∈ Finset.range e, (1 + (1 + (i : ℝ)) / L)) atTop
      (𝓝 (∏ _i ∈ Finset.range e, (1 + 0))) :=
    tendsto_finsetProd _ fun i _ ↦ (h0 _).const_add 1
  have h3 := h1.mul (h2.div_const (e.factorial : ℝ))
  have h4 : (0 + 2) / ((e : ℝ) + 1) * ((∏ _i ∈ Finset.range e, (1 + (0 : ℝ))) / e.factorial) =
      2 / (e + 1).factorial := by
    rw [Nat.factorial_succ]
    push_cast
    simp only [zero_add, add_zero, Finset.prod_const_one]
    field_simp
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with L hL
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL
  have hp : ∏ i ∈ Finset.range e, (1 + (1 + (i : ℝ)) / L) =
      (∏ i ∈ Finset.range e, ((L : ℝ) + 1 + i)) / (L : ℝ) ^ e := by
    have : (L : ℝ) ^ e = ∏ _i ∈ Finset.range e, (L : ℝ) := by simp
    rw [this, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    field_simp
    ring
  rw [spherePolysDim_succ_eq, hp, pow_succ]
  field_simp

/-- The case `t > 0` of `tendsto_spherePolysDim_div`. -/
private theorem tendsto_spherePolysDim_div_of_pos (hd : 1 ≤ d) {m : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (hm : Tendsto (fun L : ℕ ↦ (m L : ℝ) / L) atTop (𝓝 t)) :
    Tendsto (fun L : ℕ ↦ (spherePolysDim d (m L) : ℝ) / spherePolysDim d L) atTop (𝓝 (t ^ d)) := by
  have hmR : Tendsto (fun L : ℕ ↦ (m L : ℝ)) atTop atTop := by
    refine (hm.pos_mul_atTop ht tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with L hL
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hL)
  have hmN : Tendsto m atTop atTop := tendsto_natCast_atTop_iff.1 hmR
  have hc : (2 : ℝ) / d.factorial ≠ 0 := by positivity
  have hlim := tendsto_spherePolysDim_div_pow hd
  have h := ((hlim.comp hmN).mul (hm.pow d)).div hlim hc
  rw [mul_div_cancel_left₀ _ hc] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0, hmN.eventually_ne_atTop 0] with L hL hmL
  have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL
  have : (m L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hmL
  have hp : (spherePolysDim d L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (spherePolysDim_pos d L).ne'
  simp only [Function.comp_apply, Pi.div_apply, div_pow]
  field_simp

/-- If `m(L) / L → t`, then `spherePolysDim d (m L) / spherePolysDim d L → t ^ d`, for `d ≥ 1`. -/
theorem tendsto_spherePolysDim_div (hd : 1 ≤ d) {m : ℕ → ℕ} {t : ℝ}
    (hm : Tendsto (fun L : ℕ ↦ (m L : ℝ) / L) atTop (𝓝 t)) :
    Tendsto (fun L : ℕ ↦ (spherePolysDim d (m L) : ℝ) / spherePolysDim d L) atTop (𝓝 (t ^ d)) := by
  have ht : 0 ≤ t := ge_of_tendsto' hm fun _ ↦ by positivity
  rcases ht.eq_or_lt with rfl | ht
  swap
  · exact tendsto_spherePolysDim_div_of_pos hd ht hm
  obtain ⟨c, C, hc, hC, h⟩ := exists_spherePolysDim_bounds hd
  have h1 : Tendsto (fun L : ℕ ↦ C / c * ((m L : ℝ) / L + 1 / L) ^ d) atTop
      (𝓝 (C / c * (0 + 0) ^ d)) :=
    ((hm.add tendsto_one_div_atTop_nhds_zero_nat).pow d).const_mul _
  rw [add_zero, zero_pow (by omega), mul_zero] at h1
  rw [zero_pow (by omega)]
  refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with L hL
  rw [← add_div, div_pow, div_mul_div_comm]
  have := (h L).1
  refine div_le_div₀ (by positivity) (h (m L)).2 (by positivity) (le_trans ?_ this)
  gcongr
  linarith

/-- The dimension of the spherical harmonics of degree `l` on `𝕊^d`, with binomial coefficients. -/
theorem finrank_sphericalHarmonics_eq_choose_sub (d l : ℕ) :
    finrank ℂ (sphericalHarmonics d l) =
      (d + l).choose l - if 2 ≤ l then (d + l - 2).choose (l - 2) else 0 := by
  rw [finrank_sphericalHarmonics,
    MvPolynomial.finrank_harmonicSubmodule_eq_choose_sub (Fintype.card_fin _)]

/-- **The dimension of the spherical harmonics** of degree `l` on `𝕊^d`:
`(2l+d-1)/(l+d-1) binom(l+d-1, l)`. The hypothesis `2 ≤ d + l` excludes `d = 1`,
`l = 0` and `d = 0`, `l = 1`, where the denominator is `0`, and `d = l = 0`;
`finrank_sphericalHarmonics_eq_choose_sub` has no hypothesis. -/
theorem finrank_sphericalHarmonics_eq_choose (d l : ℕ) (h : 2 ≤ d + l) :
    (finrank ℂ (sphericalHarmonics d l) : ℝ) =
      (2 * l + d - 1) / (l + d - 1) * ((l + d - 1).choose l : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨e, rfl⟩ : ∃ e, l = e + 2 := ⟨l - 2, by omega⟩
    rw [finrank_sphericalHarmonics, MvPolynomial.finrank_harmonicSubmodule_eq_choose_sub
      (m := 0) (by simp)]
    simp
  cases l with
  | zero =>
    have h0 : finrank ℂ (sphericalHarmonics d 0) = 1 := by
      have := spherePolysDim_eq_sum hd 0
      rw [spherePolysDim_zero, Finset.sum_range_one] at this
      exact this.symm
    have : (d : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
      linarith
    simp [h0, this]
  | succ m =>
    have h1 := spherePolysDim_eq_sum hd (m + 1)
    rw [Finset.sum_range_succ, ← spherePolysDim_eq_sum hd m] at h1
    have h2 : (finrank ℂ (sphericalHarmonics d (m + 1)) : ℝ) =
        spherePolysDim d (m + 1) - spherePolysDim d m := by
      rw [h1]
      push_cast
      ring
    have e1 : d + (m + 1) - 1 = d + m := by omega
    have e2 : m + 1 + d - 1 = d + m := by omega
    have h3 := Nat.add_one_mul_choose_eq (d + m - 1) m
    rw [show d + m - 1 + 1 = d + m by omega] at h3
    have h4 : ((d + m).choose (m + 1) : ℝ) =
        (d + m) * (d + m - 1).choose m / (m + 1) := by
      rw [eq_div_iff (by positivity)]
      exact_mod_cast h3.symm
    rw [h2, spherePolysDim_eq hd, spherePolysDim_eq hd, e1, e2, h4]
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : (d : ℝ) ≠ 0 := by positivity
    have : (m : ℝ) + 1 + d - 1 ≠ 0 := by
      have : (0 : ℝ) < m + 1 + d - 1 := by linarith
      positivity
    push_cast
    field_simp
    ring

end AnalysisToolkit
