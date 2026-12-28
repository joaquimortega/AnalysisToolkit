/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Euclidean.Surface

/-!
# Thin annuli on the sphere

The surface measure of the annulus `sphericalCap u δ \ sphericalCap u ((1 - t) δ)` is a small
fraction of that of the cap, uniformly in `u` and `δ` (`exists_sphereMeasure_cap_diff_le`).

This follows from a bound of the surface measure of a set by the volume of its preimage under the
exponential map at `u`: that bound compares Hausdorff measures in dimension `d + 1`, which the
Lipschitz map `(t, w) ↦ t e(w)` increases at most by a constant.

**Provenance.** `FeketeSphere/Sphere/Annulus.lean` of MR2726443 (same author, Apache-2.0).
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise

namespace AnalysisToolkit

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- Coordinates of `z^⊥`: a linear isometry of `ℝ^d` onto the orthogonal complement of `z`. -/
private theorem exists_frame (z : Sph d) :
    ∃ ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] (𝔼 d), (∀ w, inner ℝ (z : 𝔼 d) (ι w) = (0 : ℝ)) ∧
      ∀ b : 𝔼 d, inner ℝ (z : 𝔼 d) b = (0 : ℝ) → ∃ w, ι w = b := by
  set K : Submodule ℝ (𝔼 d) := (ℝ ∙ (z : 𝔼 d))ᗮ
  have : Fact (Module.finrank ℝ (𝔼 d) = d + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hdim : Module.finrank ℝ K = d :=
    Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere z)
  set e := ((stdOrthonormalBasis ℝ K).reindex (finCongr hdim)).repr.symm
  refine ⟨K.subtypeₗᵢ.comp e.toLinearIsometry, fun w ↦ ?_, fun b hb ↦ ?_⟩
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (e w).property
  · have hbK : b ∈ K := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hb
    exact ⟨e.symm ⟨b, hbK⟩, by simp⟩

/-- The exponential map at `z`, read in the frame `ι`. -/
private noncomputable def expVec (z : Sph d) (ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] (𝔼 d))
    (w : EuclideanSpace ℝ (Fin d)) : 𝔼 d :=
  Real.cos ‖w‖ • (z : 𝔼 d) + Real.sinc ‖w‖ • ι w

private theorem sinc_mul_self (x : ℝ) : Real.sinc x * x = Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]

private theorem norm_expVec {z : Sph d} {ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] (𝔼 d)}
    (hι : ∀ w, inner ℝ (z : 𝔼 d) (ι w) = (0 : ℝ)) (w : EuclideanSpace ℝ (Fin d)) :
    ‖expVec z ι w‖ = 1 := by
  have hz : ‖(z : 𝔼 d)‖ = 1 := by simp
  have hsq : ‖expVec z ι w‖ ^ 2 = 1 := by
    rw [expVec, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hι, norm_smul,
      norm_smul, hz, ι.norm_map, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, ← mul_pow (Real.sinc _), sinc_mul_self]
    linear_combination Real.cos_sq_add_sin_sq ‖w‖
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hsq

private theorem abs_sinc_sub_mul_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    |Real.sinc a - Real.sinc b| * b ≤ 2 * (a - b) := by
  rcases hb.eq_or_lt with rfl | hb0
  · simpa using hab
  have ha : 0 < a := hb0.trans_le hab
  have hkey : (Real.sinc a - Real.sinc b) * b =
      (Real.sin a - Real.sin b) * (b / a) + Real.sin b / a * (b - a) := by
    rw [Real.sinc_of_ne_zero ha.ne', Real.sinc_of_ne_zero hb0.ne']
    field_simp
    ring
  have h1 : |(Real.sin a - Real.sin b) * (b / a)| ≤ (a - b) * 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ b / a)]
    exact mul_le_mul ((Real.abs_sin_sub_sin_le a b).trans_eq (abs_of_nonneg (by linarith)))
      ((div_le_one ha).2 hab) (by positivity) (by linarith)
  have h2 : |Real.sin b / a * (b - a)| ≤ 1 * (a - b) := by
    rw [abs_mul, abs_div, abs_of_pos ha, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ a - b)]
    exact mul_le_mul_of_nonneg_right
      ((div_le_one ha).2 (Real.abs_sin_le_abs.trans ((abs_of_nonneg hb).trans_le hab)))
      (by linarith)
  calc |Real.sinc a - Real.sinc b| * b = |(Real.sinc a - Real.sinc b) * b| := by
        rw [abs_mul, abs_of_nonneg hb]
    _ ≤ 2 * (a - b) := by
        rw [hkey]
        exact (abs_add_le _ _).trans (by linarith)

private theorem norm_expVec_sub_le {z : Sph d} {ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] (𝔼 d)}
    (w w' : EuclideanSpace ℝ (Fin d)) : ‖expVec z ι w - expVec z ι w'‖ ≤ 4 * ‖w - w'‖ := by
  wlog h : ‖w'‖ ≤ ‖w‖ generalizing w w'
  · rw [norm_sub_rev, norm_sub_rev w]
    exact this w' w (le_of_not_ge h)
  have hz : ‖(z : 𝔼 d)‖ = 1 := by simp
  have hab : ‖w‖ - ‖w'‖ ≤ ‖w - w'‖ := norm_sub_norm_le _ _
  have hsplit : expVec z ι w - expVec z ι w' = (Real.cos ‖w‖ - Real.cos ‖w'‖) • (z : 𝔼 d) +
      (Real.sinc ‖w‖ • ι (w - w') + (Real.sinc ‖w‖ - Real.sinc ‖w'‖) • ι w') := by
    simp only [expVec, map_sub]
    module
  have h1 : ‖(Real.cos ‖w‖ - Real.cos ‖w'‖) • (z : 𝔼 d)‖ ≤ ‖w - w'‖ := by
    rw [norm_smul, hz, mul_one, Real.norm_eq_abs]
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rwa [abs_of_nonneg (by linarith)]
  have h2 : ‖Real.sinc ‖w‖ • ι (w - w')‖ ≤ ‖w - w'‖ := by
    rw [norm_smul, ι.norm_map, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sinc_le_one _)
  have h3 : ‖(Real.sinc ‖w‖ - Real.sinc ‖w'‖) • ι w'‖ ≤ 2 * ‖w - w'‖ := by
    rw [norm_smul, ι.norm_map, Real.norm_eq_abs]
    exact (abs_sinc_sub_mul_le (norm_nonneg _) h).trans (by linarith)
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have := (norm_add_le (Real.sinc ‖w‖ • ι (w - w'))
    ((Real.sinc ‖w‖ - Real.sinc ‖w'‖) • ι w')).trans (add_le_add h2 h3)
  linarith

/-- The exponential map at `z` with values in the sphere. -/
private noncomputable def expSph (z : Sph d) (ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] (𝔼 d))
    (hι : ∀ w, inner ℝ (z : 𝔼 d) (ι w) = (0 : ℝ)) (w : EuclideanSpace ℝ (Fin d)) : Sph d :=
  ⟨expVec z ι w, by simpa using norm_expVec hι w⟩

private theorem geoDist_expSph {z : Sph d} {ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] (𝔼 d)}
    (hι : ∀ w, inner ℝ (z : 𝔼 d) (ι w) = (0 : ℝ)) {w : EuclideanSpace ℝ (Fin d)}
    (hw : ‖w‖ ≤ Real.pi) : geoDist z (expSph z ι hι w) = ‖w‖ := by
  have hz : ‖(z : 𝔼 d)‖ = 1 := by simp
  have : inner ℝ (z : 𝔼 d) (expVec z ι w) = Real.cos ‖w‖ := by
    rw [expVec, inner_add_right, real_inner_smul_right, real_inner_smul_right, hι,
      real_inner_self_eq_norm_sq, hz]
    ring
  rw [geoDist, expSph, this, Real.arccos_cos (norm_nonneg _) hw]

/-- Lipschitz maps from `ℝ × ℝ^d` to `ℝ^{d+1}` increase the volume at most by a constant. -/
private theorem exists_volume_image_le (d : ℕ) (K : ℝ≥0) : ∃ C : ℝ≥0,
    ∀ (F : ℝ × EuclideanSpace ℝ (Fin d) → 𝔼 d) (S : Set (ℝ × EuclideanSpace ℝ (Fin d))),
      LipschitzOnWith K F S → volume (F '' S) ≤ C * volume S := by
  set n : ℕ := d + 1 with hn
  have hn1 : Module.finrank ℝ (𝔼 d) = n := finrank_euclideanSpace_fin
  have hn2 : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) = n := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, hn, add_comm]
  have h1 : (μH[(n : ℝ)] : Measure (𝔼 d)).IsAddHaarMeasure := by
    rw [← hn1]
    infer_instance
  have h2 : (μH[(n : ℝ)] : Measure (ℝ × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := by
    rw [← hn2]
    infer_instance
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  set a := Measure.addHaarScalarFactor (μH[(n : ℝ)] : Measure (𝔼 d)) volume
  set b := Measure.addHaarScalarFactor
    (μH[(n : ℝ)] : Measure (ℝ × EuclideanSpace ℝ (Fin d))) volume
  have ha : (μH[(n : ℝ)] : Measure (𝔼 d)) = a • volume :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hb : (μH[(n : ℝ)] : Measure (ℝ × EuclideanSpace ℝ (Fin d))) = b • volume :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have ha0 : a ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  refine ⟨a⁻¹ * K ^ n * b, fun F S hF ↦ ?_⟩
  have h := hF.hausdorffMeasure_image_le (d := (n : ℝ)) (Nat.cast_nonneg n)
  rw [ha, hb, ENNReal.rpow_natCast] at h
  simp only [_root_.smul_apply, ENNReal.smul_def, smul_eq_mul] at h
  calc volume (F '' S) = (a⁻¹ : ℝ≥0) * ((a : ℝ≥0∞) * volume (F '' S)) := by
        rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ ha0, ENNReal.coe_one, one_mul]
    _ ≤ (a⁻¹ : ℝ≥0) * ((K : ℝ≥0∞) ^ n * (b * volume S)) := by gcongr
    _ = (a⁻¹ * K ^ n * b : ℝ≥0) * volume S := by
        rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_pow]
        simp only [mul_assoc]

/-- The measure of a set of the sphere is at most a constant times the measure of its preimage
under the exponential map. -/
private theorem exists_sphereMeasure_le_volume_preimage (hd : 1 ≤ d) : ∃ C : ℝ≥0,
    ∀ (z : Sph d) (ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] (𝔼 d))
      (hι : ∀ w, inner ℝ (z : 𝔼 d) (ι w) = (0 : ℝ)),
      (∀ b : 𝔼 d, inner ℝ (z : 𝔼 d) b = (0 : ℝ) → ∃ w, ι w = b) →
      ∀ (δ : ℝ) (A : Set (Sph d)), MeasurableSet A → (∀ v ∈ A, geoDist z v ≤ δ) →
        sphereMeasure d A ≤ C * volume (expSph z ι hι ⁻¹' A ∩ closedBall 0 δ) := by
  obtain ⟨C, hC⟩ := exists_volume_image_le d 5
  refine ⟨(d + 1 : ℕ) * C, fun z ι hι hsurj δ A hA hAδ ↦ ?_⟩
  set G := expSph z ι hι ⁻¹' A ∩ closedBall 0 δ
  set F : ℝ × EuclideanSpace ℝ (Fin d) → 𝔼 d := fun p ↦ p.1 • expVec z ι p.2 with hF
  have hlip : LipschitzOnWith 5 F (Ioo (0 : ℝ) 1 ×ˢ G) := by
    refine LipschitzOnWith.of_dist_le_mul fun p _ q hq ↦ ?_
    have hsplit : F p - F q =
        (p.1 - q.1) • expVec z ι p.2 + q.1 • (expVec z ι p.2 - expVec z ι q.2) := by
      simp only [hF]
      module
    have h1 : |p.1 - q.1| ≤ dist p q := le_max_left (dist p.1 q.1) (dist p.2 q.2)
    have h2 : ‖p.2 - q.2‖ ≤ dist p q := by
      rw [← dist_eq_norm]
      exact le_max_right (dist p.1 q.1) (dist p.2 q.2)
    have h3 : ‖q.1 • (expVec z ι p.2 - expVec z ι q.2)‖ ≤ 4 * ‖p.2 - q.2‖ := by
      rw [norm_smul, Real.norm_of_nonneg hq.1.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hq.1.2.le).trans (norm_expVec_sub_le _ _)
    rw [dist_eq_norm, hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_expVec hι, mul_one, Real.norm_eq_abs, NNReal.coe_ofNat]
    linarith
  have hsub : Ioo (0 : ℝ) 1 • (Subtype.val '' A) ⊆ F '' (Ioo (0 : ℝ) 1 ×ˢ G) := by
    rintro _ ⟨t, ht, _, ⟨v, hv, rfl⟩, rfl⟩
    have hrank : 1 < Module.rank ℝ (𝔼 d) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast Nat.succ_lt_succ hd
    obtain ⟨b, hb, hvb⟩ := exists_orthonormal_geodesic hrank z v
    obtain ⟨β, hβ⟩ := hsurj b (by simpa using hb.2 (show (0 : Fin 2) ≠ 1 by decide))
    have hβ1 : ‖β‖ = 1 := by
      rw [← ι.norm_map, hβ]
      simpa using hb.1 1
    set θ := geoDist z v
    have hθ0 : 0 ≤ θ := geoDist_nonneg _ _
    have hnorm : ‖θ • β‖ = θ := by rw [norm_smul, hβ1, mul_one, Real.norm_of_nonneg hθ0]
    have hev : expVec z ι (θ • β) = v := by
      rw [expVec, hnorm, map_smul, hβ, smul_smul, sinc_mul_self, ← hvb]
    have hev' : expSph z ι hι (θ • β) = v := Subtype.ext hev
    refine ⟨(t, θ • β), ⟨ht, ?_, ?_⟩, ?_⟩
    · rwa [mem_preimage, hev']
    · rw [mem_closedBall_zero_iff, hnorm]
      exact hAδ v hv
    · simp only [hF, hev]
  have hvol : volume (Ioo (0 : ℝ) 1 ×ˢ G) = volume G := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      one_mul]
  rw [Measure.toSphere_apply' _ hA, finrank_euclideanSpace_fin, ENNReal.coe_mul,
    ENNReal.coe_natCast, mul_assoc]
  gcongr
  exact (measure_mono hsub).trans ((hC F _ hlip).trans_eq (by rw [hvol]))

/-- A cap of radius `ρ ≤ π` has measure at least a constant times `ρ^d`. -/
private theorem exists_le_sphereMeasure_cap (hd : 1 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ (u : Sph d) (ρ : ℝ),
    0 < ρ → ρ ≤ Real.pi → ENNReal.ofReal (c * ρ ^ d) ≤ sphereMeasure d (sphericalCap u ρ) := by
  obtain ⟨c, C, hc, h⟩ := exists_sphereMeasure_ball_bounds hd
  refine ⟨c / 2 ^ d, div_pos (by exact_mod_cast hc) (by positivity), fun u ρ hρ hρπ ↦ ?_⟩
  have h1 := (h u (ρ / 2) (by positivity) (by linarith [Real.pi_le_four])).1
  refine le_trans (le_of_eq ?_) (h1.trans (measure_mono (ball_half_subset_sphericalCap u ρ)))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), div_pow]
  congr 1
  ring

/-- The volume of a Euclidean annulus of radius `ρ` and relative width `t`. -/
private theorem volume_annulus_le (hd : 1 ≤ d) {t ρ : ℝ} (hρ0 : 0 ≤ ρ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ ball 0 ((1 - t) * ρ)) ≤
      ENNReal.ofReal (d * t * ρ ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have h1t : 0 ≤ 1 - t := by linarith
  have hbern : 1 - (1 - t) ^ d ≤ d * t := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -t by linarith) d
    rw [← sub_eq_add_neg] at this
    linarith
  have hle : (1 - t) * ρ ≤ ρ := mul_le_of_le_one_left hρ0 (by linarith)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [measure_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hle))
    measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Measure.addHaar_closedBall volume _ hρ0,
    Measure.addHaar_ball volume _ (mul_nonneg h1t hρ0),
    finrank_euclideanSpace_fin, ← ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne),
    ← ENNReal.ofReal_sub _ (pow_nonneg (mul_nonneg h1t hρ0) _)]
  gcongr
  rw [mul_pow, ← one_sub_mul]
  gcongr

/-- The measure of a spherical annulus of relative width `t` is controlled by the volume of the
corresponding Euclidean annulus. Here `ρ = min δ π`. -/
private theorem sphereMeasure_cap_diff_le_volume {K : ℝ≥0}
    (hK : ∀ (z : Sph d) (ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] (𝔼 d))
      (hι : ∀ w, inner ℝ (z : 𝔼 d) (ι w) = (0 : ℝ)),
      (∀ b : 𝔼 d, inner ℝ (z : 𝔼 d) b = (0 : ℝ) → ∃ w, ι w = b) →
      ∀ (δ : ℝ) (A : Set (Sph d)), MeasurableSet A → (∀ v ∈ A, geoDist z v ≤ δ) →
        sphereMeasure d A ≤ K * volume (expSph z ι hι ⁻¹' A ∩ closedBall 0 δ))
    (u : Sph d) {t δ ρ : ℝ} (hρδ : ρ ≤ δ) (hρ : ρ = min δ Real.pi) (ht1 : t ≤ 1) :
    sphereMeasure d (sphericalCap u δ \ sphericalCap u ((1 - t) * δ)) ≤
      K * volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ ball 0 ((1 - t) * ρ)) := by
  have hρπ : ρ ≤ Real.pi := hρ ▸ min_le_right _ _
  obtain ⟨ι, hι, hsurj⟩ := exists_frame u
  set S : Set (Sph d) := {v | (1 - t) * ρ ≤ geoDist u v ∧ geoDist u v ≤ ρ}
  have hSm : MeasurableSet S :=
    (measurableSet_le measurable_const (continuous_geoDist u).measurable).inter
      (measurableSet_le (continuous_geoDist u).measurable measurable_const)
  have hsub : sphericalCap u δ \ sphericalCap u ((1 - t) * δ) ⊆ S := by
    rintro v ⟨hv1, hv2⟩
    refine ⟨?_, hρ ▸ le_min (le_of_lt hv1) (geoDist_le_pi _ _)⟩
    refine le_trans ?_ (not_lt.1 hv2)
    exact mul_le_mul_of_nonneg_left hρδ (by linarith)
  have hpre : expSph u ι hι ⁻¹' S ∩ closedBall 0 ρ ⊆
      closedBall 0 ρ \ ball 0 ((1 - t) * ρ) := by
    rintro w ⟨hw1, hw2⟩
    refine ⟨hw2, fun hw3 ↦ ?_⟩
    have hwρ := mem_closedBall_zero_iff.1 hw2
    have := hw1.1
    rw [geoDist_expSph hι (hwρ.trans hρπ)] at this
    exact absurd (mem_ball_zero_iff.1 hw3) (not_lt.2 this)
  refine (measure_mono hsub).trans ((hK u ι hι hsurj ρ S hSm fun v hv ↦ hv.2).trans ?_)
  gcongr

/-- **Thin annuli have small surface measure**: for `d ≥ 1` and every `η > 0` there is
`t ∈ (0, 1)`, which depends only on `d` and `η`, such that
`σ(cap u δ \ cap u ((1 - t) δ)) ≤ η σ(cap u δ)` for every centre `u` and every radius `δ > 0`,
where `σ` is the surface measure of `𝕊^d` and `cap u δ` the geodesic ball. -/
theorem exists_sphereMeasure_cap_diff_le (hd : 1 ≤ d) {η : ℝ≥0} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ (u : Sph d) (δ : ℝ), 0 < δ →
      sphereMeasure d (sphericalCap u δ \ sphericalCap u ((1 - t) * δ)) ≤ η * sphereMeasure d
        (sphericalCap u δ) := by
  obtain ⟨c₀, hc₀, hcap⟩ := exists_le_sphereMeasure_cap hd
  obtain ⟨K, hK⟩ := exists_sphereMeasure_le_volume_preimage hd
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set V : ℝ≥0 := (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toNNReal
  have hVv : (V : ℝ≥0∞) = volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.coe_toNNReal measure_ball_lt_top.ne
  have : (0 : ℝ) < η := by exact_mod_cast hη
  set M : ℝ := K * V * d
  have : 0 ≤ M := by positivity
  set t : ℝ := min (1 / 2) (η * c₀ / (M + 1))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨t, ht0, ht1, fun u δ hδ ↦ ?_⟩
  set ρ := min δ Real.pi
  have hρ0 : 0 < ρ := lt_min hδ Real.pi_pos
  have hρπ : ρ ≤ Real.pi := min_le_right _ _
  have hvol : volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ ball 0 ((1 - t) * ρ)) ≤
      ENNReal.ofReal (d * t * ρ ^ d) * V := hVv ▸ volume_annulus_le hd hρ0.le ht0.le ht1.le
  -- `d` is the dimension of the tangent space, in which the annulus is computed
  have hann : sphereMeasure d (sphericalCap u δ \ sphericalCap u ((1 - t) * δ)) ≤
      K * volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ ball 0 ((1 - t) * ρ)) :=
    sphereMeasure_cap_diff_le_volume hK u (min_le_left _ _) rfl ht1.le
  have hfinal : (K : ℝ) * (d * t * ρ ^ d * V) ≤ η * (c₀ * ρ ^ d) := by
    have h2 : M * t ≤ η * c₀ := by
      have h3 : t * (M + 1) ≤ η * c₀ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith
    calc (K : ℝ) * (d * t * ρ ^ d * V) = M * t * ρ ^ d := by
          simp only [M]
          ring
      _ ≤ η * c₀ * ρ ^ d := by gcongr
      _ = η * (c₀ * ρ ^ d) := mul_assoc _ _ _
  calc sphereMeasure d (sphericalCap u δ \ sphericalCap u ((1 - t) * δ))
      ≤ K * (ENNReal.ofReal (d * t * ρ ^ d) * V) := hann.trans (by gcongr)
    _ ≤ η * ENNReal.ofReal (c₀ * ρ ^ d) := by
        rw [← ENNReal.ofReal_coe_nnreal (p := η), ← ENNReal.ofReal_coe_nnreal (p := K),
          ← ENNReal.ofReal_coe_nnreal (p := V), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hfinal
    _ ≤ η * sphereMeasure d (sphericalCap u δ) := by
        gcongr
        refine (hcap u ρ hρ0 hρπ).trans (measure_mono fun v hv ↦ ?_)
        exact lt_of_lt_of_le (show geoDist u v < ρ from hv) (min_le_left _ _)

end AnalysisToolkit
