/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sphere.Euclidean.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Geodesic and chordal distance on the unit sphere

The metric of the unit sphere in Mathlib is the chordal one, `‖u - v‖`, with values in `[0, 2]`
(this is twice `chordalDist` of `AnalysisToolkit.Sphere.Chordal`, which lives on the plane). This
file relates it to the
geodesic distance `geoDist u v = arccos ⟨u, v⟩`: `‖u - v‖ = 2 sin (geoDist u v / 2)`, the two are
comparable, and every chordal ball of radius at most `2` is a cap and conversely. It also constructs
great circles through two points and points at a given distance.

## Main results

* `geoDist_eq_angle`, `geoDist_triangle`, `sphere_dist_eq_two_mul_sin`, `dist_le_geoDist`,
  `geoDist_le_two_mul_dist`.
* `ball_eq_sphericalCap`, `sphericalCap_eq_ball`.
* `exists_orthonormal_geodesic`: a great circle through two points.

**Provenance.** `HarmonicEnsemble/Sphere/Geodesic.lean` of MR3550366 and
`EquivalentNorms/Geodesic.lean` of MR2418285 (same author, Apache-2.0), now on the unit sphere of
any real inner product space. The structure `IsONPair` of the sources is replaced by Mathlib's
`Orthonormal ℝ ![a, b]`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `|⟨u, v⟩| ≤ 1` for points of the sphere. -/
private theorem abs_inner_le_one (u v : sphere (0 : E) 1) : |inner ℝ (u : E) (v : E)| ≤ 1 := by
  simpa using abs_real_inner_le_norm (u : E) (v : E)

/-- The cosine of the geodesic distance is the inner product. -/
theorem cos_geoDist (u v : sphere (0 : E) 1) :
    Real.cos (geoDist u v) = inner ℝ (u : E) (v : E) :=
  Real.cos_arccos (abs_le.1 (abs_inner_le_one u v)).1 (abs_le.1 (abs_inner_le_one u v)).2

/-- The geodesic distance is the angle between the two vectors. -/
theorem geoDist_eq_angle (u v : sphere (0 : E) 1) :
    geoDist u v = InnerProductGeometry.angle (u : E) (v : E) := by
  simp [geoDist, InnerProductGeometry.angle]

/-- `‖x - y‖² = 2 - 2⟨x, y⟩`. -/
theorem sphere_dist_sq_eq (x y : sphere (0 : E) 1) :
    dist x y ^ 2 = 2 - 2 * inner ℝ (x : E) (y : E) := by
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, norm_eq_of_mem_sphere x,
    norm_eq_of_mem_sphere y]
  ring

/-- The geodesic distance is nonnegative. -/
theorem geoDist_nonneg (u v : sphere (0 : E) 1) : 0 ≤ geoDist u v :=
  Real.arccos_nonneg _

/-- The geodesic distance is at most `π`. -/
theorem geoDist_le_pi (u v : sphere (0 : E) 1) : geoDist u v ≤ Real.pi :=
  Real.arccos_le_pi _

/-- The geodesic distance of a point to itself vanishes. -/
@[simp]
theorem geoDist_self (u : sphere (0 : E) 1) : geoDist u u = 0 := by
  rw [geoDist, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  simp

/-- The geodesic distance vanishes only on the diagonal. -/
@[simp]
theorem geoDist_eq_zero_iff {u v : sphere (0 : E) 1} : geoDist u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ geoDist_self u⟩
  have h1 := cos_geoDist u v
  rw [h, Real.cos_zero, eq_comm,
    inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere v)] at h1
  exact Subtype.ext h1

/-- Antipodal points of the unit sphere are at geodesic distance `π`. -/
@[simp]
theorem geoDist_neg_self_right (u : sphere (0 : E) 1) : geoDist u (-u) = Real.pi := by
  rw [geoDist, coe_neg_sphere, inner_neg_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere, one_pow, Real.arccos_neg_one]

/-- A point is in the cap if its geodesic distance to the centre is less than the radius. -/
@[simp]
theorem mem_sphericalCap {u v : sphere (0 : E) 1} {r : ℝ} :
    v ∈ sphericalCap u r ↔ geoDist u v < r := Iff.rfl

/-- A point belongs to every cap of positive radius centred at it. -/
theorem mem_sphericalCap_self (u : sphere (0 : E) 1) {r : ℝ} (hr : 0 < r) :
    u ∈ sphericalCap u r := by
  simpa [sphericalCap] using hr

/-- A cap of radius larger than `π` is the whole sphere. -/
theorem sphericalCap_eq_univ (u : sphere (0 : E) 1) {r : ℝ} (hr : Real.pi < r) :
    sphericalCap u r = univ :=
  eq_univ_of_forall fun _ ↦ (Real.arccos_le_pi _).trans_lt hr

/-- The geodesic distance is symmetric. -/
theorem geoDist_comm (u v : sphere (0 : E) 1) : geoDist u v = geoDist v u := by
  rw [geoDist, geoDist, real_inner_comm]

/-- The triangle inequality for the geodesic distance. -/
theorem geoDist_triangle (u v w : sphere (0 : E) 1) : geoDist u w ≤ geoDist u v + geoDist v w := by
  simp only [geoDist_eq_angle]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

/-- The geodesic distance to a point is continuous. -/
@[fun_prop]
theorem continuous_geoDist (u : sphere (0 : E) 1) : Continuous (geoDist u) := by
  unfold geoDist
  fun_prop

/-- The chordal distance is the chord of the geodesic distance. -/
theorem sphere_dist_eq_two_mul_sin (u v : sphere (0 : E) 1) :
    dist u v = 2 * Real.sin (geoDist u v / 2) := by
  have h0 := geoDist_nonneg u v
  have h1 := geoDist_le_pi u v
  have hsin : 0 ≤ Real.sin (geoDist u v / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine (sq_eq_sq₀ dist_nonneg (by linarith)).1 ?_
  have hc := Real.cos_two_mul' (geoDist u v / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), cos_geoDist] at hc
  rw [sphere_dist_sq_eq, hc]
  linear_combination (-2 : ℝ) * Real.sin_sq_add_cos_sq (geoDist u v / 2)

/-- The chord is shorter than the arc. -/
theorem dist_le_geoDist (u v : sphere (0 : E) 1) : dist u v ≤ geoDist u v := by
  have := Real.sin_le (x := geoDist u v / 2) (by linarith [geoDist_nonneg u v])
  rw [sphere_dist_eq_two_mul_sin]
  linarith

/-- The arc is at most twice as long as the chord. -/
theorem geoDist_le_two_mul_dist (u v : sphere (0 : E) 1) : geoDist u v ≤ 2 * dist u v := by
  have h0 := geoDist_nonneg u v
  have h := Real.mul_le_sin (x := geoDist u v / 2) (by linarith)
    (by linarith [geoDist_le_pi u v])
  have h4 : geoDist u v / 4 ≤ 2 / Real.pi * (geoDist u v / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    nlinarith [Real.pi_le_four]
  rw [sphere_dist_eq_two_mul_sin]
  linarith

/-- The chordal diameter of the sphere is at most `2`. -/
theorem sphere_dist_le_two (u v : sphere (0 : E) 1) : dist u v ≤ 2 := by
  rw [sphere_dist_eq_two_mul_sin]
  linarith [Real.sin_le_one (geoDist u v / 2)]

/-- The geodesic balls are open. -/
theorem isOpen_sphericalCap (u : sphere (0 : E) 1) (δ : ℝ) : IsOpen (sphericalCap u δ) :=
  isOpen_lt (continuous_geoDist u) continuous_const

/-- The geodesic ball is contained in the chordal ball of the same radius. -/
theorem sphericalCap_subset_ball (u : sphere (0 : E) 1) (δ : ℝ) : sphericalCap u δ ⊆ ball u δ := by
  intro v hv
  rw [mem_ball, dist_comm]
  exact (dist_le_geoDist u v).trans_lt hv

/-- The chordal ball of radius `δ` is contained in the geodesic ball of radius `2δ`. -/
theorem ball_subset_sphericalCap (u : sphere (0 : E) 1) (δ : ℝ) :
    ball u δ ⊆ sphericalCap u (2 * δ) := by
  intro v hv
  rw [mem_ball, dist_comm] at hv
  exact (geoDist_le_two_mul_dist u v).trans_lt (by linarith)

/-- The chordal ball of radius `δ / 2` is contained in the geodesic ball of radius `δ`. -/
theorem ball_half_subset_sphericalCap (u : sphere (0 : E) 1) (δ : ℝ) :
    ball u (δ / 2) ⊆ sphericalCap u δ := by
  simpa only [mul_div_cancel₀ δ two_ne_zero] using ball_subset_sphericalCap u (δ / 2)

/-- A chordal ball of radius `δ ≤ 2` is the cap of radius `2 arcsin (δ / 2)`. -/
theorem ball_eq_sphericalCap {δ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2) (u : sphere (0 : E) 1) :
    ball u δ = sphericalCap u (2 * Real.arcsin (δ / 2)) := by
  have hρπ : Real.arcsin (δ / 2) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hρ0 : 0 ≤ Real.arcsin (δ / 2) := Real.arcsin_nonneg.2 (by positivity)
  have hsin : Real.sin (Real.arcsin (δ / 2)) = δ / 2 :=
    Real.sin_arcsin (by linarith) (by linarith)
  ext v
  have h0 := geoDist_nonneg u v
  have h1 := geoDist_le_pi u v
  have key := Real.strictMonoOn_sin.lt_iff_lt
    (show geoDist u v / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], by linarith⟩)
    (show Real.arcsin (δ / 2) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], hρπ⟩)
  rw [hsin] at key
  change dist v u < δ ↔ geoDist u v < 2 * Real.arcsin (δ / 2)
  rw [dist_comm, sphere_dist_eq_two_mul_sin]
  constructor
  · intro h
    have := key.1 (by linarith)
    linarith
  · intro h
    have := key.2 (by linarith)
    linarith

/-- A cap of radius `ρ ≤ π` is the chordal ball of radius `2 sin (ρ / 2)`. -/
theorem sphericalCap_eq_ball {ρ : ℝ} (hρ : 0 ≤ ρ) (hρπ : ρ ≤ Real.pi) (u : sphere (0 : E) 1) :
    sphericalCap u ρ = ball u (2 * Real.sin (ρ / 2)) := by
  have h0 : 0 ≤ Real.sin (ρ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h1 := Real.sin_le_one (ρ / 2)
  rw [ball_eq_sphericalCap (by linarith) (by linarith), mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith), mul_div_cancel₀ _ (two_ne_zero' ℝ)]

/-! ### Great circles -/

/-- A pair of unit vectors that are orthogonal is an orthonormal family. -/
theorem orthonormal_pair {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) :
    Orthonormal ℝ ![a, b] := by
  refine ⟨fun i ↦ by fin_cases i <;> simpa, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]

/-- If the dimension is at least `2`, every point of the unit sphere has a unit vector orthogonal
to it. -/
theorem exists_orthonormal_left (hE : 1 < Module.rank ℝ E) (u : sphere (0 : E) 1) :
    ∃ b : E, Orthonormal ℝ ![(u : E), b] := by
  have hne : (ℝ ∙ (u : E))ᗮ ≠ ⊥ := by
    intro h
    rw [Submodule.orthogonal_eq_bot_iff] at h
    refine hE.not_ge ?_
    rw [← rank_top ℝ E, ← h]
    exact (rank_span_le _).trans (by simp)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖w‖⁻¹ • w, orthonormal_pair (norm_eq_of_mem_sphere u) (norm_smul_inv_norm hw0) ?_⟩
  rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw, mul_zero]

/-- If the dimension is at least `2`, there is a great circle through any two points `u`, `v` of
the unit sphere (also if `v = ± u`). -/
theorem exists_orthonormal_geodesic (hE : 1 < Module.rank ℝ E) (u v : sphere (0 : E) 1) :
    ∃ b : E, Orthonormal ℝ ![(u : E), b] ∧
      (v : E) = Real.cos (geoDist u v) • (u : E) + Real.sin (geoDist u v) • b := by
  set θ := geoDist u v
  set w : E := (v : E) - Real.cos θ • (u : E) with hw
  have hc : Real.cos θ = inner ℝ (u : E) (v : E) := cos_geoDist u v
  have huw : inner ℝ (u : E) w = 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere, hc]
    ring
  have hwn : ‖w‖ ^ 2 = Real.sin θ ^ 2 := by
    rw [hw, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, real_inner_comm, ← hc]
    linear_combination -Real.sin_sq_add_cos_sq θ
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (geoDist_nonneg u v) (geoDist_le_pi u v)
  have hnw : ‖w‖ = Real.sin θ := (sq_eq_sq₀ (norm_nonneg _) hsin).1 hwn
  have hv : (v : E) = Real.cos θ • (u : E) + w := by rw [hw]; abel
  rcases eq_or_ne (Real.sin θ) 0 with h0 | h0
  · obtain ⟨b, hb⟩ := exists_orthonormal_left hE u
    refine ⟨b, hb, ?_⟩
    have : w = 0 := norm_eq_zero.1 (hnw.trans h0)
    rw [h0, zero_smul]
    rwa [this] at hv
  · refine ⟨(Real.sin θ)⁻¹ • w, orthonormal_pair (norm_eq_of_mem_sphere u) ?_ ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hsin, hnw, inv_mul_cancel₀ h0]
    · rw [real_inner_smul_right, huw, mul_zero]
    · rwa [smul_inv_smul₀ h0]

/-- On the unit sphere, in dimension at least `2`, every geodesic distance in `[0, π]` from a
point is attained. -/
theorem exists_geoDist_eq (hE : 1 < Module.rank ℝ E) (u : sphere (0 : E) 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθπ : θ ≤ Real.pi) : ∃ v : sphere (0 : E) 1, geoDist u v = θ := by
  obtain ⟨b, hb⟩ := exists_orthonormal_left hE u
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have hb1 : ‖b‖ = 1 := by simpa using hb.1 1
  have hub : inner ℝ (u : E) b = 0 := by
    simpa using hb.2 (show (0 : Fin 2) ≠ 1 by decide)
  have hsq : ‖Real.cos θ • (u : E) + Real.sin θ • b‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hub,
      hu, hb1]
    simp
  have hnorm := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hsq
  refine ⟨⟨Real.cos θ • (u : E) + Real.sin θ • b, by simpa using hnorm⟩, ?_⟩
  rw [geoDist]
  change Real.arccos (inner ℝ (u : E) (Real.cos θ • (u : E) + Real.sin θ • b)) = θ
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hub,
    real_inner_self_eq_norm_sq, hu]
  simp [Real.arccos_cos hθ hθπ]

end AnalysisToolkit
