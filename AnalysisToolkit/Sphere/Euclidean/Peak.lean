/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Sphere.Euclidean.Defs
public import TauCeti.MeasureTheory.Measure.Doubling
import AnalysisToolkit.Measures.DoublingBalls
import AnalysisToolkit.Sphere.Euclidean.Bernstein
import AnalysisToolkit.Sphere.Euclidean.Geodesic
import AnalysisToolkit.Sphere.Euclidean.Polynomials
import AnalysisToolkit.Sphere.Jacobi.Decay
import AnalysisToolkit.Sphere.Jacobi.Maximum

/-!
# Peaking polynomials on the sphere `𝕊^d`

Powers of the reproducing kernel of the polynomials of degree at most `n`, normalized to be `1` at a
point, decay like any power of the distance to the point at the scale of the degree. With
Bernstein's inequality this gives a weighted sub-mean value property of `|Q|^p` for the polynomials
`Q` and any doubling measure.

## Main results

* `exists_zonal_peak`: for every `M` and `L` a polynomial `G` of degree at most `L` with `G 1 = 1`,
  `0 ≤ G ≤ 1` on `[-1, 1]` and `G ⟨u, v⟩ (1 + L ‖u - v‖) ^ M ≤ C`.
* `exists_peak_mem_spherePolys`: the same as elements of `spherePolys d L`.
* `exists_peak_mul_le`, `exists_rpow_eNorm_mul_measure_ball_le`: the weighted sub-mean value
  property, with and without a peak function, for Tau Ceti's `TauCeti.IsDoubling`.

The decay comes from `exists_abs_eval_cos_jacobi_half_mul_one_add_le`.

## Implementation notes

One polynomial is built for every degree `L` at once, namely `(P_n / P_n(1))^N` with `N = 2 M + 2`
and `n = L / N` (natural division), so that no separate argument is needed for the degrees that are
not multiples of the exponent.

**Provenance.** `FeketeSphere/Sphere/{Peak, LocalBound}.lean` of MR2726443 (same author,
Apache-2.0). The doubling condition of the source is Tau Ceti's `IsDoubling`, the finiteness of the
measure is not assumed, and the radius `1/(72 L)` of the proof is `1/(8 L)` with the Bernstein
inequality of the library.
-/

public section

noncomputable section

open MeasureTheory Metric Set Polynomial TauCeti
open scoped ENNReal NNReal

namespace AnalysisToolkit

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- `P_n^{(d/2, d/2-1)}`. -/
local notation "𝔓[" d ", " n "]" =>
  Polynomial.jacobi (((d : ℕ) : ℝ) / 2) (((d : ℕ) : ℝ) / 2 - 1) n

/-- The normalized kernel decays: `|P_n(⟨u, v⟩) / P_n(1)| (1 + n θ) ≤ C`, where `θ` is the geodesic
distance. -/
private lemma exists_abs_eval_inner_div_mul_le (hd : 1 ≤ d) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ)
    (u v : Sph d), |(𝔓[d, n]).eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) /
      (𝔓[d, n]).eval 1| * (1 + n * geoDist u v) ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_eval_cos_jacobi_half_mul_one_add_le hd
  refine ⟨max C 1, le_max_right _ _, fun n u v => ?_⟩
  have hP : 0 < (𝔓[d, n]).eval 1 := eval_one_jacobi_half_pos d n
  have h := hC n (geoDist u v) (geoDist_nonneg u v) (geoDist_le_pi u v)
  rw [cos_geoDist] at h
  rw [abs_div, abs_of_pos hP, div_mul_eq_mul_div, div_le_iff₀ hP]
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP.le)

/-- With `n = L / N`, the weight `1 + L ‖u - v‖` is controlled by `1 + n θ`. -/
private lemma one_add_mul_dist_le {L n N : ℕ} (hN : 1 ≤ N) (hL : L ≤ n * N + N) (u v : Sph d) :
    1 + L * dist u v ≤ (1 + N * Real.pi) * (1 + n * geoDist u v) := by
  have hθ0 : 0 ≤ geoDist u v := geoDist_nonneg u v
  have h3 : (L : ℝ) ≤ n * N + N := by exact_mod_cast hL
  have h4 : (L : ℝ) * dist u v ≤ (n * N + N) * geoDist u v :=
    mul_le_mul h3 (dist_le_geoDist u v) dist_nonneg (by positivity)
  have h5 : (N : ℝ) * geoDist u v ≤ N * Real.pi :=
    mul_le_mul_of_nonneg_left (geoDist_le_pi u v) (by positivity)
  have h6 : (N : ℝ) * (n * geoDist u v) ≤ (1 + N * Real.pi) * (n * geoDist u v) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h7 : (N : ℝ) * 1 ≤ N * Real.pi :=
      mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) (by positivity)
    linarith
  nlinarith

/-- The case `d = 0` of `exists_zonal_peak`: `G = ((1 + X) / 2) ^ L`. -/
private lemma exists_zonal_peak_sphere_zero (M : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, ∃ G : ℝ[X],
    G.natDegree ≤ L ∧ G.eval 1 = 1 ∧ (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ G.eval x ∧ G.eval x ≤ 1) ∧
      ∀ u v : Sph 0, G.eval (inner ℝ (u : 𝔼 0) (v : 𝔼 0)) * (1 + L * dist u v) ^ M ≤ C := by
  have hc : ∀ x : Sph 0, (x : 𝔼 0) 0 ^ 2 = 1 := fun x ↦ by
    have := norm_eq_of_mem_sphere x
    rw [EuclideanSpace.norm_eq] at this
    simpa using this
  refine ⟨1, le_rfl, fun L ↦ ⟨(Polynomial.C (1 / 2) * Polynomial.X + Polynomial.C (1 / 2)) ^ L,
    ?_, ?_, fun x hx ↦ ?_, fun u v ↦ ?_⟩⟩
  · refine Polynomial.natDegree_pow_le.trans ?_
    have : (Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2)).natDegree ≤ 1 := by
      compute_degree
    nlinarith
  · simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]; norm_num
  · simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    exact ⟨pow_nonneg (by linarith [hx.1]) _, pow_le_one₀ (by linarith [hx.1]) (by linarith [hx.2])⟩
  · have hi : inner ℝ (u : 𝔼 0) (v : 𝔼 0) = (u : 𝔼 0) 0 * (v : 𝔼 0) 0 := by
      simp [PiLp.inner_apply, mul_comm]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((hc u).trans (hc v).symm) with h | h
    · have huv : u = v := by ext i; fin_cases i; exact h
      subst huv
      rw [hi, ← sq, hc]
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, dist_self]
      norm_num
    · have e : (u : 𝔼 0) 0 * (v : 𝔼 0) 0 = -1 := by rw [h, neg_mul, ← sq, hc]
      rw [hi, e]
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
      rcases Nat.eq_zero_or_pos L with rfl | hL
      · simp
      · rw [show (1 / 2 * (-1) + 1 / 2 : ℝ) = 0 by norm_num, zero_pow hL.ne', zero_mul]
        exact zero_le_one
/-- If `|p| w ≤ B` with `w ≥ 1`, then `p ^ N w ^ M ≤ B ^ N` for `N` even and `M ≤ N`. -/
private lemma pow_mul_pow_le_of_abs_mul_le {p w B : ℝ} {M N : ℕ} (hN : Even N) (hMN : M ≤ N)
    (hw : 1 ≤ w) (h : |p| * w ≤ B) : p ^ N * w ^ M ≤ B ^ N := by
  rw [← hN.pow_abs]
  calc |p| ^ N * w ^ M ≤ |p| ^ N * w ^ N := by gcongr
    _ = (|p| * w) ^ N := (mul_pow _ _ _).symm
    _ ≤ B ^ N := by gcongr

/-- **Zonal peaking polynomials**, powers of the reproducing kernel: for every `L` there is one
polynomial `G` of degree at most `L` with `G(1) = 1`, `0 ≤ G ≤ 1` on `[-1, 1]` and
`G(⟨u, v⟩) ≤ C (1 + L ‖u - v‖)^{-M}`, with `C` independent of `L`. -/
theorem exists_zonal_peak (M : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, ∃ G : ℝ[X],
    G.natDegree ≤ L ∧ G.eval 1 = 1 ∧ (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ G.eval x ∧ G.eval x ≤ 1) ∧
      ∀ u v : Sph d, G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) * (1 + L * dist u v) ^ M ≤ C := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact exists_zonal_peak_sphere_zero M
  obtain ⟨C₁, hC₁, hdecay⟩ := exists_abs_eval_inner_div_mul_le hd
  set N := 2 * M + 2
  set K : ℝ := 1 + N * Real.pi
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hCK : 1 ≤ C₁ * K := one_le_mul_of_one_le_of_one_le hC₁ hK1
  refine ⟨(C₁ * K) ^ N, one_le_pow₀ hCK, fun L ↦ ?_⟩
  set n := L / N with hn
  have hnN : n * N ≤ L := Nat.div_mul_le_self L N
  have hLn : L ≤ n * N + N := by
    have h1 := Nat.div_add_mod L N
    have h2 := Nat.mod_lt L (show 0 < N by omega)
    rw [← hn, mul_comm] at h1
    omega
  set P := 𝔓[d, n]
  have hP1 : 0 < P.eval 1 := eval_one_jacobi_half_pos d n
  have heval : ∀ x : ℝ, (((Polynomial.C (P.eval 1)⁻¹ * P) ^ N).eval x) =
      (P.eval x / P.eval 1) ^ N := fun x ↦ by
    rw [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, inv_mul_eq_div]
  have heven : Even N := ⟨M + 1, by omega⟩
  have habs : ∀ x ∈ Icc (-1 : ℝ) 1, |P.eval x / P.eval 1| ≤ 1 := fun x hx ↦ by
    rw [abs_div, abs_of_pos hP1, div_le_one hP1]
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact abs_eval_jacobi_le_eval_one (by linarith) (by linarith) (by linarith) n hx
  refine ⟨(Polynomial.C (P.eval 1)⁻¹ * P) ^ N, ?_, ?_, fun x hx ↦ ?_, fun u v ↦ ?_⟩
  · refine Polynomial.natDegree_pow_le.trans ?_
    refine le_trans ?_ hnN
    rw [mul_comm]
    exact Nat.mul_le_mul_right N
      ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_jacobi_le _ _ n))
  · rw [heval, div_self hP1.ne', one_pow]
  · rw [heval]
    refine ⟨heven.pow_nonneg _, ?_⟩
    rw [← heven.pow_abs]
    exact pow_le_one₀ (abs_nonneg _) (habs x hx)
  · set p := P.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) / P.eval 1 with hp
    have h1 : |p| * (1 + n * geoDist u v) ≤ C₁ := hdecay n u v
    have h2 : 1 + L * dist u v ≤ K * (1 + n * geoDist u v) :=
      one_add_mul_dist_le (by omega) hLn u v
    have h3 : |p| * (1 + L * dist u v) ≤ C₁ * K := by
      calc |p| * (1 + L * dist u v) ≤ |p| * (K * (1 + n * geoDist u v)) := by gcongr
        _ = |p| * (1 + n * geoDist u v) * K := by ring
        _ ≤ C₁ * K := by gcongr
    rw [heval, ← hp]
    exact pow_mul_pow_le_of_abs_mul_le heven (by omega)
      (le_add_of_nonneg_right (by positivity)) h3

/-- **Peaking polynomials**: for every exponent `M` there are `J ∈ spherePolys d L` with
`J z = 1`, `0 ≤ J ≤ 1` and `J u ≤ C (1 + L dist u z)^{-M}`, with `C` independent of `L` and `z`. -/
theorem exists_peak_mem_spherePolys (M : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ) (z : Sph d),
    ∃ J ∈ spherePolys d L, J z = 1 ∧ ‖J‖ ≤ 1 ∧ (∀ u, 0 ≤ (J u).re ∧ (J u).im = 0) ∧
      ∀ u, ‖J u‖ * (1 + L * dist u z) ^ M ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_zonal_peak M
  refine ⟨C, hC, fun L z ↦ ?_⟩
  obtain ⟨G, hG, hG1, hG01, hGb⟩ := h L
  obtain ⟨J, hJ, hJu⟩ := exists_zonal_mem_spherePolys z hG
  have hin : ∀ u : Sph d, inner ℝ (u : 𝔼 d) (z : 𝔼 d) ∈ Icc (-1 : ℝ) 1 := fun u ↦
    real_inner_mem_Icc_of_norm_eq_one (by simp) (by simp)
  have hnorm : ∀ u, ‖J u‖ = G.eval (inner ℝ (u : 𝔼 d) (z : 𝔼 d)) := fun u ↦ by
    rw [hJu, Complex.norm_of_nonneg (hG01 _ (hin u)).1]
  refine ⟨J, hJ, ?_, ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · have hz : ‖(z : 𝔼 d)‖ = 1 := by simp
    rw [hJu, real_inner_self_eq_norm_sq, hz, one_pow, hG1, Complex.ofReal_one]
  · refine (J.norm_le zero_le_one).2 fun u ↦ ?_
    rw [hnorm]
    exact (hG01 _ (hin u)).2
  · rw [hJu, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨(hG01 _ (hin u)).1, rfl⟩
  · rw [hnorm]
    exact hGb u z

/-- A polynomial of degree at most `2 L` is at least half its maximum on the ball of radius
`1/(8 L)` around a point where the maximum is attained, by Bernstein's inequality. -/
private lemma half_norm_le_norm_apply {L : ℕ} (hL : 1 ≤ L) {P : C(Sph d, ℂ)}
    (hP : P ∈ spherePolys d (L + L)) {v w : Sph d} (hw : ‖P w‖ = ‖P‖)
    (hv : v ∈ ball w (1 / (8 * L))) : ‖P‖ / 2 ≤ ‖P v‖ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hLvw : L * dist v w ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_left (mem_ball.1 hv).le hL0.le
    rwa [show (L : ℝ) * (1 / (8 * L)) = 1 / 8 by field_simp] at h
  have h1 := norm_sub_le_dist_of_mem_spherePolys hP w v
  rw [dist_comm] at h1
  push_cast at h1
  have h2 : 2 * ((L : ℝ) + L) * ‖P‖ * dist v w ≤ ‖P‖ / 2 := by
    rw [show 2 * ((L : ℝ) + L) * ‖P‖ * dist v w = 4 * ‖P‖ * (L * dist v w) by ring]
    nlinarith [norm_nonneg P]
  have h3 := norm_sub_norm_le (P w) (P v)
  rw [hw] at h3
  linarith

/-- The pointwise estimate on the ball of radius `1/(8 L)` around a maximum `w` of `|Q J|`, where
`|J|` decays away from `u`: there `|Q J|` is at least half its maximum, by Bernstein's
inequality. -/
private theorem rpow_norm_mul_le_of_mem_ball {p : ℝ} (hp : 0 < p) {m m₁ M : ℕ}
    (hMp : ((m + m₁ : ℕ) : ℝ) ≤ M * p) {CJ : ℝ} (hCJ : 1 ≤ CJ) {L : ℕ} (hL : 1 ≤ L)
    {u v w : Sph d} {Q J : C(Sph d, ℂ)} (hPmem : Q * J ∈ spherePolys d (L + L))
    (hw : ‖(Q * J) w‖ = ‖Q * J‖) (hJv : ‖J v‖ * (1 + L * dist u v) ^ M ≤ CJ)
    (hv : v ∈ ball w (1 / (8 * L))) :
    ‖Q * J‖ ^ p * (1 + L * dist u w) ^ m₁ ≤
      (2 * CJ) ^ p * 2 ^ m₁ * (‖Q v‖ ^ p * ((1 + L * dist u v) ^ m)⁻¹) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hCJ0 : 0 < 2 * CJ := by linarith
  set P := Q * J with hP
  set S := ‖P‖
  have hS0 : 0 ≤ S := norm_nonneg _
  set y := 1 + L * dist u w with hy
  have hPv : S / 2 ≤ ‖P v‖ := half_norm_le_norm_apply hL hPmem hw hv
  set x := 1 + L * dist u v with hx
  have hx1 : 1 ≤ x := le_add_of_nonneg_right (by positivity)
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hyx : y ≤ 2 * x := by
    have htri := mul_le_mul_of_nonneg_left (dist_triangle u v w) hL0.le
    have : (0 : ℝ) ≤ L * dist u v := by positivity
    have hLvw : L * dist v w ≤ 1 / 8 := by
      have h := mul_le_mul_of_nonneg_left (mem_ball.1 hv).le hL0.le
      rwa [show (L : ℝ) * (1 / (8 * L)) = 1 / 8 by field_simp] at h
    rw [hy, hx]
    linarith
  have h4 : S / 2 * x ^ M ≤ CJ * ‖Q v‖ := by
    calc S / 2 * x ^ M ≤ ‖P v‖ * x ^ M := by gcongr
      _ = ‖Q v‖ * (‖J v‖ * x ^ M) := by rw [hP, mul_apply, norm_mul, mul_assoc]
      _ ≤ ‖Q v‖ * CJ := by gcongr
      _ = CJ * ‖Q v‖ := mul_comm _ _
  have h5 : S * x ^ M ≤ 2 * CJ * ‖Q v‖ := by linarith
  have h6 : S ^ p * x ^ (m + m₁) ≤ (2 * CJ) ^ p * ‖Q v‖ ^ p := by
    have h7 : x ^ (m + m₁) ≤ (x ^ M) ^ p := by
      rw [← Real.rpow_natCast x (m + m₁), ← Real.rpow_natCast x M, ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx1 hMp
    calc S ^ p * x ^ (m + m₁) ≤ S ^ p * (x ^ M) ^ p := by gcongr
      _ = (S * x ^ M) ^ p := (Real.mul_rpow hS0 (by positivity)).symm
      _ ≤ (2 * CJ * ‖Q v‖) ^ p := Real.rpow_le_rpow (by positivity) h5 hp.le
      _ = (2 * CJ) ^ p * ‖Q v‖ ^ p := Real.mul_rpow hCJ0.le (norm_nonneg _)
  have h8 : S ^ p * x ^ m₁ ≤ (2 * CJ) ^ p * (‖Q v‖ ^ p * (x ^ m)⁻¹) := by
    rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_assoc, ← pow_add,
      add_comm m₁]
    exact h6
  calc S ^ p * y ^ m₁ ≤ S ^ p * (2 * x) ^ m₁ := by gcongr
    _ = 2 ^ m₁ * (S ^ p * x ^ m₁) := by rw [mul_pow]; ring
    _ ≤ 2 ^ m₁ * ((2 * CJ) ^ p * (‖Q v‖ ^ p * (x ^ m)⁻¹)) := by gcongr
    _ = _ := by ring

/-- If `T ≤ C |f v|^p W v` for `v` in `s`, then `T μ s ≤ C ∫ |f|^p W`. -/
private lemma ofReal_mul_measure_le_lintegral (μ : Measure (Sph d)) {p T C : ℝ} (hp : 0 < p)
    (hC : 0 ≤ C) {f : Sph d → ℂ} {W : Sph d → ℝ} {s : Set (Sph d)} (hs : MeasurableSet s)
    (h : ∀ v ∈ s, T ≤ C * (‖f v‖ ^ p * W v)) :
    ENNReal.ofReal T * μ s ≤
      ENNReal.ofReal C * ∫⁻ v, ‖f v‖ₑ ^ p * ENNReal.ofReal (W v) ∂μ := by
  rw [← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' hs fun v hv ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  rw [← ofReal_norm (f v), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h v hv)

/-- For a doubling measure, the ball of radius `1/L` around `u` is controlled by the ball of radius
`1/(8 L)` around `w`. -/
private lemma measure_ball_one_div_le {μ : Measure (Sph d)} {D : ℝ≥0} (h : IsDoubling μ D) {m : ℕ}
    (hm : D ≤ 2 ^ m) {L : ℕ} (hL : 1 ≤ L) (u w : Sph d) :
    μ (ball u (1 / L)) ≤ 2 ^ m * ENNReal.ofReal ((1 + L * dist u w) ^ m) *
      (D ^ 3 * μ (ball w (1 / (8 * L)))) := by
  have hs : (0 : ℝ) < 1 / L := one_div_pos.2 (Nat.cast_pos.2 hL)
  have h1 := measure_ball_le_pow_dist_of_doubling h hm u w hs
  rw [div_div_eq_mul_div, div_one, mul_comm (dist u w)] at h1
  refine h1.trans ?_
  gcongr
  have h2 := h.measure_ball_two_pow_mul_le w (1 / (8 * L)) 3
  rwa [show (2 : ℝ) ^ 3 * (1 / (8 * L)) = 1 / L by field_simp; norm_num] at h2

/-- **Weighted sub-mean value property with a peak function** on `𝕊^d`: for every `p > 0`,
`D` and `m` there is `A`, which depends only on `d`, `p`, `D` and `m`, such that for every `L ≥ 1`
and `u` there is `J` of degree at most `L`, with `J u = 1` and `‖J‖ ≤ 1`, with
`‖Q J‖ ^ p μ (B(u, 1/L)) ≤ A ∫ |Q v|^p (1 + L ‖u - v‖) ^ (-m) dμ v` for every doubling measure
`μ` with constant `D` and every `Q` of degree at most `L`. -/
theorem exists_peak_mul_le {p : ℝ} (hp : 0 < p) (D : ℝ≥0) (m : ℕ) :
    ∃ A : ℝ≥0, ∀ L : ℕ, 1 ≤ L → ∀ u : Sph d, ∃ J ∈ spherePolys d L, J u = 1 ∧ ‖J‖ ≤ 1 ∧
      ∀ (μ : Measure (Sph d)), IsDoubling μ D → ∀ Q ∈ spherePolys d L,
        ‖Q * J‖ₑ ^ p * μ (ball u (1 / L)) ≤
          A * ∫⁻ v, ‖Q v‖ₑ ^ p * ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹) ∂μ := by
  obtain ⟨m₁, hm₁⟩ := pow_unbounded_of_one_lt D (one_lt_two (α := ℝ≥0))
  set M : ℕ := ⌈((m + m₁ : ℕ) : ℝ) / p⌉₊
  have hMp : ((m + m₁ : ℕ) : ℝ) ≤ M * p := by
    rw [← div_le_iff₀ hp]
    exact Nat.le_ceil _
  obtain ⟨CJ, hCJ, hpeak⟩ := exists_peak_mem_spherePolys M
  set B : ℝ≥0 := Real.toNNReal ((2 * CJ) ^ p) with hB
  refine ⟨2 ^ m₁ * D ^ 3 * 2 ^ m₁ * B, fun L hL u ↦ ?_⟩
  obtain ⟨J, hJ, hJu, hJ1, -, hJdec⟩ := hpeak L u
  refine ⟨J, hJ, hJu, hJ1, fun μ h Q hQ ↦ ?_⟩
  set P := Q * J
  have hPmem : P ∈ spherePolys d (L + L) := mul_mem_spherePolys hQ hJ
  obtain ⟨w, hw⟩ := exists_norm_apply_eq_norm P
  set S := ‖P‖
  set a : ℝ := 1 / (8 * L)
  set y := 1 + L * dist u w
  have hpt : ∀ v ∈ ball w a, S ^ p * y ^ m₁ ≤
      (2 * CJ) ^ p * 2 ^ m₁ * (‖Q v‖ ^ p * ((1 + L * dist u v) ^ m)⁻¹) := by
    intro v hv
    refine rpow_norm_mul_le_of_mem_ball hp hMp hCJ hL hPmem hw ?_ hv
    have := hJdec v
    rwa [dist_comm] at this
  have hPe : ‖P‖ₑ ^ p = ENNReal.ofReal (S ^ p) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  set I := ∫⁻ v, ‖Q v‖ₑ ^ p * ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹) ∂μ
  have hE : ENNReal.ofReal (S ^ p * y ^ m₁) * μ (ball w a) ≤
      ENNReal.ofReal ((2 * CJ) ^ p * 2 ^ m₁) * I :=
    ofReal_mul_measure_le_lintegral μ hp (by positivity) measurableSet_ball hpt
  have hBe : ENNReal.ofReal ((2 * CJ) ^ p * 2 ^ m₁) = ((B * 2 ^ m₁ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat, hB]
    push_cast
    rfl
  rw [hBe] at hE
  have hball : μ (ball u (1 / L)) ≤
      2 ^ m₁ * ENNReal.ofReal (y ^ m₁) * (D ^ 3 * μ (ball w a)) :=
    measure_ball_one_div_le h hm₁.le hL u w
  calc ‖P‖ₑ ^ p * μ (ball u (1 / L))
      ≤ ENNReal.ofReal (S ^ p) *
          (2 ^ m₁ * ENNReal.ofReal (y ^ m₁) * (D ^ 3 * μ (ball w a))) := by
        rw [hPe]
        gcongr
    _ = (2 ^ m₁ * D ^ 3) * (ENNReal.ofReal (S ^ p * y ^ m₁) * μ (ball w a)) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        ring
    _ ≤ (2 ^ m₁ * D ^ 3) * ((B * 2 ^ m₁ : ℝ≥0) * I) := by gcongr
    _ = _ := by
        push_cast
        ring

/-- **Weighted sub-mean value property** on `𝕊^d`: for every `p > 0`, `D` and `m` there is
`A` such that `|Q u|^p μ (B(u, 1/L)) ≤ A ∫ |Q v|^p (1 + L ‖u - v‖) ^ (-m) dμ v` for every doubling
measure `μ` with constant `D`, every `L`, every `Q` of degree at most `L` and every `u`.
For `L = 0` the left side is `0`, by the convention `1 / 0 = 0`. -/
theorem exists_rpow_eNorm_mul_measure_ball_le {p : ℝ} (hp : 0 < p) (D : ℝ≥0) (m : ℕ) :
    ∃ A : ℝ≥0, ∀ (μ : Measure (Sph d)), IsDoubling μ D → ∀ (L : ℕ), ∀ Q ∈ spherePolys d L,
      ∀ u : Sph d, ‖Q u‖ₑ ^ p * μ (ball u (1 / L)) ≤
          A * ∫⁻ v, ‖Q v‖ₑ ^ p * ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹) ∂μ := by
  obtain ⟨A, hA⟩ := exists_peak_mul_le hp D m
  refine ⟨A, fun μ hμ L Q hQ u ↦ ?_⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  obtain ⟨J, -, hJ, -, h⟩ := hA L hL u
  refine le_trans ?_ (h μ hμ Q hQ)
  gcongr
  have := (Q * J).norm_coe_le_norm u
  rw [mul_apply, hJ, mul_one] at this
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal this

end AnalysisToolkit
