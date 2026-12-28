/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Pluripotential.Envelope
import AnalysisToolkit.Pluripotential.RealPoints

/-!
# The extremal function of a convex body of `ℝⁿ`

For a convex set `L ⊆ ℝⁿ ⊆ ℂⁿ` with interior points, the envelope of the weight `0` on `L`, which is
twice the usual extremal function of `L`, is continuous (`continuous_polyEnvelope_convex`).

The one variable tool is the Bernstein–Walsh inequality on a segment, obtained from the inequality
on the disc by the Joukowski substitution `ζ = r (w + w⁻¹) / 2`: it gives growth near the segment
(`norm_eval_le_exp`) and an extrapolation from `[τ, 1]` to `0` (`norm_eval_zero_le`). Applied on
real lines through an interior point, it gives the bound of all competitors
(`hasGrowthBound_of_interior`) and their uniform smallness near `L`; translating competitors then
gives the uniform continuity of the envelope.

**Provenance.** `Pluripotential/ConvexBody.lean` of MR4348905 (same author, Apache-2.0). The lemmas
on the inclusion of `ℝⁿ` are in `Pluripotential.RealPoints`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace AnalysisToolkit.Pluripotential

variable {n : ℕ}

/-- Bernstein–Walsh on `[-r, r]` in the Joukowski coordinate `ζ = r (w + w⁻¹) / 2`. -/
private theorem norm_eval_joukowski_le {q : Polynomial ℂ} {d : ℕ} (hd : q.natDegree ≤ d)
    {r M : ℝ} (hr : 0 < r) (hM : ∀ t : ℝ, |t| ≤ r → ‖q.eval (t : ℂ)‖ ≤ M) {w : ℂ}
    (hw : 1 ≤ ‖w‖) : ‖q.eval (r * ((w + w⁻¹) / 2))‖ ≤ M * ‖w‖ ^ d := by
  set Q : Polynomial ℂ := ∑ k ∈ Finset.range (d + 1), Polynomial.C (q.coeff k * (r / 2) ^ k) *
    (Polynomial.X ^ (d - k) * (Polynomial.X ^ 2 + 1) ^ k) with hQ
  have hQdeg : Q.natDegree ≤ 2 * d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hk' : k ≤ d := Finset.mem_range_succ_iff.1 hk
    have h2 : (Polynomial.X ^ 2 + 1 : Polynomial ℂ).natDegree ≤ 2 := by compute_degree
    have h3 : ((Polynomial.X ^ 2 + 1 : Polynomial ℂ) ^ k).natDegree ≤ k * 2 :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ h2)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
    rw [Polynomial.natDegree_X_pow]
    omega
  have hQeval : ∀ v : ℂ, v ≠ 0 → Q.eval v = v ^ d * q.eval (r * ((v + v⁻¹) / 2)) := by
    intro v hv
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), hQ, Polynomial.eval_finsetSum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ d := Finset.mem_range_succ_iff.1 hk
    have h1 : (r : ℂ) * ((v + v⁻¹) / 2) = r / 2 * (v ^ 2 + 1) / v := by
      field_simp
    have h2 : v ^ d = v ^ (d - k) * v ^ k := (pow_sub_mul_pow v hk').symm
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_one]
    rw [h1, h2]
    simp only [div_pow, mul_pow]
    field_simp
  have hcircle : ∀ v : ℂ, ‖v‖ = 1 → ‖Q.eval v‖ ≤ M := by
    intro v hv
    have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
    have h1 : (v + v⁻¹) / 2 = (v.re : ℂ) := by
      rw [Complex.inv_eq_conj hv, Complex.add_conj]
      push_cast
      ring
    rw [hQeval v hv0, norm_mul, norm_pow, hv, one_pow, one_mul, h1, ← Complex.ofReal_mul]
    refine hM _ ?_
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (hv ▸ Complex.abs_re_le_norm v)
  have hw0 : 0 < ‖w‖ := zero_lt_one.trans_le hw
  have h := norm_eval_le_of_norm_le_circle hQdeg hcircle w
  rw [hQeval w (norm_pos_iff.1 hw0), norm_mul, norm_pow, max_eq_right hw] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) (pow_pos hw0 d)
  rw [two_mul, pow_add]
  ring

/-- Every `ζ` is `(w + w⁻¹) / 2` with `1 ≤ |w|`. Adapted from `exists_jouk` of
`MR3805019/RealSampling/Extremal/LowerBound.lean`. -/
private theorem exists_joukowski (ζ : ℂ) : ∃ w : ℂ, 1 ≤ ‖w‖ ∧ ζ = (w + w⁻¹) / 2 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (ζ ^ 2 - 1) two_pos
  have hmul : (ζ + s) * (ζ - s) = 1 := by linear_combination -hs
  obtain ⟨w, hw1, hwζ⟩ : ∃ w : ℂ, 1 ≤ ‖w‖ ∧ w ^ 2 - 2 * ζ * w + 1 = 0 := by
    rcases le_total 1 ‖ζ + s‖ with h | h
    · exact ⟨ζ + s, h, by linear_combination hs⟩
    · refine ⟨ζ - s, ?_, by linear_combination hs⟩
      have h1 : ‖ζ + s‖ * ‖ζ - s‖ = 1 := by rw [← norm_mul, hmul, norm_one]
      nlinarith [norm_nonneg (ζ - s), norm_nonneg (ζ + s)]
  have hw0 : w ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hw1)
  refine ⟨w, hw1, ?_⟩
  field_simp
  linear_combination -hwζ

/-- Bernstein–Walsh inequality on a segment, near the segment and outside: if `|q| ≤ M` on
`[-r, r]` and `deg q ≤ d`, then `|q ζ| ≤ M e^{d |ζ| / r}`. -/
theorem norm_eval_le_exp {q : Polynomial ℂ} {d : ℕ} (hd : q.natDegree ≤ d) {r M : ℝ} (hr : 0 < r)
    (hM : ∀ t : ℝ, |t| ≤ r → ‖q.eval (t : ℂ)‖ ≤ M) (ζ : ℂ) :
    ‖q.eval ζ‖ ≤ M * Real.exp (d * (‖ζ‖ / r)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hr.le))
  obtain ⟨w, hw, hζ⟩ := exists_joukowski (ζ / r)
  have hw0 : 0 < ‖w‖ := zero_lt_one.trans_le hw
  have hζ' : (r : ℂ) * ((w + w⁻¹) / 2) = ζ := by
    rw [← hζ, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  have h := norm_eval_joukowski_le hd hr hM hw
  rw [hζ'] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hM0)
  rw [Real.exp_natCast_mul]
  refine pow_le_pow_left₀ hw0.le ?_ d
  have h1 : ‖w‖ - ‖w‖⁻¹ ≤ 2 * (‖ζ‖ / r) := by
    have h := norm_sub_norm_le w (-w⁻¹)
    rw [norm_neg, norm_inv, sub_neg_eq_add] at h
    have h3 : w + w⁻¹ = 2 * (ζ / r) := by
      rw [hζ]
      ring
    rwa [h3, norm_mul, Complex.norm_two, norm_div, Complex.norm_of_nonneg hr.le] at h
  have h2 : Real.log ‖w‖ ≤ Real.sinh (Real.log ‖w‖) := Real.self_le_sinh_iff.2 (Real.log_nonneg hw)
  rw [Real.sinh_log hw0] at h2
  rw [← Real.log_le_iff_le_exp hw0]
  linarith

/-- Extrapolation from `[τ, 1]` to `0`: if `deg q ≤ d` and `|q| ≤ M` on `[τ, 1]`, `0 < τ < 1`, then
`|q 0| ≤ M ((1 + √τ) / (1 - √τ))^d`. -/
theorem norm_eval_zero_le {q : Polynomial ℂ} {d : ℕ} (hd : q.natDegree ≤ d) {τ M : ℝ}
    (hτ : 0 < τ) (hτ1 : τ < 1) (hM : ∀ t ∈ Icc τ 1, ‖q.eval (t : ℂ)‖ ≤ M) :
    ‖q.eval 0‖ ≤ M * ((1 + √τ) / (1 - √τ)) ^ d := by
  set c : ℝ := (1 + τ) / 2 with hc
  set h : ℝ := (1 - τ) / 2 with hh
  set p : Polynomial ℂ := q.comp (Polynomial.C (c : ℂ) + Polynomial.C (h : ℂ) * Polynomial.X)
    with hp
  have hpeval : ∀ x : ℂ, p.eval x = q.eval (c + h * x) := fun x ↦ by
    simp [hp, Polynomial.eval_comp]
  have hpdeg : p.natDegree ≤ d := by
    have h1 : (Polynomial.C (c : ℂ) + Polynomial.C (h : ℂ) * Polynomial.X).natDegree ≤ 1 := by
      compute_degree
    exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul hd h1).trans_eq (mul_one d))
  have hpM : ∀ t : ℝ, |t| ≤ 1 → ‖p.eval (t : ℂ)‖ ≤ M := by
    intro t ht
    rw [abs_le] at ht
    rw [hpeval]
    have h0 : 0 ≤ h := by rw [hh]; linarith
    have h1 := mul_le_mul_of_nonneg_left ht.1 h0
    have h2 := mul_le_mul_of_nonneg_left ht.2 h0
    have := hM (c + h * t) ⟨by linarith, by linarith⟩
    exact_mod_cast this
  have hs1 : √τ < 1 := by rwa [Real.sqrt_lt' one_pos, one_pow]
  have hs0 : 0 ≤ √τ := Real.sqrt_nonneg τ
  have hs2 : √τ ^ 2 = τ := Real.sq_sqrt hτ.le
  set a : ℝ := (1 + √τ) / (1 - √τ) with ha
  have ha1 : 1 ≤ a := by
    rw [ha, le_div_iff₀ (by linarith)]
    linarith
  have hna : ‖-(a : ℂ)‖ = a := by
    rw [norm_neg, Complex.norm_of_nonneg (zero_le_one.trans ha1)]
  have key : c + h * ((-a + (-a)⁻¹) / 2) = 0 := by
    have h1 : 1 - √τ ≠ 0 := by linarith
    have h2 : 1 + √τ ≠ 0 := by positivity
    rw [hc, hh, ha]
    field_simp
    linear_combination (-4 : ℝ) * hs2
  have := norm_eval_joukowski_le hpdeg one_pos hpM (w := -(a : ℂ)) (by rw [hna]; exact ha1)
  rw [hna, hpeval, Complex.ofReal_one, one_mul] at this
  have key' : (c : ℂ) + h * ((-(a : ℂ) + (-(a : ℂ))⁻¹) / 2) = 0 := by exact_mod_cast key
  rwa [key'] at this

/-- Real and imaginary parts of a point of `ℂⁿ`. -/
private theorem exists_eq_toCn_add (z : Cn n) :
    ∃ c d : Rn n, z = toCn c + Complex.I • toCn d ∧ ‖c‖ ≤ ‖z‖ ∧ ‖d‖ ≤ ‖z‖ :=
  ⟨reCn z, imCn z, (toCn_reCn_add_I_smul z).symm, norm_reCn_le z, norm_imCn_le z⟩

/-- A polynomial of degree at most `m` which is at most `1` at the real points
`x + c + t d`, `|t| ≤ r`, is at most `e^{m / r}` at `x + c + i d`. -/
private theorem norm_polyEval_le_exp {p : MvPolynomial (Fin n) ℂ} {m : ℕ} (hp : p.totalDegree ≤ m)
    (x c d : Rn n) {r : ℝ} (hr : 0 < r)
    (h : ∀ t : ℝ, |t| ≤ r → ‖polyEval p (toCn (x + c + t • d))‖ ≤ 1) :
    ‖polyEval p (toCn x + (toCn c + Complex.I • toCn d))‖ ≤ Real.exp (m * (1 / r)) := by
  obtain ⟨q, hq, hqe⟩ := exists_polynomial_line hp (toCn (x + c)) (toCn d)
  have := norm_eval_le_exp hq hr (M := 1) (fun t ht ↦ by
    rw [hqe, ← toCn_smul, ← toCn_add]
    exact h t ht) Complex.I
  rwa [hqe, one_mul, Complex.norm_I, toCn_add, add_assoc] at this

/-- A competitor for the weight `0` is at most one in modulus on `S`. -/
private theorem IsCompetitor.norm_le_one {S : Set (Cn n)} {m : ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hp : IsCompetitor S (fun _ ↦ 0) m p) {w : Cn n} (hw : w ∈ S) : ‖polyEval p w‖ ≤ 1 := by
  have := hp.sq_norm_le w hw
  rw [mul_zero, Real.exp_zero] at this
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 this

variable {L : Set (Rn n)}

/-- If `L ⊆ ℝⁿ` has interior points, the competitors for the weight `0` on `L` satisfy a uniform
bound of logarithmic growth. -/
theorem hasGrowthBound_of_interior (hL : (interior L).Nonempty) :
    HasGrowthBound (toCn '' L) fun _ ↦ 0 := by
  obtain ⟨a, ha⟩ := hL
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 ha)
  set r : ℝ := ρ / 2 with hr
  have hr0 : 0 < r := by positivity
  set K : ℝ := 1 + 2 / r ^ 2 + 2 * ‖toCn a‖ ^ 2 / r ^ 2 with hK
  refine ⟨2 + Real.log K, fun m p hp z ↦ ?_⟩
  have hsmall : ∀ y ∈ closedBall (toCn a) r, ‖polyEval p y‖ ^ 2 ≤ Real.exp (m * 2) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    obtain ⟨c, d, hcd, hc, hd⟩ := exists_eq_toCn_add (y - toCn a)
    have := norm_polyEval_le_exp hp.totalDegree_le a c d one_pos fun t ht ↦ by
      refine hp.norm_le_one (mem_image_of_mem _ (hball ?_))
      rw [mem_closedBall, dist_eq_norm, add_assoc, add_sub_cancel_left]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul ht (hd.trans hy) (norm_nonneg d) zero_le_one
      linarith [hc.trans hy]
    rw [← hcd, add_sub_cancel, div_one, mul_one] at this
    refine (pow_le_pow_left₀ (norm_nonneg _) this 2).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    ring_nf
  refine (sq_norm_polyEval_le hp.totalDegree_le hr0 hsmall z).trans (Real.exp_le_exp.2 ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
  have hK0 : 0 < K := by positivity
  set X : ℝ := ‖z - toCn a‖ / r with hX
  have hmax : max 1 X ^ 2 ≤ K * (1 + ‖z‖ ^ 2) := by
    have h1 : max 1 X ^ 2 ≤ 1 + X ^ 2 := by
      rcases le_total X 1 with h | h
      · rw [max_eq_left h]
        nlinarith [sq_nonneg X]
      · rw [max_eq_right h]
        linarith
    have h2 : X ^ 2 ≤ (2 / r ^ 2) * ‖z‖ ^ 2 + 2 * ‖toCn a‖ ^ 2 / r ^ 2 := by
      have h3 : ‖z - toCn a‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖toCn a‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z (toCn a)) 2
        nlinarith [sq_nonneg (‖z‖ - ‖toCn a‖)]
      rw [hX, div_pow]
      refine (div_le_div_of_nonneg_right h3 (sq_nonneg r)).trans_eq ?_
      ring
    have h4 : 0 ≤ 2 / r ^ 2 := by positivity
    have h5 : 0 ≤ 2 * ‖toCn a‖ ^ 2 / r ^ 2 := by positivity
    have h6 := mul_nonneg h5 (sq_nonneg ‖z‖)
    rw [hK]
    nlinarith [sq_nonneg ‖z‖]
  have hlog := Real.log_le_log (by positivity) hmax
  rw [Real.log_pow, Real.log_mul hK0.ne' (by positivity), Nat.cast_ofNat] at hlog
  rw [logWeight]
  linarith

/-- Small values of `log ((1 + √τ) / (1 - √τ))`. -/
private theorem exists_log_one_add_sqrt_div_lt {c : ℝ} (hc : 0 < c) :
    ∃ τ : ℝ, Real.log ((1 + √τ) / (1 - √τ)) < c ∧ 0 < τ ∧ τ < 1 := by
  have hcont : ContinuousAt (fun τ : ℝ ↦ Real.log ((1 + √τ) / (1 - √τ))) 0 := by
    refine ContinuousAt.log (ContinuousAt.div (by fun_prop) (by fun_prop) ?_) ?_ <;> simp
  have h1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Real.log ((1 + √τ) / (1 - √τ)) < c :=
    nhdsWithin_le_nhds (hcont.eventually_lt_const (by simpa using hc))
  exact (h1.and (Ioo_mem_nhdsGT one_pos)).exists

/-- In a convex set containing the ball of radius `ρ` around `a`, the segment from `b` to `a`
has a neighbourhood which grows linearly. -/
private theorem add_smul_sub_add_mem (hc : Convex ℝ L) {a b y : Rn n} {ρ τ t : ℝ} (hρ : 0 ≤ ρ)
    (hball : closedBall a ρ ⊆ L) (hb : b ∈ L) (hτ0 : 0 < τ) (ht : t ∈ Icc τ 1)
    (hy : ‖y‖ ≤ τ * ρ) : b + t • (a - b) + y ∈ L := by
  have ht0 : 0 < t := hτ0.trans_le ht.1
  have hmem : a + t⁻¹ • y ∈ L := by
    refine hball ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
      Real.norm_of_nonneg ht0.le, inv_mul_le_iff₀ ht0]
    exact hy.trans (mul_le_mul_of_nonneg_right ht.1 hρ)
  have := hc hb hmem (sub_nonneg.2 ht.2) ht0.le (sub_add_cancel 1 t)
  convert this using 1
  rw [smul_add, smul_inv_smul₀ ht0.ne']
  module

/-- The competitors are uniformly small near a convex body. -/
private theorem exists_norm_polyEval_le (hc : Convex ℝ L) (hi : (interior L).Nonempty) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ m p, IsCompetitor (toCn '' L) (fun _ ↦ 0) m p → ∀ b ∈ L,
      ∀ v : Cn n, ‖v‖ < δ → ‖polyEval p (toCn b + v)‖ ≤ Real.exp (m * ε) := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 ha)
  obtain ⟨τ, hτε, hτ0, hτ1⟩ := exists_log_one_add_sqrt_div_lt (half_pos hε)
  have hτρ : 0 < τ * ρ := mul_pos hτ0 hρ
  set δ : ℝ := min (τ * ρ / 2) (ε * (τ * ρ) / 4)
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  set r : ℝ := τ * ρ / (2 * δ) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : 1 ≤ r := by
    rw [hr, le_div_iff₀ (by positivity)]
    linarith [min_le_left (τ * ρ / 2) (ε * (τ * ρ) / 4)]
  have hrε : 1 / r ≤ ε / 2 := by
    rw [hr, one_div_div, div_le_iff₀ hτρ]
    linarith [min_le_right (τ * ρ / 2) (ε * (τ * ρ) / 4)]
  refine ⟨δ, hδ0, fun m p hp b hb v hv ↦ ?_⟩
  obtain ⟨c, d, rfl, hcv, hdv⟩ := exists_eq_toCn_add v
  have hseg : ∀ t ∈ Icc τ 1, ∀ y : Rn n, ‖y‖ ≤ τ * ρ → b + t • (a - b) + y ∈ L := fun t ht y hy ↦
    add_smul_sub_add_mem hc hρ.le hball hb hτ0 ht hy
  have hnear : ∀ t ∈ Icc τ 1, ‖polyEval p (toCn (b + t • (a - b)) +
      (toCn c + Complex.I • toCn d))‖ ≤ Real.exp (m * (1 / r)) := by
    intro t ht
    refine norm_polyEval_le_exp hp.totalDegree_le _ c d hr0 fun s hs ↦
      hp.norm_le_one (mem_image_of_mem _ ?_)
    rw [add_assoc]
    refine hseg t ht _ ((norm_add_le _ _).trans ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := mul_le_mul hs (hdv.trans hv.le) (norm_nonneg d) hr0.le
    have h2 : δ ≤ r * δ := le_mul_of_one_le_left hδ0.le hr1
    have h3 : r * δ = τ * ρ / 2 := by
      rw [hr]
      field_simp
    linarith [hcv.trans hv.le]
  obtain ⟨q, hq, hqe⟩ := exists_polynomial_line hp.totalDegree_le
    (toCn b + (toCn c + Complex.I • toCn d)) (toCn (a - b))
  have h0 := norm_eval_zero_le hq hτ0 hτ1
    (M := Real.exp (m * (1 / r))) fun t ht ↦ by
      rw [hqe, ← toCn_smul, add_right_comm, ← toCn_add]
      exact hnear t ht
  rw [hqe, zero_smul, add_zero] at h0
  refine h0.trans ?_
  have hs1 : √τ < 1 := by rwa [Real.sqrt_lt' one_pos, one_pow]
  have hpos : 0 < (1 + √τ) / (1 - √τ) := div_pos (by positivity) (sub_pos.2 hs1)
  have hA : (1 + √τ) / (1 - √τ) ≤ Real.exp (ε / 2) := (Real.log_le_iff_le_exp hpos).1 hτε.le
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hA m)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add, ← mul_add]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m))

/-- The envelope of the weight `0` on a convex set `L ⊆ ℝⁿ` with interior points is continuous on
`ℂⁿ`. It is twice the usual extremal function of `L`. -/
theorem continuous_polyEnvelope_convex (hc : Convex ℝ L) (hi : (interior L).Nonempty) :
    Continuous (polyEnvelope (toCn '' L) fun _ ↦ 0) := by
  set S : Set (Cn n) := toCn '' L
  have hg : HasGrowthBound S fun _ ↦ 0 := hasGrowthBound_of_interior hi
  have hbdd : BddBelow ((fun _ : Cn n ↦ (0 : ℝ)) '' S) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  refine (Metric.uniformContinuous_iff.2 fun ε hε ↦ ?_).continuous
  obtain ⟨δ, hδ, hsmall⟩ := exists_norm_polyEval_le hc hi (show 0 < ε / 4 by positivity)
  have key : ∀ z h : Cn n, ‖h‖ < δ →
      polyEnvelope S (fun _ ↦ 0) (z + h) ≤ polyEnvelope S (fun _ ↦ 0) z + ε / 2 := by
    intro z h hh
    refine polyEnvelope_le hbdd fun m p hp ↦ ?_
    obtain ⟨q, hq, hqe⟩ := exists_translate hp.totalDegree_le h
    set k : ℂ := (Real.exp (-(m * (ε / 4))) : ℂ)
    have hnk : ‖k‖ = Real.exp (-(m * (ε / 4))) := Complex.norm_of_nonneg (Real.exp_pos _).le
    have heval : ∀ y, ‖polyEval (MvPolynomial.C k * q) y‖ =
        Real.exp (-(m * (ε / 4))) * ‖polyEval p (y + h)‖ := fun y ↦ by
      rw [← hnk, ← hqe]
      simp [polyEval]
    have hcomp : IsCompetitor S (fun _ ↦ 0) m (MvPolynomial.C k * q) := by
      refine ⟨hp.one_le, ?_, ?_⟩
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact hq
      · rintro _ ⟨b, hb, rfl⟩
        rw [mul_zero, Real.exp_zero, heval]
        refine pow_le_one₀ (by positivity) ?_
        rw [Real.exp_neg, inv_mul_le_one₀ (Real.exp_pos _)]
        exact hsmall m p hp b hb h hh
    have := hcomp.sq_norm_le_exp hg z
    rw [heval, mul_pow, ← Real.exp_natCast_mul] at this
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (Real.exp_pos (((2 : ℕ) : ℝ) * -(m * (ε / 4))))
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩
  rw [dist_eq_norm] at hxy
  have h1 := key y (x - y) hxy
  have h2 := key x (y - x) (by rwa [norm_sub_rev])
  rw [add_sub_cancel] at h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end AnalysisToolkit.Pluripotential
