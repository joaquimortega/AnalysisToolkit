/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Spectral.Smoothing

/-!
# Decay of the kernels of multipliers from finite propagation speed

For a complete spectral system whose operators `cos (t √(-Δ))` have finite propagation speed and
whose band-limited functions satisfy the sup bound in dimension `m`, the kernels
`∑ H(freq i / L) φ_i(z) φ_i(w)` are at most `C L^m (1 + L d(z, w))^{-N}`, and with the Lipschitz
bound they are Lipschitz at distances `1 / L`. The multiplier `H` needs only to vanish for
`1 ≤ |x|` and to have Fourier tails of order `N`; this holds for every smooth even such `H`
and for every `N`.

## Main definitions and results

* `HasFourierTail H N`: the property of `H` that is used.
* `hasFourierTail_of_decay`, `IsMultiplier.hasFourierTail`: sufficient conditions.
* `SpectralSystem.kernel_decay_of_hasFourierTail`, `SpectralSystem.kernel_decay_of_propagation`.
* `SpectralSystem.kernel_lipschitz_of_hasFourierTail`,
  `SpectralSystem.kernel_lipschitz_of_propagation`.

## Implementation notes

In both estimates the times are cut at `|t| = L d(z, w) / c - 5 - 2 / c`, for radii of the balls
`1 / n` with `n ≥ 4 L / c`; no separate case is needed for small `L d(z, w)`.

**Provenance.** MR2956935, `BeurlingLandau/Kernel.lean`, with the form for multipliers with Fourier
tails of MR3010851 (same author, Apache-2.0). Changes: names of the library; the Lipschitz bound is
also given for multipliers with Fourier tails; a pseudometric space instead of a compact metric
space, and any measure that is positive on open sets instead of a finite one.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace AnalysisToolkit.Spectral

/-- A continuous function with `|g t| ≤ C (1 + |t|)⁻²` is integrable. -/
private theorem integrable_of_decay {g : ℝ → ℝ} (hgc : Continuous g)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ t, |g t| ≤ C / (1 + |t|) ^ 2) : Integrable g := by
  obtain ⟨C, -, h⟩ := h
  have h2 : Integrable fun t : ℝ ↦ (1 + ‖t‖) ^ (-(2 : ℝ)) := integrable_one_add_norm (by simp)
  refine Integrable.mono' (h2.const_mul C) hgc.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv, Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact h t

/-- The tails of an integrable function with fast decay. -/
private theorem exists_tail {g : ℝ → ℝ} (hg : Integrable g) {N : ℕ} {C : ℝ} (hC : 0 < C)
    (hgd : ∀ t, |g t| ≤ C / (1 + |t|) ^ (N + 2)) :
    ∃ J : ℝ, 0 < J ∧ ∀ T : ℝ, ∫ t in {t | T ≤ |t|}, |g t| ≤ J / (1 + max T 0) ^ N := by
  set w : ℝ → ℝ := fun t ↦ (1 + ‖t‖) ^ (-(2 : ℝ)) with hw
  have hwi : Integrable w := integrable_one_add_norm (by simp)
  have hw0 : ∀ t, 0 ≤ w t := fun t ↦ Real.rpow_nonneg (by positivity) _
  have : 0 ≤ ∫ t, w t := integral_nonneg hw0
  refine ⟨C * (∫ t, w t) + 1, by positivity, fun T ↦ ?_⟩
  set s : Set ℝ := {t | T ≤ |t|}
  have hsm : MeasurableSet s := measurableSet_le measurable_const continuous_abs.measurable
  set K : ℝ := C / (1 + max T 0) ^ N with hK
  have hm : 0 < 1 + max T 0 := by positivity
  have hK0 : 0 ≤ K := div_nonneg hC.le (pow_nonneg hm.le _)
  have h1 : ∫ t in s, |g t| ≤ ∫ t in s, K * w t := by
    refine setIntegral_mono_on hg.abs.integrableOn (hwi.const_mul _).integrableOn hsm
      fun t ht ↦ ?_
    have ht' : max T 0 ≤ |t| := max_le ht (abs_nonneg _)
    have e : w t = ((1 + |t|) ^ 2)⁻¹ := by
      simp only [hw, Real.norm_eq_abs]
      rw [Real.rpow_neg (by positivity), Real.rpow_two]
    refine (hgd t).trans ?_
    rw [e, hK, pow_add, div_mul_eq_div_div, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (sq_nonneg _))
    exact div_le_div_of_nonneg_left hC.le (pow_pos hm _)
      (pow_le_pow_left₀ hm.le (by linarith) _)
  have h2 : ∫ t in s, K * w t ≤ K * ∫ t, w t := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hwi (Eventually.of_forall hw0)) hK0
  refine (h1.trans h2).trans ?_
  rw [hK, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hm.le _)

/-- `H` is `Φ²` times the cosine transform of an integrable `g`, where `(η, Φ)` is a localizer and
the integral of `|g|` over `T ≤ |t|` is at most `J (1 + max T 0)^{-N}`. The decay of order `N` of
the kernels of `H` uses only this property of `H`. -/
def HasFourierTail (H : ℝ → ℝ) (N : ℕ) : Prop :=
  ∃ η Φ g : ℝ → ℝ, ∃ J : ℝ, IsLocalizer η Φ ∧ Integrable g ∧
    (∀ x, H x = Φ x ^ 2 * ∫ t, g t * Real.cos (t * x)) ∧ 0 < J ∧
    ∀ T : ℝ, ∫ t in {t | T ≤ |t|}, |g t| ≤ J / (1 + max T 0) ^ N

/-- A continuous `g` with `|g t| ≤ C (1 + |t|)^{-(N+2)}` has tails of order `T^{-N}`. -/
theorem hasFourierTail_of_decay {H η Φ g : ℝ → ℝ}
    (hΦ : IsLocalizer η Φ)
    (hgc : Continuous g) {N : ℕ} {C : ℝ}
    (hg : ∀ t, |g t| ≤ C / (1 + |t|) ^ (N + 2))
    (hHg : ∀ x, H x = Φ x ^ 2 * ∫ t, g t * Real.cos (t * x)) : HasFourierTail H N := by
  wlog hC : 0 < C generalizing C
  · refine this (C := max C 1) (fun t ↦ (hg t).trans ?_) (lt_max_of_lt_right one_pos)
    exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have hgi : Integrable g := integrable_of_decay hgc ⟨C, hC, fun t ↦ (hg t).trans
    (div_le_div_of_nonneg_left hC.le (by positivity)
      (pow_le_pow_right₀ (by linarith [abs_nonneg t]) (Nat.le_add_left 2 N)))⟩
  obtain ⟨J, hJ, htail⟩ := exists_tail hgi hC hg
  exact ⟨η, Φ, g, J, hΦ, hgi, hHg, hJ, htail⟩

/-- Every multiplier has Fourier tails of every order. -/
theorem IsMultiplier.hasFourierTail {H : ℝ → ℝ}
    (hH : IsMultiplier H) (N : ℕ) :
    HasFourierTail H N := by
  obtain ⟨η, Φ, hΦ⟩ := exists_isLocalizer
  obtain ⟨g, hgc, hgd, hHg⟩ := hH.exists_fourier hΦ
  obtain ⟨Cg, -, hg2⟩ := hgd (N + 2)
  exact hasFourierTail_of_decay hΦ hgc hg2 hHg

namespace SpectralSystem

/-- The support of a difference of functions supported in balls with near centres. -/
private theorem dist_lt_of_sub_ne_zero {M : Type*} [PseudoMetricSpace M] {X X' : M → ℝ} {z z' : M}
    {ρ d : ℝ} (h : ∀ x, X x ≠ 0 → dist z x < ρ) (h' : ∀ x, X' x ≠ 0 → dist z' x < ρ) (hd : 0 ≤ d)
    (hz : dist z z' ≤ d) (x : M) (hx : (X - X') x ≠ 0) : dist z x < ρ + d := by
  by_cases h0 : X x = 0
  · have h1 := h' x fun h1 ↦ hx (by rw [Pi.sub_apply, h0, h1, sub_zero])
    linarith [dist_triangle z z' x]
  · linarith [h x h0]

/-- The threshold of times in the estimate of the kernels and the resulting decay. -/
private theorem one_div_threshold_le {c L d : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hd : 0 ≤ d) (N : ℕ)
    {J : ℝ} (hJ : 0 ≤ J) :
    J / (1 + max (L * d / c - 5 - 2 / c) 0) ^ N ≤ J * (6 * c + 3) ^ N / (1 + L * d) ^ N := by
  set T : ℝ := L * d / c - 5 - 2 / c with hT
  have hm : 0 < 1 + max T 0 := by positivity
  have h1 : 1 + L * d ≤ (6 * c + 3) * (1 + max T 0) := by
    have e : L * d = c * T + 5 * c + 2 := by
      rw [hT]
      field_simp
      ring
    have h2 : c * T ≤ c * max T 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le
    have h3 : 0 ≤ max T 0 := le_max_right _ _
    nlinarith
  have h4 : 0 ≤ 1 + L * d := by
    have := mul_nonneg hL hd
    linarith
  rw [div_le_div_iff₀ (pow_pos hm _) (pow_pos (by positivity) _), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4 h1 _) hJ

/-- For `n ≥ 4 L / c` the radius `1 / n` is at most `c / (4 L)`. -/
private theorem four_div_le {c L n : ℝ} (hc : 0 < c) (hL : 0 < L) (hn : 0 < n)
    (h : 4 * L / c ≤ n) : 4 * (1 / n) ≤ c / L := by
  rw [div_le_iff₀ hc] at h
  rw [mul_one_div, div_le_div_iff₀ hn hL, mul_comm c]
  exact h

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] {μ : Measure M}
  {S : SpectralSystem M μ}

/-- The terms of the kernel of a multiplier with `L < freq i` vanish. -/
private theorem tsum_kernel {H : ℝ → ℝ} (hH : ∀ x, 1 ≤ |x| → H x = 0) {L : ℝ} (hL : 0 < L)
    (a b : S.ι → ℝ) :
    ∑' i, H (S.freq i / L) * (a i * b i) = ∑ i ∈ S.idx L, H (S.freq i / L) * a i * b i := by
  rw [tsum_eq_sum (s := S.idx L)]
  · exact Finset.sum_congr rfl fun i _ ↦ by ring
  · intro i hi
    rw [S.mem_idx, not_le] at hi
    have : 1 ≤ |S.freq i / L| := by
      refine le_trans ?_ (le_abs_self _)
      rw [le_div_iff₀ hL, one_mul]
      exact hi.le
    rw [hH _ this, zero_mul]

variable [OpensMeasurableSpace M]

/-- The separation of the supports of the two smoothed functions, for radii `r ≤ c / (4 L)`. -/
private theorem threshold_le_dist_sub {c L d r : ℝ} (hc : 0 < c) (hL : 0 < L) (hr : 4 * r ≤ c / L) :
    c * (L * d / c - 5 - 2 / c) / L ≤ d - (2 * c / L + 2 * r + 2 / L) - (2 * c / L + 2 * r) := by
  have e : c * (L * d / c - 5 - 2 / c) / L = d - 5 * (c / L) - 2 / L := by
    field_simp
  have : 0 ≤ c / L := div_nonneg hc.le hL.le
  rw [e, mul_div_assoc]
  linarith

/-- **Decay of the kernels of multipliers** from finite propagation speed: for a complete system
with speed `c` and the sup bound in dimension `m`, if `H` vanishes for `1 ≤ |x|` and has Fourier
tails of order `N`, then
`|∑ H(freq i / L) φ_i(z) φ_i(w)| ≤ C L^m (1 + L d(z, w))^{-N}` for `1 ≤ L`. -/
theorem kernel_decay_of_hasFourierTail [μ.IsOpenPosMeasure] {c : ℝ} (hcomp : S.IsComplete)
    (hprop : S.HasPropagation c) {m : ℕ}
    (hsup : S.HasSupBound m) {H : ℝ → ℝ} (hH : ∀ x, 1 ≤ |x| → H x = 0)
    {N : ℕ} (hHN : HasFourierTail H N) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      ∀ z w : M, |S.multiplierKernel H L z w| ≤ C * L ^ m / (1 + L * dist z w) ^ N := by
  wlog hc : 0 < c generalizing c
  · exact this (hprop.mono (le_max_left c 1)) (lt_max_of_lt_right one_pos)
  obtain ⟨η, Φ, g, J, hΦ, hgi, hHg, hJ, htail⟩ := hHN
  obtain ⟨Cs, hCs, hs⟩ := hsup
  obtain ⟨Cn, hCn, hn⟩ := hcomp.exists_integral_sq_le hΦ m
  set G : ℝ → ℝ := fun x ↦ ∫ t, g t * Real.cos (t * x)
  refine ⟨Cn * Cs * (J * (6 * c + 3) ^ N), by positivity, fun L hL z w ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  set P : ℝ := Cn * Cs * L ^ m with hP
  have hP0 : 0 ≤ P := mul_nonneg (mul_nonneg hCn.le hCs.le) (pow_nonneg hL0.le _)
  have hlim := tendsto_sum_coef_normalizedIndicator (S := S) (μ := μ) H L z w
  refine le_of_tendsto hlim.abs ?_
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (4 * L / c)
  filter_upwards [eventually_ge_atTop n₀] with n hnn
  have hnL : 4 * L / c ≤ n := hn₀.trans (Nat.cast_le.2 hnn)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (div_pos (by linarith) hc) hnL
  have hsm : ∀ y : M, ∃ X : M → ℝ, MemLp X 2 μ ∧
      (∀ i, S.coef X i = Φ (S.freq i / L) * S.coef (normalizedIndicator μ y (1 / n)) i) ∧
      (∀ x, X x ≠ 0 → dist y x < 2 * c / L + 2 * (1 / n)) ∧ ∫ x, X x ^ 2 ∂μ ≤ P := by
    intro y
    obtain ⟨X, hX, hXc, hXs⟩ := hcomp.exists_localized_smoothing hc.le hprop hΦ hL0 y (1 / n)
    exact ⟨X, hX, hXc, hXs, hn L Cs hL _ X hX hXc fun Λ hΛ F hF ↦
      sum_coef_normalizedIndicator_le hCs.le hs y _ hΛ hF⟩
  obtain ⟨X, hX, hXc, hXs, hXn⟩ := hsm z
  obtain ⟨Y, hY, hYc, hYs, hYn⟩ := hsm w
  have hT : c * (L * dist z w / c - 5 - 2 / c) / L
      ≤ dist z w - (2 * c / L + 2 * (1 / n)) - (2 * c / L + 2 * (1 / n)) :=
    (threshold_le_dist_sub hc hL0 (four_div_le hc hL0 hn0 hnL)).trans
      (by linarith [div_nonneg zero_le_two hL0.le])
  have key := hcomp.abs_tsum_le_of_hasPropagation (G := G) hc hprop hgi (fun x ↦ rfl) hL0
    hX hY hXs hYs
    (P := P) (α := 1) zero_le_one (by rwa [one_pow, mul_one]) hYn hT
  have e : ∑' i, G (S.freq i / L) * (S.coef X i * S.coef Y i)
      = ∑ i ∈ S.idx L, H (S.freq i / L) *
        S.coef (normalizedIndicator μ z (1 / n)) i *
          S.coef (normalizedIndicator μ w (1 / n)) i := by
    rw [← tsum_kernel hH hL0]
    refine tsum_congr fun i ↦ ?_
    rw [hXc, hYc, hHg]
    ring
  rw [e, mul_one] at key
  refine (key.trans (mul_le_mul_of_nonneg_left ((htail _).trans
    (one_div_threshold_le hc hL0.le dist_nonneg N hJ.le)) hP0)).trans_eq ?_
  rw [hP]
  ring

/-- The kernels of a multiplier decay faster than any power of `L d(z, w)`, for a complete system
with finite propagation speed and the sup bound. -/
theorem kernel_decay_of_propagation [μ.IsOpenPosMeasure] {c : ℝ} (hcomp : S.IsComplete)
    (hprop : S.HasPropagation c) {m : ℕ}
    (hsup : S.HasSupBound m) {H : ℝ → ℝ} (hH : IsMultiplier H) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      ∀ z w : M, |S.multiplierKernel H L z w| ≤ C * L ^ m / (1 + L * dist z w) ^ N :=
  kernel_decay_of_hasFourierTail hcomp hprop hsup hH.eq_zero (hH.hasFourierTail N)

/-- The Lipschitz estimate at the level of the normalised indicators of the balls of radius `r`,
with the norms of the smoothed functions as hypotheses. -/
private theorem abs_sum_coef_sub_le {c : ℝ} (hc : 0 < c) (hcomp : S.IsComplete)
    (hprop : S.HasPropagation c) {H η Φ g : ℝ → ℝ} (hH : ∀ x, 1 ≤ |x| → H x = 0)
    (hΦ : IsLocalizer η Φ) (hgi : Integrable g)
    (hHg : ∀ x, H x = Φ x ^ 2 * ∫ t, g t * Real.cos (t * x)) {J : ℝ} (hJ : 0 < J) {N : ℕ}
    (htail : ∀ T : ℝ, ∫ t in {t | T ≤ |t|}, |g t| ≤ J / (1 + max T 0) ^ N) {L P : ℝ}
    (hL : 1 ≤ L) (hP0 : 0 ≤ P) {z z' w : M} (hzz : dist z z' ≤ 1 / L) {r : ℝ} (hr : 0 < r)
    (hrL : 4 * r ≤ c / L)
    (hnorm : ∀ X : M → ℝ, MemLp X 2 μ →
      (∀ i, S.coef X i = Φ (S.freq i / L) * S.coef (normalizedIndicator μ w r) i) →
        ∫ x, X x ^ 2 ∂μ ≤ P)
    (hnorm' : ∀ X : M → ℝ, MemLp X 2 μ →
      (∀ i, S.coef X i = Φ (S.freq i / L) *
        S.coef (normalizedIndicator μ z r - normalizedIndicator μ z' r) i) →
        ∫ x, X x ^ 2 ∂μ ≤ P * (L * (dist z z' + 2 * r)) ^ 2) :
    |(∑ i ∈ S.idx L, H (S.freq i / L) *
        S.coef (normalizedIndicator μ z r) i * S.coef (normalizedIndicator μ w r) i)
      - ∑ i ∈ S.idx L, H (S.freq i / L) *
        S.coef (normalizedIndicator μ z' r) i * S.coef (normalizedIndicator μ w r) i|
      ≤ P * (L * (dist z z' + 2 * r)) * (J * (6 * c + 3) ^ N / (1 + L * dist z w) ^ N) := by
  have hL0 : 0 < L := by linarith
  set G : ℝ → ℝ := fun x ↦ ∫ t, g t * Real.cos (t * x)
  set δ : ℝ := dist z z' + 2 * r
  have hδ0 : 0 < δ := add_pos_of_nonneg_of_pos dist_nonneg (by linarith)
  obtain ⟨X, hX, hXc, hXs⟩ := hcomp.exists_localized_smoothing hc.le hprop hΦ hL0 z r
  obtain ⟨X', hX', hXc', hXs'⟩ := hcomp.exists_localized_smoothing hc.le hprop hΦ hL0 z' r
  obtain ⟨Y, hY, hYc, hYs⟩ := hcomp.exists_localized_smoothing hc.le hprop hΦ hL0 w r
  have hDc : ∀ i, S.coef (X - X') i = Φ (S.freq i / L) *
      S.coef (normalizedIndicator μ z r - normalizedIndicator μ z' r) i := by
    intro i
    rw [coef_sub hX hX', coef_sub (memLp_normalizedIndicator _ _)
      (memLp_normalizedIndicator _ _), hXc, hXc', mul_sub]
  have hDs : ∀ x, (X - X') x ≠ 0 → dist z x < 2 * c / L + 2 * r + 2 / L :=
    dist_lt_of_sub_ne_zero hXs hXs' (div_pos two_pos hL0).le
      (hzz.trans (div_le_div_of_nonneg_right one_le_two hL0.le))
  have hT := threshold_le_dist_sub (d := dist z w) hc hL0 hrL
  have key := hcomp.abs_tsum_le_of_hasPropagation (G := G) hc hprop hgi (fun x ↦ rfl) hL0
    (hX.sub hX') hY hDs hYs (P := P) (α := L * δ) (mul_pos hL0 hδ0).le (hnorm' _ (hX.sub hX') hDc)
    (hnorm Y hY hYc) hT
  have e : ∑' i, G (S.freq i / L) * (S.coef (X - X') i * S.coef Y i)
      = (∑ i ∈ S.idx L, H (S.freq i / L) *
          S.coef (normalizedIndicator μ z r) i * S.coef (normalizedIndicator μ w r) i)
        - ∑ i ∈ S.idx L, H (S.freq i / L) *
          S.coef (normalizedIndicator μ z' r) i * S.coef (normalizedIndicator μ w r) i := by
    rw [← Finset.sum_sub_distrib]
    have : ∑' i, G (S.freq i / L) * (S.coef (X - X') i * S.coef Y i)
        = ∑' i, H (S.freq i / L) *
            (S.coef (normalizedIndicator μ z r - normalizedIndicator μ z' r) i *
              S.coef (normalizedIndicator μ w r) i) := by
      refine tsum_congr fun i ↦ ?_
      rw [hDc, hYc, hHg]
      ring
    rw [this, tsum_kernel hH hL0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coef_sub (memLp_normalizedIndicator _ _) (memLp_normalizedIndicator _ _)]
    ring
  rw [e] at key
  exact key.trans (mul_le_mul_of_nonneg_left ((htail _).trans
    (one_div_threshold_le hc hL0.le dist_nonneg N hJ.le)) (mul_nonneg hP0 (mul_pos hL0 hδ0).le))

/-- The `L²` norms of the smoothed normalised indicators of a ball and of the difference of two
balls, from the sup and Lipschitz bounds. -/
private theorem exists_integral_sq_indicator_le [μ.IsOpenPosMeasure] (hcomp : S.IsComplete) {m : ℕ}
    (hsup : S.HasSupBound m) (hlip : S.HasLipschitzBound m) {η Φ : ℝ → ℝ}
    (hΦ : IsLocalizer η Φ) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ L : ℝ, 1 ≤ L → ∀ (z z' w : M) (r : ℝ),
      (∀ X : M → ℝ, MemLp X 2 μ →
        (∀ i, S.coef X i = Φ (S.freq i / L) * S.coef (normalizedIndicator μ w r) i) →
          ∫ x, X x ^ 2 ∂μ ≤ Q * L ^ m) ∧
      ∀ X : M → ℝ, MemLp X 2 μ →
        (∀ i, S.coef X i = Φ (S.freq i / L) *
          S.coef (normalizedIndicator μ z r - normalizedIndicator μ z' r) i) →
          ∫ x, X x ^ 2 ∂μ ≤ Q * L ^ m * (L * (dist z z' + 2 * r)) ^ 2 := by
  obtain ⟨Cs, hCs, hs⟩ := hsup
  obtain ⟨Cl, hCl, hl⟩ := hlip
  obtain ⟨Cn, hCn, hn⟩ := hcomp.exists_integral_sq_le hΦ m
  obtain ⟨Cn', -, hn'⟩ := hcomp.exists_integral_sq_le hΦ (m + 2)
  set Q : ℝ := max (Cn * Cs) (Cn' * Cl)
  have hQ0 : 0 < Q := lt_max_of_lt_left (mul_pos hCn hCs)
  refine ⟨Q, hQ0, fun L hL z z' w r ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  refine ⟨fun Y hY hYc ↦ ?_, fun X hX hXc ↦ ?_⟩
  · refine (hn L Cs hL _ Y hY hYc fun Λ hΛ F hF ↦
      sum_coef_normalizedIndicator_le hCs.le hs w _ hΛ hF).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hL0.le _)
  · set δ : ℝ := dist z z' + 2 * r with hδ
    have h1 := hn' L (Cl * δ ^ 2) hL _ X hX hXc
      fun Λ hΛ F hF ↦ by
        refine (sum_coef_normalizedIndicator_sub_le hCl.le hl z z' _ hΛ hF).trans_eq ?_
        rw [hδ]
        ring
    refine h1.trans ?_
    have e1 : Cn' * (Cl * δ ^ 2) * L ^ (m + 2) = (Cn' * Cl) * (L ^ m * (L * δ) ^ 2) := by ring
    rw [e1, mul_assoc Q]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (pow_nonneg hL0.le _) (sq_nonneg _))

/-- **Lipschitz bound of the kernels of multipliers**: for a complete system with speed `c` and the
sup and Lipschitz bounds in dimension `m`, if `H` vanishes for `1 ≤ |x|` and has Fourier tails of
order `N`, then for `1 ≤ L` and `d(z, z') ≤ 1 / L` the difference of the kernels at `(z, w)` and
`(z', w)` is at most `C L^m (L d(z, z')) (1 + L d(z, w))^{-N}`. -/
theorem kernel_lipschitz_of_hasFourierTail [μ.IsOpenPosMeasure] {c : ℝ} (hcomp : S.IsComplete)
    (hprop : S.HasPropagation c) {m : ℕ} (hsup : S.HasSupBound m) (hlip : S.HasLipschitzBound m)
    {H : ℝ → ℝ} (hH : ∀ x, 1 ≤ |x| → H x = 0) {N : ℕ} (hHN : HasFourierTail H N) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ z z' w : M, dist z z' ≤ 1 / L →
      |S.multiplierKernel H L z w - S.multiplierKernel H L z' w| ≤
        C * L ^ m * (L * dist z z') / (1 + L * dist z w) ^ N := by
  wlog hc : 0 < c generalizing c
  · exact this (hprop.mono (le_max_left c 1)) (lt_max_of_lt_right one_pos)
  obtain ⟨η, Φ, g, J, hΦ, hgi, hHg, hJ, htail⟩ := hHN
  obtain ⟨Q, hQ0, hQ⟩ := exists_integral_sq_indicator_le hcomp hsup hlip hΦ
  refine ⟨Q * (J * (6 * c + 3) ^ N), by positivity, fun L hL z z' w hzz ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  set P : ℝ := Q * L ^ m with hP
  have hP0 : 0 ≤ P := mul_nonneg hQ0.le (pow_nonneg hL0.le _)
  have hlim : Tendsto (fun n : ℕ ↦
      (∑ i ∈ S.idx L, H (S.freq i / L) * S.coef (normalizedIndicator μ z (1 / n)) i *
        S.coef (normalizedIndicator μ w (1 / n)) i)
      - ∑ i ∈ S.idx L, H (S.freq i / L) * S.coef (normalizedIndicator μ z' (1 / n)) i *
        S.coef (normalizedIndicator μ w (1 / n)) i) atTop
      (𝓝 (S.multiplierKernel H L z w - S.multiplierKernel H L z' w)) :=
    (tendsto_sum_coef_normalizedIndicator H L z w).sub
      (tendsto_sum_coef_normalizedIndicator H L z' w)
  have hlim2 : Tendsto (fun n : ℕ ↦
      P * (L * (dist z z' + 2 * (1 / n))) * (J * (6 * c + 3) ^ N / (1 + L * dist z w) ^ N))
      atTop (𝓝 (P * (L * (dist z z' + 2 * 0)) *
        (J * (6 * c + 3) ^ N / (1 + L * dist z w) ^ N))) :=
    (((tendsto_one_div_atTop_nhds_zero_nat.const_mul 2).const_add _).const_mul L
      |>.const_mul P).mul_const _
  have hfin : |S.multiplierKernel H L z w - S.multiplierKernel H L z' w|
      ≤ P * (L * (dist z z' + 2 * 0)) * (J * (6 * c + 3) ^ N / (1 + L * dist z w) ^ N) := by
    refine le_of_tendsto_of_tendsto hlim.abs hlim2 ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (4 * L / c)
    filter_upwards [eventually_ge_atTop n₀] with n hnn
    have hnL : 4 * L / c ≤ n := hn₀.trans (Nat.cast_le.2 hnn)
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (div_pos (by linarith) hc) hnL
    have hr : (0 : ℝ) < 1 / n := one_div_pos.2 hn0
    exact abs_sum_coef_sub_le hc hcomp hprop hH hΦ hgi hHg hJ htail hL hP0 hzz hr
      (four_div_le hc hL0 hn0 hnL) (hQ L hL z z' w _).1 (hQ L hL z z' w _).2
  refine hfin.trans_eq ?_
  rw [hP]
  ring

/-- The Lipschitz bound of the kernels of a multiplier at distances at most `1 / L`, with decay
faster than any power of `L d(z, w)`. -/
theorem kernel_lipschitz_of_propagation [μ.IsOpenPosMeasure] {c : ℝ} (hcomp : S.IsComplete)
    (hprop : S.HasPropagation c) {m : ℕ} (hsup : S.HasSupBound m) (hlip : S.HasLipschitzBound m)
    {H : ℝ → ℝ} (hH : IsMultiplier H) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ z z' w : M, dist z z' ≤ 1 / L →
      |S.multiplierKernel H L z w - S.multiplierKernel H L z' w| ≤
        C * L ^ m * (L * dist z z') / (1 + L * dist z w) ^ N :=
  kernel_lipschitz_of_hasFourierTail hcomp hprop hsup hlip hH.eq_zero (hH.hasFourierTail N)

end SpectralSystem

end AnalysisToolkit.Spectral
