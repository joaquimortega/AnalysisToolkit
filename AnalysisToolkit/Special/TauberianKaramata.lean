/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Karamata's Tauberian theorem for Laplace sums

For nonnegative weights `a i` at real points `x i`, finitely many of them below each bound, the
behaviour of the Laplace sum `∑ a_i e^{-t x_i}` as `t → 0+` determines that of the counting function
`∑_{x_i ≤ X} a_i` as `X → ∞`: if `t^γ ∑ a_i e^{-t x_i} → κ`, then
`X^{-γ} ∑_{x_i ≤ X} a_i → κ / Γ(γ + 1)`. The theorem is of interest for `γ > 0`; for `γ = 0` it is
the convergence of `∑ a_i`, and for `γ < 0` the weights are `0`.

## Main results

* `karamata_tauberian_uniform`: the theorem uniformly in a parameter, for weights `a y i`.
* `karamata_tauberian`: the theorem for one family of weights, as a limit.

## Implementation notes

For `γ > 0` and `x i ≥ 0` the proof is Karamata's: the limit of
`t^γ ∑ a_i e^{-t x_i} q(e^{-t x_i})` exists for monomials `q`, hence for polynomials, continuous
functions, and `q(u) = u⁻¹ 1_{u ≥ 1/e}`, which gives the counting function. The two continuous
approximations of the last one are `(max u e⁻²)⁻¹` times a piecewise linear function of `u`. Points
`x i < 0`, of which there are finitely many, are treated by a translation.

**Provenance.** MR2956935, `BeurlingLandau/Karamata.lean` (same author, Apache-2.0). Changes: names
of the library, long proofs divided, points `x i < 0` and exponents `γ ≤ 0` are allowed, the
statement for one family of weights is new.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace AnalysisToolkit

/-- The integrand of `lapLim` is integrable for a bounded measurable `q`. -/
private theorem integrableOn_gamma_mul {γ : ℝ} (hγ : 0 < γ) {q : ℝ → ℝ} (hq : Measurable q)
    {B : ℝ} (hB : ∀ u ∈ Set.Icc (0 : ℝ) 1, |q u| ≤ B) :
    IntegrableOn (fun u ↦ Real.exp (-u) * u ^ (γ - 1) * q (Real.exp (-u))) (Set.Ioi 0) := by
  have h1 := (Real.GammaIntegral_convergent hγ).mul_bdd (c := B)
    (f := fun u ↦ Real.exp (-u) * u ^ (γ - 1)) (g := fun u ↦ q (Real.exp (-u)))
    (hq.comp (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u (hu : 0 < u) ↦ by
      rw [Real.norm_eq_abs]
      exact hB _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩))
  exact h1

/-- The series of `lapSum` converges for `q` bounded on `[0, 1]`. -/
private theorem summable_mul_comp {ι : Type*} {a x : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 < t)
    (hsum : Summable fun i ↦ a i * Real.exp (-t * x i)) {q : ℝ → ℝ} {B : ℝ}
    (hB : ∀ u ∈ Set.Icc (0 : ℝ) 1, |q u| ≤ B) :
    Summable fun i ↦ a i * Real.exp (-t * x i) * q (Real.exp (-t * x i)) := by
  refine Summable.of_norm_bounded (hsum.mul_right B) fun i ↦ ?_
  have h0 : 0 ≤ a i * Real.exp (-t * x i) := mul_nonneg (ha i) (Real.exp_pos _).le
  rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left (hB _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩) h0
  have := mul_nonneg ht.le (hx i)
  linarith

/-- The weighted Laplace sum `t^γ ∑ a_i e^{-t x_i} q(e^{-t x_i})`. -/
private noncomputable def lapSum {ι : Type*} (a x : ι → ℝ) (γ t : ℝ) (q : ℝ → ℝ) : ℝ :=
  t ^ γ * ∑' i, a i * Real.exp (-t * x i) * q (Real.exp (-t * x i))

/-- The limit of `lapSum` as `t → 0`. -/
private noncomputable def lapLim (κ γ : ℝ) (q : ℝ → ℝ) : ℝ :=
  κ / Real.Gamma γ * ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ (γ - 1) * q (Real.exp (-u))

/-- `lapSum` tends to `lapLim` uniformly in the parameter. -/
private def UnifLim {Y ι : Type*} (a : Y → ι → ℝ) (x : ι → ℝ) (κ γ : ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ t : ℝ, 0 < t → t < t₀ → ∀ y, |lapSum (a y) x γ t q - lapLim κ γ q| ≤ η

/-- A continuous function is bounded on `[0, 1]`. -/
private theorem exists_bound_Icc {q : ℝ → ℝ} (hq : Continuous q) :
    ∃ B : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, |q u| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hq.continuousOn
  exact ⟨B, fun u hu ↦ by rw [← Real.norm_eq_abs]; exact hB u hu⟩

/-- The series of `lapSum` converges for continuous `q`. -/
private theorem summable_mul_continuous {ι : Type*} {a x : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 < t)
    (hsum : Summable fun i ↦ a i * Real.exp (-t * x i)) {q : ℝ → ℝ} (hq : Continuous q) :
    Summable fun i ↦ a i * Real.exp (-t * x i) * q (Real.exp (-t * x i)) := by
  obtain ⟨B, hB⟩ := exists_bound_Icc hq
  exact summable_mul_comp ha hx ht hsum hB

/-- The integrand of `lapLim` is integrable for continuous `q`. -/
private theorem integrableOn_gamma_continuous {γ : ℝ} (hγ : 0 < γ) {q : ℝ → ℝ}
    (hq : Continuous q) :
    IntegrableOn (fun u ↦ Real.exp (-u) * u ^ (γ - 1) * q (Real.exp (-u))) (Set.Ioi 0) := by
  obtain ⟨B, hB⟩ := exists_bound_Icc hq
  exact integrableOn_gamma_mul hγ hq.measurable hB

/-- `lapSum` is monotone in `q`. -/
private theorem lapSum_mono {ι : Type*} {a x : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {γ t : ℝ} (ht : 0 < t)
    {p q : ℝ → ℝ} (hp : Summable fun i ↦ a i * Real.exp (-t * x i) * p (Real.exp (-t * x i)))
    (hq : Summable fun i ↦ a i * Real.exp (-t * x i) * q (Real.exp (-t * x i)))
    (hpq : ∀ u, p u ≤ q u) : lapSum a x γ t p ≤ lapSum a x γ t q := by
  refine mul_le_mul_of_nonneg_left (hp.tsum_le_tsum (fun i ↦ ?_) hq)
    (Real.rpow_nonneg ht.le _)
  exact mul_le_mul_of_nonneg_left (hpq _) (mul_nonneg (ha _) (Real.exp_pos _).le)

/-- The limit of `lapSum` for a monomial, from the hypothesis at the time `(k + 1) t`. -/
private theorem unifLim_monomial {Y ι : Type*} {a : Y → ι → ℝ} {x : ι → ℝ} {κ γ : ℝ} (hγ : 0 < γ)
    (h : ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y,
      |t ^ γ * ∑' i, a y i * Real.exp (-t * x i) - κ| ≤ η)
    (k : ℕ) (c : ℝ) : UnifLim a x κ γ (fun u ↦ c * u ^ k) := by
  intro ε hε
  set r : ℝ := (k : ℝ) + 1 with hr
  have hr0 : 0 < r := by positivity
  set w : ℝ := (1 / r) ^ γ with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos (by positivity) _
  have hM : 0 < |c| * w + 1 := by positivity
  obtain ⟨t₀, ht₀, H⟩ := h (ε / (|c| * w + 1)) (div_pos hε hM)
  refine ⟨t₀ / r, div_pos ht₀ hr0, fun t ht htt y ↦ ?_⟩
  have hrt : r * t < t₀ := by
    rw [lt_div_iff₀ hr0] at htt
    linarith
  have H' := H (r * t) (mul_pos hr0 ht) hrt y
  have hexp : ∀ u : ℝ, Real.exp (-u) * Real.exp (-u) ^ k = Real.exp (-(r * u)) := by
    intro u
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    rw [hr]; ring
  have hwt : w * (r * t) ^ γ = t ^ γ := by
    rw [hw, ← Real.mul_rpow (by positivity) (mul_pos hr0 ht).le]
    congr 1
    field_simp
  have h1 : lapSum (a y) x γ t (fun u ↦ c * u ^ k)
      = c * w * ((r * t) ^ γ * ∑' i, a y i * Real.exp (-(r * t) * x i)) := by
    have : ∀ i, a y i * Real.exp (-t * x i) * (c * Real.exp (-t * x i) ^ k)
        = c * (a y i * Real.exp (-(r * t) * x i)) := by
      intro i
      have := hexp (t * x i)
      rw [show -t * x i = -(t * x i) by ring,
        show -(r * t) * x i = -(r * (t * x i)) by ring, ← this]
      ring
    simp only [lapSum, this, tsum_mul_left]
    rw [← hwt]
    ring
  have h2 : lapLim κ γ (fun u ↦ c * u ^ k) = c * w * κ := by
    have : ∀ u : ℝ, Real.exp (-u) * u ^ (γ - 1) * (c * Real.exp (-u) ^ k)
        = c * (u ^ (γ - 1) * Real.exp (-(r * u))) := by
      intro u
      rw [← hexp u]
      ring
    simp only [lapLim, this]
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hγ hr0, ← hw]
    field_simp
  rw [h1, h2, ← mul_sub, abs_mul, abs_mul, abs_of_pos hw0]
  refine (mul_le_mul_of_nonneg_left H' (by positivity)).trans ?_
  rw [mul_div_assoc', div_le_iff₀ hM]
  nlinarith

/-- `UnifLim` is stable under sums of continuous functions. -/
private theorem unifLim_add {Y ι : Type*} {a : Y → ι → ℝ} {x : ι → ℝ} {κ γ : ℝ}
    (ha : ∀ y i, 0 ≤ a y i) (hx : ∀ i, 0 ≤ x i) (hγ : 0 < γ)
    (hsum : ∀ y, ∀ t : ℝ, 0 < t → Summable fun i ↦ a y i * Real.exp (-t * x i))
    {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) (gp : UnifLim a x κ γ p)
    (gq : UnifLim a x κ γ q) : UnifLim a x κ γ (fun u ↦ p u + q u) := by
  intro ε hε
  obtain ⟨t₁, ht₁, H₁⟩ := gp (ε / 2) (half_pos hε)
  obtain ⟨t₂, ht₂, H₂⟩ := gq (ε / 2) (half_pos hε)
  refine ⟨min t₁ t₂, lt_min ht₁ ht₂, fun t ht htt y ↦ ?_⟩
  have e1 : lapSum (a y) x γ t (fun u ↦ p u + q u)
        = lapSum (a y) x γ t p + lapSum (a y) x γ t q := by
    simp only [lapSum, mul_add]
    rw [(summable_mul_continuous (ha y) hx ht (hsum y t ht) hp).tsum_add
      (summable_mul_continuous (ha y) hx ht (hsum y t ht) hq), mul_add]
  have e2 : lapLim κ γ (fun u ↦ p u + q u) = lapLim κ γ p + lapLim κ γ q := by
    simp only [lapLim, mul_add]
    rw [integral_add (integrableOn_gamma_continuous hγ hp)
      (integrableOn_gamma_continuous hγ hq), mul_add]
  have h1 := H₁ t ht (htt.trans_le (min_le_left _ _)) y
  have h2 := H₂ t ht (htt.trans_le (min_le_right _ _)) y
  rw [e1, e2, add_sub_add_comm]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- `UnifLim` holds for polynomials. -/
private theorem unifLim_polynomial {Y ι : Type*} {a : Y → ι → ℝ} {x : ι → ℝ} {κ γ : ℝ}
    (ha : ∀ y i, 0 ≤ a y i) (hx : ∀ i, 0 ≤ x i) (hγ : 0 < γ)
    (hsum : ∀ y, ∀ t : ℝ, 0 < t → Summable fun i ↦ a y i * Real.exp (-t * x i))
    (h : ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y,
      |t ^ γ * ∑' i, a y i * Real.exp (-t * x i) - κ| ≤ η)
    (P : Polynomial ℝ) : UnifLim a x κ γ (fun u ↦ P.eval u) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact unifLim_add ha hx hγ hsum p.continuous q.continuous hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact unifLim_monomial hγ h n c

/-- Two continuous weights that differ by at most `δ` on `[0, 1]` give weighted sums that differ by
at most `δ` times the Laplace sum. -/
private theorem abs_lapSum_sub_le {ι : Type*} {a x : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hx : ∀ i, 0 ≤ x i)
    {γ t : ℝ} (ht : 0 < t) (hs0 : Summable fun i ↦ a i * Real.exp (-t * x i)) {p q : ℝ → ℝ}
    (hPc : Continuous p) (hq : Continuous q) {δ : ℝ}
    (hP : ∀ u ∈ Set.Icc (0 : ℝ) 1, |p u - q u| < δ) :
    |lapSum a x γ t q - lapSum a x γ t p| ≤ δ * (t ^ γ * ∑' i, a i * Real.exp (-t * x i)) := by
  have e : lapSum a x γ t q - lapSum a x γ t (fun u ↦ p u)
      = t ^ γ * ∑' i, (a i * Real.exp (-t * x i) * q (Real.exp (-t * x i))
          - a i * Real.exp (-t * x i) * p (Real.exp (-t * x i))) := by
    simp only [lapSum]
    rw [(summable_mul_continuous ha hx ht hs0 hq).tsum_sub
        (summable_mul_continuous ha hx ht hs0 hPc), mul_sub]
  have hb : ‖∑' i, (a i * Real.exp (-t * x i) * q (Real.exp (-t * x i))
          - a i * Real.exp (-t * x i) * p (Real.exp (-t * x i)))‖
      ≤ (∑' i, a i * Real.exp (-t * x i)) * δ := by
    refine tsum_of_norm_bounded (hs0.hasSum.mul_right δ) fun i ↦ ?_
    have h0 : 0 ≤ a i * Real.exp (-t * x i) := mul_nonneg (ha _) (Real.exp_pos _).le
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs, abs_sub_comm]
    refine mul_le_mul_of_nonneg_left (hP _ ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.2 ?_⟩).le h0
    have := mul_nonneg ht.le (hx i)
    linarith
  rw [e, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _), ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht.le _)).trans_eq ?_
  ring

/-- Two continuous weights that differ by at most `δ` on `[0, 1]` give limits that differ by at most
`δ κ`. -/
private theorem abs_lapLim_sub_le {κ γ δ : ℝ} (hγ : 0 < γ) (hκ : 0 ≤ κ) {p q : ℝ → ℝ}
    (hPc : Continuous p) (hq : Continuous q) (hP : ∀ u ∈ Set.Icc (0 : ℝ) 1, |p u - q u| < δ) :
    |lapLim κ γ q - lapLim κ γ p| ≤ δ * κ := by
  have hΓ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  have e : lapLim κ γ q - lapLim κ γ (fun u ↦ p u)
      = κ / Real.Gamma γ * ∫ u in Set.Ioi 0,
          (Real.exp (-u) * u ^ (γ - 1) * q (Real.exp (-u))
            - Real.exp (-u) * u ^ (γ - 1) * p (Real.exp (-u))) := by
    simp only [lapLim]
    rw [integral_sub (integrableOn_gamma_continuous hγ hq)
      (integrableOn_gamma_continuous hγ hPc), mul_sub]
  have hb : ‖∫ u in Set.Ioi 0, (Real.exp (-u) * u ^ (γ - 1) * q (Real.exp (-u))
            - Real.exp (-u) * u ^ (γ - 1) * p (Real.exp (-u)))‖
      ≤ ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ (γ - 1) * δ := by
    refine norm_integral_le_of_norm_le ((Real.GammaIntegral_convergent hγ).mul_const δ)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u (hu : 0 < u) ↦ ?_))
    have h0 : 0 ≤ Real.exp (-u) * u ^ (γ - 1) :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _)
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hP _ ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (by linarith)⟩).le h0
  rw [integral_mul_const, ← Real.Gamma_eq_integral hγ] at hb
  have hc0 : 0 ≤ κ / Real.Gamma γ := div_nonneg hκ hΓ.le
  rw [e, abs_mul, abs_of_nonneg hc0, ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hb hc0).trans_eq ?_
  field_simp

/-- `UnifLim` holds for continuous functions, by the Weierstrass theorem. -/
private theorem unifLim_continuous {Y ι : Type*} {a : Y → ι → ℝ} {x : ι → ℝ} {κ γ : ℝ}
    (ha : ∀ y i, 0 ≤ a y i) (hx : ∀ i, 0 ≤ x i)
    (hγ : 0 < γ) (hκ : 0 ≤ κ)
    (hsum : ∀ y, ∀ t : ℝ, 0 < t → Summable fun i ↦ a y i * Real.exp (-t * x i))
    (h : ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y,
      |t ^ γ * ∑' i, a y i * Real.exp (-t * x i) - κ| ≤ η)
    {q : ℝ → ℝ} (hq : Continuous q) : UnifLim a x κ γ q := by
  intro ε hε
  set δ : ℝ := ε / 3 / (κ + 1) with hδ
  have hκ1 : 0 < κ + 1 := by linarith
  have hδ0 : 0 < δ := div_pos (by linarith) hκ1
  have hδκ : δ * (κ + 1) = ε / 3 := by rw [hδ]; field_simp
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 q hq.continuousOn δ hδ0
  obtain ⟨t₁, ht₁, H₁⟩ := unifLim_polynomial ha hx hγ hsum h P (ε / 3) (by linarith)
  obtain ⟨t₃, ht₃, H₃⟩ := h 1 one_pos
  refine ⟨min t₁ t₃, lt_min ht₁ ht₃, fun t ht htt y ↦ ?_⟩
  have htt₁ := htt.trans_le (min_le_left _ _)
  have htt₃ := htt.trans_le (min_le_right _ _)
  have hPc : Continuous fun u ↦ P.eval u := P.continuous
  have hs0 := hsum y t ht
  have hν1 : |lapSum (a y) x γ t q - lapSum (a y) x γ t (fun u ↦ P.eval u)| ≤ δ * (κ + 1) := by
    refine (abs_lapSum_sub_le (ha y) hx ht hs0 hPc hq hP).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (H₃ t ht htt₃ y)).2]) hδ0.le
  have hσ1 : |lapLim κ γ q - lapLim κ γ (fun u ↦ P.eval u)| ≤ δ * κ :=
    abs_lapLim_sub_le hγ hκ hPc hq hP
  have h1 := H₁ t ht htt₁ y
  have : δ * κ ≤ ε / 3 := by nlinarith
  have a1 := abs_le.1 hν1
  have a2 := abs_le.1 hσ1
  have a3 := abs_le.1 h1
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- The function `u⁻¹ 1_{u ≥ 1/e}`, which turns `lapSum` into a counting function. -/
private noncomputable def step (u : ℝ) : ℝ := if Real.exp (-1) ≤ u then u⁻¹ else 0

/-- `step` is bounded on `[0, 1]`. -/
private theorem abs_step_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, |step u| ≤ Real.exp 1 := by
  intro u _
  by_cases hu : Real.exp (-1) ≤ u
  · have h0 : 0 < u := (Real.exp_pos _).trans_le hu
    simp only [step, ite_eq_left hu, abs_of_pos (inv_pos.2 h0)]
    rw [inv_le_comm₀ h0 (Real.exp_pos _), ← Real.exp_neg]
    exact hu
  · simp only [step, ite_eq_right hu, abs_zero, (Real.exp_pos _).le]

/-- The function of `step` in the integral of `lapLim` is integrable. -/
private theorem integrableOn_gamma_step {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun u ↦ Real.exp (-u) * u ^ (γ - 1) * step (Real.exp (-u))) (Set.Ioi 0) :=
  integrableOn_gamma_mul hγ
    (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_inv
      measurable_const) abs_step_le

/-- If `p` and `q` agree at `e^{-u}` for `u` outside `[1 - δ, 1 + δ]`, and differ by at most `e^u`
inside, their limits `lapLim` differ by at most a constant times `δ`. -/
private theorem lapLim_sub_le {κ γ δ : ℝ} (hγ : 0 < γ) (hκ : 0 ≤ κ) (hδ0 : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hin : ∀ u ∈ Set.Icc (1 - δ) (1 + δ),
      Real.exp (-u) * (q (Real.exp (-u)) - p (Real.exp (-u))) ≤ 1)
    (hout : ∀ u ∉ Set.Icc (1 - δ) (1 + δ), q (Real.exp (-u)) = p (Real.exp (-u))) :
    lapLim κ γ q - lapLim κ γ p ≤
      κ / Real.Gamma γ * (2 * δ * max ((1 / 2 : ℝ) ^ (γ - 1)) ((3 / 2 : ℝ) ^ (γ - 1))) := by
  have hΓ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  set M : ℝ := max ((1 / 2 : ℝ) ^ (γ - 1)) ((3 / 2 : ℝ) ^ (γ - 1))
  set c₀ : ℝ := κ / Real.Gamma γ
  have hc₀0 : 0 ≤ c₀ := div_nonneg hκ hΓ.le
  have e : lapLim κ γ q - lapLim κ γ p = c₀ * ∫ u in Set.Ioi 0,
      (Real.exp (-u) * u ^ (γ - 1) * q (Real.exp (-u))
        - Real.exp (-u) * u ^ (γ - 1) * p (Real.exp (-u))) := by
    simp only [lapLim, c₀]
    rw [integral_sub (integrableOn_gamma_continuous hγ hq)
      (integrableOn_gamma_continuous hγ hp), mul_sub]
  have hb : ∫ u in Set.Ioi 0, (Real.exp (-u) * u ^ (γ - 1) * q (Real.exp (-u))
        - Real.exp (-u) * u ^ (γ - 1) * p (Real.exp (-u)))
      ≤ ∫ u in Set.Ioi (0 : ℝ), (Set.Icc (1 - δ) (1 + δ)).indicator (fun _ ↦ M) u := by
    refine setIntegral_mono_on ((integrableOn_gamma_continuous hγ hq).sub
      (integrableOn_gamma_continuous hγ hp))
      ((integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const measure_Icc_lt_top.ne)).integrableOn measurableSet_Ioi ?_
    intro u (hu : 0 < u)
    by_cases hmem : u ∈ Set.Icc (1 - δ) (1 + δ)
    · rw [Set.indicator_of_mem hmem]
      have hpow : u ^ (γ - 1) ≤ M := by
        have h1 : (1 / 2 : ℝ) ≤ u := by linarith [hmem.1]
        have h2 : u ≤ 3 / 2 := by linarith [hmem.2]
        rcases le_total 0 (γ - 1) with hs | hs
        · exact (Real.rpow_le_rpow hu.le h2 hs).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) h1 hs).trans (le_max_left _ _)
      have key : ∀ a b : ℝ, Real.exp (-u) * u ^ (γ - 1) * a - Real.exp (-u) * u ^ (γ - 1) * b
          = u ^ (γ - 1) * (Real.exp (-u) * (a - b)) := fun a b ↦ by ring
      rw [key]
      exact (mul_le_of_le_one_right (Real.rpow_nonneg hu.le _) (hin u hmem)).trans hpow
    · rw [Set.indicator_of_notMem hmem, hout u hmem, sub_self]
  have hI : ∫ u in Set.Ioi (0 : ℝ), (Set.Icc (1 - δ) (1 + δ)).indicator (fun _ ↦ M) u
      = 2 * δ * M := by
    have hsub : Set.Icc (1 - δ) (1 + δ) ⊆ Set.Ioi 0 := fun u hu ↦
      Set.mem_Ioi.2 (by linarith [hu.1])
    rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.2 hsub, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (hb.trans_eq hI) hc₀0

/-- The piecewise linear function that is `0` below `α` and `1` above `β`. -/
private noncomputable def ramp (α β u : ℝ) : ℝ := min 1 (max 0 ((u - α) / (β - α)))

private lemma continuous_ramp (α β : ℝ) : Continuous (ramp α β) :=
  continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))

private lemma ramp_nonneg (α β u : ℝ) : 0 ≤ ramp α β u := le_min zero_le_one (le_max_left _ _)

private lemma ramp_le_one (α β u : ℝ) : ramp α β u ≤ 1 := min_le_left _ _

private lemma ramp_of_le {α β u : ℝ} (hαβ : α < β) (hu : u ≤ α) : ramp α β u = 0 := by
  have : (u - α) / (β - α) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp only [ramp, max_eq_left this, min_eq_right zero_le_one]

private lemma ramp_of_ge {α β u : ℝ} (hαβ : α < β) (hu : β ≤ u) : ramp α β u = 1 := by
  have : 1 ≤ (u - α) / (β - α) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  rw [ramp, max_eq_right (zero_le_one.trans this), min_eq_left this]

/-- Continuous functions below and above `step` that agree at `e^{-u}` for `u` outside
`[1 - δ, 1 + δ]` and differ by at most `e^u` inside. -/
private theorem exists_step_sandwich {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ hm hp : ℝ → ℝ, Continuous hm ∧ Continuous hp ∧ (∀ u, hm u ≤ step u) ∧
      (∀ u, step u ≤ hp u) ∧
      (∀ u ∈ Set.Icc (1 - δ) (1 + δ),
        Real.exp (-u) * (hp (Real.exp (-u)) - hm (Real.exp (-u))) ≤ 1) ∧
      ∀ u ∉ Set.Icc (1 - δ) (1 + δ), hp (Real.exp (-u)) = hm (Real.exp (-u)) := by
  set h₀ : ℝ → ℝ := step with hh₀
  unfold step at hh₀
  set g : ℝ → ℝ := fun u ↦ (max u (Real.exp (-2)))⁻¹ with hg
  have hgc : Continuous g :=
    Continuous.inv₀ (continuous_id.max continuous_const)
      fun u ↦ (lt_max_of_lt_right (Real.exp_pos _)).ne'
  have hg0 : ∀ u, 0 ≤ g u := fun u ↦
    inv_nonneg.2 (le_max_of_le_right (Real.exp_pos _).le)
  have e1 : Real.exp (-1 - δ) < Real.exp (-1) := Real.exp_lt_exp.2 (by linarith)
  have e2 : Real.exp (-1) < Real.exp (-1 + δ) := Real.exp_lt_exp.2 (by linarith)
  have e3 : Real.exp (-2) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by norm_num)
  set hm : ℝ → ℝ := fun u ↦ g u * ramp (Real.exp (-1)) (Real.exp (-1 + δ)) u with hhm
  set hp : ℝ → ℝ := fun u ↦ g u * ramp (Real.exp (-1 - δ)) (Real.exp (-1)) u with hhp
  have hmc : Continuous hm := hgc.mul (continuous_ramp _ _)
  have hpc : Continuous hp := hgc.mul (continuous_ramp _ _)
  have hgh : ∀ u, Real.exp (-1) ≤ u → g u = u⁻¹ := fun u hu ↦ by
    simp only [hg, max_eq_left (e3.trans hu)]
  have hle1 : ∀ u, hm u ≤ h₀ u := by
    intro u
    by_cases hu : Real.exp (-1) ≤ u
    · simp only [hh₀, hhm, ite_eq_left hu, ← hgh u hu]
      exact mul_le_of_le_one_right (hg0 _) (ramp_le_one _ _ _)
    · simp only [hh₀, hhm, ite_eq_right hu, ramp_of_le e2 (le_of_not_ge hu), mul_zero, le_refl]
  have hle2 : ∀ u, h₀ u ≤ hp u := by
    intro u
    by_cases hu : Real.exp (-1) ≤ u
    · simp only [hh₀, hhp, ite_eq_left hu, ramp_of_ge e1 hu, mul_one, hgh u hu, le_refl]
    · simp only [hh₀, ite_eq_right hu]
      exact mul_nonneg (hg0 _) (ramp_nonneg _ _ _)
  refine ⟨hm, hp, hmc, hpc, hle1, hle2, fun u hmem ↦ ?_, fun u hmem ↦ ?_⟩
  · have hu2 : Real.exp (-2) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith [hmem.2])
    have hgu : Real.exp (-u) * g (Real.exp (-u)) = 1 := by
      simp only [hg, max_eq_left hu2]
      exact mul_inv_cancel₀ (Real.exp_pos _).ne'
    simp only [hhp, hhm, ← mul_sub]
    rw [← mul_assoc, hgu, one_mul]
    exact (sub_le_self _ (ramp_nonneg _ _ _)).trans (ramp_le_one _ _ _)
  · rcases not_and_or.1 hmem with h1 | h1
    · have h2 : Real.exp (-1 + δ) ≤ Real.exp (-u) :=
        Real.exp_le_exp.2 (by linarith [not_le.1 h1])
      simp only [hhp, hhm, ramp_of_ge e2 h2, ramp_of_ge e1 (e2.le.trans h2)]
    · have h2 : Real.exp (-u) ≤ Real.exp (-1 - δ) :=
        Real.exp_le_exp.2 (by linarith [not_le.1 h1])
      simp only [hhp, hhm, ramp_of_le e1 h2, ramp_of_le e2 (h2.trans e1.le)]

/-- Continuous functions below and above `step` whose limits `lapLim` differ by at most `ε`. -/
private theorem exists_step_approx {κ γ : ℝ} (hγ : 0 < γ) (hκ : 0 ≤ κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ hm hp : ℝ → ℝ, Continuous hm ∧ Continuous hp ∧ (∀ u, hm u ≤ step u) ∧
      (∀ u, step u ≤ hp u) ∧ lapLim κ γ hm ≤ lapLim κ γ step ∧
      lapLim κ γ step ≤ lapLim κ γ hp ∧ lapLim κ γ hp - lapLim κ γ hm ≤ ε := by
  have hΓ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  set M : ℝ := max ((1 / 2 : ℝ) ^ (γ - 1)) ((3 / 2 : ℝ) ^ (γ - 1))
  have : 0 < M := lt_max_of_lt_left (Real.rpow_pos_of_pos (by norm_num) _)
  set c₀ : ℝ := κ / Real.Gamma γ
  have hc₀0 : 0 ≤ c₀ := div_nonneg hκ hΓ.le
  set δ : ℝ := min (1 / 2) (ε / (2 * c₀ * M + 1))
  have hD : 0 < 2 * c₀ * M + 1 := by positivity
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε hD)
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  have hδε : c₀ * (2 * δ * M) ≤ ε := by
    have h1 : δ * (2 * c₀ * M + 1) ≤ ε := by
      rw [← le_div_iff₀ hD]; exact min_le_right _ _
    nlinarith
  obtain ⟨hm, hp, hmc, hpc, hle1, hle2, hin, hout⟩ := exists_step_sandwich hδ0 hδ2
  have hσmono : ∀ p q : ℝ → ℝ,
      IntegrableOn (fun u ↦ Real.exp (-u) * u ^ (γ - 1) * p (Real.exp (-u))) (Set.Ioi 0) →
      IntegrableOn (fun u ↦ Real.exp (-u) * u ^ (γ - 1) * q (Real.exp (-u))) (Set.Ioi 0) →
      (∀ u, p u ≤ q u) → lapLim κ γ p ≤ lapLim κ γ q := by
    intro p q ip iq hpq
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ip iq measurableSet_Ioi ?_) hc₀0
    intro u (hu : 0 < u)
    exact mul_le_mul_of_nonneg_left (hpq _)
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _))
  have hσm := hσmono hm step (integrableOn_gamma_continuous hγ hmc)
    (integrableOn_gamma_step hγ) hle1
  have hσp := hσmono step hp (integrableOn_gamma_step hγ)
    (integrableOn_gamma_continuous hγ hpc) hle2
  have hdiff : lapLim κ γ hp - lapLim κ γ hm ≤ ε :=
    (lapLim_sub_le hγ hκ hδ0 hδ2 hmc hpc hin hout).trans hδε
  exact ⟨hm, hp, hmc, hpc, hle1, hle2, hσm, hσp, hdiff⟩

/-- `UnifLim` holds for the discontinuous function `step`, by squeezing it between two continuous
functions. -/
private theorem unifLim_step {Y ι : Type*} {a : Y → ι → ℝ} {x : ι → ℝ} {κ γ : ℝ}
    (ha : ∀ y i, 0 ≤ a y i) (hx : ∀ i, 0 ≤ x i)
    (hγ : 0 < γ) (hκ : 0 ≤ κ)
    (hsum : ∀ y, ∀ t : ℝ, 0 < t → Summable fun i ↦ a y i * Real.exp (-t * x i))
    (h : ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y,
      |t ^ γ * ∑' i, a y i * Real.exp (-t * x i) - κ| ≤ η) : UnifLim a x κ γ step := by
  intro ε hε
  obtain ⟨hm, hp, hmc, hpc, hle1, hle2, hσm, hσp, hdiff⟩ :=
    exists_step_approx (κ := κ) hγ hκ (half_pos hε)
  obtain ⟨t₁, ht₁, H₁⟩ := unifLim_continuous ha hx hγ hκ hsum h hmc (ε / 2) (half_pos hε)
  obtain ⟨t₂, ht₂, H₂⟩ := unifLim_continuous ha hx hγ hκ hsum h hpc (ε / 2) (half_pos hε)
  refine ⟨min t₁ t₂, lt_min ht₁ ht₂, fun t ht htt y ↦ ?_⟩
  have a1 := abs_le.1 (H₁ t ht (htt.trans_le (min_le_left _ _)) y)
  have a2 := abs_le.1 (H₂ t ht (htt.trans_le (min_le_right _ _)) y)
  have s0 := summable_mul_comp (ha y) hx ht (hsum y t ht) abs_step_le
  have b1 := lapSum_mono (γ := γ) (ha y) ht
    (summable_mul_continuous (ha y) hx ht (hsum y t ht) hmc) s0 hle1
  have b2 := lapSum_mono (γ := γ) (ha y) ht s0
    (summable_mul_continuous (ha y) hx ht (hsum y t ht) hpc) hle2
  rw [abs_le]
  constructor <;> linarith [a1.1, a2.2]

/-- At `t = 1 / X` the weighted sum with the weight `step` is the counting function divided by
`X^γ`. -/
private theorem lapSum_step {ι : Type*} {a x : ι → ℝ} (hfin : ∀ X : ℝ, {i | x i ≤ X}.Finite) (γ : ℝ)
    {X : ℝ} (hX0 : 0 < X) :
    lapSum a x γ X⁻¹ step = (X ^ γ)⁻¹ * ∑ i ∈ (hfin X).toFinset, a i := by
  have hiff : ∀ i, Real.exp (-1) ≤ Real.exp (-X⁻¹ * x i) ↔ x i ≤ X := by
    intro i
    rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, inv_mul_le_iff₀ hX0, mul_one]
  simp only [lapSum]
  rw [Real.inv_rpow hX0.le]
  congr 1
  rw [tsum_eq_sum (s := (hfin X).toFinset)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Set.Finite.mem_toFinset] at hi
    simp only [step, ite_eq_left ((hiff i).2 hi)]
    rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  · intro i hi
    rw [Set.Finite.mem_toFinset] at hi
    simp only [step, ite_eq_right (mt (hiff i).1 hi), mul_zero]

/-- The limit for the weight `step`. -/
private theorem lapLim_step (κ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    lapLim κ γ step = κ / Real.Gamma (γ + 1) := by
  have e : ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ (γ - 1) * step (Real.exp (-u))
      = ∫ u in Set.Ioi 0, (Set.Iic (1 : ℝ)).indicator (fun u ↦ u ^ (γ - 1)) u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have : Real.exp (-1) ≤ Real.exp (-u) ↔ u ∈ Set.Iic (1 : ℝ) := by
      rw [Real.exp_le_exp, neg_le_neg_iff, Set.mem_Iic]
    by_cases hu : u ∈ Set.Iic (1 : ℝ)
    · simp only [step, ite_eq_left (this.2 hu), Set.indicator_of_mem hu]
      rw [mul_right_comm, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
    · simp only [step, ite_eq_right (mt this.1 hu), Set.indicator_of_notMem hu, mul_zero]
  have e' : ∫ u in (0 : ℝ)..1, u ^ (γ - 1) = 1 / γ := by
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow,
      Real.zero_rpow hγ.ne', sub_zero]
  simp only [lapLim]
  rw [e, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le zero_le_one, e', Real.Gamma_add_one hγ.ne']
  field_simp

/-- `karamata_tauberian_uniform` for `γ > 0` and `x i ≥ 0`. -/
private theorem karamata_tauberian_uniform_of_pos {Y ι : Type*} {a : Y → ι → ℝ}
    (ha : ∀ y i, 0 ≤ a y i) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hfin : ∀ X : ℝ, {i | x i ≤ X}.Finite) {κ γ : ℝ} (hγ : 0 < γ)
    (hsum : ∀ y, ∀ t : ℝ, 0 < t → Summable fun i ↦ a y i * Real.exp (-t * x i))
    (h : ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y,
        |t ^ γ * ∑' i, a y i * Real.exp (-t * x i) - κ| ≤ η) :
    ∀ η : ℝ, 0 < η → ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ y,
      |∑ i ∈ (hfin X).toFinset, a y i - κ / Real.Gamma (γ + 1) * X ^ γ| ≤ η * X ^ γ := by
  intro η hη
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · exact ⟨1, one_pos, fun X _ y ↦ (hY.false y).elim⟩
  have hκ : 0 ≤ κ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨t₀, ht₀, H⟩ := h ε hε
    have H' := abs_le.1 (H (t₀ / 2) (by linarith) (by linarith) y₀)
    have : 0 ≤ (t₀ / 2) ^ γ * ∑' i, a y₀ i * Real.exp (-(t₀ / 2) * x i) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (tsum_nonneg fun i ↦ mul_nonneg (ha _ _) (Real.exp_pos _).le)
    linarith [H'.2]
  obtain ⟨t₀, ht₀, H⟩ := unifLim_step ha hx hγ hκ hsum h η hη
  refine ⟨2 / t₀, div_pos two_pos ht₀, fun X hX y ↦ ?_⟩
  have hX0 : 0 < X := (div_pos two_pos ht₀).trans_le hX
  have hXt : X⁻¹ < t₀ := by
    rw [inv_lt_comm₀ hX0 ht₀]
    refine lt_of_lt_of_le ?_ hX
    rw [div_eq_mul_inv]
    linarith [inv_pos.2 ht₀]
  have H' := H X⁻¹ (inv_pos.2 hX0) hXt y
  rw [lapSum_step hfin γ hX0, lapLim_step κ hγ] at H'
  have hXγ : 0 < X ^ γ := Real.rpow_pos_of_pos hX0 _
  have e : ∑ i ∈ (hfin X).toFinset, a y i - κ / Real.Gamma (γ + 1) * X ^ γ
      = X ^ γ * ((X ^ γ)⁻¹ * ∑ i ∈ (hfin X).toFinset, a y i - κ / Real.Gamma (γ + 1)) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hXγ, mul_comm η]
  exact mul_le_mul_of_nonneg_left H' hXγ.le

/-- The Laplace sum at the time `t` is at most the partial sum up to `X` plus `e^{-tX/2}` times the
Laplace sum at the time `t / 2`. -/
private theorem tsum_exp_le_sum_add {ι : Type*} {a x : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hx : ∀ i, 0 ≤ x i) (hfin : ∀ X : ℝ, {i | x i ≤ X}.Finite)
    (hsum : ∀ t : ℝ, 0 < t → Summable fun i ↦ a i * Real.exp (-t * x i)) {t : ℝ} (ht : 0 < t)
    (X : ℝ) :
    ∑' i, a i * Real.exp (-t * x i) ≤ ∑ i ∈ (hfin X).toFinset, a i +
      Real.exp (-(t / 2) * X) * ∑' i, a i * Real.exp (-(t / 2) * x i) := by
  classical
  have h1 := (hasSum_sum_of_ne_finset_zero (s := (hfin X).toFinset)
    (f := fun i ↦ if x i ≤ X then a i else 0) fun i hi ↦ ite_eq_right fun hiX ↦
      hi ((hfin X).mem_toFinset.2 hiX)).add
    ((hsum (t / 2) (half_pos ht)).hasSum.mul_left (Real.exp (-(t / 2) * X)))
  have hs : ∑ i ∈ (hfin X).toFinset, (if x i ≤ X then a i else 0) =
      ∑ i ∈ (hfin X).toFinset, a i :=
    Finset.sum_congr rfl fun i hi ↦ ite_eq_left ((hfin X).mem_toFinset.1 hi)
  rw [hs] at h1
  refine hasSum_le (fun i ↦ ?_) (hsum t ht).hasSum h1
  have he : 0 ≤ Real.exp (-(t / 2) * X) * (a i * Real.exp (-(t / 2) * x i)) := by
    have := ha i
    positivity
  split_ifs with hiX
  · refine le_add_of_le_of_nonneg (mul_le_of_le_one_right (ha i) ?_) he
    exact Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg ht.le (hx i)])
  · rw [zero_add, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (ha i)
    nlinarith [mul_le_mul_of_nonneg_left (not_le.1 hiX).le ht.le]

/-- `karamata_tauberian_uniform` for `γ = 0` and `x i ≥ 0`: the partial sums tend to `κ` if the
Laplace sums do. -/
private theorem karamata_tauberian_uniform_zero {Y ι : Type*} {a : Y → ι → ℝ}
    (ha : ∀ y i, 0 ≤ a y i) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hfin : ∀ X : ℝ, {i | x i ≤ X}.Finite)
    {κ : ℝ} (hsum : ∀ y, ∀ t : ℝ, 0 < t → Summable fun i ↦ a y i * Real.exp (-t * x i))
    (h : ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y,
        |∑' i, a y i * Real.exp (-t * x i) - κ| ≤ η) :
    ∀ η : ℝ, 0 < η → ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ y,
      |∑ i ∈ (hfin X).toFinset, a y i - κ| ≤ η := by
  intro η hη
  obtain ⟨t₀, ht₀, H⟩ := h (η / 2) (half_pos hη)
  set t : ℝ := t₀ / 2
  have ht : 0 < t := half_pos ht₀
  have htt : t < t₀ := half_lt_self ht₀
  have hlim : Tendsto (fun X : ℝ ↦ Real.exp (-(t / 2) * X) * (κ + η / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X : ℝ ↦ Real.exp (-(t / 2) * X)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using h1.mul_const (κ + η / 2)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (hlim.eventually_le_const (half_pos hη))
  refine ⟨max X₀ 1, lt_max_of_lt_right one_pos, fun X hX y ↦ abs_le.2 ⟨?_, ?_⟩⟩
  · -- the terms with `x i > X` are at most `e^{-tX/2}` times those at the time `t / 2`
    have hle := tsum_exp_le_sum_add (ha y) hx hfin (hsum y) ht X
    have h1 := (abs_le.1 (H t ht htt y)).1
    have h2 := (abs_le.1 (H (t / 2) (half_pos ht) (by linarith) y)).2
    have h3 := mul_le_mul_of_nonneg_left (show ∑' i, a y i * Real.exp (-(t / 2) * x i) ≤ κ + η / 2
      by linarith) (Real.exp_pos (-(t / 2) * X)).le
    linarith [hX₀ X ((le_max_left _ _).trans hX)]
  · -- a finite sum is the limit of the sums with the factors `e^{-s x i}`
    have h1 : Tendsto (fun s : ℝ ↦ ∑ i ∈ (hfin X).toFinset, a y i * Real.exp (-s * x i)) (𝓝[>] 0)
        (𝓝 (∑ i ∈ (hfin X).toFinset, a y i)) := by
      have : Continuous fun s : ℝ ↦ ∑ i ∈ (hfin X).toFinset, a y i * Real.exp (-s * x i) := by
        fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : ∑ i ∈ (hfin X).toFinset, a y i ≤ κ + η / 2 := by
      refine le_of_tendsto h1 ?_
      filter_upwards [Ioo_mem_nhdsGT ht₀] with s hs
      have := (abs_le.1 (H s hs.1 hs.2 y)).2
      refine ((hsum y s hs.1).sum_le_tsum _ fun i _ ↦
        mul_nonneg (ha y i) (Real.exp_pos _).le).trans (by linarith)
    linarith

/-- If `t^γ ∑ a_i e^{-t x_i}` is bounded as `t → 0`, with `γ < 0`, the weights are `0`. -/
private theorem eq_zero_of_rpow_mul_tsum_le {ι : Type*} {a x : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {γ : ℝ}
    (hγ : γ < 0) (hsum : ∀ t : ℝ, 0 < t → Summable fun i ↦ a i * Real.exp (-t * x i)) {B t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (h : ∀ t : ℝ, 0 < t → t < t₀ → t ^ γ * ∑' i, a i * Real.exp (-t * x i) ≤ B) (i : ι) :
    a i = 0 := by
  have h1 : Tendsto (fun t : ℝ ↦ a i * Real.exp (-t * x i)) (𝓝[>] 0) (𝓝 (a i)) := by
    have : Continuous fun t : ℝ ↦ a i * Real.exp (-t * x i) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ ↦ B * t ^ (-γ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (-γ) (Or.inr (by linarith))).tendsto.const_mul B
    rw [Real.zero_rpow (by linarith), mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_antisymm (le_of_tendsto_of_tendsto h1 h2 ?_) (ha i)
  filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
  refine ((hsum t ht.1).le_tsum i fun j _ ↦ mul_nonneg (ha j) (Real.exp_pos _).le).trans ?_
  have h3 := mul_le_mul_of_nonneg_right (h t ht.1 ht.2) (Real.rpow_nonneg ht.1.le (-γ))
  rwa [mul_right_comm, ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero, one_mul] at h3

/-- `karamata_tauberian_uniform` for `x i ≥ 0`. -/
private theorem karamata_tauberian_uniform_of_nonneg {Y ι : Type*} {a : Y → ι → ℝ}
    (ha : ∀ y i, 0 ≤ a y i) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hfin : ∀ X : ℝ, {i | x i ≤ X}.Finite)
    {κ γ : ℝ} (hsum : ∀ y, ∀ t : ℝ, 0 < t → Summable fun i ↦ a y i * Real.exp (-t * x i))
    (h : ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y,
        |t ^ γ * ∑' i, a y i * Real.exp (-t * x i) - κ| ≤ η) :
    ∀ η : ℝ, 0 < η → ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ y,
      |∑ i ∈ (hfin X).toFinset, a y i - κ / Real.Gamma (γ + 1) * X ^ γ| ≤ η * X ^ γ := by
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · intro η hη
    refine ⟨1, one_pos, fun X hX y ↦ ?_⟩
    obtain ⟨t₀, ht₀, H⟩ := h 1 one_pos
    have h0 : ∀ i, a y i = 0 := eq_zero_of_rpow_mul_tsum_le (ha y) hγ (hsum y) ht₀ (B := κ + 1)
      fun t ht htt ↦ by linarith [(abs_le.1 (H t ht htt y)).2]
    have hκ : κ = 0 := by
      refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg κ))
      obtain ⟨t₁, ht₁, H₁⟩ := h ε hε
      simpa [h0] using H₁ (t₁ / 2) (half_pos ht₁) (half_lt_self ht₁) y
    have : 0 ≤ η * X ^ γ := mul_nonneg hη.le (Real.rpow_nonneg (by linarith) _)
    simpa [h0, hκ] using this
  · simpa using karamata_tauberian_uniform_zero ha hx hfin hsum (by simpa using h)
  · exact karamata_tauberian_uniform_of_pos ha hx hfin hγ hsum h

/-- `(X + c)^γ` is asymptotic to `X^γ`. -/
private theorem tendsto_add_rpow_div (c γ : ℝ) :
    Tendsto (fun X : ℝ ↦ (X + c) ^ γ / X ^ γ) atTop (𝓝 1) := by
  have h1 : Tendsto (fun X : ℝ ↦ (1 + c / X) ^ γ) atTop (𝓝 1) := by
    have h2 : Tendsto (fun X : ℝ ↦ 1 + c / X) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := c)).div_atTop tendsto_id |>.const_add 1
    simpa using h2.rpow_const (p := γ) (Or.inl one_ne_zero)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-c)] with X hX hXc
  rw [← Real.div_rpow (by linarith) hX.le, add_div, div_self hX.ne']

/-- The asymptotics `t^γ ∑ a_i e^{-t x_i} → κ`, uniform in `y`, is preserved by a translation of
the points `x_i`. -/
private theorem unif_laplace_add_const {Y ι : Type*} {a : Y → ι → ℝ} {x : ι → ℝ} {κ γ : ℝ}
    (h : ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y,
        |t ^ γ * ∑' i, a y i * Real.exp (-t * x i) - κ| ≤ η) (c : ℝ) :
    ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y,
        |t ^ γ * ∑' i, a y i * Real.exp (-t * (x i + c)) - κ| ≤ η := by
  intro η hη
  have hexp (y : Y) (t : ℝ) (i : ι) : a y i * Real.exp (-t * (x i + c)) =
      Real.exp (-t * c) * (a y i * Real.exp (-t * x i)) := by
    rw [mul_add, Real.exp_add]
    ring
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-t * c) * (η / 4) + |κ| * |Real.exp (-t * c) - 1|)
      (𝓝[>] 0) (𝓝 (η / 4)) := by
    have : Continuous fun t : ℝ ↦
      Real.exp (-t * c) * (η / 4) + |κ| * |Real.exp (-t * c) - 1| := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t₁, ht₁, H₁⟩ := h (η / 4) (by positivity)
  obtain ⟨t₂, ht₂, H₂⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (hlim.eventually_le_const (show η / 4 < η by linarith))
  refine ⟨min t₁ t₂, lt_min ht₁ ht₂, fun t ht htt y ↦ ?_⟩
  simp only [hexp, tsum_mul_left]
  have e : t ^ γ * (Real.exp (-t * c) * ∑' i, a y i * Real.exp (-t * x i)) - κ =
      Real.exp (-t * c) * (t ^ γ * ∑' i, a y i * Real.exp (-t * x i) - κ) +
        κ * (Real.exp (-t * c) - 1) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (le_trans ?_ (H₂ ⟨ht, htt.trans_le (min_le_right _ _)⟩))
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  gcongr
  exact H₁ t ht (htt.trans_le (min_le_left _ _)) y

/-- **Karamata's Tauberian theorem**, uniformly in a parameter `y`: if `t^γ ∑ a_i(y) e^{-t x_i} → κ`
as `t → 0+` uniformly in `y`, then `∑_{x_i ≤ X} a_i(y) = (κ / Γ(γ+1) + o(1)) X^γ` uniformly in
`y`. The exponent `γ` is any real number, but for `γ < 0` the hypothesis holds only if all the
weights are `0`. -/
theorem karamata_tauberian_uniform {Y ι : Type*} {a : Y → ι → ℝ} (ha : ∀ y i, 0 ≤ a y i) {x : ι → ℝ}
    (hfin : ∀ X : ℝ, {i | x i ≤ X}.Finite) {κ γ : ℝ}
    (hsum : ∀ y, ∀ t : ℝ, 0 < t → Summable fun i ↦ a y i * Real.exp (-t * x i))
    (h : ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y,
        |t ^ γ * ∑' i, a y i * Real.exp (-t * x i) - κ| ≤ η) :
    ∀ η : ℝ, 0 < η → ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ y,
      |∑ i ∈ (hfin X).toFinset, a y i - κ / Real.Gamma (γ + 1) * X ^ γ| ≤ η * X ^ γ := by
  -- translate the points by `c`, so that they are nonnegative
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i, 0 ≤ x i + c := by
    refine ⟨∑ i ∈ (hfin 0).toFinset, |x i|, fun i ↦ ?_⟩
    rcases le_or_gt (x i) 0 with hi | hi
    · have := Finset.single_le_sum (f := fun i ↦ |x i|) (fun j _ ↦ abs_nonneg _)
        ((hfin 0).mem_toFinset.2 hi)
      linarith [neg_abs_le (x i)]
    · exact add_nonneg hi.le (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
  have hfin' : ∀ X : ℝ, {i | x i + c ≤ X}.Finite := fun X ↦
    (hfin (X - c)).subset fun i hi ↦ le_sub_iff_add_le.2 hi
  have hexp (y : Y) (t : ℝ) (i : ι) : a y i * Real.exp (-t * (x i + c)) =
      Real.exp (-t * c) * (a y i * Real.exp (-t * x i)) := by
    rw [mul_add, Real.exp_add]
    ring
  have key := karamata_tauberian_uniform_of_nonneg ha hc hfin' (κ := κ) (γ := γ)
    (fun y t ht ↦ by simpa only [hexp] using (hsum y t ht).mul_left _) (unif_laplace_add_const h c)
  intro η hη
  set K := κ / Real.Gamma (γ + 1)
  obtain ⟨X₁, -, H⟩ := key (η / 4) (by positivity)
  have hlim : Tendsto (fun X : ℝ ↦ η / 4 * ((X + c) ^ γ / X ^ γ) + |K| * |(X + c) ^ γ / X ^ γ - 1|)
      atTop (𝓝 (η / 4)) := by
    have h1 := tendsto_add_rpow_div c γ
    simpa using (h1.const_mul (η / 4)).add ((h1.sub_const 1).abs.const_mul |K|)
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.1
    (hlim.eventually_le_const (show η / 4 < η by linarith))
  refine ⟨max (max X₂ (X₁ - c)) 1, lt_max_of_lt_right one_pos, fun X hX y ↦ ?_⟩
  have hX0 : 0 < X := one_pos.trans_le ((le_max_right _ _).trans hX)
  have hXγ : 0 < X ^ γ := Real.rpow_pos_of_pos hX0 _
  have h1 := H (X + c) (by linarith [(le_max_right _ _).trans ((le_max_left _ _).trans hX)]) y
  have h2 := hX₂ X ((le_max_left _ _).trans ((le_max_left _ _).trans hX))
  have hset : (hfin' (X + c)).toFinset = (hfin X).toFinset := by
    ext i
    simp
  rw [hset] at h1
  have e : ∑ i ∈ (hfin X).toFinset, a y i - K * X ^ γ =
      (∑ i ∈ (hfin X).toFinset, a y i - K * (X + c) ^ γ) + K * ((X + c) ^ γ - X ^ γ) := by ring
  have h3 : |(X + c) ^ γ - X ^ γ| = |(X + c) ^ γ / X ^ γ - 1| * X ^ γ := by
    rw [← abs_of_pos hXγ, ← abs_mul, abs_of_pos hXγ, sub_mul, div_mul_cancel₀ _ hXγ.ne', one_mul]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, h3]
  refine (add_le_add h1 le_rfl).trans ?_
  have h4 := mul_le_mul_of_nonneg_right h2 hXγ.le
  have h5 : η / 4 * (X + c) ^ γ = η / 4 * ((X + c) ^ γ / X ^ γ) * X ^ γ := by
    field_simp
  rw [h5]
  linarith

/-- **Karamata's Tauberian theorem**: let `a i ≥ 0` be weights at real points `x i`, finitely many
of them below each bound. If `t^γ ∑ a_i e^{-t x_i} → κ` as `t → 0+`, then
`X^{-γ} ∑_{x_i ≤ X} a_i → κ / Γ(γ + 1)` as `X → ∞`. For `γ < 0` the hypothesis holds only if all the
weights are `0`. -/
theorem karamata_tauberian {ι : Type*} {a x : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hfin : ∀ X : ℝ, {i | x i ≤ X}.Finite) {κ γ : ℝ}
    (hsum : ∀ t : ℝ, 0 < t → Summable fun i ↦ a i * Real.exp (-t * x i))
    (h : Tendsto (fun t ↦ t ^ γ * ∑' i, a i * Real.exp (-t * x i)) (𝓝[>] 0) (𝓝 κ)) :
    Tendsto (fun X ↦ X ^ (-γ) * ∑ i ∈ (hfin X).toFinset, a i) atTop
      (𝓝 (κ / Real.Gamma (γ + 1))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X₀, hX₀, H⟩ := karamata_tauberian_uniform (Y := Unit) (a := fun _ ↦ a) (fun _ ↦ ha)
    hfin (fun _ ↦ hsum) (fun η hη ↦ by
      obtain ⟨t₀, ht₀, H⟩ := Metric.tendsto_nhdsWithin_nhds.1 h η hη
      refine ⟨t₀, ht₀, fun t ht htt _ ↦ (H (Set.mem_Ioi.2 ht) ?_).le⟩
      rwa [Real.dist_0_eq_abs, abs_of_pos ht]) (ε / 2) (half_pos hε)
  refine ⟨X₀, fun X hX ↦ ?_⟩
  have hX0 : 0 < X := hX₀.trans_le hX
  have hXγ : 0 < X ^ γ := Real.rpow_pos_of_pos hX0 _
  have e : X ^ (-γ) * ∑ i ∈ (hfin X).toFinset, a i - κ / Real.Gamma (γ + 1)
      = (∑ i ∈ (hfin X).toFinset, a i - κ / Real.Gamma (γ + 1) * X ^ γ) / X ^ γ := by
    rw [Real.rpow_neg hX0.le]
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hXγ, div_lt_iff₀ hXγ]
  exact (H X hX ()).trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hXγ)

end AnalysisToolkit
