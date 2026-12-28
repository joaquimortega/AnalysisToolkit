/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.JensenZeros
public import AnalysisToolkit.PaleyWiener.ExpType
import TauCeti.Analysis.Complex.RealIdentity

/-!
# Zeros of functions of exponential type

The type `t` is counted in radians, as in `AnalysisToolkit.PaleyWiener.ExpType`.

* `IsExpTypeLE.sum_log_div_norm_add_le`: Jensen's inequality for an entire function of
  exponential type at most `t` with `‖f‖ ≤ M` on `ℝ` and `f x ≠ 0`, `x ∈ ℝ`:
  `∑_{u ∈ Z} log (R / |u - x|) + log ‖f x‖ ≤ log M + 2 t R / π` for zeros `Z` in `|z - x| ≤ R`.
* `eq_zero_of_mem_paleyWienerLp_top_of_forall_exists_zeros`: `f ∈ PW_t^∞` is zero if for every
  `J` it has `J` distinct zeros with `|ζ_j| ≤ (j + 1) / (2 D) + C` and `t < π D`.
* `eq_zero_of_mem_paleyWienerLp_top_of_perturbed_lattice`: `f ∈ PW_t^∞` is zero if it vanishes on
  an injective family `γ` with `|γ_k - k / D| ≤ L`, `k ∈ ℤ`, and `t < π D`.
* `dslope_mem_paleyWienerLp`: if `f ∈ PW_t^p` and `f α = 0`, then `(f z) / (z - α) ∈ PW_t^p`;
  `sub_mul_dslope_mem_paleyWienerLp`: the zero `α` can be moved to any point `β`.

**Provenance.** `DensitiesHarmonicMeasure/Bernstein.lean` and `MemPW.exists_replace_zero` of
`DensitiesHarmonicMeasure/PaleyWiener.lean` (MR2277823); `MemBernstein.sum_log_div_le` of
`OrtegaCerdaSeip/Necessity/Density.lean` and `MemBernstein.dslope_mem` of
`OrtegaCerdaSeip/Beurling/Lemma2.lean` (MR1682065). Stated for `IsExpTypeLE` and `paleyWienerLp`,
with type in radians; no lower bound on `M`; complex zeros near the lattice; every exponent `p` in
the division by a zero. Same author, Apache-2.0.
-/

public section

open Complex Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace AnalysisToolkit

variable {f : ℂ → ℂ} {t D : ℝ} {p : ℝ≥0∞}

/-! ## Jensen's inequality -/

/-- **Jensen's inequality for functions of exponential type.** `f` entire of type at most `t`,
bounded by `M` on `ℝ`, `f x ≠ 0` at a real point `x`, and `Z` a finite set of zeros of `f` in the
disc `|z - x| ≤ R`. -/
theorem IsExpTypeLE.sum_log_div_norm_add_le (hf : IsExpTypeLE t f) (hd : Differentiable ℂ f)
    {M : ℝ} (hM : ∀ y : ℝ, ‖f y‖ ≤ M) {x R : ℝ} (hx : f x ≠ 0)
    (hR : 0 ≤ R) (Z : Finset ℂ) (hZ : ∀ u ∈ Z, f u = 0 ∧ ‖u - x‖ ≤ R) :
    ∑ u ∈ Z, Real.log (R / ‖u - x‖) + Real.log ‖f x‖ ≤ Real.log M + 2 * t * R / Real.pi := by
  rcases lt_or_ge t 0 with ht | ht
  · exact absurd (congrFun (hf.eq_zero_of_neg hd ht) _) hx
  rcases hR.eq_or_lt with rfl | hR
  · have : Z = ∅ := Finset.eq_empty_of_forall_notMem fun u hu ↦ by
      obtain ⟨h1, h2⟩ := hZ u hu
      rw [norm_le_zero_iff, sub_eq_zero] at h2
      exact hx (h2 ▸ h1)
    subst this
    simpa using Real.log_le_log (norm_pos_iff.2 hx) (hM x)
  have hM0 : 0 < M := (norm_pos_iff.2 hx).trans_le (hM x)
  -- normalize, so that `log ‖g z‖ ≤ t |Im z|` also at the zeros of `g`
  set g : ℂ → ℂ := fun z ↦ f z / M with hg
  have hgd : Differentiable ℂ g := hd.div_const _
  have hng : ∀ z, ‖g z‖ = ‖f z‖ / M := fun z ↦ by simp [hg, abs_of_pos hM0]
  have hgx : g x ≠ 0 := div_ne_zero hx (ofReal_ne_zero.2 hM0.ne')
  have hsum := sum_log_div_norm_add_le_circleAverage (f := g) (c := x) hR
    (fun z _ ↦ hgd.analyticAt z) hgx Z fun u hu ↦ ⟨by simp [hg, (hZ u hu).1], (hZ u hu).2⟩
  have havg : Real.circleAverage (fun z ↦ Real.log ‖g z‖) x R ≤ 2 * t * R / Real.pi := by
    have hle : Real.circleAverage (fun z ↦ Real.log ‖g z‖) x R ≤
        Real.circleAverage (fun z : ℂ ↦ 0 + t * |z.im|) x R := by
      refine Real.circleAverage_mono
        (MeromorphicOn.circleIntegrable_log_norm fun z _ ↦ (hgd.analyticAt z).meromorphicAt)
        (Continuous.continuousOn (by fun_prop)).circleIntegrable' fun z _ ↦ ?_
      rw [zero_add]
      rcases eq_or_ne (g z) 0 with hz | hz
      · rw [hz, norm_zero, Real.log_zero]
        positivity
      refine (Real.log_le_log (norm_pos_iff.2 hz) ?_).trans_eq (Real.log_exp _)
      rw [hng, div_le_iff₀' hM0]
      exact hf.norm_le_mul_exp_abs_im hd hM z
    rw [circleAverage_add_mul_abs_im, abs_of_pos hR] at hle
    exact hle.trans_eq (by ring)
  have hlog : Real.log ‖g x‖ = Real.log ‖f x‖ - Real.log M := by
    rw [hng, Real.log_div (norm_ne_zero_iff.2 hx) hM0.ne']
  linarith

/-! ## Uniqueness -/

/-- An upper bound in Stirling's formula: `log n! ≤ n log n - n + log n + 1`. -/
private theorem log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial) ≤ n * Real.log n - n + Real.log n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have h := Real.one_sub_inv_le_log_of_pos (x := (n + 1) / n) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    rw [Nat.factorial_succ]; push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have h2 : (n + 1 : ℝ) * (1 - ((n + 1) / n : ℝ)⁻¹) = 1 := by field_simp; ring
    have h3 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ n + 1)
    rw [h2] at h3
    nlinarith

/-- `∑ log (j + 1 + q)` over `j < J` as a difference of logarithms of factorials. -/
private theorem sum_log_add_eq (q J : ℕ) :
    ∑ j ∈ Finset.range J, Real.log (j + 1 + q) =
      Real.log ((J + q).factorial) - Real.log (q.factorial) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, show J + 1 + q = (J + q) + 1 by ring, Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    ring_nf

/-- The sum of `log ((J + q) / (j + 1 + q))` over `j < J` is `J` up to a logarithm. -/
private theorem sum_log_quotient_ge (q J : ℕ) (hJ : 1 ≤ J) :
    (J : ℝ) - (q + 1) * Real.log (J + q) - 1 ≤
      ∑ j ∈ Finset.range J, Real.log ((J + q) / (j + 1 + q)) := by
  have h1 : ∑ j ∈ Finset.range J, Real.log ((J + q) / (j + 1 + q)) =
      J * Real.log (J + q) - ∑ j ∈ Finset.range J, Real.log (j + 1 + q) := by
    have h : ∀ j ∈ Finset.range J, Real.log ((J + q) / (j + 1 + q)) =
        Real.log (J + q) - Real.log (j + 1 + q) := fun j _ ↦ by
      have : (0 : ℝ) < J := by exact_mod_cast hJ
      rw [Real.log_div (by positivity) (by positivity)]
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib]
    simp
  have h2 := log_factorial_le (J + q) (by omega)
  have h3 : 0 ≤ Real.log (q.factorial) :=
    Real.log_nonneg (by exact_mod_cast q.factorial_pos)
  rw [h1, sum_log_add_eq]
  push_cast at h2 ⊢
  linarith

/-- A linear function of positive slope is not bounded by a logarithm. -/
private theorem not_forall_mul_le_log {c : ℝ} (hc : 0 < c) (q : ℕ) (K : ℝ)
    (key : ∀ J : ℕ, 1 ≤ J → c * J ≤ (q + 1) * Real.log (J + q) + K) : False := by
  have hlim : Tendsto (fun J : ℕ ↦ (J : ℝ) + q) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hε : 0 < c / (2 * (q + 1)) := by positivity
  have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto hlim).def hε
  have hbig : ∀ᶠ J : ℕ in atTop, c * q / 2 + K < c / 2 * J :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hc)).eventually_gt_atTop _
  obtain ⟨J, hJlog, hJbig, hJ1⟩ := (hlog.and (hbig.and (eventually_ge_atTop 1))).exists
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  simp only [Function.comp, id_eq, Real.norm_eq_abs] at hJlog
  rw [abs_of_nonneg (Real.log_nonneg (by linarith)),
    abs_of_nonneg (show (0 : ℝ) ≤ J + q by linarith)] at hJlog
  have h5 := mul_le_mul_of_nonneg_left hJlog (show (0 : ℝ) ≤ q + 1 by linarith)
  have h6 : (q + 1) * (c / (2 * (q + 1)) * (J + q)) = c / 2 * J + c * q / 2 := by
    field_simp
  have := key J hJ1
  linarith

/-- Jensen's inequality with `J` zeros near the lattice of density `D`: the inequality that bounds
`J` when `t < π D`. -/
private theorem one_sub_mul_le_log_add (hd : Differentiable ℂ f) (hexp : IsExpTypeLE t f)
    (hD : 0 < D) {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {x : ℝ} (hx : f x ≠ 0)
    {C : ℝ} {q J : ℕ} (hqC : 2 * D * (C + 1 / (2 * D) + |x|) ≤ q) (hJ : 1 ≤ J)
    {ζ : ℕ → ℂ} (hinj : InjOn ζ (Iio J))
    (hζ : ∀ j < J, f (ζ j) = 0 ∧ ‖ζ j‖ ≤ (j + 1) / (2 * D) + C) :
    (1 - t / (Real.pi * D)) * J ≤ (q + 1) * Real.log (J + q) +
      (Real.log M + 2 * t * (C + 1 / (2 * D) + |x|) / Real.pi - Real.log ‖f x‖ + 1) := by
  have hC : 0 ≤ C + 1 / (2 * D) := by
    have := (norm_nonneg _).trans (hζ 0 hJ).2
    rwa [Nat.cast_zero, zero_add, add_comm] at this
  set C' : ℝ := C + 1 / (2 * D) + |x|
  have hC'0 : 0 ≤ C' := add_nonneg hC (abs_nonneg x)
  set θ : ℝ := t / (Real.pi * D) with hθ
  set K : ℝ := Real.log M + 2 * t * C' / Real.pi - Real.log ‖f x‖ + 1 with hK
  have : (0 : ℝ) < J := by exact_mod_cast hJ
  set R : ℝ := J / (2 * D) + C' with hR
  have hRpos : 0 < R := add_pos_of_pos_of_nonneg (by positivity) hC'0
  have hζx : ∀ j < J, ‖ζ j - x‖ ≤ (j + 1) / (2 * D) + C' := fun j hj ↦ by
    have h1 := norm_sub_le (ζ j) x
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 := (hζ j hj).2
    have h3 : 0 ≤ 1 / (2 * D) := by positivity
    linarith
  have hinj' : InjOn ζ (Finset.range J) := by rwa [Finset.coe_range]
  have hsum := hexp.sum_log_div_norm_add_le hd hM hx hRpos.le
    ((Finset.range J).image ζ) (by
      intro u hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
      rw [Finset.mem_range] at hj
      refine ⟨(hζ j hj).1, (hζx j hj).trans ?_⟩
      have : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
      rw [hR]
      gcongr)
  rw [Finset.sum_image hinj'] at hsum
  have hlow : ∑ j ∈ Finset.range J, Real.log ((J + q) / (j + 1 + q)) ≤
      ∑ j ∈ Finset.range J, Real.log (R / ‖ζ j - x‖) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hζ0 : ζ j - x ≠ 0 := sub_ne_zero.2 fun h ↦ hx (h ▸ (hζ j hj).1)
    have hjJ : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
    refine Real.log_le_log (by positivity) ?_
    have h1 : ((J : ℝ) + q) / (j + 1 + q) ≤ (J + 2 * D * C') / (j + 1 + 2 * D * C') := by
      have : 0 ≤ 2 * D * C' := mul_nonneg (by positivity) hC'0
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hqC (sub_nonneg.2 hjJ)]
    have h2 : (J + 2 * D * C') / (j + 1 + 2 * D * C') = R / ((j + 1) / (2 * D) + C') := by
      rw [hR]
      field_simp
    exact h1.trans (h2.trans_le
      (div_le_div_of_nonneg_left hRpos.le (norm_pos_iff.2 hζ0) (hζx j hj)))
  have h3 := sum_log_quotient_ge q J hJ
  have h4 : 2 * t * R / Real.pi = θ * J + 2 * t * C' / Real.pi := by
    rw [hR, hθ]
    field_simp
  rw [hK]
  linarith

/-- **Too many zeros.** A function of `PW_t^∞` that for every `J` has `J` distinct zeros `ζ_j` with
`‖ζ_j‖ ≤ (j + 1) / (2 D) + C`, where `t < π D`, is zero. -/
theorem eq_zero_of_mem_paleyWienerLp_top_of_forall_exists_zeros (hf : f ∈ paleyWienerLp t ∞)
    (htD : t < Real.pi * D) {C : ℝ} (hz : ∀ J : ℕ, ∃ ζ : ℕ → ℂ, InjOn ζ (Iio J) ∧
      ∀ j < J, f (ζ j) = 0 ∧ ‖ζ j‖ ≤ (j + 1) / (2 * D) + C) : f = 0 := by
  obtain ⟨hd, hexp, M, hM⟩ := mem_paleyWienerLp_top_iff.1 hf
  rcases lt_or_ge t 0 with ht | ht
  · exact hexp.eq_zero_of_neg hd ht
  have hD : 0 < D := pos_of_mul_pos_right (ht.trans_lt htD) Real.pi_pos.le
  -- a real point where `f` does not vanish
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x : ℝ, f x ≠ 0 := by
    by_contra! h
    exact hne (funext fun z ↦ hd.differentiableOn.eqOn_of_frequently_ofReal_eq
      (differentiableOn_const (0 : ℂ)) isOpen_univ isPreconnected_univ
      (mem_univ ((0 : ℝ) : ℂ)) (.of_forall h) (mem_univ z))
  set C' : ℝ := C + 1 / (2 * D) + |x|
  set q : ℕ := ⌈2 * D * C'⌉₊
  have hqC : 2 * D * C' ≤ q := Nat.le_ceil _
  set θ : ℝ := t / (Real.pi * D) with hθ
  set K : ℝ := Real.log M + 2 * t * C' / Real.pi - Real.log ‖f x‖ + 1
  have key (J : ℕ) (hJ : 1 ≤ J) : (1 - θ) * J ≤ (q + 1) * Real.log (J + q) + K := by
    obtain ⟨ζ, hinj, hζ⟩ := hz J
    exact one_sub_mul_le_log_add hd hexp hD hM hx hqC hJ hinj hζ
  have hc : 0 < 1 - θ := by
    rw [sub_pos, hθ, div_lt_one (by positivity)]
    exact htD
  exact not_forall_mul_le_log hc q K key

/-- **Uniqueness for perturbed lattices.** A function of `PW_t^∞` that vanishes on an injective
family `γ_k`, `k ∈ ℤ`, with `‖γ_k - k / D‖ ≤ L` and `t < π D`, is zero. -/
theorem eq_zero_of_mem_paleyWienerLp_top_of_perturbed_lattice (hf : f ∈ paleyWienerLp t ∞)
    (htD : t < Real.pi * D) {γ : ℤ → ℂ} (hinj : Function.Injective γ) {L : ℝ}
    (hγ : ∀ k : ℤ, ‖γ k - k / D‖ ≤ L) (h0 : ∀ k, f (γ k) = 0) : f = 0 := by
  rcases lt_or_ge t 0 with ht | ht
  · exact hf.2.1.eq_zero_of_neg hf.1 ht
  have hD : 0 < D := pos_of_mul_pos_right (ht.trans_lt htD) Real.pi_pos.le
  -- enumerate `ℤ` as `0, 1, -1, 2, -2, …`
  set e : ℕ → ℤ := fun j ↦ if j % 2 = 0 then -((j / 2 : ℕ) : ℤ) else (((j + 1) / 2 : ℕ) : ℤ)
    with he
  have heinj : Function.Injective e := fun a b hab ↦ by
    simp only [he] at hab
    split_ifs at hab <;> omega
  have heabs : ∀ j : ℕ, |((e j : ℤ) : ℝ)| ≤ (j + 1) / 2 := fun j ↦ by
    have h : 2 * |e j| ≤ (j : ℤ) + 1 := by
      simp only [he]
      split_ifs <;> rcases abs_cases (-((j / 2 : ℕ) : ℤ)) <;>
        rcases abs_cases (((j + 1) / 2 : ℕ) : ℤ) <;> omega
    have h' : (2 : ℝ) * |((e j : ℤ) : ℝ)| ≤ (j : ℝ) + 1 := by exact_mod_cast h
    linarith
  refine eq_zero_of_mem_paleyWienerLp_top_of_forall_exists_zeros hf htD (C := L) fun J ↦
    ⟨fun j ↦ γ (e j), (hinj.comp heinj).injOn, fun j _ ↦ ⟨h0 _, ?_⟩⟩
  have h1 := norm_le_norm_sub_add (γ (e j)) (((e j : ℤ) : ℂ) / D)
  have h2 : ‖((e j : ℤ) : ℂ) / D‖ ≤ (j + 1) / (2 * D) := by
    rw [norm_div, Complex.norm_intCast, Complex.norm_of_nonneg hD.le, ← div_div]
    gcongr
    exact heabs j
  have h3 := hγ (e j)
  linarith

/-! ## Division by a zero -/

/-- The difference quotient of an entire function of type at most `t` has type at most `t`. -/
theorem IsExpTypeLE.dslope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : IsExpTypeLE t f) (hd : Differentiable ℂ f) (α : ℂ) :
    IsExpTypeLE t (dslope f α) := by
  have hg : Differentiable ℂ (_root_.dslope f α) := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope univ_mem).2 hd.differentiableOn)
  rcases lt_or_ge t 0 with ht | ht
  · rw [hf.eq_zero_of_neg hd ht]
    intro ε _
    refine ⟨0, fun z ↦ ?_⟩
    rcases eq_or_ne z α with rfl | h <;> simp [dslope_of_ne, slope, *]
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := hf.exists_pos hε
  obtain ⟨K, hK⟩ := (isCompact_closedBall α 1).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK α (mem_closedBall_self zero_le_one))
  refine ⟨K + C + ‖f α‖, fun z ↦ ?_⟩
  have hexp : 1 ≤ Real.exp ((t + ε) * ‖z‖) := Real.one_le_exp (by positivity)
  rcases le_or_gt ‖z - α‖ 1 with hz | hz
  · refine (hK z (mem_closedBall_iff_norm.2 hz)).trans ?_
    exact (le_add_of_nonneg_right hC0.le |>.trans (le_add_of_nonneg_right (norm_nonneg _))).trans
      (le_mul_of_one_le_right (by positivity) hexp)
  have hne : z ≠ α := by
    rintro rfl
    norm_num at hz
  have h1 : ‖_root_.dslope f α z‖ ≤ ‖f z - f α‖ := by
    rw [dslope_of_ne _ hne, slope_def_module, norm_smul, norm_inv]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hz.le)
  calc ‖_root_.dslope f α z‖ ≤ ‖f z‖ + ‖f α‖ := h1.trans (norm_sub_le _ _)
    _ ≤ C * Real.exp ((t + ε) * ‖z‖) + ‖f α‖ * Real.exp ((t + ε) * ‖z‖) :=
      add_le_add (hC z) (le_mul_of_one_le_right (norm_nonneg _) hexp)
    _ ≤ (K + C + ‖f α‖) * Real.exp ((t + ε) * ‖z‖) := by
      rw [← add_mul]
      gcongr
      exact le_add_of_nonneg_left hK0

/-- **Division by a zero.** If `f ∈ PW_t^p` and `f α = 0`, the difference quotient
`f z / (z - α)` (with the value `f' α` at `α`) is in `PW_t^p`. -/
theorem dslope_mem_paleyWienerLp (hf : f ∈ paleyWienerLp t p) {α : ℂ} (hα : f α = 0) :
    dslope f α ∈ paleyWienerLp t p := by
  obtain ⟨hd, hexp, hLp⟩ := mem_paleyWienerLp_iff.1 hf
  have hg : Differentiable ℂ (dslope f α) := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope univ_mem).2 hd.differentiableOn)
  refine mem_paleyWienerLp_iff.2 ⟨hg, hexp.dslope hd α, ?_⟩
  obtain ⟨K, hK⟩ := (isCompact_closedBall α 1).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hmaj : MemLp (fun x : ℝ ↦ ‖f x‖ + (Icc (α.re - 1) (α.re + 1)).indicator (fun _ ↦ K) x)
      p volume :=
    hLp.norm.add (memLp_indicator_const p measurableSet_Icc.nullMeasurableSet K
      (Or.inr measure_Icc_lt_top.ne))
  refine hmaj.mono' (hg.continuous.comp continuous_ofReal).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK α (mem_closedBall_self zero_le_one))
  have hind : 0 ≤ (Icc (α.re - 1) (α.re + 1)).indicator (fun _ ↦ K) x :=
    indicator_nonneg (fun _ _ ↦ hK0) _
  rcases le_or_gt ‖(x : ℂ) - α‖ 1 with hx | hx
  · have h1 := (abs_re_le_norm ((x : ℂ) - α)).trans hx
    rw [sub_re, ofReal_re, abs_le] at h1
    have hmem : x ∈ Icc (α.re - 1) (α.re + 1) := ⟨by linarith [h1.1], by linarith [h1.2]⟩
    rw [indicator_of_mem hmem]
    exact (hK _ (mem_closedBall_iff_norm.2 hx)).trans (le_add_of_nonneg_left (norm_nonneg _))
  · have hne : (x : ℂ) ≠ α := by
      rintro h
      norm_num [h] at hx
    refine le_add_of_le_of_nonneg ?_ hind
    rw [dslope_of_ne _ hne, slope_def_field, hα, sub_zero, norm_div]
    exact div_le_self (norm_nonneg _) hx.le

/-- **Moving a zero.** If `f ∈ PW_t^p` and `f α = 0`, then `(z - β) f z / (z - α)` is in `PW_t^p`;
it vanishes at `β`, and `sub_mul_dslope_of_ne` gives its values. -/
theorem sub_mul_dslope_mem_paleyWienerLp (hf : f ∈ paleyWienerLp t p) {α : ℂ} (hα : f α = 0)
    (β : ℂ) : (fun z ↦ (z - β) * dslope f α z) ∈ paleyWienerLp t p := by
  have h : (fun z ↦ (z - β) * dslope f α z) = f + (α - β) • dslope f α := by
    funext z
    have h := sub_smul_dslope f α z
    rw [smul_eq_mul, hα, sub_zero] at h
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h]
    ring
  rw [h]
  exact add_mem hf (Submodule.smul_mem _ _ (dslope_mem_paleyWienerLp hf hα))

/-- The value of `(z - β) * dslope f α z` away from the zero `α` of `f`. -/
theorem sub_mul_dslope_of_ne {α z : ℂ} (hα : f α = 0) (hz : z ≠ α) (β : ℂ) :
    (z - β) * dslope f α z = f z * ((z - β) / (z - α)) := by
  rw [dslope_of_ne _ hz, slope_def_field, hα, sub_zero]
  ring

end AnalysisToolkit
