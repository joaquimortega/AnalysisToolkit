/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Pluripotential.Bergman
public import AnalysisToolkit.Pluripotential.Envelope
public import AnalysisToolkit.Pluripotential.Smoothing
public import AnalysisToolkit.Pluripotential.WeakContinuity

/-!
# Comparison with the Bergman measures of good weights

Let `μ` be a finite measure on a compact set `K ⊆ ℂⁿ` and `φ` a continuous weight, such that the
envelope `V` of `φ` on `K` is continuous and the Bernstein–Markov property holds. The integrals of a
smooth plurisubharmonic function `h ≥ -M` of logarithmic growth against the Bergman measures of
`(μ, φ)` are bounded from below (`exists_forall_le_integral_bergman`), by comparison of the Gram
determinants of `μ` with those of Lebesgue measure `dV`.

Let `ε, t > 0`, and let `φ'` be a good weight with `V + ε log (1 + |z|²) ≤ φ'` on `ℂⁿ` and
`φ' ≤ φ + ε (1 + κ)` on `K`, where `κ` is an upper bound of `log (1 + |z|²)` on `K`. Put
`ψ = φ' + t h`, and let `J_μ` and `J_ψ` be the integrals of `h` against the Bergman measures of
`(μ, φ)` and of `(dV, ψ)`. Write `L_ν(w)` for `logGram ν w k`. Then, up to terms that tend to `0`
as `k → ∞`:

* S1 (concavity for `μ`): `L_μ(φ + t h) - L_μ(φ) ≤ t J_μ`;
* S2 (bound of the Bergman function for `dV` on `K`): `L_dV(ψ) ≤ L_μ(φ + t h) + ε (1 + κ)`;
* S3 (Bernstein–Markov property and the envelope): `L_μ(φ) ≤ L_dV(φ') + ε`;
* S4 (concavity for `dV`): `t J_ψ ≤ L_dV(ψ) - L_dV(φ')`.

Adding them gives `J_ψ - ε (2 + κ) / t ≤ J_μ + o(1)`. The integrals `J_ψ` are bounded from below by
`IsGoodWeight.eventually_le_integral_bergman`. Finally `ε = t²` with `t` small, `φ'` is a smoothing
of `V + ε log (1 + |z|²)`, and the Monge–Ampère density of `ψ` is compared with that of the
approximations of `V`.

The Bernstein–Markov property is `HasBernsteinMarkov`. It follows from a bound with a power of `k`
(`HasBernsteinMarkov.of_le_mul_pow`), and together with `HasGrowthBound` it implies that the pair is
admissible (`HasBernsteinMarkov.isAdmissible`).

**Provenance.** `Pluripotential/Comparison.lean` of MR4348905 (same author, Apache-2.0). The two
lemmas on the Bernstein–Markov property are new, and two hypotheses of
`exists_forall_le_integral_bergman` are removed.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace AnalysisToolkit.Pluripotential

variable {n : ℕ}

variable {K : Set (Cn n)} {φ : Cn n → ℝ}

/-- The Bernstein–Markov property of `(μ, φ)` on `K`: for every `ε > 0` there is `C` with
`|p|² e^{-kφ} ≤ C e^{εk} ∫ |p|² e^{-kφ} dμ` on `K` for all `k ≥ 1` and all `p` of degree at
most `k`. -/
@[expose] def HasBernsteinMarkov (μ : Measure (Cn n)) (K : Set (Cn n)) (φ : Cn n → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k →
    ∀ z ∈ K, ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ≤
      C * Real.exp (ε * k) * ∫ w, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) ∂μ

/-- The Bernstein–Markov property follows from a bound with a power of `k`, that is, `|p|² e^{-kφ} ≤
C k^N ∫ |p|² e^{-kφ} dμ` on `K` for all `k ≥ 1` and all `p` of degree at most `k`. -/
theorem HasBernsteinMarkov.of_le_mul_pow {μ : Measure (Cn n)} {C N : ℝ}
    (h : ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k → ∀ z ∈ K,
      ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ≤
        C * (k : ℝ) ^ N * ∫ w, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) ∂μ) :
    HasBernsteinMarkov μ K φ := by
  intro ε hε
  set m := ⌈N⌉₊
  refine ⟨|C| * (m.factorial / ε ^ m), fun k hk p hp z hz ↦ (h k hk p hp z hz).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun w ↦ by positivity)
  rw [mul_assoc]
  refine mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg _)
  have h1 : (k : ℝ) ^ N ≤ (k : ℝ) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (Nat.le_ceil N)
  have h2 := Real.pow_div_factorial_le_exp (ε * k) (by positivity) m
  rw [div_le_iff₀ (by positivity), mul_pow] at h2
  refine h1.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- If `(μ, φ)` has the Bernstein–Markov property on `K` and the competitors of the envelope satisfy
`HasGrowthBound`, then `(μ, φ)` is admissible for every `k ≥ 1`. -/
theorem HasBernsteinMarkov.isAdmissible {μ : Measure (Cn n)} (hBM : HasBernsteinMarkov μ K φ)
    (hgr : HasGrowthBound K φ) {k : ℕ} (hk : 1 ≤ k) : IsAdmissible μ φ k := by
  refine .of_pos fun p hp h0 ↦ (integral_nonneg fun z ↦ by positivity).lt_of_ne fun h ↦ h0 ?_
  refine hgr.eq_zero fun z hz ↦ ?_
  obtain ⟨C, hC⟩ := hBM 1 one_pos
  have h1 := hC k hk p hp z hz
  rw [← h, mul_zero] at h1
  have h2 : ‖polyEval p z‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left h1 (Real.exp_pos _)
  simpa using h2

/-- If `v` is a smooth plurisubharmonic function with `V ≤ v ≤ V + ε`, and `V` differs from
`log (1 + |z|²)` by a bounded function, then `v + ε log (1 + |z|²)` is a good weight. -/
private theorem isGoodWeight_add_logWeight {V v : Cn n → ℝ} (hv : IsSmoothPsh v) {ε C₁ C₂ : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hVv : ∀ z, V z ≤ v z) (hvV : ∀ z, v z ≤ V z + ε)
    (h1 : ∀ z, logWeight z - C₁ ≤ V z) (h2 : ∀ z, V z ≤ logWeight z + C₂) :
    IsGoodWeight (fun z ↦ v z + ε * logWeight z) ε (1 + ε) := by
  refine ⟨by simpa only [one_mul] using hv.combo isSmoothPsh_logWeight zero_le_one hε,
    ⟨C₁, fun z ↦ ?_⟩, ⟨C₂ + 1, fun z ↦ ?_⟩⟩
  · linarith [hVv z, h1 z]
  · linarith [hvV z, h2 z]

/-- The smoothing of `V + ε log (1 + |z|²)`: a good weight between `V + ε log (1 + |z|²)` and
`V + ε + ε log (1 + |z|²)`. -/
private theorem exists_isGoodWeight_near {V : Cn n → ℝ} (hVs : IsSubmean V)
    (hVu : UniformContinuous V) {ε C₁ C₂ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h1 : ∀ z, logWeight z - C₁ ≤ V z) (h2 : ∀ z, V z ≤ logWeight z + C₂) :
    ∃ φ' : Cn n → ℝ, IsGoodWeight φ' ε (1 + ε) ∧ (∀ z, V z + ε * logWeight z ≤ φ' z) ∧
      ∀ z, φ' z ≤ V z + ε + ε * logWeight z := by
  obtain ⟨w, hw, -, hwV, hwlim⟩ := hVs.exists_antitone hVu
  obtain ⟨j, hj⟩ := (Metric.tendstoUniformly_iff.1 hwlim ε hε).exists
  have hVv : ∀ z, V z ≤ w j z := fun z ↦ (hwV j z).1
  have hvV : ∀ z, w j z ≤ V z + ε := fun z ↦ by
    have := hj z
    rw [dist_comm, Real.dist_eq] at this
    linarith [(abs_lt.1 this).2]
  exact ⟨fun z ↦ w j z + ε * logWeight z,
    isGoodWeight_add_logWeight (hw j) hε.le hε1 hVv hvV h1 h2,
    fun z ↦ by linarith [hVv z], fun z ↦ by linarith [hvV z]⟩

/-- Adding `t h`, with `h` smooth plurisubharmonic, bounded below and of logarithmic growth, to a
good weight gives a good weight. -/
private theorem isGoodWeight_add_mul {φ' h : Cn n → ℝ} {ε L B M t : ℝ}
    (hφ' : IsGoodWeight φ' ε L) (hh : IsSmoothPsh h) (hhB : HasLogGrowth B h)
    (hM : ∀ z, -M ≤ h z) (ht : 0 ≤ t) :
    IsGoodWeight (fun z ↦ φ' z + t * h z) ε (L + t * B) := by
  obtain ⟨c, hc⟩ := hφ'.lower
  obtain ⟨c', hc'⟩ := hφ'.upper
  obtain ⟨c'', hc''⟩ := hhB
  refine ⟨by simpa only [one_mul] using hφ'.isSmoothPsh.combo hh zero_le_one ht,
    ⟨c + t * M, fun z ↦ ?_⟩, ⟨c' + t * c'', fun z ↦ ?_⟩⟩
  · have := mul_le_mul_of_nonneg_left (hM z) ht
    linarith [hc z]
  · have := mul_le_mul_of_nonneg_left (hc'' z) ht
    linarith [hc' z]

/-- Step S1: concavity of `logGram` for the measure `μ`. -/
private theorem logGram_add_mul_sub_le {μ : Measure (Cn n)} [IsFiniteMeasure μ] (hK : IsCompact K)
    (hμ : μ Kᶜ = 0) (hφ : Continuous φ) {h : Cn n → ℝ} (hh : Continuous h) {k : ℕ} (hk : 1 ≤ k)
    (hadm : IsAdmissible μ φ k) {e : Idx n k → MvPolynomial (Fin n) ℂ}
    (he : IsPolyONB μ φ k e) (t : ℝ) :
    logGram μ (fun z ↦ φ z + t * h z) k - logGram μ φ k ≤
      t * ((Fintype.card (Idx n k) : ℝ)⁻¹ * ∫ z, h z * bergmanFun φ k e z ∂μ) := by
  have hψ : Continuous fun z ↦ φ z + t * h z := hφ.add (continuous_const.mul hh)
  refine (logGram_sub_le hk (hadm.of_isCompact hK hμ hψ) he fun p _ ↦ ?_).trans_eq ?_
  · exact integrable_of_compl_null hK hμ ((hψ.sub hφ).mul (continuous_weighted p hφ k))
  · simp only [add_sub_cancel_left, mul_assoc, integral_const_mul]
    ring

/-- Step S2: the weight `ψ` of Lebesgue measure against the weight `w` of `μ`. -/
private theorem logGram_volume_le {μ : Measure (Cn n)} [IsFiniteMeasure μ] (hμ : μ Kᶜ = 0)
    {ψ w : Cn n → ℝ} {a C : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hadm : IsAdmissible μ w k) (hadm' : IsAdmissible volume ψ k) (hC : 0 < C)
    (hsup : ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k → ∀ z ∈ K,
      ‖polyEval p z‖ ^ 2 * Real.exp (-(k * ψ z)) ≤
        C * (k : ℝ) ^ n * ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * ψ x)))
    (ha : ∀ z ∈ K, ψ z ≤ w z + a) :
    logGram volume ψ k ≤ logGram μ w k + a +
      (k : ℝ)⁻¹ * Real.log ((μ.real univ + 1) * C * (k : ℝ) ^ n) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have : (0 : ℝ) < μ.real univ + 1 := by positivity
  have hc : 0 < (μ.real univ + 1) * C * (k : ℝ) ^ n := by positivity
  have key := logGram_le_add (ν := μ) (φ := w) (ν' := volume) (φ' := ψ) hadm hadm'
    (c := (μ.real univ + 1) * C * (k : ℝ) ^ n * Real.exp (k * a))
    (mul_pos hc (Real.exp_pos _)) fun p hp ↦ by
      set I := ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * ψ x))
      have : 0 ≤ I := integral_nonneg fun x ↦ by positivity
      have hpt : ∀ᵐ z ∂μ, ‖polyEval p z‖ ^ 2 * Real.exp (-(k * w z)) ≤
          C * (k : ℝ) ^ n * I * Real.exp (k * a) := by
        filter_upwards [mem_ae_iff.2 hμ] with z hz
        have h1 : Real.exp (-(k * w z)) ≤ Real.exp (-(k * ψ z)) * Real.exp (k * a) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith [ha z hz]
        calc ‖polyEval p z‖ ^ 2 * Real.exp (-(k * w z))
            ≤ ‖polyEval p z‖ ^ 2 * Real.exp (-(k * ψ z)) * Real.exp (k * a) := by
              rw [mul_assoc]; gcongr
          _ ≤ C * (k : ℝ) ^ n * I * Real.exp (k * a) :=
              mul_le_mul_of_nonneg_right (hsup p hp z hz) (Real.exp_pos _).le
      refine (integral_mono_ae (hadm.integrable p hp) (integrable_const _) hpt).trans ?_
      rw [integral_const, smul_eq_mul]
      have : 0 ≤ C * (k : ℝ) ^ n * I * Real.exp (k * a) := by positivity
      nlinarith
  rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp, mul_add,
    inv_mul_cancel_left₀ hk0.ne'] at key
  linarith

/-- Step S3: Bernstein–Markov property and the envelope. -/
private theorem logGram_le_volume {μ : Measure (Cn n)} (hgr : HasGrowthBound K φ)
    {φ' : Cn n → ℝ} {ε C : ℝ} {k : ℕ} (hk : 1 ≤ k) (hkε : (n + 1 : ℝ) ≤ k * ε)
    (hadm : IsAdmissible μ φ k) (hadm' : IsAdmissible volume φ' k)
    (hBM : ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k → ∀ z ∈ K,
      ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ≤
        C * Real.exp (ε * k) * ∫ w, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) ∂μ)
    (hφ' : ∀ z, polyEnvelope K φ z + ε * logWeight z ≤ φ' z) :
    logGram μ φ k ≤ logGram volume φ' k + ε + (k : ℝ)⁻¹ *
      Real.log ((max C 0 + 1) * ((∫ z : Cn n, Real.exp (-((n + 1) * logWeight z))) + 1)) := by
  have hAi : Integrable fun z : Cn n ↦ Real.exp (-((n + 1) * logWeight z)) := by
    simpa only [zero_sub] using integrable_exp_sub_mul_logWeight (n := n) 0 (b := n + 1)
      (by linarith)
  set A := ∫ z : Cn n, Real.exp (-((n + 1) * logWeight z)) with hA
  have : 0 ≤ A := integral_nonneg fun z ↦ (Real.exp_pos _).le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : 0 < (max C 0 + 1) * (A + 1) := by positivity
  have key := logGram_le_add (ν := volume) (φ := φ') (ν' := μ) (φ' := φ) hadm' hadm
    (c := (max C 0 + 1) * (A + 1) * Real.exp (k * ε)) (mul_pos hc (Real.exp_pos _)) fun p hp ↦ by
      set J := ∫ w, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) ∂μ
      have : 0 ≤ J := integral_nonneg fun x ↦ by positivity
      set S := (max C 0 + 1) * Real.exp (k * ε) * J with hS
      have hK' : ∀ w ∈ K, ‖polyEval p w‖ ^ 2 ≤ S * Real.exp (k * φ w) := fun w hw ↦ by
        have h1 := hBM p hp w hw
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
        refine h1.trans ?_
        rw [hS, mul_comm ε]
        gcongr
        linarith [le_max_left C 0]
      have hpt : ∀ z, ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ' z)) ≤
          S * Real.exp (-((n + 1) * logWeight z)) := fun z ↦ by
        have h1 := sq_norm_le_mul_exp_polyEnvelope hgr hp hK' z
        calc ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ' z))
            ≤ S * Real.exp (k * polyEnvelope K φ z) * Real.exp (-(k * φ' z)) := by gcongr
          _ ≤ S * Real.exp (-((n + 1) * logWeight z)) := by
              rw [mul_assoc, ← Real.exp_add]
              gcongr
              have h2 := mul_le_mul_of_nonneg_left (hφ' z) hk0.le
              have h3 := mul_le_mul_of_nonneg_right hkε (logWeight_nonneg z)
              linarith
      refine (integral_mono (hadm'.integrable p hp)
        (hAi.const_mul S) hpt).trans ?_
      rw [integral_const_mul, ← hA]
      calc S * A ≤ S * (A + 1) := by gcongr; linarith
        _ = _ := by rw [hS]; ring
  rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp, mul_add,
    inv_mul_cancel_left₀ hk0.ne'] at key
  linarith

/-- Integrability of `h |p|² e^{-kψ}` when `ψ - t h` is also admissible and `h` is bounded below. -/
private theorem integrable_mul_weighted {ν : Measure (Cn n)} {φ' h : Cn n → ℝ} {t M : ℝ} {k : ℕ}
    (ht : 0 < t) (hk : 1 ≤ k) (hφ' : Continuous φ') (hh : Continuous h) (hM : ∀ z, -M ≤ h z)
    (hadm : IsAdmissible ν (fun z ↦ φ' z + t * h z) k) (hadm' : IsAdmissible ν φ' k)
    {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ k) :
    Integrable (fun z ↦ h z *
      (‖polyEval p z‖ ^ 2 * Real.exp (-(k * (φ' z + t * h z))))) ν := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkt : (0 : ℝ) < k * t := mul_pos hk0 ht
  have hψ : Continuous fun z ↦ φ' z + t * h z := hφ'.add (continuous_const.mul hh)
  refine Integrable.mono' (((hadm'.integrable p hp).const_mul (k * t)⁻¹).add
    ((hadm.integrable p hp).const_mul |M|))
    (hh.mul (continuous_weighted p hψ k)).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have habs : |h z| ≤ (k * t)⁻¹ * Real.exp (k * t * h z) + |M| := by
    have h1 : h z ≤ (k * t)⁻¹ * Real.exp (k * t * h z) := by
      rw [inv_mul_eq_div, le_div_iff₀ hkt, mul_comm]
      linarith [Real.add_one_le_exp (k * t * h z)]
    have h2 : 0 ≤ (k * t)⁻¹ * Real.exp (k * t * h z) := by positivity
    rw [abs_le]
    constructor
    · linarith [hM z, le_abs_self M]
    · linarith [abs_nonneg M]
  have hexp : Real.exp (k * t * h z) * Real.exp (-(k * (φ' z + t * h z))) =
      Real.exp (-(k * φ' z)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hW : 0 ≤ ‖polyEval p z‖ ^ 2 * Real.exp (-(k * (φ' z + t * h z))) := by positivity
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hW]
  refine (mul_le_mul_of_nonneg_right habs hW).trans_eq ?_
  rw [Pi.add_apply, ← hexp]
  ring

/-- Step S4: concavity of `logGram` for Lebesgue measure at the weight `φ' + t h`. -/
private theorem mul_integral_le_logGram_sub {φ' h : Cn n → ℝ} {t M : ℝ} {k : ℕ}
    (ht : 0 < t) (hk : 1 ≤ k) (hφ' : Continuous φ') (hh : Continuous h) (hM : ∀ z, -M ≤ h z)
    (hadm : IsAdmissible volume (fun z ↦ φ' z + t * h z) k) (hadm' : IsAdmissible volume φ' k)
    {e : Idx n k → MvPolynomial (Fin n) ℂ}
    (he : IsPolyONB volume (fun z ↦ φ' z + t * h z) k e) :
    t * ((Fintype.card (Idx n k) : ℝ)⁻¹ *
        ∫ z, h z * bergmanFun (fun z ↦ φ' z + t * h z) k e z) ≤
      logGram volume (fun z ↦ φ' z + t * h z) k - logGram volume φ' k := by
  have key := logGram_sub_le (φ' := φ') hk hadm' he fun p hp ↦ by
    refine ((integrable_mul_weighted ht hk hφ' hh hM hadm hadm' hp).const_mul (-t)).congr
      (.of_forall fun z ↦ ?_)
    ring
  have h1 : ∀ z, (φ' z - (φ' z + t * h z)) * bergmanFun (fun z ↦ φ' z + t * h z) k e z =
      -t * (h z * bergmanFun (fun z ↦ φ' z + t * h z) k e z) := fun z ↦ by ring
  simp only [h1, integral_const_mul] at key
  linear_combination key

/-- The error terms of the steps S2 and S3 tend to `0`. -/
private theorem tendsto_inv_mul_log_mul_pow {a : ℝ} (ha : 0 < a) (b : ℝ) (n : ℕ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * Real.log (a * (k : ℝ) ^ n) + (k : ℝ)⁻¹ * Real.log b)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ Real.log k / k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1
      one_ne_zero).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k : ℕ ↦ (Real.log a + Real.log b) / k + n * (Real.log k / k))
      atTop (𝓝 (0 + n * 0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).add (h1.const_mul _)
  rw [mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.log_mul ha.ne' (pow_pos hk0 n).ne', Real.log_pow]
  ring

/-- The comparison of `μ` with Lebesgue measure for the weight `φ' + t h`: the sum of the steps S1
to S4. -/
private theorem exists_forall_integral_sub_le {μ : Measure (Cn n)} [IsFiniteMeasure μ]
    (hK : IsCompact K) (hμ : μ Kᶜ = 0) (hφ : Continuous φ) (hgr : HasGrowthBound K φ)
    (hBM : HasBernsteinMarkov μ K φ) {e : (k : ℕ) → Idx n k → MvPolynomial (Fin n) ℂ}
    (he : ∀ k, 1 ≤ k → IsPolyONB μ φ k (e k)) {h φ' : Cn n → ℝ} {t M ε L L' κ : ℝ}
    (hh : Continuous h) (hM : ∀ z, -M ≤ h z) (ht : 0 < t) (hε : 0 < ε)
    (hφ' : IsGoodWeight φ' ε L) (hψ : IsGoodWeight (fun z ↦ φ' z + t * h z) ε L')
    (hVφ' : ∀ z, polyEnvelope K φ z + ε * logWeight z ≤ φ' z)
    (hKφ' : ∀ z ∈ K, φ' z ≤ φ z + ε * (1 + κ)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ e', IsPolyONB volume (fun z ↦ φ' z + t * h z) k e' →
      (Fintype.card (Idx n k) : ℝ)⁻¹ *
          (∫ z, h z * bergmanFun (fun z ↦ φ' z + t * h z) k e' z) - ε * (2 + κ) / t - η ≤
        (Fintype.card (Idx n k) : ℝ)⁻¹ * ∫ z, h z * bergmanFun φ k (e k) z ∂μ := by
  obtain ⟨C₂, hC₂, hsup⟩ := hψ.exists_sq_norm_le hK
  obtain ⟨C₃, hC₃⟩ := hBM ε hε
  set A := ∫ z : Cn n, Real.exp (-((n + 1) * logWeight z)) with hA
  have : 0 ≤ A := integral_nonneg fun z ↦ (Real.exp_pos _).le
  have hlim := tendsto_inv_mul_log_mul_pow (a := (μ.real univ + 1) * C₂)
    (by positivity) ((max C₃ 0 + 1) * (A + 1)) n
  filter_upwards [eventually_add_one_le_mul n hε, hlim.eventually_lt_const (mul_pos ht hη),
    eventually_ge_atTop 1]
    with k hk hsmall hk1 e' he'
  have hφ'c := hφ'.isSmoothPsh.contDiff.continuous
  have hkε : (n : ℝ) < k * ε := by linarith
  have hadmμ := (he k hk1).isAdmissible
  have hadm' := hφ'.isAdmissible hkε
  have hadmψ := he'.isAdmissible
  have hw : Continuous fun z ↦ φ z + t * h z := hφ.add (continuous_const.mul hh)
  have S1 := logGram_add_mul_sub_le hK hμ hφ hh hk1 hadmμ (he k hk1) t
  have S2 := logGram_volume_le hμ (ψ := fun z ↦ φ' z + t * h z) (a := ε * (1 + κ)) hk1
    (hadmμ.of_isCompact hK hμ hw) hadmψ hC₂ (fun p hp z hz ↦ hsup k hkε p hp z hz)
    (fun z hz ↦ by linarith [hKφ' z hz])
  have S3 := logGram_le_volume hgr hk1 hk hadmμ hadm' (fun p hp z hz ↦ hC₃ k hk1 p hp z hz)
    hVφ'
  have S4 := mul_integral_le_logGram_sub ht hk1 hφ'c hh hM hadmψ hadm' he'
  rw [← hA] at S3
  set Jμ := (Fintype.card (Idx n k) : ℝ)⁻¹ * ∫ z, h z * bergmanFun φ k (e k) z ∂μ
  set Jψ := (Fintype.card (Idx n k) : ℝ)⁻¹ *
    ∫ z, h z * bergmanFun (fun z ↦ φ' z + t * h z) k e' z
  have hsum : t * Jψ - ε * (2 + κ) - t * η ≤ t * Jμ := by linarith
  have h2 : t * (Jψ - ε * (2 + κ) / t - η) = t * Jψ - ε * (2 + κ) - t * η := by
    field_simp
  rw [← h2] at hsum
  exact le_of_mul_le_mul_left hsum ht

/-- The integrals of `h` against the Bergman measures of a good weight, from below. -/
private theorem eventually_le_integral_bergman_of_le {ψ h f φ' : Cn n → ℝ} {t M ε L F : ℝ}
    (hψ : IsGoodWeight ψ ε L) (hψe : ψ = fun z ↦ φ' z + t * h z) (hε : 0 < ε)
    (ht : 0 < t) (hφ' : IsGoodWeight φ' ε (1 + ε)) (hh : Continuous h) (hM : ∀ z, -M ≤ h z)
    (hf : Continuous f) (hfc : HasCompactSupport f) (h0 : ∀ z, 0 ≤ f z) (hF : ∀ z, f z ≤ F)
    (hfh : ∀ z, f z - M ≤ h z) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ e, IsPolyONB volume ψ k e →
      (∫ z, f z * maDensity ψ z) - F * (L ^ n - 1) - η - M ≤
        (Fintype.card (Idx n k) : ℝ)⁻¹ * ∫ z, h z * bergmanFun ψ k e z := by
  filter_upwards [hψ.eventually_le_integral_bergman hε hf h0 hF hη,
    eventually_add_one_le_mul n hε, eventually_ge_atTop 1] with k hk hkε hk1 e he
  have hadm := he.isAdmissible
  have hadm' := hφ'.isAdmissible (by linarith : (n : ℝ) < k * ε)
  have hψc := hψ.isSmoothPsh.contDiff.continuous
  obtain ⟨hBint, hBval⟩ := he.integral_bergmanFun
  have hhB : Integrable fun z ↦ h z * bergmanFun ψ k e z := by
    have : (fun z ↦ h z * bergmanFun ψ k e z) = fun z ↦
        ∑ i, h z * (‖polyEval (e i) z‖ ^ 2 * Real.exp (-(k * ψ z))) := by
      funext z
      rw [bergmanFun, Finset.sum_mul, Finset.mul_sum]
    rw [this]
    refine integrable_finsetSum _ fun i _ ↦ ?_
    subst hψe
    exact integrable_mul_weighted ht hk1 hφ'.isSmoothPsh.contDiff.continuous hh hM hadm hadm'
      (he.totalDegree_le i)
  have hfB : Integrable fun z ↦ f z * bergmanFun ψ k e z := by
    exact (hf.mul (continuous_bergmanFun hψc k e)).integrable_of_hasCompactSupport hfc.mul_right
  have hmono : (∫ z, f z * bergmanFun ψ k e z) - M * Fintype.card (Idx n k) ≤
      ∫ z, h z * bergmanFun ψ k e z := by
    rw [← hBval, ← integral_const_mul, ← integral_sub hfB (hBint.const_mul M)]
    refine integral_mono (hfB.sub (hBint.const_mul M)) hhB fun z ↦ ?_
    have := mul_le_mul_of_nonneg_right (hfh z) (bergmanFun_nonneg ψ k e z)
    simpa only [sub_mul] using this
  have hN := cast_card_idx_pos n k
  have h2 := mul_le_mul_of_nonneg_left hmono (inv_pos.2 hN).le
  rw [mul_sub, mul_comm M, inv_mul_cancel_left₀ hN.ne'] at h2
  linarith [hk e he]

/-- The choice of the parameter `t` (with `ε = t²`): all the errors are smaller than `η`. -/
private theorem exists_small_param (n : ℕ) (F B Cw κ κ' H : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ F * ((1 + t ^ 2 + t * B) ^ n - 1) < η ∧
      Cw * (t ^ 2 * (1 + κ') + t * H) < η ∧ t * (2 + κ) < η := by
  have small : ∀ g : ℝ → ℝ, Continuous g → g 0 = 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < η :=
    fun g hg h0 ↦ ((h0 ▸ hg.tendsto 0).eventually_lt_const hη).filter_mono
      nhdsWithin_le_nhds
  have h01 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, hsA, hsB, hsC⟩ := (h01.and
    ((small (fun t ↦ F * ((1 + t ^ 2 + t * B) ^ n - 1)) (by fun_prop) (by simp)).and
    ((small (fun t ↦ Cw * (t ^ 2 * (1 + κ') + t * H)) (by fun_prop) (by simp)).and
    (small (fun t ↦ t * (2 + κ)) (by fun_prop) (by simp))))).exists
  exact ⟨t, ht.1, ht.2, hsA, hsB, hsC⟩

/-- The comparison together with the lower bound for the Bergman measures of `ψ = φ' + t h`: a
lower bound of the integrals against the Bergman measures of `μ` by the Monge–Ampère density of
`ψ`. -/
private theorem eventually_maDensity_le_integral_bergman {μ : Measure (Cn n)} [IsFiniteMeasure μ]
    (hK : IsCompact K) (hμ : μ Kᶜ = 0) (hφ : Continuous φ) (hgr : HasGrowthBound K φ)
    (hBM : HasBernsteinMarkov μ K φ) {e : (k : ℕ) → Idx n k → MvPolynomial (Fin n) ℂ}
    (he : ∀ k, 1 ≤ k → IsPolyONB μ φ k (e k)) {h φ' f : Cn n → ℝ} {t M ε L' κ F : ℝ}
    (hh : Continuous h) (hM : ∀ z, -M ≤ h z) (ht : 0 < t) (hε : 0 < ε)
    (hφ' : IsGoodWeight φ' ε (1 + ε)) (hψ : IsGoodWeight (fun z ↦ φ' z + t * h z) ε L')
    (hVφ' : ∀ z, polyEnvelope K φ z + ε * logWeight z ≤ φ' z)
    (hKφ' : ∀ z ∈ K, φ' z ≤ φ z + ε * (1 + κ)) (hf : Continuous f) (hfc : HasCompactSupport f)
    (h0 : ∀ z, 0 ≤ f z) (hF : ∀ z, f z ≤ F) (hfh : ∀ z, f z - M ≤ h z) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop,
      (∫ z, f z * maDensity (fun z ↦ φ' z + t * h z) z) - F * (L' ^ n - 1) - M -
          ε * (2 + κ) / t - 2 * η ≤
        (Fintype.card (Idx n k) : ℝ)⁻¹ * ∫ z, h z * bergmanFun φ k (e k) z ∂μ := by
  filter_upwards [exists_forall_integral_sub_le hK hμ hφ hgr hBM he hh hM ht hε hφ' hψ hVφ' hKφ' hη,
    eventually_le_integral_bergman_of_le hψ rfl hε ht hφ' hh hM hf hfc h0 hF hfh hη,
    eventually_add_one_le_mul n hε] with k h1 h2 h3
  obtain ⟨e', he'⟩ := (hψ.isAdmissible (by linarith : (n : ℝ) < k * ε)).exists_isPolyONB
  linarith [h1 e' he', h2 e' he']

/-- The distance between the weight `φ' + t h` and an approximation `u` of the envelope `V`, at a
point. -/
private theorem abs_add_mul_sub_le {V φ' h u : Cn n → ℝ} {z : Cn n} {ε t κ H η : ℝ} (hε : 0 ≤ ε)
    (ht : 0 ≤ t) (hκ : logWeight z ≤ κ) (hH : |h z| ≤ H) (hu : |V z - u z| ≤ η)
    (h1 : V z + ε * logWeight z ≤ φ' z) (h2 : φ' z ≤ V z + ε + ε * logWeight z) :
    |φ' z + t * h z - u z| ≤ ε * (1 + κ) + t * H + η := by
  rw [abs_le] at hu hH ⊢
  have a2 := mul_le_mul_of_nonneg_left hκ hε
  have a4 := mul_le_mul_of_nonneg_left hH.1 ht
  have a5 := mul_le_mul_of_nonneg_left hH.2 ht
  have a6 := mul_nonneg hε (logWeight_nonneg z)
  constructor <;> linarith [hu.1, hu.2]

/-- The function `χ (h + M)`, with `χ` a cut-off and `h ≥ -M`. -/
private theorem cutoff_mul_add_properties {h χ : Cn n → ℝ} {M : ℝ} (hh : ContDiff ℝ ∞ h)
    (hM : ∀ z, -M ≤ h z) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχ01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (fun z ↦ χ z * (h z + M)) ∧ HasCompactSupport (fun z ↦ χ z * (h z + M)) ∧
      (∀ z, 0 ≤ χ z * (h z + M)) ∧ ∀ z, χ z * (h z + M) - M ≤ h z := by
  refine ⟨hχ.mul (hh.add contDiff_const), hχc.mul_right,
    fun z ↦ mul_nonneg (hχ01 z).1 (by linarith [hM z]), fun z ↦ ?_⟩
  have := mul_le_of_le_one_left (show 0 ≤ h z + M by linarith [hM z]) (hχ01 z).2
  linarith

/-- Bounds for `logWeight` and for a continuous function on the support of `f`. -/
private theorem exists_bounds_on_tsupport {f h : Cn n → ℝ} (hfc : HasCompactSupport f)
    (hh : Continuous h) : ∃ κ H : ℝ, 0 ≤ κ ∧ 0 ≤ H ∧ (∀ z ∈ tsupport f, logWeight z ≤ κ) ∧
      ∀ z ∈ tsupport f, |h z| ≤ H := by
  obtain ⟨κ, hκ⟩ := (hfc.isCompact.insert 0).bddAbove_image (f := logWeight)
    isSmoothPsh_logWeight.contDiff.continuous.continuousOn
  obtain ⟨H, hH⟩ := (hfc.isCompact.insert 0).exists_bound_of_continuousOn hh.continuousOn
  refine ⟨κ, H, (logWeight_nonneg _).trans (hκ (mem_image_of_mem _ (mem_insert 0 (tsupport f)))),
    (norm_nonneg _).trans (hH _ (mem_insert 0 (tsupport f))),
    fun z hz ↦ hκ (mem_image_of_mem _ (mem_insert_of_mem 0 hz)), fun z hz ↦ ?_⟩
  exact (Real.norm_eq_abs _) ▸ hH z (mem_insert_of_mem 0 hz)

/-- Weak continuity of the Monge–Ampère densities: if `u i` tends to `V` uniformly on the support of
`f` and `ψ` is at distance at most `E` from `V` there, then eventually the integral against `u i`
exceeds the one against `ψ` by at most `Cw E + η`. -/
private theorem eventually_integral_maDensity_le {f V ψ : Cn n → ℝ} {u : ℕ → Cn n → ℝ}
    {Cw L E η : ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hCw : 0 ≤ Cw)
    (hweak : ∀ u v : Cn n → ℝ, IsSmoothPsh u → HasLogGrowth L u → IsSmoothPsh v →
      HasLogGrowth L v → ∀ δ : ℝ, 0 ≤ δ → (∀ z ∈ tsupport f, |u z - v z| ≤ δ) →
        |∫ z, f z * (maDensity u z - maDensity v z)| ≤ Cw * δ)
    (hψ : IsSmoothPsh ψ) (hψg : HasLogGrowth L ψ) (hu : ∀ i, IsSmoothPsh (u i))
    (hug : ∀ i, HasLogGrowth L (u i)) (hunif : TendstoUniformlyOn u V atTop (tsupport f))
    (hE : 0 ≤ E) (hψV : ∀ z ∈ tsupport f, |ψ z - V z| ≤ E) (hη : 0 < η) :
    ∀ᶠ i in atTop,
      (∫ z, f z * maDensity (u i) z) ≤ (∫ z, f z * maDensity ψ z) + Cw * E + η := by
  have hη' : 0 < η / (Cw + 1) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif _ hη'] with i hi
  have hclose : ∀ z ∈ tsupport f, |ψ z - u i z| ≤ E + η / (Cw + 1) := fun z hz ↦
    (abs_sub_le _ (V z) _).trans
      (add_le_add (hψV z hz) (le_of_lt ((Real.dist_eq _ _) ▸ hi z hz)))
  have hw := hweak ψ (u i) hψ hψg (hu i) (hug i) _ (add_nonneg hE hη'.le) hclose
  have hint : ∀ g : Cn n → ℝ, IsSmoothPsh g → Integrable fun z ↦ f z * maDensity g z :=
    fun g hg ↦ (hf.mul (continuous_maDensity hg.contDiff)).integrable_of_hasCompactSupport
      hfc.mul_right
  simp only [mul_sub] at hw
  rw [integral_sub (hint ψ hψ) (hint _ (hu i)), abs_le] at hw
  have hηC : Cw * (η / (Cw + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith [hw.1]

/-- A smooth weight `φ'` close to `V + ε logWeight`, such that `ψ = φ' + t h` is a good weight
close to `V` on a set where `logWeight` and `h` are bounded. -/
private theorem exists_isGoodWeight_add_mul_near {V h : Cn n → ℝ} {ε t B M κ H C₁ C₂ : ℝ}
    {S : Set (Cn n)} (hVs : IsSubmean V) (hVu : UniformContinuous V) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hC₁ : ∀ z, logWeight z - C₁ ≤ V z) (hC₂ : ∀ z, V z ≤ logWeight z + C₂) (hh : IsSmoothPsh h)
    (hB : 0 ≤ B) (hhB : HasLogGrowth B h) (hM : ∀ z, -M ≤ h z) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hκ : ∀ z ∈ S, logWeight z ≤ κ) (hH : ∀ z ∈ S, |h z| ≤ H) :
    ∃ φ' : Cn n → ℝ, IsGoodWeight φ' ε (1 + ε) ∧
      (∀ z, V z + ε * logWeight z ≤ φ' z) ∧ (∀ z, φ' z ≤ V z + ε + ε * logWeight z) ∧
      IsGoodWeight (fun z ↦ φ' z + t * h z) ε (1 + ε + t * B) ∧
      HasLogGrowth (2 + B) (fun z ↦ φ' z + t * h z) ∧
      ∀ z ∈ S, |φ' z + t * h z - V z| ≤ ε * (1 + κ) + t * H := by
  obtain ⟨φ', hφ', hVφ', hφ'V⟩ := exists_isGoodWeight_near hVs hVu hε hε1 hC₁ hC₂
  have hψ : IsGoodWeight (fun z ↦ φ' z + t * h z) ε (1 + ε + t * B) :=
    isGoodWeight_add_mul hφ' hh hhB hM ht
  have htB : t * B ≤ B := mul_le_of_le_one_left hB ht1
  refine ⟨φ', hφ', hVφ', hφ'V, hψ, hψ.upper.mono (by linarith), fun z hz ↦ ?_⟩
  have := abs_add_mul_sub_le (u := V) (η := 0) hε.le ht (hκ z hz) (hH z hz)
    (by simp) (hVφ' z) (hφ'V z)
  simpa using this

/-- The envelope of a weight with growth bound, once it is continuous: uniformly continuous,
sub-mean, and at bounded distance from `logWeight`. -/
private theorem exists_polyEnvelope_bounds (hK : IsCompact K) (hφ : Continuous φ)
    (hbdd : BddBelow (φ '' K)) (hgr : HasGrowthBound K φ)
    (hV : Continuous (polyEnvelope K φ)) :
    UniformContinuous (polyEnvelope K φ) ∧ IsSubmean (polyEnvelope K φ) ∧
      ∃ C₁ C₂ : ℝ, (∀ z, logWeight z - C₁ ≤ polyEnvelope K φ z) ∧
        ∀ z, polyEnvelope K φ z ≤ logWeight z + C₂ := by
  obtain ⟨C₁, hC₁⟩ := exists_logWeight_sub_le_polyEnvelope hK.isBounded hbdd hgr
  obtain ⟨C₂, hC₂⟩ := hgr.hasLogGrowth
  simp only [one_mul] at hC₂ hC₁
  exact ⟨uniformContinuous_polyEnvelope hK hφ.continuousOn hgr hV,
    isSubmean_polyEnvelope hgr hbdd hV, C₁, C₂, hC₁, hC₂⟩

/-- **The lower bound**: for all large `k` and `i`, `∫ χ (h + M) maDensity (u i) - M - δ ≤ N_k⁻¹ ∫ h
B_k dμ`, where `B_k` is the Bergman function of `(μ, φ)` and `N_k` the dimension. Here `h` is
smooth, plurisubharmonic, of logarithmic growth, and at least `-M`; `χ` is a smooth function of
compact support with `0 ≤ χ ≤ 1`; `u i` are smooth plurisubharmonic functions of growth at most `1`
that converge locally uniformly to the envelope of `φ` on `K`. -/
theorem exists_forall_le_integral_bergman {μ : Measure (Cn n)} [IsFiniteMeasure μ]
    (hK : IsCompact K) (hμ : μ Kᶜ = 0) (hφ : Continuous φ)
    (hgr : HasGrowthBound K φ)
    (hBM : HasBernsteinMarkov μ K φ) {e : (k : ℕ) → Idx n k → MvPolynomial (Fin n) ℂ}
    (he : ∀ k, 1 ≤ k → IsPolyONB μ φ k (e k)) {u : ℕ → Cn n → ℝ} (hu : ∀ i, IsSmoothPsh (u i))
    (hug : ∀ i, HasLogGrowth 1 (u i))
    (hlim : TendstoLocallyUniformly u (polyEnvelope K φ) atTop) {h : Cn n → ℝ}
    (hh : IsSmoothPsh h) {B : ℝ} (hhB : HasLogGrowth B h) {M : ℝ}
    (hM : ∀ z, -M ≤ h z) {χ : Cn n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχ01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ i₀ : ℕ, ∀ k ≥ k₀, ∀ i ≥ i₀,
      (∫ z, χ z * (h z + M) * maDensity (u i) z) - M - δ ≤
        (Fintype.card (Idx n k) : ℝ)⁻¹ * ∫ z, h z * bergmanFun φ k (e k) z ∂μ := by
  have hbdd : BddBelow (φ '' K) := (hK.image hφ).bddBelow
  have hV : Continuous (polyEnvelope K φ) :=
    hlim.continuous (Eventually.of_forall fun i ↦ (hu i).contDiff.continuous).frequently
  obtain ⟨B, hB, hhB⟩ : ∃ B, 0 ≤ B ∧ HasLogGrowth B h :=
    ⟨max B 0, le_max_right _ _, hhB.mono (le_max_left _ _)⟩
  set V := polyEnvelope K φ
  obtain ⟨hVu, hVs, C₁, C₂, hC₁, hC₂⟩ := exists_polyEnvelope_bounds hK hφ hbdd hgr hV
  -- the cut-off function and the constants that do not depend on `ε`, `t`
  set f : Cn n → ℝ := fun z ↦ χ z * (h z + M) with _hfdef
  obtain ⟨hf, hfc, hf0, hfh⟩ : ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ z, 0 ≤ f z) ∧
      ∀ z, f z - M ≤ h z := cutoff_mul_add_properties hh.contDiff hM hχ hχc hχ01
  obtain ⟨F, hF⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hfF : ∀ z, f z ≤ F := fun z ↦ (le_abs_self _).trans (hF z)
  obtain ⟨Cw, hCw, hweak⟩ := exists_abs_integral_maDensity_sub_le hf hfc
    (L := 2 + B) (by linarith)
  obtain ⟨κ, hκ⟩ := hK.bddAbove_image (f := logWeight)
    isSmoothPsh_logWeight.contDiff.continuous.continuousOn
  obtain ⟨κ', H, hκ'0, hH0, hκ', hH⟩ := exists_bounds_on_tsupport hfc hh.contDiff.continuous
  -- the choice of `t`, and `ε = t²`
  have hδ6 : 0 < δ / 6 := by positivity
  obtain ⟨t, ht, ht1, hsA, hsB, hsC⟩ := exists_small_param n F B Cw κ κ' H hδ6
  set ε := t ^ 2 with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := pow_le_one₀ ht.le ht1.le
  -- the smooth weight `φ'` and `ψ = φ' + t h`
  obtain ⟨φ', hφ', hVφ', hφ'V, hψ, hψg, hψV⟩ := exists_isGoodWeight_add_mul_near hVs hVu hε hε1
    hC₁ hC₂ hh hB hhB hM ht.le ht1.le hκ' hH
  set ψ : Cn n → ℝ := fun z ↦ φ' z + t * h z
  have hE : 0 ≤ ε * (1 + κ') + t * H :=
    add_nonneg (mul_nonneg hε.le (by linarith)) (mul_nonneg ht.le hH0)
  -- the choice of `i₀`
  have hunif : TendstoUniformlyOn u V atTop (tsupport f) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hfc.isCompact).1
      hlim.tendstoLocallyUniformlyOn
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (eventually_integral_maDensity_le hf.continuous hfc hCw
    hweak hψ.isSmoothPsh hψg hu (fun i ↦ (hug i).mono (by linarith)) hunif hE hψV hδ6)
  -- the choice of `k₀`
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (eventually_maDensity_le_integral_bergman hK hμ hφ hgr hBM
    he hh.contDiff.continuous hM ht hε hφ' hψ hVφ'
    (κ := κ) (fun z hz ↦ by
      have h1 : V z ≤ φ z := polyEnvelope_le_of_mem hbdd hz
      have h2 := mul_le_mul_of_nonneg_left (hκ (mem_image_of_mem _ hz)) hε.le
      linarith [hφ'V z]) hf.continuous hfc hf0 hfF hfh hδ6)
  refine ⟨k₀, i₀, fun k hk i hi ↦ ?_⟩
  have h1 := hk₀ k hk
  have h2 := hi₀ i hi
  have hsC' : ε * (2 + κ) / t ≤ δ / 6 := by
    have : ε * (2 + κ) / t = t * (2 + κ) := by
      rw [hεdef]; field_simp
    linarith
  -- fold the cut-off function `f = χ (h + M)` in the goal
  change (∫ z, f z * maDensity (u i) z) - M - δ ≤ _
  have : Cw * (ε * (1 + κ') + t * H) = Cw * (t ^ 2 * (1 + κ') + t * H) := by rw [hεdef]
  linarith

end AnalysisToolkit.Pluripotential
