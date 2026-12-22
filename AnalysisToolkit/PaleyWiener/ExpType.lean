/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
import TauCeti.Analysis.Complex.PhragmenLindelof.Basic
import TauCeti.Analysis.Complex.RealIdentity

/-!
# Functions of exponential type and the spaces `PW_t^p`

* `IsExpTypeLE t f`: `f` has exponential type at most `t`, that is `‖f z‖ ≤ C_ε e^{(t + ε) ‖z‖}`
  for every `ε > 0`. Operations, and the bound `‖f z‖ ≤ M e^{t |Im z|}` if `‖f‖ ≤ M` on `ℝ`.
* `paleyWienerLp t p`: the space `PW_t^p` of the entire functions of exponential type at most `t`
  whose restriction to `ℝ` is in `L^p`, `0 < p ≤ ∞`. For `p = ∞` it is Bernstein's space `B_t`.
  The type is counted in radians: the functions of type `π τ` are `paleyWienerLp (π * τ) p`.
  Real translations and dilations, products.

The Paley–Wiener theorem is in `AnalysisToolkit.PaleyWiener.Theorem` for `p = 2`.

**Provenance.** The definitions are those of MR1923965 (`IsExpTypeLE`, `MemPW`, the case `t = π`,
`p = 2`), with any type and any exponent; the lemmas on `MemPW` of
`DensitiesHarmonicMeasure/PaleyWiener.lean` (MR2277823), generalized. Same author, Apache-2.0.
-/

@[expose] public noncomputable section

open Complex Filter MeasureTheory Set
open scoped ENNReal Topology ComplexConjugate

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] {f g : ℂ → E} {s t : ℝ}

/-! ## Exponential type -/

/-- `f` has *exponential type at most `t`*: for every `ε > 0` there is a constant `C` with
`‖f z‖ ≤ C e^{(t + ε) ‖z‖}` for all `z`. -/
def IsExpTypeLE (t : ℝ) (f : ℂ → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp ((t + ε) * ‖z‖)

/-- The bound of the definition with a positive constant. -/
theorem IsExpTypeLE.exists_pos (hf : IsExpTypeLE t f) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp ((t + ε) * ‖z‖) := by
  obtain ⟨C, hC⟩ := hf ε hε
  exact ⟨max C 1, by positivity, fun z ↦ (hC z).trans (by gcongr; exact le_max_left _ _)⟩

/-- A function with `‖f z‖ ≤ C e^{t ‖z‖}` has exponential type at most `t`. -/
theorem isExpTypeLE_of_norm_le {C : ℝ} (h : ∀ z, ‖f z‖ ≤ C * Real.exp (t * ‖z‖)) :
    IsExpTypeLE t f := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  exact fun ε hε ↦ ⟨C, fun z ↦ (h z).trans (by gcongr; linarith)⟩

/-- A function with `‖f z‖ ≤ C e^{t |Im z|}` has exponential type at most `t ≥ 0`. -/
theorem isExpTypeLE_of_norm_le_im (ht : 0 ≤ t) {C : ℝ}
    (h : ∀ z, ‖f z‖ ≤ C * Real.exp (t * |z.im|)) : IsExpTypeLE t f := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  exact isExpTypeLE_of_norm_le fun z ↦ (h z).trans (by gcongr; exact abs_im_le_norm z)

/-- A function of type at most `s ≤ t` has type at most `t`. -/
theorem IsExpTypeLE.mono (hf : IsExpTypeLE s f) (h : s ≤ t) : IsExpTypeLE t f := fun ε hε ↦ by
  obtain ⟨C, hC0, hC⟩ := hf.exists_pos hε
  exact ⟨C, fun z ↦ (hC z).trans (by gcongr)⟩

/-- A function of type at most `t'` for all `t' > t` has type at most `t`. -/
theorem isExpTypeLE_of_forall_lt (h : ∀ t' > t, IsExpTypeLE t' f) : IsExpTypeLE t f := fun ε hε ↦ by
  obtain ⟨C, hC⟩ := h (t + ε / 2) (by linarith) (ε / 2) (by linarith)
  exact ⟨C, fun z ↦ (hC z).trans_eq (by ring_nf)⟩

/-- The zero function has type at most `t`, for every real `t`. -/
theorem isExpTypeLE_zero (t : ℝ) : IsExpTypeLE t (0 : ℂ → E) := fun _ _ ↦ ⟨0, by simp⟩

/-- A constant has type at most `t`, for `t ≥ 0`. -/
theorem isExpTypeLE_const (ht : 0 ≤ t) (c : E) : IsExpTypeLE t fun _ ↦ c :=
  isExpTypeLE_of_norm_le_im ht (C := ‖c‖) fun z ↦
    le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))

/-- The sum of two functions of type at most `t`. -/
theorem IsExpTypeLE.add (hf : IsExpTypeLE t f) (hg : IsExpTypeLE t g) : IsExpTypeLE t (f + g) := by
  intro ε hε
  obtain ⟨C, hC⟩ := hf ε hε
  obtain ⟨D, hD⟩ := hg ε hε
  exact ⟨C + D, fun z ↦ (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hC z) (hD z))⟩

/-- The opposite of a function of type at most `t`. -/
theorem IsExpTypeLE.neg (hf : IsExpTypeLE t f) : IsExpTypeLE t (-f) := fun ε hε ↦
  (hf ε hε).imp fun _ h z ↦ by simpa using h z

/-- The difference of two functions of type at most `t`. -/
theorem IsExpTypeLE.sub (hf : IsExpTypeLE t f) (hg : IsExpTypeLE t g) : IsExpTypeLE t (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- The function `e^{a z}` has type at most `|a|`. -/
theorem isExpTypeLE_cexp_mul (a : ℂ) : IsExpTypeLE ‖a‖ fun z ↦ exp (a * z) :=
  isExpTypeLE_of_norm_le (C := 1) fun z ↦ by
    rw [one_mul, norm_exp, ← norm_mul]
    exact Real.exp_le_exp.2 (re_le_norm _)

/-- If `f` has type at most `t`, then `z ↦ f (a z)` has type at most `|a| t`. -/
theorem IsExpTypeLE.comp_const_mul (hf : IsExpTypeLE t f) (a : ℂ) :
    IsExpTypeLE (‖a‖ * t) fun z ↦ f (a * z) := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := hf.exists_pos (ε := ε / (‖a‖ + 1)) (by positivity)
  refine ⟨C, fun z ↦ (hC _).trans ?_⟩
  have h : ‖a‖ * (ε / (‖a‖ + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg a]
  rw [norm_mul, ← mul_assoc]
  gcongr
  linarith

/-- The type does not change in a translation. -/
theorem IsExpTypeLE.comp_add_const (hf : IsExpTypeLE t f) (a : ℂ) :
    IsExpTypeLE t fun z ↦ f (z + a) := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := hf.exists_pos hε
  refine ⟨C * Real.exp (|t + ε| * ‖a‖), fun z ↦ (hC _).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  have h := abs_le.1 (abs_norm_sub_norm_le (z + a) z)
  rw [add_sub_cancel_left] at h
  have h' : (t + ε) * (‖z + a‖ - ‖z‖) ≤ |t + ε| * ‖a‖ :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact abs_le.2 h)
  linarith

variable [NormedSpace ℂ E]

/-- A multiple of a function of type at most `t`. -/
theorem IsExpTypeLE.const_smul (hf : IsExpTypeLE t f) (c : ℂ) : IsExpTypeLE t (c • f) := by
  intro ε hε
  obtain ⟨C, hC⟩ := hf ε hε
  refine ⟨‖c‖ * C, fun z ↦ ?_⟩
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg c)

/-- The product of a scalar function of type at most `s` and a function of type at most `t` has
type at most `s + t`. -/
theorem IsExpTypeLE.smul {a : ℂ → ℂ} (ha : IsExpTypeLE s a) (hf : IsExpTypeLE t f) :
    IsExpTypeLE (s + t) fun z ↦ a z • f z := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := ha.exists_pos (half_pos hε)
  obtain ⟨D, hD⟩ := hf (ε / 2) (half_pos hε)
  refine ⟨C * D, fun z ↦ ?_⟩
  rw [norm_smul]
  refine (mul_le_mul (hC z) (hD z) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  ring_nf

/-- The product of two functions of types at most `s` and `t` has type at most `s + t`. -/
theorem IsExpTypeLE.mul {f g : ℂ → ℂ} (hf : IsExpTypeLE s f) (hg : IsExpTypeLE t g) :
    IsExpTypeLE (s + t) (f * g) :=
  hf.smul hg

/-- If `f` has type at most `t`, then `f ^ n` has type at most `n t`. -/
theorem IsExpTypeLE.pow {f : ℂ → ℂ} (hf : IsExpTypeLE t f) (n : ℕ) :
    IsExpTypeLE (n * t) (f ^ n) := by
  induction n with
  | zero => simpa [Pi.one_def] using isExpTypeLE_const le_rfl (1 : ℂ)
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul hf

/-- A finite product of functions of types at most `t i` has type at most `∑ t i`. -/
theorem IsExpTypeLE.prod {ι : Type*} (s : Finset ι) {t : ι → ℝ} {f : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, IsExpTypeLE (t i) (f i)) : IsExpTypeLE (∑ i ∈ s, t i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.one_def] using isExpTypeLE_const le_rfl (1 : ℂ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi ↦ h i (by simp [hi]))

/-- The type does not change in the reflection `z ↦ conj (f (conj z))`. -/
theorem IsExpTypeLE.conj_conj {f : ℂ → ℂ} (hf : IsExpTypeLE t f) :
    IsExpTypeLE t fun z ↦ conj (f (conj z)) := fun ε hε ↦ by
  obtain ⟨C, hC⟩ := hf ε hε
  exact ⟨C, fun z ↦ by simpa using hC (conj z)⟩

/-- **Phragmén–Lindelöf.** An entire function of exponential type at most `t`, bounded by `M` on the
real line, satisfies `‖f z‖ ≤ M e^{t |Im z|}`. -/
theorem IsExpTypeLE.norm_le_mul_exp_abs_im (hf : IsExpTypeLE t f) (hd : Differentiable ℂ f) {M : ℝ}
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z : ℂ) : ‖f z‖ ≤ M * Real.exp (t * |z.im|) :=
  TauCeti.PhragmenLindelof.norm_le_mul_exp_abs_im_of_forall_pos_norm_le_exp hd hf hM z

/-- For an entire function that is bounded on `ℝ`, the two usual definitions of exponential type at
most `t` agree. -/
theorem isExpTypeLE_iff_exists_norm_le_im (ht : 0 ≤ t) (hd : Differentiable ℂ f)
    (hb : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M) :
    IsExpTypeLE t f ↔ ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (t * |z.im|) :=
  ⟨fun h ↦ hb.imp fun _ hM ↦ h.norm_le_mul_exp_abs_im hd hM,
    fun ⟨_, hC⟩ ↦ isExpTypeLE_of_norm_le_im ht hC⟩

/-- The derivative of an entire function has the same type. -/
theorem IsExpTypeLE.deriv (hf : IsExpTypeLE t f) (hd : Differentiable ℂ f) :
    IsExpTypeLE t (deriv f) := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := hf.exists_pos hε
  refine ⟨C * Real.exp |t + ε|, fun z ↦ ?_⟩
  have h : ∀ w ∈ Metric.sphere z 1, ‖f w‖ ≤ C * Real.exp |t + ε| * Real.exp ((t + ε) * ‖z‖) := by
    intro w hw
    refine (hC w).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    have h1 := abs_norm_sub_norm_le w z
    rw [← dist_eq_norm, Metric.mem_sphere.1 hw] at h1
    have h2 : (t + ε) * (‖w‖ - ‖z‖) ≤ |t + ε| * 1 :=
      (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    linarith
  simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hd.diffContOnCl h

/-- The only entire function of negative exponential type is zero. -/
theorem IsExpTypeLE.eq_zero_of_neg (hf : IsExpTypeLE t f) (hd : Differentiable ℂ f) (ht : t < 0) :
    f = 0 := by
  obtain ⟨C, hC⟩ := hf (-t / 2) (by linarith)
  have hlim : Tendsto f (cocompact ℂ) (𝓝 0) := by
    refine squeeze_zero_norm hC ?_
    have h : Tendsto (fun z : ℂ ↦ (t + -t / 2) * ‖z‖) (cocompact ℂ) atBot :=
      tendsto_norm_cocompact_atTop.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h).const_mul C
  exact funext fun z ↦ hd.apply_eq_of_tendsto_cocompact z hlim

/-! ## The spaces -/

/-- The space `PW_t^p`: the entire functions of exponential type at most `t` (in radians) whose
restriction to the real line is in `L^p`, `0 < p ≤ ∞`. For `p = 0` the space is `{0}`
(`paleyWienerLp_exponent_zero`), and also for `t < 0` (`IsExpTypeLE.eq_zero_of_neg`). -/
def paleyWienerLp (t : ℝ) (p : ℝ≥0∞) : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f ∧ IsExpTypeLE t f ∧ MemLp (fun x : ℝ ↦ f x) p}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.add hg.2.2⟩
  zero_mem' := ⟨differentiable_const 0, fun _ _ ↦ ⟨0, by simp⟩, MemLp.zero⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, hf.2.1.const_smul c,
    (hf.2.2.const_smul c : MemLp (c • fun x : ℝ ↦ f x) p)⟩

variable {f g : ℂ → ℂ} {p : ℝ≥0∞}

/-- The definition of `PW_t^p`. -/
theorem mem_paleyWienerLp_iff : f ∈ paleyWienerLp t p ↔
    Differentiable ℂ f ∧ IsExpTypeLE t f ∧ MemLp (fun x : ℝ ↦ f x) p :=
  Iff.rfl

/-- `PW_t^∞` is Bernstein's space: the entire functions of type at most `t` bounded on `ℝ`. -/
theorem mem_paleyWienerLp_top_iff : f ∈ paleyWienerLp t ∞ ↔
    Differentiable ℂ f ∧ IsExpTypeLE t f ∧ ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M := by
  rw [mem_paleyWienerLp_iff]
  refine and_congr_right fun hd ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨M, hM⟩ ↦ ?_⟩
  · have hc : Continuous fun x : ℝ ↦ f x := hd.continuous.comp continuous_ofReal
    refine ⟨(eLpNorm (fun x : ℝ ↦ f x) ∞).toReal, fun x ↦ ?_⟩
    have hs : IsClosed {x : ℝ | ‖f x‖ ≤ (eLpNorm (fun x : ℝ ↦ f x) ∞).toReal} :=
      isClosed_le hc.norm continuous_const
    refine hs.closure_subset (Measure.dense_of_ae (μ := volume) ?_ x)
    filter_upwards [ae_le_eLpNormEssSup (f := fun x : ℝ ↦ f x)] with y hy
    rw [← eLpNorm_exponent_top h.aestronglyMeasurable] at hy
    simpa using ENNReal.toReal_mono h.eLpNorm_ne_top hy
  · exact memLp_top_of_bound (hd.continuous.comp continuous_ofReal).aestronglyMeasurable M
      (.of_forall hM)

/-- An entire function with `‖f z‖ ≤ C e^{t |Im z|}`, `t ≥ 0`, and with restriction in `L^p` is in
`PW_t^p`. -/
theorem mem_paleyWienerLp_of_norm_le_im (ht : 0 ≤ t) (hd : Differentiable ℂ f) {C : ℝ}
    (hC : ∀ z, ‖f z‖ ≤ C * Real.exp (t * |z.im|)) (hf : MemLp (fun x : ℝ ↦ f x) p) :
    f ∈ paleyWienerLp t p :=
  ⟨hd, isExpTypeLE_of_norm_le_im ht hC, hf⟩

/-- `PW_s^p ⊆ PW_t^p` for `s ≤ t`. -/
theorem paleyWienerLp_mono_type (h : s ≤ t) : paleyWienerLp s p ≤ paleyWienerLp t p :=
  fun _ hf ↦ ⟨hf.1, hf.2.1.mono h, hf.2.2⟩

/-- For the exponent `0` the space is trivial: in Mathlib `MemLp f 0` says that the support of `f`
has finite measure. -/
theorem paleyWienerLp_exponent_zero : paleyWienerLp t 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ?_
  have hfin := (memLp_zero_iff.1 hf.2.2).2
  by_contra hne
  have h0 : volume {x : ℝ | f x = 0} = 0 := by
    refine measure_null_of_locally_null _ fun x₀ _ ↦ ?_
    have h : ¬ ∃ᶠ x : ℝ in 𝓝[≠] x₀, f x = (fun _ : ℂ ↦ (0 : ℂ)) x := fun h ↦
      hne (funext fun z ↦ hf.1.differentiableOn.eqOn_of_frequently_ofReal_eq
        (differentiableOn_const (0 : ℂ)) isOpen_univ isPreconnected_univ (mem_univ _) h
        (mem_univ z))
    rw [not_frequently, eventually_nhdsWithin_iff] at h
    refine ⟨{x₀}, ?_, by simp⟩
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [h] with x hx hx0
    by_contra hxx
    exact hx hxx hx0
  have h1 : (volume : Measure ℝ) univ ≤ volume (Function.support fun x : ℝ ↦ ‖f x‖ₑ) := by
    refine measure_mono_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx _
    simpa [Function.mem_support] using hx
  rw [Real.volume_univ, top_le_iff] at h1
  exact hfin.ne h1

/-- If `f ∈ PW_t^p` and `a ≠ 0` is real, then `z ↦ f (a z)` is in `PW_{|a| t}^p`. -/
theorem comp_ofReal_mul_mem_paleyWienerLp (hf : f ∈ paleyWienerLp t p) {a : ℝ} (ha : a ≠ 0) :
    (fun z ↦ f (a * z)) ∈ paleyWienerLp (|a| * t) p := by
  refine ⟨hf.1.comp (differentiable_id.const_mul _), by simpa using hf.2.1.comp_const_mul a, ?_⟩
  have hm := Real.map_volume_mul_left ha
  have h2 : MemLp (fun x : ℝ ↦ f x) p (Measure.map (a * ·) volume) := by
    rw [hm]; exact hf.2.2.smul_measure ENNReal.ofReal_ne_top
  simpa [Function.comp_def] using h2.comp_of_map (by fun_prop)

/-- The product of functions of `PW_s^p` and `PW_t^q` is in `PW_{s+t}^r`, where
`1/r = 1/p + 1/q`. -/
theorem mul_mem_paleyWienerLp {q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (hf : f ∈ paleyWienerLp s p) (hg : g ∈ paleyWienerLp t q) : f * g ∈ paleyWienerLp (s + t) r :=
  ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1, hf.2.2.mul hg.2.2⟩

/-- `PW_t^p` is invariant under real translations. -/
theorem comp_add_ofReal_mem_paleyWienerLp (hf : f ∈ paleyWienerLp t p) (a : ℝ) :
    (fun z ↦ f (z + a)) ∈ paleyWienerLp t p := by
  refine ⟨hf.1.comp (differentiable_id.add_const _), hf.2.1.comp_add_const a, ?_⟩
  have h := hf.2.2.comp_measurePreserving (measurePreserving_add_right volume a)
  simpa [Function.comp_def] using h

/-- `PW_t^p` is invariant under `f ↦ conj (f (conj z))`. -/
theorem conj_conj_mem_paleyWienerLp (hf : f ∈ paleyWienerLp t p) :
    (fun z ↦ conj (f (conj z))) ∈ paleyWienerLp t p := by
  refine ⟨fun z ↦ ?_, hf.2.1.conj_conj, ?_⟩
  · exact differentiableAt_conj_conj_iff.2 (hf.1 (conj z))
  · have h : MemLp (fun x : ℝ ↦ conj (f x)) p := hf.2.2.star
    simpa only [conj_ofReal] using h

end AnalysisToolkit
