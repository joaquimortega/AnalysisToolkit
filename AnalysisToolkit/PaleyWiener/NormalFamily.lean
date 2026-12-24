/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.UniformLimit
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Precompact
public import AnalysisToolkit.PaleyWiener.PlancherelPolyaBounds

/-!
# Compactness in Bernstein's space and in `PW_t^p`

Entire functions of exponential type at most `t`, uniformly bounded on the real line, form a normal
family, and the limits stay in the class with the same bound.

* `exists_tendstoLocallyUniformlyOn_of_ultrafilter`: **Montel** along an ultrafilter, for a
  locally bounded family of holomorphic maps.
* `isExpTypeLE_and_norm_le_of_tendsto`: the growth bound and the bound on the real line pass to
  pointwise limits. This statement does not say that the limit is entire.
* `IsExpTypeLE.exists_tendstoLocallyUniformly_of_norm_le`,
  `IsExpTypeLE.exists_subseq_tendstoLocallyUniformly_of_norm_le`: compactness in Bernstein's space,
  along ultrafilters and for sequences.
* `IsExpTypeLE.differentiable_of_tendsto`: the pointwise limit is entire, for values in a
  finite-dimensional space.
* `eLpNorm_le_of_tendstoLocallyUniformly`: Fatou for a locally uniform limit along any filter.
* `exists_tendstoLocallyUniformly_of_eLpNorm_le`,
  `exists_subseq_tendstoLocallyUniformly_of_eLpNorm_le`: compactness of the balls of `PW_t^p`.

`paleyWienerLp t ∞` is Bernstein's space (`mem_paleyWienerLp_top_iff`).

**Provenance.** `OrtegaCerdaSeip/Bernstein/NormalFamily.lean` of MR3223467 (same author,
Apache-2.0). Its space `MemBernstein τ` is `IsExpTypeLE τ` with boundedness on `ℝ`; its proof of
Montel's theorem is replaced by Tau Ceti's theorem. The statements on `PW_t^p` are new.
-/

public section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal Topology

namespace AnalysisToolkit

/-! ## Montel along an ultrafilter -/

/-- **Montel's theorem, ultrafilter form**: a locally bounded family of holomorphic maps on an open
set converges locally uniformly along every ultrafilter, to a holomorphic map. -/
theorem exists_tendstoLocallyUniformlyOn_of_ultrafilter {ι V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [ProperSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {Ω : Set V} {F : ι → V → E} (𝒰 : Ultrafilter ι) (hΩ : IsOpen Ω)
    (hF : ∀ i, DifferentiableOn ℂ (F i) Ω) (hb : IsLocallyBoundedOn F Ω) :
    ∃ g : V → E, DifferentiableOn ℂ g Ω ∧ TendstoLocallyUniformlyOn F g (𝒰 : Filter ι) Ω := by
  classical
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  set f : ι → C(Ω, E) := fun i ↦ ⟨Ω.domRestrict (F i), (hF i).continuousOn.domRestrict⟩
  have hc := isCompact_closure_range_of_isLocallyBoundedOn (f := f) hΩ hF hb fun _ ↦ rfl
  obtain ⟨g₀, -, hg₀⟩ := hc.ultrafilter_le_nhds' (𝒰.map f)
    (Ultrafilter.mem_map.2 (univ_mem' fun i ↦ subset_closure (mem_range_self i)))
  set g : V → E := fun z ↦ if h : z ∈ Ω then g₀ ⟨z, h⟩ else 0 with hg
  have hT : TendstoLocallyUniformlyOn F g (𝒰 : Filter ι) Ω := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have h : Tendsto f (𝒰 : Filter ι) (𝓝 g₀) := hg₀
    have e : g ∘ ((↑) : Ω → V) = g₀ := funext fun z ↦ by simp [hg, z.property]
    rw [e]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 h
  exact ⟨g, hT.differentiableOn_of_locallyCompactSpace (.of_forall hF) hΩ, hT⟩

/-! ## Bernstein's space -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {t M : ℝ}

/-- A pointwise limit of entire functions of exponential type at most `t` bounded by
`M` on the real line has exponential type at most `t` and is bounded by `M` on the real line. This
statement does not say that the limit is entire; for that see
`IsExpTypeLE.differentiable_of_tendsto`. -/
theorem isExpTypeLE_and_norm_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → E} {f : ℂ → E} (hF : ∀ i, Differentiable ℂ (F i))
    (ht : ∀ i, IsExpTypeLE t (F i)) (hM : ∀ i, ∀ x : ℝ, ‖F i x‖ ≤ M)
    (hlim : ∀ z, Tendsto (fun i ↦ F i z) l (𝓝 (f z))) :
    IsExpTypeLE t f ∧ ∀ x : ℝ, ‖f x‖ ≤ M := by
  have hfM (x : ℝ) : ‖f x‖ ≤ M := le_of_tendsto (hlim x).norm (.of_forall fun i ↦ hM i x)
  refine ⟨?_, hfM⟩
  rcases lt_or_ge t 0 with h0 | h0
  · have : f = 0 := funext fun z ↦ tendsto_nhds_unique (hlim z) <| by
      simp [(ht _).eq_zero_of_neg (hF _) h0]
    exact this ▸ isExpTypeLE_zero t
  exact isExpTypeLE_of_norm_le_im h0 (C := M) fun z ↦
    le_of_tendsto (hlim z).norm (.of_forall fun i ↦ (ht i).norm_le_mul_exp_abs_im (hF i) (hM i) z)

/-- The family is locally bounded. -/
private lemma isLocallyBoundedOn_of_isExpTypeLE {ι : Type*} {F : ι → ℂ → E}
    (hF : ∀ i, Differentiable ℂ (F i)) (ht : ∀ i, IsExpTypeLE t (F i))
    (hM : ∀ i, ∀ x : ℝ, ‖F i x‖ ≤ M) : IsLocallyBoundedOn F univ := by
  refine isLocallyBoundedOn_def.2 fun K _ hK ↦ ?_
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (f := fun z : ℂ ↦ M * Real.exp (t * |z.im|)) (by fun_prop)
  exact ⟨C, fun i z hz ↦ ((ht i).norm_le_mul_exp_abs_im (hF i) (hM i) z).trans
    ((le_abs_self _).trans (hC z hz))⟩

variable [ProperSpace E]

/-- **Compactness in Bernstein's space, ultrafilter form**: a family of entire functions of type at
most `t`, bounded by `M` on the real line, converges locally uniformly along every ultrafilter to a
function of the same class with the same bound. -/
theorem IsExpTypeLE.exists_tendstoLocallyUniformly_of_norm_le {ι : Type*} (𝒰 : Ultrafilter ι)
    {F : ι → ℂ → E} (hF : ∀ i, Differentiable ℂ (F i)) (ht : ∀ i, IsExpTypeLE t (F i))
    (hM : ∀ i, ∀ x : ℝ, ‖F i x‖ ≤ M) :
    ∃ f : ℂ → E, Differentiable ℂ f ∧ IsExpTypeLE t f ∧ (∀ x : ℝ, ‖f x‖ ≤ M) ∧
      TendstoLocallyUniformly F f (𝒰 : Filter ι) := by
  obtain ⟨f, hd, hT⟩ := exists_tendstoLocallyUniformlyOn_of_ultrafilter 𝒰 isOpen_univ
    (fun i ↦ (hF i).differentiableOn) (isLocallyBoundedOn_of_isExpTypeLE hF ht hM)
  rw [differentiableOn_univ] at hd
  have h := isExpTypeLE_and_norm_le_of_tendsto hF ht hM fun z ↦ hT.tendsto_at (mem_univ z)
  exact ⟨f, hd, h.1, h.2, tendstoLocallyUniformlyOn_univ.1 hT⟩

/-- **Compactness in Bernstein's space**: a sequence of entire functions of type at most `t`,
bounded by `M` on the real line, has a subsequence that converges locally uniformly to a function
of the same class with the same bound. -/
theorem IsExpTypeLE.exists_subseq_tendstoLocallyUniformly_of_norm_le {F : ℕ → ℂ → E}
    (hF : ∀ n, Differentiable ℂ (F n)) (ht : ∀ n, IsExpTypeLE t (F n))
    (hM : ∀ n, ∀ x : ℝ, ‖F n x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℂ → E, Differentiable ℂ f ∧ IsExpTypeLE t f ∧
      (∀ x : ℝ, ‖f x‖ ≤ M) ∧ TendstoLocallyUniformly (fun n ↦ F (φ n)) f atTop := by
  obtain ⟨φ, f, hφ, hd, hT⟩ := montel isOpen_univ (fun n ↦ (hF n).differentiableOn)
    (isLocallyBoundedOn_of_isExpTypeLE hF ht hM)
  rw [differentiableOn_univ] at hd
  have h := isExpTypeLE_and_norm_le_of_tendsto (fun n ↦ hF (φ n)) (fun n ↦ ht (φ n))
    (fun n ↦ hM (φ n)) fun z ↦ hT.tendsto_at (mem_univ z)
  exact ⟨φ, hφ, f, hd, h.1, h.2, tendstoLocallyUniformlyOn_univ.1 hT⟩

/-- A pointwise limit of entire functions of exponential type at most `t`, bounded by `M` on the
real line, with values in a finite-dimensional space, is entire. -/
theorem IsExpTypeLE.differentiable_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → E} {f : ℂ → E} (hF : ∀ i, Differentiable ℂ (F i))
    (ht : ∀ i, IsExpTypeLE t (F i)) (hM : ∀ i, ∀ x : ℝ, ‖F i x‖ ≤ M)
    (hlim : ∀ z, Tendsto (fun i ↦ F i z) l (𝓝 (f z))) : Differentiable ℂ f := by
  obtain ⟨g, hd, -, -, hT⟩ :=
    IsExpTypeLE.exists_tendstoLocallyUniformly_of_norm_le (Ultrafilter.of l) hF ht hM
  have : f = g := funext fun z ↦ tendsto_nhds_unique ((hlim z).mono_left (Ultrafilter.of_le l))
    ((tendstoLocallyUniformlyOn_univ.2 hT).tendsto_at (mem_univ z))
  exact this ▸ hd

/-! ## The spaces `PW_t^p` -/

/-- **Fatou for a locally uniform limit** along any non-trivial filter: if continuous
functions `F i` converge locally uniformly to a continuous `f` and eventually `‖F i‖_p ≤ C` on the
real line, then `‖f‖_p ≤ C`. -/
theorem eLpNorm_le_of_tendstoLocallyUniformly {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} (hF : ∀ i, Continuous (F i)) (hf : Continuous f)
    (hT : TendstoLocallyUniformly F f l) {p C : ℝ≥0∞}
    (hC : ∀ᶠ i in l, eLpNorm (fun x : ℝ ↦ F i x) p ≤ C) :
    eLpNorm (fun x : ℝ ↦ f x) p ≤ C := by
  set G : ι → C(ℂ, ℂ) := fun i ↦ ⟨F i, hF i⟩
  set g : C(ℂ, ℂ) := ⟨f, hf⟩
  have h : Tendsto G l (𝓝 g) := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 hT
  -- the compact-open topology is first countable, so a sequence of the family converges to `f`
  have hcl : g ∈ closure (G '' {i | eLpNorm (fun x : ℝ ↦ F i x) p ≤ C}) :=
    mem_closure_of_tendsto h (hC.mono fun i hi ↦ mem_image_of_mem G hi)
  obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.1 hcl
  choose i hi hiu using hu
  have hc (n : ℕ) : AEStronglyMeasurable (fun x : ℝ ↦ F (i n) x) :=
    ((hF _).comp continuous_ofReal).aestronglyMeasurable
  have hpt (x : ℝ) : Tendsto (fun n ↦ F (i n) x) atTop (𝓝 (f x)) := by
    have := ((continuous_eval_const (x : ℂ)).tendsto g).comp hulim
    refine this.congr fun n ↦ ?_
    rw [Function.comp_apply, ← hiu n]
    rfl
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hc _
    (hf.comp continuous_ofReal).aestronglyMeasurable (.of_forall hpt)).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall hi)

/-- The bound on the real line of a function of `PW_t^p` with `‖f‖_p ≤ C < ∞`, `p ≠ 0`. -/
private lemma exists_norm_le_of_eLpNorm_le {p C : ℝ≥0∞} (hC : C ≠ ∞) :
    ∃ M : ℝ, ∀ f ∈ paleyWienerLp t p, eLpNorm (fun x : ℝ ↦ f x) p ≤ C → ∀ x : ℝ, ‖f x‖ ≤ M := by
  set K : ℝ≥0∞ := ENNReal.ofReal (2 * Real.exp (p.toReal * |t| * 1) / (Real.pi * 1)) ^
    (p⁻¹ - ∞⁻¹).toReal
  have hK : K ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top).ne
  refine ⟨(K * C).toReal, fun f hf hfC x ↦ ?_⟩
  have hc : Continuous fun x : ℝ ↦ f x := hf.1.continuous.comp continuous_ofReal
  have h : eLpNorm (fun x : ℝ ↦ f x) ∞ ≤ K * C :=
    (eLpNorm_le_of_mem_paleyWienerLp hf le_top one_pos).trans (mul_le_mul_right hfC K)
  have hs : IsClosed {x : ℝ | ‖f x‖ ≤ (K * C).toReal} := isClosed_le hc.norm continuous_const
  refine hs.closure_subset (Measure.dense_of_ae (μ := volume) ?_ x)
  filter_upwards [ae_le_eLpNormEssSup (f := fun x : ℝ ↦ f x)] with y hy
  rw [← eLpNorm_exponent_top hc.aestronglyMeasurable] at hy
  simpa using ENNReal.toReal_mono (ENNReal.mul_ne_top hK hC) (hy.trans h)

/-- A locally uniform limit of functions of `PW_t^p` with `‖·‖_p ≤ C < ∞` that are uniformly
bounded on `ℝ` is in `PW_t^p` with norm at most `C`. -/
private lemma mem_and_eLpNorm_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {p C : ℝ≥0∞} (hC : C ≠ ∞) (hF : ∀ i, F i ∈ paleyWienerLp t p)
    (hFC : ∀ i, eLpNorm (fun x : ℝ ↦ F i x) p ≤ C) (hd : Differentiable ℂ f)
    (ht : IsExpTypeLE t f) (hT : TendstoLocallyUniformly F f l) :
    f ∈ paleyWienerLp t p ∧ eLpNorm (fun x : ℝ ↦ f x) p ≤ C := by
  have h := eLpNorm_le_of_tendstoLocallyUniformly (fun i ↦ (hF i).1.continuous) hd.continuous hT
    (.of_forall hFC)
  rcases eq_or_ne p 0 with rfl | hp
  · have h0 : f = 0 := funext fun z ↦ by
      have hz : Tendsto (fun i ↦ F i z) l (𝓝 (f z)) :=
        (tendstoLocallyUniformlyOn_univ.2 hT).tendsto_at (mem_univ z)
      refine tendsto_nhds_unique hz ?_
      have (i : ι) : F i = 0 := by
        simpa [paleyWienerLp_exponent_zero] using hF i
      simp [this]
    exact ⟨h0 ▸ zero_mem _, h⟩
  exact ⟨⟨hd, ht, (memLp_iff_eLpNorm_of_ne_zero hp).2 (h.trans_lt hC.lt_top)⟩, h⟩

/-- **Compactness of the balls of `PW_t^p`, ultrafilter form**: a family in `PW_t^p` with
`‖F i‖_p ≤ C < ∞` converges locally uniformly along every ultrafilter to a function of `PW_t^p`
with `‖f‖_p ≤ C`. -/
theorem exists_tendstoLocallyUniformly_of_eLpNorm_le {ι : Type*} (𝒰 : Ultrafilter ι)
    {F : ι → ℂ → ℂ} {p C : ℝ≥0∞} (hC : C ≠ ∞) (hF : ∀ i, F i ∈ paleyWienerLp t p)
    (hFC : ∀ i, eLpNorm (fun x : ℝ ↦ F i x) p ≤ C) :
    ∃ f ∈ paleyWienerLp t p, eLpNorm (fun x : ℝ ↦ f x) p ≤ C ∧
      TendstoLocallyUniformly F f (𝒰 : Filter ι) := by
  obtain ⟨M, hM⟩ := exists_norm_le_of_eLpNorm_le (t := t) (p := p) hC
  obtain ⟨f, hd, ht, -, hT⟩ := IsExpTypeLE.exists_tendstoLocallyUniformly_of_norm_le 𝒰
    (fun i ↦ (hF i).1) (fun i ↦ (hF i).2.1) fun i ↦ hM _ (hF i) (hFC i)
  have h := mem_and_eLpNorm_le_of_tendsto hC hF hFC hd ht hT
  exact ⟨f, h.1, h.2, hT⟩

/-- **Compactness of the balls of `PW_t^p`**: a sequence in `PW_t^p` with `‖F n‖_p ≤ C < ∞` has a
subsequence that converges locally uniformly to a function of `PW_t^p` with `‖f‖_p ≤ C`. -/
theorem exists_subseq_tendstoLocallyUniformly_of_eLpNorm_le {F : ℕ → ℂ → ℂ} {p C : ℝ≥0∞}
    (hC : C ≠ ∞) (hF : ∀ n, F n ∈ paleyWienerLp t p)
    (hFC : ∀ n, eLpNorm (fun x : ℝ ↦ F n x) p ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f ∈ paleyWienerLp t p,
      eLpNorm (fun x : ℝ ↦ f x) p ≤ C ∧
        TendstoLocallyUniformly (fun n ↦ F (φ n)) f atTop := by
  obtain ⟨M, hM⟩ := exists_norm_le_of_eLpNorm_le (t := t) (p := p) hC
  obtain ⟨φ, hφ, f, hd, ht, -, hT⟩ := IsExpTypeLE.exists_subseq_tendstoLocallyUniformly_of_norm_le
    (fun n ↦ (hF n).1) (fun n ↦ (hF n).2.1) fun n ↦ hM _ (hF n) (hFC n)
  have h := mem_and_eLpNorm_le_of_tendsto hC (fun n ↦ hF (φ n)) (fun n ↦ hFC (φ n)) hd ht hT
  exact ⟨φ, hφ, f, h.1, h.2, hT⟩

end AnalysisToolkit
