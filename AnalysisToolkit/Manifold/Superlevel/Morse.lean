/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Superlevel.Green
public import AnalysisToolkit.Manifold.Superlevel.ODE

/-!
# The differential inequality for the distribution function of a Morse function

## Main result

* `AnalysisToolkit.RiemannianManifold.IsSuperlevelAdmissible.ae_deriv_le_of_contMDiffOn`: if the
  isoperimetric inequality holds with the regular profile `h`, `u` is a smooth Morse function and
  `-c ≤ Δu`, then `μ' ≤ -h(μ) / (c μ)` almost everywhere.

The proof combines the derivative `μ' = -∫ |∇u|⁻¹`, the bound `∫ |∇u| ≤ c μ` given by Green's
identity, the Cauchy–Schwarz inequality on the level set and the isoperimetric inequality.

**Provenance.** MR4895872, `Geometry/Morse.lean`; see `AnalysisToolkit.Manifold.Superlevel.Levels`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace AnalysisToolkit.RiemannianManifold

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

variable {u : M → ℝ} {U : Set M} {τ : EReal} {c : ℝ} {h : ℝ → ℝ}

/-- `∫_{u = t} |∇u| dℋⁿ⁻¹ ≤ c μ(t)` for almost every `t > τ`: Green's inequality at the level `t`
itself, using that `μ` is continuous at `t`. -/
private lemma ae_levelGrad_le [Nontrivial E] (hu : IsSuperlevelAdmissible I u U τ c) (hc : 0 < c)
    (hm : HasNondegenerateCriticalPointsOn I u U) :
    ∀ᵐ t : ℝ, τ < t → levelGrad I u U t ≤
      ENNReal.ofReal (c * superlevelVolume (riemannianVolume I M) u U t) := by
  have key : ∀ q : ℚ, ∀ᵐ r : ℝ, τ < (q : ℝ) → (q : ℝ) < r → levelGrad I u U r ≤
      ENNReal.ofReal (c * superlevelVolume (riemannianVolume I M) u U q) := by
    intro q
    by_cases hq : τ < (q : ℝ)
    swap
    · exact Eventually.of_forall fun r h ↦ (hq h).elim
    filter_upwards [ae_levelGrad_le_of_lt hu hc hq] with r hr _ h
    rw [ENNReal.ofReal_mul hc.le, superlevelVolume,
      ENNReal.ofReal_toReal (hu.isCompact _ hq).measure_lt_top.ne]
    exact hr h
  filter_upwards [ae_all_iff.2 key, hu.ae_hasDerivAt_superlevelVolume hm] with t ht hd hτ
  obtain ⟨a, haτ, hat⟩ := EReal.lt_iff_exists_rat_btwn.1 hτ
  have hat' : (a : ℝ) < t := by exact_mod_cast hat
  have hcont := (hd hτ).2.continuousAt
  have htend : Tendsto (fun s ↦ ENNReal.ofReal (c * superlevelVolume (riemannianVolume I M) u U s))
    (𝓝[<] t)
      (𝓝 (ENNReal.ofReal (c * superlevelVolume (riemannianVolume I M) u U t))) :=
    (ENNReal.tendsto_ofReal (hcont.tendsto.const_mul c)).mono_left nhdsWithin_le_nhds
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  have h1 := (htend.eventually_lt_const hy).and (Ioo_mem_nhdsLT hat')
  obtain ⟨s, hs, hsI⟩ := h1.exists
  obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hsI.2
  have hqτ : τ < (q : ℝ) := by
    have h2 : (a : ℝ) < q := hsI.1.trans hsq
    have h3 : τ < ((a : ℝ) : EReal) := by exact_mod_cast haτ
    exact h3.trans (EReal.coe_lt_coe_iff.2 h2)
  refine (ht q hqτ hqt).trans (le_trans (ENNReal.ofReal_le_ofReal ?_) hs.le)
  have hsτ : τ < (s : EReal) := by
    have h3 : τ < ((a : ℝ) : EReal) := by exact_mod_cast haτ
    exact h3.trans (EReal.coe_lt_coe_iff.2 hsI.1)
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hu.isCompact s hsτ).measure_lt_top.ne
    (measure_mono fun x hx ↦ ⟨hx.1, hsq.le.trans hx.2⟩)) hc.le

omit [I.Boundaryless] [SecondCountableTopology M] in
/-- **Cauchy–Schwarz on a level set**: `ℋ({u = t})² ≤ (∫ |∇u| dℋ) (∫ |∇u|⁻¹ dℋ)` on a level set
without critical points. -/
private lemma sq_measure_level_le (hUo : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) {r : ℝ}
    (hr : ∀ x ∈ U, u x = r → mgradient I u x ≠ 0) :
    hypersurfaceMeasure I M {x ∈ U | u x = r} ^ 2 ≤
      levelGrad I u U r * levelInvGrad I u U r := by
  set V := regularSet I u U
  set N := V.indicator fun x ↦ ‖mgradient I u x‖ₑ with hN
  have hNm : Measurable N := measurable_indicator_enorm_mgradient hUo hu
  have hset : {x ∈ U | u x = r} = V ∩ u ⁻¹' {r} := by
    ext x
    exact ⟨fun h ↦ ⟨⟨h.1, hr x h.1 h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  have hmeas : MeasurableSet (V ∩ u ⁻¹' {r}) :=
    measurableSet_regularSet_inter_preimage hUo hu (measurableSet_singleton r)
  set ν := (hypersurfaceMeasure I M).restrict (V ∩ u ⁻¹' {r})
  have h2 : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν h2 (f := fun x ↦ N x ^ (2⁻¹ : ℝ))
    (g := fun x ↦ (N x)⁻¹ ^ (2⁻¹ : ℝ)) (hNm.pow_const _).aemeasurable
    (hNm.inv.pow_const _).aemeasurable
  have hsq : ∀ a : ℝ≥0∞, (a ^ (2⁻¹ : ℝ)) ^ (2 : ℝ) = a := fun a ↦ by
    rw [← ENNReal.rpow_mul]; norm_num
  have h1 : ∫⁻ x, ((fun x ↦ N x ^ (2⁻¹ : ℝ)) * fun x ↦ (N x)⁻¹ ^ (2⁻¹ : ℝ)) x ∂ν =
      hypersurfaceMeasure I M {x ∈ U | u x = r} := by
    rw [hset, ← setLIntegral_one]
    refine setLIntegral_congr_fun hmeas fun x hx ↦ ?_
    have h0 : N x ≠ 0 := by
      rw [hN, indicator_of_mem hx.1]; simpa using hx.1.2
    have ht : N x ≠ ⊤ := by
      rw [hN, indicator_of_mem hx.1]; simp
    change N x ^ (2⁻¹ : ℝ) * (N x)⁻¹ ^ (2⁻¹ : ℝ) = 1
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_inv_cancel h0 ht,
      ENNReal.one_rpow]
  have hD : ∫⁻ x, N x ∂ν = levelGrad I u U r :=
    setLIntegral_congr_fun hmeas fun x hx ↦ by simp [hN, indicator_of_mem hx.1]
  have hJ : ∫⁻ x, (N x)⁻¹ ∂ν = levelInvGrad I u U r :=
    setLIntegral_congr_fun hmeas fun x hx ↦ by simp [hN, indicator_of_mem hx.1]
  simp_rw [hsq] at h
  rw [h1, hD, hJ] at h
  refine (pow_le_pow_left h 2).trans_eq ?_
  have hsq' : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [mul_pow, hsq', hsq']

omit [I.Boundaryless] in
/-- At a level `t` without critical points, where `μ` is continuous and
`∫ |∇u| dℋ ≤ c μ(t)`: the isoperimetric inequality gives `h(μ) ≤ c μ ∫ |∇u|⁻¹ dℋ`. -/
private lemma le_mul_levelInvGrad (hiso : IsoperimetricInequality I (riemannianVolume I M) h)
    (hc : 0 < c) (hu : IsSuperlevelAdmissible I u U τ c) (hs : ContMDiffOn I 𝓘(ℝ) ∞ u U) {t : ℝ}
    (hτ : τ < t) (hcrit : ∀ x ∈ U, u x = t → mfderiv I 𝓘(ℝ) u x ≠ 0)
    (hcont : ContinuousAt (superlevelVolume (riemannianVolume I M) u U) t)
    (hfin : levelInvGrad I u U t ≠ ⊤)
    (hD : levelGrad I u U t ≤ ENNReal.ofReal (c * superlevelVolume (riemannianVolume I M) u U t))
    (hmass : superlevelVolume (riemannianVolume I M) u U t ∈
      massInterval (riemannianVolume I M univ)) :
    h (superlevelVolume (riemannianVolume I M) u U t) ≤
      c * superlevelVolume (riemannianVolume I M) u U t * (levelInvGrad I u U t).toReal := by
  have hcpt := hu.isCompact t hτ
  obtain ⟨hA, hAc, hAs, hAf⟩ := hasSmoothBoundary_superlevel hu.isOpen hs hcpt hcrit
  set A := {x ∈ U | t < u x}
  set μ := superlevelVolume (riemannianVolume I M) u U
  have hAle : riemannianVolume I M A ≤ riemannianVolume I M {x ∈ U | t ≤ u x} :=
    measure_mono fun x hx ↦ ⟨hx.1, hx.2.le⟩
  have hAt : riemannianVolume I M A ≠ ⊤ := ne_top_of_le_ne_top hcpt.measure_lt_top.ne hAle
  -- continuity of `μ` shows that the level set has no volume
  have hvol : (riemannianVolume I M A).toReal = μ t := by
    refine le_antisymm (ENNReal.toReal_mono hcpt.measure_lt_top.ne hAle) ?_
    refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t))) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs'
    exact ENNReal.toReal_mono hAt (measure_mono fun x hx ↦
      ⟨hx.1, lt_of_lt_of_le (mem_Ioi.1 hs') hx.2⟩)
  have h1 := hiso.le_sq hA hAc hAs (by rw [hvol]; exact hmass)
  rw [hvol] at h1
  have h2 : ENNReal.ofReal (h (μ t)) ≤
      ENNReal.ofReal (c * μ t) * levelInvGrad I u U t := by
    refine h1.trans ((pow_le_pow_left (measure_mono hAf) 2).trans
      ((sq_measure_level_le hu.isOpen (hu.contMDiffOn.of_le one_le_two) fun x hx hxt h0 ↦
        hcrit x hx hxt (mgradient_eq_zero_iff.1 h0)).trans ?_))
    gcongr
  have hμ0 : 0 ≤ c * μ t := mul_nonneg hc.le ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hμ0] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hμ0 ENNReal.toReal_nonneg)).1 h2

/-- **The differential inequality** for smooth Morse functions: if the isoperimetric inequality
holds with the regular profile `h`, then `μ' ≤ -h(μ) / (c μ)` at almost every level `t > τ` below
the supremum of `u`. This is a step towards `IsSuperlevelAdmissible.ae_deriv_le`, which is for every
function of class `C²`. -/
theorem IsSuperlevelAdmissible.ae_deriv_le_of_contMDiffOn [Nontrivial E]
    (hiso : IsoperimetricInequality I (riemannianVolume I M) h)
    (hreg : IsRegularProfile (riemannianVolume I M univ) h) (hc : 0 < c)
    (hu : IsSuperlevelAdmissible I u U τ c) (hs : ContMDiffOn I 𝓘(ℝ) ∞ u U)
    (hm : HasNondegenerateCriticalPointsOn I u U) :
    ∀ᵐ t : ℝ, τ < t → (∃ x ∈ U, t < u x) →
      ∃ d, HasDerivAt (superlevelVolume (riemannianVolume I M) u U) d t ∧
      d ≤ -(h (superlevelVolume (riemannianVolume I M) u U t) /
        (c * superlevelVolume (riemannianVolume I M) u U t)) := by
  have hcrit : ∀ᵐ t : ℝ, t ∉ u '' {x ∈ U | mfderiv I 𝓘(ℝ) u x = 0} :=
    (hm.countable_setOf_mfderiv_eq_zero.image u).ae_notMem volume
  filter_upwards [hu.ae_hasDerivAt_superlevelVolume hm, ae_levelGrad_le hu hc hm, hcrit]
    with t hd hD ht hτ hne
  obtain ⟨hfin, hd⟩ := hd hτ
  have hcpt := hu.isCompact t hτ
  refine ⟨_, hd, ?_⟩
  set μ := superlevelVolume (riemannianVolume I M) u U t
  have hμpos : 0 < μ := by
    obtain ⟨x, hx, hxt⟩ := hne
    have hA : IsOpen {x ∈ U | t < u x} :=
      hs.continuousOn.isOpen_inter_preimage hu.isOpen isOpen_Ioi
    have h0 := hA.measure_pos (riemannianVolume I M) ⟨x, hx, hxt⟩
    exact ENNReal.toReal_pos (h0.trans_le (measure_mono
      (t := {x ∈ U | t ≤ u x}) fun y hy ↦ ⟨hy.1, hy.2.le⟩)).ne' hcpt.measure_lt_top.ne
  have hofReal : ENNReal.ofReal μ = riemannianVolume I M {x ∈ U | t ≤ u x} :=
    ENNReal.ofReal_toReal hcpt.measure_lt_top.ne
  have hle : ENNReal.ofReal μ ≤ riemannianVolume I M univ :=
    hofReal ▸ measure_mono (subset_univ _)
  rcases hle.lt_or_eq with hlt | heq
  · have h1 := le_mul_levelInvGrad hiso hc hu hs hτ (fun x hx hxt h0 ↦ ht ⟨x, ⟨hx, h0⟩, hxt⟩)
      hd.continuousAt hfin (hD hτ) ⟨hμpos, hlt⟩
    rw [neg_le_neg_iff, div_le_iff₀ (mul_pos hc hμpos), mul_comm]
    exact h1
  · have htop : riemannianVolume I M univ ≠ ⊤ := heq ▸ ENNReal.ofReal_ne_top
    have h0 : h μ = 0 := by
      have := hreg.eq_zero htop
      rwa [← heq, ENNReal.toReal_ofReal hμpos.le] at this
    rw [h0, zero_div, neg_zero, neg_nonpos]
    exact ENNReal.toReal_nonneg

end AnalysisToolkit.RiemannianManifold
