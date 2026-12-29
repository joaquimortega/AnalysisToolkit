/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Disc.Bergman.Space
public import AnalysisToolkit.Disc.TaylorCoeff

/-!
# Dilations, density of the polynomials and completeness in the Bergman spaces of the disc

## Main results

* for every `p`, the dilations `f(ρ ·)`, `0 ≤ ρ ≤ 1`, have norm at most that of `f`, and the
  norm of `f` is the supremum of the norms of its dilations, also if it is infinite.

Moreover:

* for `p < ∞`, the dilations tend to `f` in `A^p_α` as `ρ → 1`;
* for `p < ∞`, the polynomials are dense in `A^p_α`;
* `A^p_α` is complete, for every `p`.

**Provenance.** `ContractiveHardy/Bergman/Basic.lean` of MR3858278 and
`ContractiveBergman/OneVar.lean` of MR3885157 (same author, Apache-2.0). The convergence of the
dilations is now proved by the lemma of Riesz and Scheffé (Fatou's lemma on the disc) instead of
dominated convergence on circles. Tau Ceti has related forms of that lemma, in
`TauCeti.MeasureTheory.Integral.Scheffe` and, for every `p > 0`,
`TauCeti.tendsto_integral_norm_rpow_sub_integral_norm_sub_rpow`; they are not used here.
-/

public section

open MeasureTheory Metric Set Filter AddCircle Complex
open scoped ENNReal Real Topology

namespace AnalysisToolkit

variable {α ρ : ℝ} {p : ℝ≥0∞} {f : ℂ → ℂ}

/-! ## Dilations -/

private theorem mul_mem_disc (hρ : ρ ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul, Complex.norm_of_nonneg hρ.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) hρ.2).trans_lt hz

private theorem differentiableOn_dilate (hf : DifferentiableOn ℂ f (ball 0 1))
    (hρ : ρ ∈ Icc (0 : ℝ) 1) : DifferentiableOn ℂ (fun z ↦ f (ρ * z)) (ball 0 1) :=
  hf.comp (differentiableOn_id.const_mul _) fun _ hz ↦ mul_mem_disc hρ hz

private theorem lintegral_dilate_le {q : ℝ} (hq : 0 < q) (α : ℝ)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    ∫⁻ z, ‖f (ρ * z)‖ₑ ^ q ∂bergmanMeasure α ≤ ∫⁻ z, ‖f z‖ₑ ^ q ∂bergmanMeasure α := by
  rw [lintegral_eNorm_rpow_bergmanMeasure α q (differentiableOn_dilate hf hρ).continuousOn,
    lintegral_eNorm_rpow_bergmanMeasure α q hf.continuousOn]
  refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ mul_le_mul_right ?_ _
  have h1 : ρ * r ≤ r := mul_le_of_le_one_left hr.1.le hρ.2
  have h := monotoneOn_lintegral_eNorm_rpow_circle hq hf
    ⟨mul_nonneg hρ.1 hr.1.le, h1.trans_lt hr.2⟩ (Ioo_subset_Ico_self hr) h1
  simpa only [ofReal_mul, mul_assoc] using h

/-- **The dilations are contractions** of `A^p_α`: `‖f(ρ ·)‖_{p,α} ≤ ‖f‖_{p,α}` for every `p`
and `0 ≤ ρ ≤ 1`. -/
theorem bergmanNorm_dilate_le (hf : DifferentiableOn ℂ f (ball 0 1)) (p : ℝ≥0∞) (α : ℝ)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) : bergmanNorm p α (fun z ↦ f (ρ * z)) ≤ bergmanNorm p α f := by
  have hd := differentiableOn_dilate hf hρ
  rcases le_or_gt α (-1) with hα | hα
  · simp [bergmanNorm_of_le_neg_one hα]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [bergmanNorm_exponent_zero hd.continuousOn]
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [bergmanNorm_top hα hd.continuousOn, bergmanNorm_top hα hf.continuousOn]
    exact iSup₂_le fun z hz ↦ le_biSup (fun z ↦ ‖f z‖ₑ) (mul_mem_disc hρ hz)
  have hq := ENNReal.toReal_pos hp0 hp
  rw [← ENNReal.rpow_le_rpow_iff hq,
    bergmanNorm_rpow_eq_lintegral hp0 hp
      (aestronglyMeasurable_bergmanMeasure α hd.continuousOn),
    bergmanNorm_rpow_eq_lintegral hp0 hp
      (aestronglyMeasurable_bergmanMeasure α hf.continuousOn)]
  exact lintegral_dilate_le hq α hf hρ

/-- **The norm is the supremum of the norms of the dilations**:
`sup_{0<ρ<1} ‖f(ρ ·)‖_{p,α} = ‖f‖_{p,α}` for every `p` and every `f` holomorphic in the disc,
whether the norm is finite or not. -/
theorem iSup_bergmanNorm_dilate (hf : DifferentiableOn ℂ f (ball 0 1)) (p : ℝ≥0∞) (α : ℝ) :
    ⨆ ρ ∈ Ioo (0 : ℝ) 1, bergmanNorm p α (fun z ↦ f (ρ * z)) = bergmanNorm p α f := by
  refine le_antisymm (iSup₂_le fun ρ hρ ↦
    bergmanNorm_dilate_le hf p α (Ioo_subset_Icc_self hρ)) ?_
  obtain ⟨ρ, -, hρ, hρ1⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n z ↦ f (ρ n * z))
    (fun n ↦ aestronglyMeasurable_bergmanMeasure α
      (differentiableOn_dilate hf (Ioo_subset_Icc_self (hρ n))).continuousOn) _
    (aestronglyMeasurable_bergmanMeasure α hf.continuousOn)
    ((ae_mem_ball_bergmanMeasure α).mono fun z hz ↦ ?_)).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦
      le_biSup (fun r : ℝ ↦ bergmanNorm p α (fun z ↦ f (r * z))) (hρ n)))
  have h1 : Tendsto (fun n ↦ (ρ n : ℂ) * z) atTop (𝓝 z) := by
    simpa using ((continuous_ofReal.tendsto 1).comp hρ1).mul_const z
  exact (hf.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp h1

private theorem enorm_sub_rpow_le (a b : ℂ) {q : ℝ} (hq : 0 ≤ q) :
    ‖a - b‖ₑ ^ q ≤ 2 ^ q * (‖a‖ₑ ^ q + ‖b‖ₑ ^ q) :=
  (ENNReal.rpow_le_rpow eNorm_sub_le hq).trans
    (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hq)

/-- The lemma of Riesz and Scheffé: a.e. convergence and control of the integrals of `|g n|^q`
give convergence in `L^q`. -/
private theorem tendsto_lintegral_enorm_sub_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q : ℝ} (hq : 0 < q) {g : ℕ → X → ℂ} {h : X → ℂ} (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hh : AEStronglyMeasurable h μ) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (h x)))
    (hle : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ q ∂μ ≤ ∫⁻ x, ‖h x‖ₑ ^ q ∂μ)
    (hfin : ∫⁻ x, ‖h x‖ₑ ^ q ∂μ ≠ ∞) :
    Tendsto (fun n ↦ ∫⁻ x, ‖h x - g n x‖ₑ ^ q ∂μ) atTop (𝓝 0) := by
  set I := ∫⁻ x, ‖h x‖ₑ ^ q ∂μ
  set D : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ x, ‖h x - g n x‖ₑ ^ q ∂μ
  set C : ℝ≥0∞ := 2 ^ q
  have hCt : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofNat_ne_top
  set S : ℕ → X → ℝ≥0∞ := fun n x ↦ C * (‖h x‖ₑ ^ q + ‖g n x‖ₑ ^ q)
  have hhm : AEMeasurable (fun x ↦ ‖h x‖ₑ ^ q) μ := hh.eNorm.pow_const q
  have hSm (n : ℕ) : AEMeasurable (S n) μ := (hhm.add ((hg n).eNorm.pow_const q)).const_mul C
  have hDm (n : ℕ) : AEMeasurable (fun x ↦ ‖h x - g n x‖ₑ ^ q) μ :=
    (hh.sub (hg n)).eNorm.pow_const q
  have hDS (n : ℕ) (x : X) : ‖h x - g n x‖ₑ ^ q ≤ S n x := enorm_sub_rpow_le _ _ hq.le
  have hSI (n : ℕ) : ∫⁻ x, S n x ∂μ ≤ C * (I + I) := by
    rw [lintegral_const_mul' _ _ hCt, lintegral_add_left' hhm]
    gcongr
    exact hle n
  have hfin2 : C * (I + I) ≠ ∞ :=
    ENNReal.mul_ne_top hCt (ENNReal.add_ne_top.2 ⟨hfin, hfin⟩)
  have hDI (n : ℕ) : D n ≤ C * (I + I) := (lintegral_mono (hDS n)).trans (hSI n)
  have hmain : C * (I + I) ≤ C * (I + I) - limsup D atTop := by
    have hpt : ∀ᵐ x ∂μ, C * (‖h x‖ₑ ^ q + ‖h x‖ₑ ^ q) =
        liminf (fun n ↦ S n x - ‖h x - g n x‖ₑ ^ q) atTop := by
      filter_upwards [hlim] with x hx
      refine (Tendsto.liminf_eq ?_).symm
      have h1 := ENNReal.Tendsto.const_mul (a := C)
        ((tendsto_const_nhds (x := ‖h x‖ₑ ^ q)).add (hx.eNorm.ennrpow_const q)) (Or.inr hCt)
      have h2 := ((hx.const_sub (h x)).eNorm.ennrpow_const q)
      rw [sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hq] at h2
      simpa using ENNReal.Tendsto.sub h1 h2 (Or.inr ENNReal.zero_ne_top)
    have h0 : ∫⁻ x, C * (‖h x‖ₑ ^ q + ‖h x‖ₑ ^ q) ∂μ = C * (I + I) := by
      rw [lintegral_const_mul' _ _ hCt, lintegral_add_left' hhm]
    have key : C * (I + I) ≤ liminf (fun n ↦ C * (I + I) - D n) atTop := by
      refine h0.symm.le.trans ((lintegral_congr_ae hpt).le.trans
        ((lintegral_liminf_le' fun n ↦ (hSm n).sub (hDm n)).trans
          (liminf_le_liminf (.of_forall fun n ↦ ?_))))
      simp only [Pi.sub_apply]
      rw [lintegral_sub' (hDm n) (ne_top_of_le_ne_top hfin2 (hDI n)) (.of_forall (hDS n))]
      exact tsub_le_tsub_right (hSI n) _
    rwa [ENNReal.liminf_const_sub atTop D hfin2] at key
  have hsup : limsup D atTop = 0 := by
    have hle' : limsup D atTop ≤ C * (I + I) := limsup_le_of_le (h := .of_forall hDI)
    have h := (ENNReal.le_sub_iff_add_le_left (ne_top_of_le_ne_top hfin2 hle') hle').1 hmain
    exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_right hfin2).1 (by rwa [zero_add]))
  exact tendsto_of_le_liminf_of_limsup_le zero_le hsup.le

private theorem tendsto_bergmanNorm_sub_dilate_seq (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hf : MemBergman p α f) {ρ : ℕ → ℝ} (hρ : ∀ n, ρ n ∈ Ioo (0 : ℝ) 1)
    (hρ1 : Tendsto ρ atTop (𝓝 1)) :
    Tendsto (fun n ↦ bergmanNorm p α (fun z ↦ f z - f (ρ n * z))) atTop (𝓝 0) := by
  have hfd := hf.differentiableOn
  have hq := ENNReal.toReal_pos hp0 hp
  set μ := bergmanMeasure α
  have hρI (n : ℕ) : ρ n ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hρ n)
  have hm (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 1)) : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_bergmanMeasure α hg.continuousOn
  have hsub (n : ℕ) : DifferentiableOn ℂ (fun z ↦ f z - f (ρ n * z)) (ball 0 1) :=
    hfd.sub (differentiableOn_dilate hfd (hρI n))
  have hfin : ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂μ ≠ ∞ := by
    rw [← bergmanNorm_rpow_eq_lintegral hp0 hp (hm f hfd)]
    exact ENNReal.rpow_ne_top_of_nonneg hq.le hf.bergmanNorm_lt_top.ne
  have h := tendsto_lintegral_enorm_sub_rpow (μ := μ) hq
    (g := fun n z ↦ f (ρ n * z)) (h := f) (fun n ↦ hm _ (differentiableOn_dilate hfd (hρI n)))
    (hm f hfd) ((ae_mem_ball_bergmanMeasure α).mono fun z hz ↦ ?_)
    (fun n ↦ lintegral_dilate_le hq α hfd (hρI n)) hfin
  · have h' := h.ennrpow_const p.toReal⁻¹
    rw [ENNReal.zero_rpow_of_pos (inv_pos.2 hq)] at h'
    refine h'.congr fun n ↦ ?_
    rw [← bergmanNorm_rpow_eq_lintegral hp0 hp (hm _ (hsub n)), ENNReal.rpow_rpow_inv hq.ne']
  · have h1 : Tendsto (fun n ↦ (ρ n : ℂ) * z) atTop (𝓝 z) := by
      simpa using ((continuous_ofReal.tendsto 1).comp hρ1).mul_const z
    exact (hfd.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp h1

/-- **The dilations converge in `A^p_α`**: `‖f - f(ρ ·)‖_{p,α} → 0` as `ρ → 1⁻`, `p < ∞`. -/
theorem tendsto_bergmanNorm_sub_dilate (hp : p ≠ ∞) (hf : MemBergman p α f) :
    Tendsto (fun ρ : ℝ ↦ bergmanNorm p α (fun z ↦ f z - f (ρ * z))) (𝓝[<] 1) (𝓝 0) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ico_mem_nhdsLT one_pos] with r hr
    exact (bergmanNorm_exponent_zero (hf.differentiableOn.sub
      (differentiableOn_dilate hf.differentiableOn (Ico_subset_Icc_self hr))).continuousOn α).symm
  refine tendsto_of_seq_tendsto fun ρ hρ ↦ ?_
  have h01 : ∀ᶠ n in atTop, ρ n ∈ Ioo (0 : ℝ) 1 := hρ.eventually (Ioo_mem_nhdsLT zero_lt_one)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h01
  rw [← tendsto_add_atTop_iff_nat N]
  exact tendsto_bergmanNorm_sub_dilate_seq hp0 hp hf (ρ := fun n ↦ ρ (n + N))
    (fun n ↦ hN _ (Nat.le_add_left _ _))
    ((hρ.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat N))

/-! ## Density of the polynomials -/

/-- **The polynomials are dense in `A^p_α`**, `p < ∞`. -/
theorem exists_polynomial_bergmanNorm_sub_lt (hp : p ≠ ∞)
    (hf : MemBergman p α f) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ P : Polynomial ℂ, bergmanNorm p α (fun z ↦ f z - P.eval z) < ε := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact ⟨0, by simpa [bergmanNorm_exponent_zero hf.differentiableOn.continuousOn] using hε⟩
  have hfd := hf.differentiableOn
  set μ := bergmanMeasure α
  obtain ⟨ρ, -, hρ, hρ1⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  have hm (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 1)) : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_bergmanMeasure α hg.continuousOn
  have hd (n : ℕ) := differentiableOn_dilate hfd (Ioo_subset_Icc_self (hρ n))
  have h1 := tendsto_bergmanNorm_sub_dilate_seq hp0 hp hf hρ hρ1
  choose P hP using fun n : ℕ ↦ exists_polynomial_norm_dilate_sub_le hfd
    (Ioo_subset_Ico_self (hρ n))
    (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have hPm (n : ℕ) : AEStronglyMeasurable (fun z ↦ (P n).eval z) μ :=
    hm _ (P n).differentiable.differentiableOn
  have h2 : Tendsto (fun n ↦ eLpNorm (fun z ↦ f (ρ n * z) - (P n).eval z) p μ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := μ univ ^ p.toReal⁻¹)
      (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
        (measure_ne_top μ univ)))
    rw [ENNReal.ofReal_zero, mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun n ↦ ?_
    exact eLpNorm_le_of_ae_bound ((hm _ (hd n)).sub (hPm n))
      ((ae_mem_ball_bergmanMeasure α).mono (hP n))
  have h3 : Tendsto (fun n ↦ eLpNorm (fun z ↦ f z - (P n).eval z) p μ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (h1.add h2) (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
    rw [add_zero, mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun n ↦ ?_
    refine le_of_eq_of_le (congrArg (fun g ↦ eLpNorm g p μ) ?_) (eLpNorm_add_le' p)
    ext z
    simp
  obtain ⟨n, hn⟩ := (h3.eventually_lt_const hε).exists
  exact ⟨P n, hn⟩

/-! ## Completeness -/

/-- A sequence of holomorphic functions which is Cauchy in the Bergman norm converges at every
point, and the limit is holomorphic. -/
private theorem exists_differentiableOn_tendsto (hα : -1 < α) (hp0 : p ≠ 0)
    {F : ℕ → ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) (ball 0 1))
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      bergmanNorm p α (fun z ↦ F m z - F n z) < ε) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)) := by
  have huc (R : ℝ) (hR0 : 0 ≤ R) (hR : R < 1) : UniformCauchySeqOn F atTop (closedBall 0 R) := by
    set e := (α + 2) / p.toReal
    have he0 : 0 ≤ e := div_nonneg (by linarith) ENNReal.toReal_nonneg
    have hR2 : 0 < 1 - R ^ 2 := sub_pos.2 (pow_lt_one₀ hR0 hR two_ne_zero)
    set C : ℝ≥0∞ := ENNReal.ofReal ((1 - R ^ 2) ^ (-e))
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨d, hd0, hd⟩ := ENNReal.exists_pos_mul_lt
      (ENNReal.ofReal_ne_top (r := (1 - R ^ 2) ^ (-e)))
      (ENNReal.ofReal_pos.2 hε).ne'
    obtain ⟨N, hN⟩ := hc d hd0
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have hz' : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 hz
    have hz1 := hz'.trans_lt hR
    have hC : ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-e)) ≤ C :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hR2
        (by nlinarith [norm_nonneg z]) (neg_nonpos.2 he0))
    have h := (eNorm_apply_le_mul_bergmanNorm hα hp0 ((hF m).sub (hF n)) hz1).trans
      (mul_le_mul' hC (hN m hm n hn).le)
    have h' := h.trans_lt (by rwa [mul_comm])
    rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε, Pi.sub_apply, ← dist_eq_norm] at h'
  set f : ℂ → ℂ := fun z ↦ limUnder atTop fun n ↦ F n z
  have hlim : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      ((huc ‖z‖ (norm_nonneg z) hz).cauchySeq (mem_closedBall_zero_iff.2 le_rfl)))
  refine ⟨f, ?_, hlim⟩
  refine TendstoLocallyUniformlyOn.differentiableOn (F := F) (φ := atTop) ?_
    (.of_forall hF) isOpen_ball
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK hKc
  obtain ⟨R, hR, hKR⟩ := exists_lt_subset_ball hKc.isClosed hK
  have hR' : max R 0 < 1 := max_lt hR one_pos
  have hsub : K ⊆ closedBall (0 : ℂ) (max R 0) :=
    hKR.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left _ _)))
  refine ((huc _ (le_max_right _ _) hR').tendstoUniformlyOn_of_tendsto fun z hz ↦ ?_).mono hsub
  exact hlim z (closedBall_subset_ball hR' hz)

/-- **The Bergman spaces are complete**: a sequence of `A^p_α` which is Cauchy for
the norm converges in the norm to a function of `A^p_α`. (For `α ≤ -1` or `p = 0` the norm is
`0`.) -/
theorem exists_memBergman_tendsto_bergmanNorm_sub
    {F : ℕ → ℂ → ℂ} (hF : ∀ n, MemBergman p α (F n))
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      bergmanNorm p α (fun z ↦ F m z - F n z) < ε) :
    ∃ f : ℂ → ℂ, MemBergman p α f ∧
      Tendsto (fun n ↦ bergmanNorm p α (fun z ↦ F n z - f z)) atTop (𝓝 0) := by
  rcases le_or_gt α (-1) with hα | hα
  · exact ⟨0, ⟨differentiableOn_const 0, by simp [bergmanNorm_of_le_neg_one hα]⟩,
      by simp [bergmanNorm_of_le_neg_one hα]⟩
  have hFd (n : ℕ) := (hF n).differentiableOn
  rcases eq_or_ne p 0 with rfl | hp0
  · refine ⟨fun _ ↦ 0, by simpa using memBergman_polynomial 0 0 α, ?_⟩
    simp only [sub_zero, bergmanNorm_exponent_zero (hFd _).continuousOn, tendsto_const_nhds]
  obtain ⟨f, hfd, hlim⟩ := exists_differentiableOn_tendsto hα hp0 hFd hc
  unfold bergmanNorm at hc ⊢
  set μ := bergmanMeasure α
  have hm (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 1)) : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_bergmanMeasure α hg.continuousOn
  have hfatou (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ N, ∀ n ≥ N, eLpNorm (fun z ↦ F n z - f z) p μ ≤ ε := by
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun m z ↦ F n z - F m z)
      (fun m ↦ hm _ ((hFd n).sub (hFd m))) _ (hm _ ((hFd n).sub hfd))
      ((ae_mem_ball_bergmanMeasure α).mono fun z hz ↦ (hlim z hz).const_sub _)).trans
      (liminf_le_of_frequently_le' (Eventually.frequently ?_))
    exact (eventually_ge_atTop N).mono fun m hm ↦ (hN n hn m hm).le
  refine ⟨f, ⟨hfd, ?_⟩, ENNReal.tendsto_atTop_zero.2 hfatou⟩
  obtain ⟨N, hN⟩ := hfatou 1 one_pos
  have hFN : eLpNorm (F N) p μ < ∞ := (hF N).bergmanNorm_lt_top
  have heq : f = F N - fun z ↦ F N z - f z := by
    ext z
    simp
  unfold bergmanNorm
  calc eLpNorm f p μ = eLpNorm (F N - fun z ↦ F N z - f z) p μ := by rw [← heq]
    _ ≤ ENNReal.LpAddConst p * (eLpNorm (F N) p μ + eLpNorm (fun z ↦ F N z - f z) p μ) :=
        eLpNorm_sub_le' p
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p)
        (ENNReal.add_lt_top.2 ⟨hFN, (hN N le_rfl).trans_lt ENNReal.one_lt_top⟩)

end AnalysisToolkit
