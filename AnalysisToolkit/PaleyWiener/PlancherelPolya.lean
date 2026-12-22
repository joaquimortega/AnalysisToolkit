/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.PaleyWiener.ExpType
import AnalysisToolkit.Complex.LocalEstimates

/-!
# The Plancherel–Pólya inequality on horizontal lines

For an entire function `f` of exponential type at most `t`, with values in a complex normed space,
and every exponent `0 < p < ∞`,
`∫ ‖f (x + i y)‖ ^ p dx ≤ e^{p t |y|} ∫ ‖f x‖ ^ p dx`.

## Main results

* `AnalysisToolkit.le_of_forall_le_circleAverage`: a maximum principle for continuous functions with
  the sub-mean-value property on an arbitrary closed set of the plane.
* `AnalysisToolkit.IsExpTypeLE.lintegral_enorm_rpow_line_le`: the Plancherel–Pólya inequality.

The consequences (pointwise bounds, inclusions between the spaces `PW_t^p`, separated sets,
derivatives) are in `AnalysisToolkit.PaleyWiener.PlancherelPolyaBounds`.

**Proof.** There is no duality argument for `p < 1`, so the proof is uniform in `p`: the function
`V z = ∫_{-A}^{A} ‖f (z + s)‖ ^ p ds`, multiplied by `‖h z‖ ^ p` with `h` holomorphic, has the
sub-mean-value property. The Phragmén–Lindelöf principle is applied to
`‖e^{i (t + δ) z}‖ ^ p V z`, first on the two upper quadrants, with the damping factor
`exp (-η (c z)^{3/2})`, and then on the upper half-plane, with the factor `(1 - i η z)⁻¹`.

**Provenance.** New proofs. The statement is classical (M. Plancherel and G. Pólya, *Fonctions
entières et intégrales de Fourier multiples*, Comment. Math. Helv. 9 (1937); R. P. Boas, *Entire
functions*, Theorem 6.7.1). It is needed for MR4802989 and MR5028029.
-/

public section

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal Topology Real

namespace AnalysisToolkit

variable {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} {t p A : ℝ}

/-! ## A maximum principle -/

/-- **Maximum principle** (the Phragmén–Lindelöf step). Let `u` be continuous on a closed set
`K ⊆ ℂ`, at most `M` near infinity in `K`, and suppose that at every point `a ∈ K` with `M < u a`
the small circles about `a` lie in `K` and `u a` is at most the average of `u` over them. Then
`u ≤ M` on `K`. -/
theorem le_of_forall_le_circleAverage {u : ℂ → ℝ} {K : Set ℂ} {M : ℝ} (hK : IsClosed K)
    (hu : ContinuousOn u K) (hinf : ∀ᶠ z in cocompact ℂ, z ∈ K → u z ≤ M)
    (hmean : ∀ a ∈ K, M < u a → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      sphere a r ⊆ K ∧ u a ≤ Real.circleAverage u a r)
    {z : ℂ} (hz : z ∈ K) : u z ≤ M := by
  by_contra! hzM
  obtain ⟨L, hL, hLsub⟩ := mem_cocompact.1 hinf
  set S := K ∩ u ⁻¹' Ici (u z)
  have hS : IsCompact S := by
    refine hL.of_isClosed_subset (hu.preimage_isClosed_of_isClosed hK isClosed_Ici) fun w hw ↦ ?_
    by_contra hwL
    exact (hzM.trans_le hw.2).not_ge (hLsub hwL hw.1)
  obtain ⟨b, hbS, hb⟩ := hS.exists_isMaxOn ⟨z, hz, self_mem_Ici⟩ (hu.mono inter_subset_left)
  set T := S ∩ u ⁻¹' Ici (u b)
  have hT : IsCompact T :=
    hS.of_isClosed_subset ((hu.mono inter_subset_left).preimage_isClosed_of_isClosed hS.isClosed
      isClosed_Ici) inter_subset_left
  obtain ⟨a, haT, ha⟩ := hT.exists_isMaxOn ⟨b, hbS, self_mem_Ici⟩ continuous_norm.continuousOn
  have hmax : ∀ w ∈ K, u w ≤ u a := by
    intro w hw
    rcases le_or_gt (u z) (u w) with h | h
    · exact (hb ⟨hw, h⟩).trans haT.2
    · exact h.le.trans haT.1.2
  obtain ⟨r, ⟨hsub, hle⟩, hr : 0 < r⟩ :=
    ((hmean a haT.1.1 (hzM.trans_le haT.1.2)).and self_mem_nhdsWithin).exists
  -- The point of the circle that is farthest from the origin.
  set c : ℂ := circleMap a r (arg a)
  have hnorm : ‖c‖ = ‖a‖ + r := by
    have h : c = ((‖a‖ + r : ℝ) : ℂ) * exp (arg a * I) := by
      simp only [c, circleMap, ofReal_add, add_mul, norm_mul_exp_arg_mul_I]
    rw [h, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hcS : c ∈ sphere a r := circleMap_mem_sphere a hr.le _
  have hlt : u c < u a := by
    refine (hmax c (hsub hcS)).lt_of_ne fun h ↦ ?_
    have hcT : c ∈ T :=
      ⟨⟨hsub hcS, haT.1.2.trans_eq h.symm⟩, haT.2.trans_eq h.symm⟩
    have := isMaxOn_iff.1 ha c hcT
    linarith
  -- Hence the average over the circle is smaller than `u a`.
  have hmaps (θ : ℝ) : circleMap a r θ ∈ K := hsub (circleMap_mem_sphere a hr.le θ)
  have hcont : Continuous fun θ ↦ u (circleMap a r θ) :=
    hu.comp_continuous (continuous_circleMap a r) hmaps
  have hper : Function.Periodic (fun θ ↦ u (circleMap a r θ)) (2 * π) := fun θ ↦ by
    simp only [periodic_circleMap a r θ]
  have hint : (∫ θ in (0 : ℝ)..2 * π, u (circleMap a r θ)) < ∫ _ in (0 : ℝ)..2 * π, u a := by
    obtain ⟨θ, hθ, hθc⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos (arg a)
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      Real.two_pi_pos hcont.continuousOn continuousOn_const (fun x _ ↦ hmax _ (hmaps x))
      ⟨θ, Ico_subset_Icc_self hθ, ?_⟩
    simpa only [← hθc] using hlt
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  rw [Real.circleAverage_def, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ Real.two_pi_pos] at hle
  linarith

/-! ## The averaged function -/

/-- The integral of `‖f‖ ^ p` over the horizontal segment of half-length `A` about `z`. -/
private noncomputable def segInt (f : ℂ → E) (p A : ℝ) (z : ℂ) : ℝ :=
  ∫ s in -A..A, ‖f (z + s)‖ ^ p

private theorem continuous_segInt (hf : Continuous f) (hp : 0 ≤ p) :
    Continuous (segInt f p A) := by
  have h : Continuous fun q : ℂ × ℝ ↦ ‖f (q.1 + q.2)‖ ^ p :=
    (hf.comp (by fun_prop)).norm.rpow_const fun _ ↦ Or.inr hp
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun z s ↦ ‖f (z + s)‖ ^ p) h (-A) A

private theorem segInt_nonneg (hA : 0 ≤ A) (z : ℂ) : 0 ≤ segInt f p A z :=
  intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity

variable [NormedSpace ℂ E]

/-- The sub-mean-value inequality for `‖h‖ ^ p` times the integral over segments. -/
private theorem rpow_mul_segInt_le_circleAverage {h : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (hf : Differentiable ℂ f) (hp : 0 ≤ p) (hA : 0 ≤ A) (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (closedBall a r)) :
    ‖h a‖ ^ p * segInt f p A a ≤
      Real.circleAverage (fun z ↦ ‖h z‖ ^ p * segInt f p A z) a r := by
  have hmaps (θ : ℝ) : circleMap a r θ ∈ closedBall a r :=
    sphere_subset_closedBall (circleMap_mem_sphere a hr.le θ)
  have hhc : Continuous fun θ ↦ h (circleMap a r θ) :=
    hh.continuousOn.comp_continuous (continuous_circleMap a r) hmaps
  set F : ℝ → ℝ → ℝ := fun s θ ↦ ‖h (circleMap a r θ) • f (circleMap a r θ + s)‖ ^ p with hF
  have hFc : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun q : ℝ × ℝ ↦ f (circleMap a r q.2 + q.1) :=
      hf.continuous.comp (by fun_prop)
    exact ((hhc.comp continuous_snd).smul h1).norm.rpow_const fun _ ↦ Or.inr hp
  have hmul (z w : ℂ) : ‖h z • f w‖ ^ p = ‖h z‖ ^ p * ‖f w‖ ^ p := by
    rw [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hpt (s : ℝ) : ‖h a‖ ^ p * ‖f (a + s)‖ ^ p ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, F s θ := by
    have hfs : Differentiable ℂ fun z ↦ f (z + s) := hf.comp (differentiable_id.add_const _)
    have hd : DiffContOnCl ℂ (fun z ↦ h z • f (z + s)) (ball a |r|) := by
      rw [abs_of_pos hr]
      exact (hh.smul hfs.differentiableOn).diffContOnCl_ball subset_rfl
    have := norm_rpow_le_circleAverage hd hp
    rwa [hmul, Real.circleAverage_def, smul_eq_mul] at this
  have hL : Continuous fun s : ℝ ↦ ‖h a‖ ^ p * ‖f (a + s)‖ ^ p :=
    continuous_const.mul ((hf.continuous.comp (by fun_prop)).norm.rpow_const fun _ ↦ Or.inr hp)
  have hR : Continuous fun s : ℝ ↦ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, F s θ :=
    continuous_const.mul <| intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := F) hFc 0 (2 * π)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -A ≤ A)
    (hL.intervalIntegrable _ _) (hR.intervalIntegrable _ _) fun s _ ↦ hpt s
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_intervalIntegral_swap] at hmono
  · refine hmono.trans_eq ?_
    rw [Real.circleAverage_def, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [hF, hmul, segInt, intervalIntegral.integral_const_mul]
  · exact (hFc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- The maximum principle for `‖h‖ ^ p` times the integral over segments, `h` holomorphic in an open
set `Ω ⊆ K`. -/
private theorem rpow_mul_segInt_le {h : ℂ → ℂ} {K Ω : Set ℂ} {M : ℝ} (hf : Differentiable ℂ f)
    (hp : 0 ≤ p) (hA : 0 ≤ A) (hK : IsClosed K) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (hc : ContinuousOn h K) (hd : DifferentiableOn ℂ h Ω)
    (hbd : ∀ z ∈ K, z ∉ Ω → ‖h z‖ ^ p * segInt f p A z ≤ M)
    (hinf : ∀ᶠ z in cocompact ℂ, z ∈ K → ‖h z‖ ^ p * segInt f p A z ≤ M)
    {z : ℂ} (hz : z ∈ K) : ‖h z‖ ^ p * segInt f p A z ≤ M := by
  refine le_of_forall_le_circleAverage (u := fun z ↦ ‖h z‖ ^ p * segInt f p A z) hK
    ((hc.norm.rpow_const fun _ _ ↦ Or.inr hp).mul
      (continuous_segInt hf.continuous hp).continuousOn) hinf (fun a ha haM ↦ ?_) hz
  have haΩ : a ∈ Ω := by
    by_contra haΩ
    exact (hbd a ha haΩ).not_gt haM
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds haΩ)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hsub : closedBall a r ⊆ Ω := (closedBall_subset_closedBall hr.2.le).trans hball
  exact ⟨(sphere_subset_closedBall.trans hsub).trans hΩK,
    rpow_mul_segInt_le_circleAverage hf hp hA hr.1 (hd.mono hsub)⟩

/-! ## Damping factors -/

/-- `Re w^{3/2}` is positive and large in the sector `|Im w| ≤ Re w`. -/
private theorem cos_mul_rpow_le_re_cpow {w : ℂ} (hw : |w.im| ≤ w.re) :
    Real.cos (3 * π / 8) * ‖w‖ ^ (3 / 2 : ℝ) ≤ (w ^ ((3 / 2 : ℝ) : ℂ)).re := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [zero_cpow (by norm_num : (3 / 2 : ℂ) ≠ 0), Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hre : 0 ≤ w.re := (abs_nonneg _).trans hw
  have hcos : Real.cos (π / 4) ≤ Real.cos |arg w| := by
    rw [Real.cos_abs, cos_arg hw0, le_div_iff₀ (norm_pos_iff.2 hw0), Real.cos_pi_div_four]
    have h1 : w.im ^ 2 ≤ w.re ^ 2 := sq_le_sq' (abs_le.1 hw).1 (abs_le.1 hw).2
    have h2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
    have h3 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    refine le_of_sq_le_sq ?_ hre
    rw [mul_pow, div_pow, h3, h2]
    linarith
  have harg : |arg w| ≤ π / 4 :=
    (Real.strictAntiOn_cos.le_iff_ge ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨abs_nonneg _, abs_arg_le_pi w⟩).1 hcos
  rw [cpow_ofReal_re, mul_comm]
  gcongr
  rw [← Real.cos_abs (arg w * (3 / 2)), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    (by linarith)

/-- **Phragmén–Lindelöf in a quadrant** for the integral over segments. The quadrant is
`{z | 0 ≤ a Re z ∧ 0 ≤ Im z}`, and `c` rotates it into the sector `|Im w| ≤ Re w`. -/
private theorem rpow_mul_segInt_le_quadrant {g : ℂ → ℂ} {c : ℂ} {a M k C : ℝ}
    (hf : Differentiable ℂ f) (hp : 0 < p) (hA : 0 ≤ A) (hg : Differentiable ℂ g) (hc : c ≠ 0)
    (ha : a ≠ 0)
    (hsector : ∀ z : ℂ, 0 ≤ a * z.re → 0 ≤ z.im → |(c * z).im| ≤ (c * z).re)
    (hslit : ∀ z : ℂ, 0 < a * z.re → 0 < z.im → c * z ∈ slitPlane)
    (hM : 0 < M) (hgrowth : ∀ z, ‖g z‖ ^ p * segInt f p A z ≤ C * Real.exp (k * ‖z‖))
    (hre : ∀ x : ℝ, ‖g x‖ ^ p * segInt f p A x ≤ M)
    (him : ∀ y : ℝ, 0 ≤ y → ‖g (y * I)‖ ^ p * segInt f p A (y * I) ≤ M)
    {z : ℂ} (hz : 0 ≤ a * z.re) (hz' : 0 ≤ z.im) : ‖g z‖ ^ p * segInt f p A z ≤ M := by
  set b : ℝ := Real.cos (3 * π / 8)
  have hb : 0 < b := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  set K : Set ℂ := {z | 0 ≤ a * z.re ∧ 0 ≤ z.im}
  set h : ℝ → ℂ → ℂ := fun η z ↦ exp (-η * (c * z) ^ ((3 / 2 : ℝ) : ℂ)) * g z
  -- The size of the damping factor.
  have hdamp {η : ℝ} (hη : 0 ≤ η) {w : ℂ} (hw : w ∈ K) :
      ‖h η w‖ ^ p ≤
        Real.exp (-(p * η * b * (‖c‖ * ‖w‖) ^ (3 / 2 : ℝ))) * ‖g w‖ ^ p := by
    simp only [h, norm_mul]
    rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_exp, ← Real.exp_mul,
      ← norm_mul]
    gcongr
    have := cos_mul_rpow_le_re_cpow (hsector w hw.1 hw.2)
    rw [neg_mul, neg_re, re_ofReal_mul]
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hp.le hη)
    change p * η * (b * _) ≤ _ at this
    linarith
  have hle1 {η : ℝ} (hη : 0 ≤ η) {w : ℂ} (hw : w ∈ K) :
      ‖h η w‖ ^ p * segInt f p A w ≤ ‖g w‖ ^ p * segInt f p A w := by
    refine mul_le_mul_of_nonneg_right ((hdamp hη hw).trans ?_) (segInt_nonneg hA w)
    refine mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_))
    positivity
  have key {η : ℝ} (hη : 0 < η) : ‖h η z‖ ^ p * segInt f p A z ≤ M := by
    refine rpow_mul_segInt_le (h := h η) (K := K)
      (Ω := {z | 0 < a * z.re ∧ 0 < z.im}) hf hp.le hA ?_ ?_ (fun w hw ↦ ⟨hw.1.le, hw.2.le⟩)
      ?_ ?_ ?_ ?_ ⟨hz, hz'⟩
    · exact (isClosed_le continuous_const (continuous_const.mul continuous_re)).inter
        (isClosed_le continuous_const continuous_im)
    · exact (isOpen_lt continuous_const (continuous_const.mul continuous_re)).inter
        (isOpen_lt continuous_const continuous_im)
    · have hpow : Continuous fun w : K ↦ (c * w) ^ ((3 / 2 : ℝ) : ℂ) := by
        refine continuous_iff_continuousAt.2 fun w ↦ ?_
        have hs := hsector w w.property.1 w.property.2
        have hcw : ContinuousAt (fun w : K ↦ c * (w : ℂ)) w := by fun_prop
        refine ContinuousAt.comp (g := fun x : ℂ ↦ x ^ ((3 / 2 : ℝ) : ℂ)) ?_ hcw
        rcases eq_or_ne (c * (w : ℂ)) 0 with h0 | h0
        · rw [h0]
          exact continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)
        refine continuousAt_cpow_const (mem_slitPlane_iff.2 (Or.inl ?_))
        refine ((abs_nonneg _).trans hs).lt_of_ne fun h ↦ h0 ?_
        rw [← h] at hs
        exact Complex.ext h.symm (abs_nonpos_iff.1 hs)
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((continuous_const.mul hpow).cexp).mul (hg.continuous.comp continuous_subtypeVal)
    · intro w hw
      refine DifferentiableAt.differentiableWithinAt ?_
      have h1 : DifferentiableAt ℂ (fun w ↦ (c * w) ^ ((3 / 2 : ℝ) : ℂ)) w :=
        (differentiableAt_id.const_mul c).cpow_const (hslit w hw.1 hw.2)
      exact (h1.const_mul _).cexp.mul (hg w)
    · intro w hw hwΩ
      refine (hle1 hη.le hw).trans ?_
      rcases hw.2.lt_or_eq with hi | hi
      · have hr : a * w.re = 0 :=
          le_antisymm (not_lt.1 fun h ↦ hwΩ ⟨h, hi⟩) hw.1
        have hw' : w = (w.im : ℂ) * I :=
          Complex.ext (by simp [(mul_eq_zero.1 hr).resolve_left ha]) (by simp)
        rw [hw']
        exact him _ hw.2
      · have hw' : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [← hi])
        rw [hw']
        exact hre _
    · have hlim : Tendsto (fun x : ℝ ↦ C * Real.exp (x * (k - p * η * b * ‖c‖ ^ (3 / 2 : ℝ) * √x)))
          atTop (𝓝 0) := by
        have hpos : 0 < p * η * b * ‖c‖ ^ (3 / 2 : ℝ) :=
          mul_pos (by positivity) (Real.rpow_pos_of_pos (norm_pos_iff.2 hc) _)
        have h1 : Tendsto (fun x : ℝ ↦ k - p * η * b * ‖c‖ ^ (3 / 2 : ℝ) * √x) atTop atBot :=
          tendsto_atBot_add_const_left _ k
            (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.const_mul_atTop hpos))
        have h2 := Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_atBot₀ h1)
        simpa [Function.comp_def] using h2.const_mul C
      filter_upwards [(hlim.comp (tendsto_norm_cocompact_atTop (E := ℂ))).eventually_le_const hM]
        with w hw hwK
      refine le_trans ?_ hw
      have h32 : ‖w‖ ^ (3 / 2 : ℝ) = ‖w‖ * √‖w‖ := by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add_of_nonneg (norm_nonneg _) zero_le_one (by norm_num), Real.rpow_one]
      calc ‖h η w‖ ^ p * segInt f p A w
          ≤ Real.exp (-(p * η * b * (‖c‖ * ‖w‖) ^ (3 / 2 : ℝ))) *
              (‖g w‖ ^ p * segInt f p A w) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hdamp hη.le hwK) (segInt_nonneg hA w)
        _ ≤ Real.exp (-(p * η * b * (‖c‖ * ‖w‖) ^ (3 / 2 : ℝ))) *
              (C * Real.exp (k * ‖w‖)) :=
            mul_le_mul_of_nonneg_left (hgrowth w) (Real.exp_pos _).le
        _ = _ := by
            simp only [Function.comp_apply]
            rw [mul_left_comm, ← Real.exp_add, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), h32]
            ring_nf
  have hlim : Tendsto (fun η : ℝ ↦ ‖h η z‖ ^ p * segInt f p A z) (𝓝[>] 0)
      (𝓝 (‖g z‖ ^ p * segInt f p A z)) := by
    have h1 : Continuous fun η : ℝ ↦ ‖h η z‖ ^ p * segInt f p A z :=
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp.le).mul continuous_const
    have h0 : h 0 z = g z := by simp [h]
    simpa only [h0] using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun η hη ↦ key hη)

/-- **Phragmén–Lindelöf in the upper half-plane** for the integral over segments: if the weighted
integral is bounded on the half-plane, it is bounded by its supremum on the real line. -/
private theorem rpow_mul_segInt_le_half_plane {g : ℂ → ℂ} {M N : ℝ}
    (hf : Differentiable ℂ f) (hp : 0 < p) (hA : 0 ≤ A) (hg : Differentiable ℂ g) (hM : 0 < M)
    (hbdd : ∀ z : ℂ, 0 ≤ z.im → ‖g z‖ ^ p * segInt f p A z ≤ N)
    (hre : ∀ x : ℝ, ‖g x‖ ^ p * segInt f p A x ≤ M)
    {z : ℂ} (hz : 0 ≤ z.im) : ‖g z‖ ^ p * segInt f p A z ≤ M := by
  set h : ℝ → ℂ → ℂ := fun η z ↦ (1 - I * η * z)⁻¹ * g z
  have hden {η : ℝ} (hη : 0 ≤ η) {w : ℂ} (hw : 0 ≤ w.im) :
      1 ≤ ‖1 - I * η * w‖ ∧ η * ‖w‖ ≤ ‖1 - I * η * w‖ := by
    have hre : (1 - I * η * w).re = 1 + η * w.im := by simp
    have him : (1 - I * η * w).im = -(η * w.re) := by simp
    have h0 := mul_nonneg hη hw
    refine ⟨le_trans ?_ (re_le_norm _), ?_⟩
    · rw [hre]; linarith
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply, hre, him]
    nlinarith
  have hne {η : ℝ} (hη : 0 ≤ η) {w : ℂ} (hw : 0 ≤ w.im) : 1 - I * η * w ≠ 0 :=
    norm_pos_iff.1 (one_pos.trans_le (hden hη hw).1)
  have hnorm (η : ℝ) (w : ℂ) : ‖h η w‖ ^ p * segInt f p A w =
      (‖1 - I * η * w‖ ^ p)⁻¹ * (‖g w‖ ^ p * segInt f p A w) := by
    simp only [h, norm_mul, norm_inv]
    rw [Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow (norm_nonneg _), mul_assoc]
  have hle1 {η : ℝ} (hη : 0 ≤ η) {w : ℂ} (hw : 0 ≤ w.im) :
      ‖h η w‖ ^ p * segInt f p A w ≤ ‖g w‖ ^ p * segInt f p A w := by
    rw [hnorm]
    exact mul_le_of_le_one_left (mul_nonneg (by positivity) (segInt_nonneg hA w))
      (inv_le_one_of_one_le₀ (Real.one_le_rpow (hden hη hw).1 hp.le))
  have key {η : ℝ} (hη : 0 < η) : ‖h η z‖ ^ p * segInt f p A z ≤ M := by
    refine rpow_mul_segInt_le (h := h η) (K := {z | 0 ≤ z.im}) (Ω := {z | 0 < z.im}) hf hp.le hA
      (isClosed_le continuous_const continuous_im) (isOpen_lt continuous_const continuous_im)
      (fun w (hw : 0 < w.im) ↦ hw.le) ?_ ?_ ?_ ?_ hz
    · exact (ContinuousOn.inv₀ (by fun_prop) fun w hw ↦ hne hη.le hw).mul
        hg.continuous.continuousOn
    · intro w (hw : 0 < w.im)
      exact (((differentiableAt_id.const_mul _).const_sub 1).inv (hne hη.le hw.le)
        |>.mul (hg w)).differentiableWithinAt
    · intro w (hw : 0 ≤ w.im) (hwΩ : ¬0 < w.im)
      have hw' : w = (w.re : ℂ) :=
        Complex.ext (by simp) (by simp [le_antisymm (not_lt.1 hwΩ) hw])
      refine (hle1 hη.le hw).trans ?_
      rw [hw']
      exact hre _
    · have hlim : Tendsto (fun x : ℝ ↦ ((η * x) ^ p)⁻¹ * N) atTop (𝓝 0) := by
        have h1 := (tendsto_rpow_atTop hp).comp (tendsto_id.const_mul_atTop hη)
        simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp h1).mul_const N
      filter_upwards [(hlim.comp (tendsto_norm_cocompact_atTop (E := ℂ))).eventually_le_const hM,
        (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop 0]
        with w hw hw0 (hwK : 0 ≤ w.im)
      refine le_trans ?_ hw
      rw [hnorm, Function.comp_apply]
      refine mul_le_mul ?_ (hbdd w hwK) (mul_nonneg (by positivity) (segInt_nonneg hA w))
        (by positivity)
      exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hη hw0) _)
        (Real.rpow_le_rpow (by positivity) (hden hη.le hwK).2 hp.le)
  have hlim : Tendsto (fun η : ℝ ↦ ‖h η z‖ ^ p * segInt f p A z) (𝓝[≥] 0)
      (𝓝 (‖g z‖ ^ p * segInt f p A z)) := by
    have h1 : ContinuousOn (fun η : ℝ ↦ ‖h η z‖ ^ p * segInt f p A z) (Ici 0) := by
      refine ContinuousOn.mul (ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr hp.le)
        continuousOn_const
      exact ((ContinuousOn.inv₀ (by fun_prop) fun η hη ↦ hne hη hz).mul continuousOn_const).norm
    have h0 : h 0 z = g z := by simp [h]
    have h2 := (h1 0 self_mem_Ici).tendsto
    rwa [h0] at h2
  exact le_of_tendsto (hlim.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
    (eventually_mem_nhdsWithin.mono fun η hη ↦ key hη)

/-! ## Segments on the upper half-plane -/

/-- The key estimate: the integral over a segment on the line `Im z = y ≥ 0`. -/
private theorem segInt_le {δ M y : ℝ} (hf : IsExpTypeLE t f) (hd : Differentiable ℂ f)
    (hp : 0 < p) (hA : 0 ≤ A) (hδ : 0 < δ) (hM : ∀ x : ℝ, segInt f p A x ≤ M) (hy : 0 ≤ y) :
    segInt f p A (y * I) ≤ Real.exp (p * (t + δ) * y) * M := by
  set g : ℂ → ℂ := fun z ↦ exp (I * (t + δ) * z)
  have hg : Differentiable ℂ g := (differentiable_id.const_mul _).cexp
  have hgn (z : ℂ) : ‖g z‖ ^ p = Real.exp (-(p * (t + δ) * z.im)) := by
    have : (I * (t + δ) * z).re = -((t + δ) * z.im) := by simp
    simp only [g]
    rw [norm_exp, this, ← Real.exp_mul]
    ring_nf
  -- Growth of the averaged function.
  set ε : ℝ := min δ 1
  have hε : 0 < ε := lt_min hδ one_pos
  obtain ⟨C, hC0, hC⟩ := hf.exists_pos hε
  have hseg (z : ℂ) {B : ℝ} (hB : ∀ s : ℝ, |s| ≤ A → ‖f (z + s)‖ ≤ B) :
      segInt f p A z ≤ B ^ p * (2 * A) := by
    have h : ‖∫ s in -A..A, ‖f (z + s)‖ ^ p‖ ≤ B ^ p * |A - -A| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le (by linarith)] at hs
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hB s (abs_le.2 ⟨hs.1.le, hs.2⟩)) hp.le
    rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)] at h
    exact (le_abs_self _).trans h
  have hexp (z : ℂ) (s : ℝ) (hs : |s| ≤ A) :
      ‖f (z + s)‖ ≤ C * Real.exp ((t + ε) * ‖z‖ + |t + ε| * A) := by
    refine (hC _).trans ?_
    gcongr
    have h1 : |‖z + s‖ - ‖z‖| ≤ A := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rwa [add_sub_cancel_left, norm_real, Real.norm_eq_abs]
    have h2 : (t + ε) * (‖z + s‖ - ‖z‖) ≤ |t + ε| * A :=
      (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    linarith
  have hV (z : ℂ) : ‖g z‖ ^ p * segInt f p A z ≤
      C ^ p * (2 * A) * Real.exp (p * (-((t + δ) * z.im) + (t + ε) * ‖z‖ + |t + ε| * A)) := by
    refine (mul_le_mul_of_nonneg_left (hseg z (hexp z)) (by positivity)).trans_eq ?_
    rw [hgn, Real.mul_rpow hC0.le (Real.exp_pos _).le, ← Real.exp_mul]
    calc _ = C ^ p * (2 * A) * (Real.exp (-(p * (t + δ) * z.im)) *
          Real.exp (((t + ε) * ‖z‖ + |t + ε| * A) * p)) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  set k : ℝ := p * (|t + δ| + |t + ε|)
  set C' : ℝ := C ^ p * (2 * A) * Real.exp (p * (|t + ε| * A))
  have hgrowth (z : ℂ) : ‖g z‖ ^ p * segInt f p A z ≤ C' * Real.exp (k * ‖z‖) := by
    refine (hV z).trans ?_
    simp only [C', k]
    rw [mul_assoc (C ^ p * (2 * A)), ← Real.exp_add]
    gcongr _ * Real.exp ?_
    have h1 : -((t + δ) * z.im) ≤ |t + δ| * ‖z‖ :=
      (neg_le_abs _).trans (by rw [abs_mul]; gcongr; exact abs_im_le_norm z)
    have h2 : (t + ε) * ‖z‖ ≤ |t + ε| * ‖z‖ := by gcongr; exact le_abs_self _
    have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hp.le
    linarith
  -- The bound on the imaginary half-axis.
  have haxis (y : ℝ) (hy : 0 ≤ y) : ‖g (y * I)‖ ^ p * segInt f p A (y * I) ≤ C' := by
    refine (hV _).trans ?_
    have h1 : ‖(y : ℂ) * I‖ = y := by simp [abs_of_nonneg hy]
    have h2 : ((y : ℂ) * I).im = y := by simp
    rw [h1, h2]
    simp only [C']
    gcongr _ * Real.exp (p * ?_)
    have h3 : (t + ε) * y ≤ (t + δ) * y := by gcongr; exact min_le_left _ _
    linarith
  -- It suffices to bound by `M + e`.
  have main (e : ℝ) (he : 0 < e) : ‖g (y * I)‖ ^ p * segInt f p A (y * I) ≤ M + e := by
    have hM0 : 0 ≤ M := (segInt_nonneg hA _).trans (hM 0)
    have hreal (x : ℝ) : ‖g x‖ ^ p * segInt f p A x ≤ M + e := by
      rw [hgn, ofReal_im, mul_zero, neg_zero, Real.exp_zero, one_mul]
      linarith [hM x]
    set N : ℝ := max (M + e) C'
    have hN : 0 < N := lt_max_of_lt_left (by linarith)
    have hquad (a : ℝ) (c : ℂ) (hc : c ≠ 0) (ha : a ≠ 0)
        (hsector : ∀ z : ℂ, 0 ≤ a * z.re → 0 ≤ z.im → |(c * z).im| ≤ (c * z).re)
        (hslit : ∀ z : ℂ, 0 < a * z.re → 0 < z.im → c * z ∈ slitPlane)
        (z : ℂ) (hz : 0 ≤ a * z.re) (hz' : 0 ≤ z.im) : ‖g z‖ ^ p * segInt f p A z ≤ N :=
      rpow_mul_segInt_le_quadrant hd hp hA hg hc ha hsector hslit hN hgrowth
        (fun x ↦ (hreal x).trans (le_max_left _ _))
        (fun y hy ↦ (haxis y hy).trans (le_max_right _ _)) hz hz'
    have hbdd (z : ℂ) (hz : 0 ≤ z.im) : ‖g z‖ ^ p * segInt f p A z ≤ N := by
      rcases le_total 0 z.re with hr | hr
      · refine hquad 1 (1 - I) (fun h ↦ by simpa using congrArg re h) one_ne_zero
          (fun w hw hw' ↦ ?_)
          (fun w hw hw' ↦ mem_slitPlane_iff.2 (Or.inl ?_)) z (by simpa using hr) hz
        · simp only [mul_im, mul_re, sub_re, sub_im, one_re, one_im, I_re, I_im, abs_le]
          constructor <;> linarith
        · simp only [mul_re, sub_re, sub_im, one_re, one_im, I_re, I_im]
          linarith
      · refine hquad (-1) (-1 - I) (fun h ↦ by simpa using congrArg re h) (by norm_num)
          (fun w hw hw' ↦ ?_)
          (fun w hw hw' ↦ mem_slitPlane_iff.2 (Or.inl ?_)) z (by simpa using hr) hz
        · simp only [mul_im, mul_re, sub_re, sub_im, neg_re, neg_im, one_re, one_im, I_re, I_im,
            abs_le]
          constructor <;> linarith
        · simp only [mul_re, sub_re, sub_im, neg_re, neg_im, one_re, one_im, I_re, I_im]
          linarith
    exact rpow_mul_segInt_le_half_plane hd hp hA hg (by linarith) hbdd hreal (by simpa using hy)
  have h := le_of_forall_pos_le_add main
  rw [hgn] at h
  have him : ((y : ℂ) * I).im = y := by simp
  rwa [him, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h

omit [NormedSpace ℂ E] in
private theorem enorm_rpow_eq_ofReal (x : E) (hp : 0 ≤ p) :
    ‖x‖ₑ ^ p = ENNReal.ofReal (‖x‖ ^ p) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]

/-- The inequality in the upper half-plane. -/
private theorem lintegral_line_le_of_nonneg {y : ℝ} (hf : IsExpTypeLE t f)
    (hd : Differentiable ℂ f) (hp : 0 < p) (hy : 0 ≤ y) :
    ∫⁻ x : ℝ, ‖f (x + y * I)‖ₑ ^ p ≤
      ENNReal.ofReal (Real.exp (p * t * y)) * ∫⁻ x : ℝ, ‖f x‖ₑ ^ p := by
  set N := ∫⁻ x : ℝ, ‖f x‖ₑ ^ p
  rcases eq_or_ne N ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne']
    exact le_top
  have hcont (v : ℝ) : Continuous fun x : ℝ ↦ ‖f (x + v * I)‖ ^ p :=
    (hd.continuous.comp (by fun_prop)).norm.rpow_const fun _ ↦ Or.inr hp.le
  have hline (v : ℝ) : ∫⁻ x : ℝ, ‖f (x + v * I)‖ₑ ^ p =
      ∫⁻ x : ℝ, ENNReal.ofReal (‖f (x + v * I)‖ ^ p) :=
    lintegral_congr fun x ↦ enorm_rpow_eq_ofReal _ hp.le
  have h0 : N = ∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ p) :=
    lintegral_congr fun x ↦ enorm_rpow_eq_ofReal _ hp.le
  have hcont0 : Continuous fun x : ℝ ↦ ‖f x‖ ^ p := by simpa using hcont 0
  have hint : Integrable fun x : ℝ ↦ ‖f x‖ ^ p := by
    refine (lintegral_ofReal_ne_top_iff_integrable hcont0.aestronglyMeasurable
      (.of_forall fun x ↦ by positivity)).1 ?_
    rwa [← h0]
  set M : ℝ := ∫ x : ℝ, ‖f x‖ ^ p
  have hNM : N = ENNReal.ofReal M := by
    rw [h0, ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦ by positivity)]
  have hseg {A : ℝ} (hA : 0 ≤ A) (x : ℝ) : segInt f p A x ≤ M := by
    have h : segInt f p A x = ∫ u in -A + x..A + x, ‖f u‖ ^ p := by
      rw [← intervalIntegral.integral_comp_add_right fun u : ℝ ↦ ‖f u‖ ^ p]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [ofReal_add, add_comm]
    rw [h, intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hint (.of_forall fun u ↦ by positivity)
  -- The bound on each segment, then `δ → 0`.
  have hA {A : ℝ} (hA : 0 ≤ A) : ∫⁻ x in Ioc (-A) A, ENNReal.ofReal (‖f (x + y * I)‖ ^ p) ≤
      ENNReal.ofReal (Real.exp (p * t * y)) * N := by
    have h : segInt f p A (y * I) ≤ Real.exp (p * t * y) * M := by
      have hlim : Tendsto (fun δ : ℝ ↦ Real.exp (p * (t + δ) * y) * M) (𝓝[>] 0)
          (𝓝 (Real.exp (p * t * y) * M)) := by
        have hc : Continuous fun δ : ℝ ↦ Real.exp (p * (t + δ) * y) * M := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun δ hδ ↦
        segInt_le hf hd hp hA hδ (hseg hA) hy)
    have he : segInt f p A (y * I) = ∫ x in Ioc (-A) A, ‖f (x + y * I)‖ ^ p := by
      rw [segInt, intervalIntegral.integral_of_le (by linarith)]
      simp only [add_comm]
    rw [hNM, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ofReal_integral_eq_lintegral_ofReal (hcont y).integrableOn_Ioc
        (.of_forall fun x ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal (he ▸ h)
  -- `A → ∞`.
  have hlim := (aecover_Ioc (μ := volume) (l := atTop) tendsto_neg_atTop_atBot
    tendsto_id).lintegral_tendsto_of_countably_generated
    (hcont y).measurable.ennreal_ofReal.aemeasurable
  rw [hline]
  exact le_of_tendsto hlim ((eventually_ge_atTop 0).mono fun A h ↦ hA h)

/-! ## The inequality on horizontal lines -/

/-- **Plancherel–Pólya inequality.** For `f` entire of exponential type at most `t` and `0 < p`,
`∫ ‖f (x + i y)‖ ^ p dx ≤ e^{p t |y|} ∫ ‖f x‖ ^ p dx`. (If the right-hand side is infinite there is
nothing to prove.) -/
theorem IsExpTypeLE.lintegral_enorm_rpow_line_le (hf : IsExpTypeLE t f) (hd : Differentiable ℂ f)
    (hp : 0 < p) (y : ℝ) :
    ∫⁻ x : ℝ, ‖f (x + y * I)‖ₑ ^ p ≤
      ENNReal.ofReal (Real.exp (p * t * |y|)) * ∫⁻ x : ℝ, ‖f x‖ₑ ^ p := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    exact lintegral_line_le_of_nonneg hf hd hp hy
  have h1 : IsExpTypeLE t fun z ↦ f (-z) := by simpa using hf.comp_const_mul (-1)
  have h := lintegral_line_le_of_nonneg h1 (hd.comp differentiable_neg) hp (neg_nonneg.2 hy)
  have e1 : ∫⁻ x : ℝ, ‖f (-((x : ℂ) + (-y : ℝ) * I))‖ₑ ^ p =
      ∫⁻ x : ℝ, ‖f (x + y * I)‖ₑ ^ p := by
    rw [← lintegral_neg_eq_self (μ := volume) fun x : ℝ ↦ ‖f (x + y * I)‖ₑ ^ p]
    refine lintegral_congr fun x ↦ ?_
    congr 3
    push_cast
    ring
  have e2 : ∫⁻ x : ℝ, ‖f (-(x : ℂ))‖ₑ ^ p = ∫⁻ x : ℝ, ‖f x‖ₑ ^ p := by
    simpa using lintegral_neg_eq_self (μ := volume) fun x : ℝ ↦ ‖f x‖ₑ ^ p
  rw [e1, e2] at h
  rwa [abs_of_nonpos hy]

end AnalysisToolkit
