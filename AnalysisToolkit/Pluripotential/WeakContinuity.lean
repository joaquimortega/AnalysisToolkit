/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Pluripotential.Mass
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Weak continuity of the Monge–Ampère density

The integral of a smooth test function against the Monge–Ampère density is Lipschitz in the
potential, for the uniform distance on the support of the test function
(`exists_abs_integral_maDensity_sub_le`). The difference of the determinants is written as an
integral along the segment between the potentials, and the adjugate is bounded with the determinant
of the potential plus the logarithmic weight (`trace_adjugate_mul_le_det_add`). For continuous test
functions and for functions on an open set see `Pluripotential.Localization`.

**Provenance.** The second part of `Pluripotential/Mass.lean` of MR4348905 (same author,
Apache-2.0).
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace AnalysisToolkit.Pluripotential

variable {n : ℕ}

/-- `det A + tr (adj A · B) ≤ det (A + B)` for `A` positive definite. -/
private lemma det_add_trace_adjugate_mul_le_of_posDef {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    A.det.re + (A.adjugate * B).trace.re ≤ (A + B).det.re := by
  have hdet : 0 < A.det := hA.det_pos
  have hu : IsUnit A.det := hdet.ne'.isUnit
  have hre : A.det = (A.det.re : ℂ) :=
    Complex.ext rfl (by simpa using (Complex.lt_def.1 hdet).2.symm)
  have hpos : 0 < A.det.re := (Complex.lt_def.1 hdet).1
  obtain ⟨C, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.1 hB
  have h1 := (hA.posSemidef.inv.mul_mul_conjTranspose_same C).one_add_re_trace_le_re_det_one_add
  have h2 : A + C.conjTranspose * C = A * (1 + A⁻¹ * C.conjTranspose * C) := by
    rw [mul_add, mul_one, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left A _ hu]
  have h3 : A.adjugate = A.det • A⁻¹ :=
    Matrix.adjugate_eq_det_smul_of_mul_eq_one (Matrix.mul_nonsing_inv A hu)
  have h4 : (1 + A⁻¹ * C.conjTranspose * C).det = (1 + C * A⁻¹ * C.conjTranspose).det := by
    rw [Matrix.det_one_add_mul_comm, Matrix.mul_assoc]
  have h5 : (A⁻¹ * (C.conjTranspose * C)).trace = (C * A⁻¹ * C.conjTranspose).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h2, Matrix.det_mul, h4, h3, Matrix.smul_mul, Matrix.trace_smul, h5, hre]
  simp only [smul_eq_mul, RCLike.re_eq_complex_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    at h1 ⊢
  nlinarith

/-- `tr (adj A · B) ≤ det (A + B)` for positive semidefinite matrices. -/
theorem trace_adjugate_mul_le_det_add {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : (A.adjugate * B).trace.re ≤ (A + B).det.re := by
  have h (t : ℝ) (ht : 0 < t) := det_add_trace_adjugate_mul_le_of_posDef
    (A := A + (t : ℂ) • 1) (Matrix.PosDef.posSemidef_add hA
      (Matrix.PosDef.one.smul (by exact_mod_cast ht : (0 : ℂ) < (t : ℂ)))) hB
  have hc1 : Continuous fun t : ℝ ↦ (A + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det.re +
      ((A + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).adjugate * B).trace.re := by fun_prop
  have hc2 : Continuous fun t : ℝ ↦
      (A + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + B).det.re := by fun_prop
  have hlim := le_of_tendsto_of_tendsto ((hc1.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((hc2.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Ioi (0 : ℝ)) fun t ht ↦ h t ht)
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at hlim
  have h0 := (Complex.le_def.1 hA.det_nonneg).1
  rw [Complex.zero_re] at h0
  linarith

open scoped MatrixOrder in
/-- The adjugate of a positive semidefinite matrix is positive semidefinite. -/
private lemma posSemidef_adjugate {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    A.adjugate.PosSemidef := by
  have h (t : ℝ) (ht : 0 < t) : (A + (t : ℂ) • 1).adjugate.PosSemidef := by
    have hp : (A + (t : ℂ) • 1).PosDef := Matrix.PosDef.posSemidef_add hA
      (Matrix.PosDef.one.smul (by exact_mod_cast ht : (0 : ℂ) < (t : ℂ)))
    rw [Matrix.adjugate_eq_det_smul_of_mul_eq_one
      (Matrix.mul_nonsing_inv _ hp.det_pos.ne'.isUnit)]
    exact hp.posSemidef.inv.smul hp.det_pos.le
  have hc : Continuous fun t : ℝ ↦ (A + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).adjugate := by
    fun_prop
  have hl : Tendsto (fun t : ℝ ↦ (A + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).adjugate)
      (𝓝[>] 0) (𝓝 A.adjugate) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcl : IsClosed {M : Matrix (Fin n) (Fin n) ℂ | M.PosSemidef} := by
    simp only [← Matrix.nonneg_iff_posSemidef]
    exact isClosed_Ici
  exact hcl.mem_of_tendsto hl (eventually_nhdsWithin_of_forall fun t ht ↦ h t ht)

/-- `tr (adj A · X) ≥ 0` for positive semidefinite `A` and `X`. -/
private lemma re_trace_adjugate_mul_nonneg {A X : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hX : X.PosSemidef) : 0 ≤ (A.adjugate * X).trace.re := by
  obtain ⟨C, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.1 hX
  have h := ((posSemidef_adjugate hA).mul_mul_conjTranspose_same C).trace_nonneg
  have h2 : (A.adjugate * (C.conjTranspose * C)).trace =
      (C * A.adjugate * C.conjTranspose).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h2]
  exact (Complex.le_def.1 h).1

/-- A Hermitian matrix is at most the sum of the norms of its entries, times the identity. -/
private lemma posSemidef_smul_one_sub {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) {b : ℝ}
    (hb : ∑ i, ∑ j, ‖M i j‖ ≤ b) : ((b : ℂ) • 1 - M).PosSemidef := by
  have hH : ((b : ℂ) • 1 - M).IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ hM
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  set N := ∑ i, ‖x i‖ ^ 2 with hN
  have hx (i : Fin n) : ‖x i‖ ^ 2 ≤ N :=
    Finset.single_le_sum (f := fun i ↦ ‖x i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hxx : star x ⬝ᵥ x = (N : ℂ) := by
    simp only [dotProduct, Pi.star_apply, hN, Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.star_def, Complex.conj_mul']
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : ‖star x ⬝ᵥ M.mulVec x‖ ≤ b * N := by
    have h1 : ‖star x ⬝ᵥ M.mulVec x‖ ≤ ∑ i, ∑ j, ‖M i j‖ * N := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      rw [norm_mul, norm_mul, norm_star, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      nlinarith [hx i, hx j, sq_nonneg (‖x i‖ - ‖x j‖)]
    refine h1.trans ?_
    simp only [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hb hN0
  have him : (star x ⬝ᵥ M.mulVec x).im = 0 := by
    simpa using hM.im_star_dotProduct_mulVec_self x
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    hxx, smul_eq_mul, Complex.le_def]
  refine ⟨?_, ?_⟩
  · have := (Complex.re_le_norm _).trans hle
    simp only [Complex.zero_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    linarith
  · simp [him]

/-- The trace against `adj A` is controlled by a matrix `P` with `-P ≤ X ≤ P`. -/
private lemma norm_trace_adjugate_mul_le {A X P : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hX : X.IsHermitian) (h1 : (P - X).PosSemidef) (h2 : (P + X).PosSemidef) :
    ‖(A.adjugate * X).trace‖ ≤ (A.adjugate * P).trace.re := by
  have hadj := (posSemidef_adjugate hA).isHermitian
  have him : (A.adjugate * X).trace.im = 0 := by
    have h : star (A.adjugate * X).trace = (A.adjugate * X).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hadj.eq,
        Matrix.trace_mul_comm]
    exact Complex.conj_eq_iff_im.1 h
  have e1 := re_trace_adjugate_mul_nonneg hA h1
  have e2 := re_trace_adjugate_mul_nonneg hA h2
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at e1
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re] at e2
  have he : (A.adjugate * X).trace = ((A.adjugate * X).trace.re : ℂ) :=
    Complex.ext rfl (by simpa using him)
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- If `A ≥ 0`, `H ≥ a` with `a > 0`, and `F` is Hermitian with entries of total norm at most `b`,
then `‖tr (adj A · F)‖ ≤ (b / a) det (A + H)`. -/
private lemma norm_trace_adjugate_mul_le_det_add {A F H : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hF : F.IsHermitian) (hH : H.PosSemidef) {a b : ℝ} (ha : 0 < a)
    (hHa : (H - (a : ℂ) • 1).PosSemidef) (hb : ∑ i, ∑ j, ‖F i j‖ ≤ b) :
    ‖(A.adjugate * F).trace‖ ≤ b / a * (A + H).det.re := by
  have hb0 : 0 ≤ b :=
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans hb
  have hPa : (((b / a : ℝ) : ℂ) • H - (b : ℂ) • 1).PosSemidef := by
    have h := hHa.smul (show (0 : ℂ) ≤ ((b / a : ℝ) : ℂ) by
      exact_mod_cast div_nonneg hb0 ha.le)
    rwa [smul_sub, smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ b ha.ne'] at h
  have hm : (((b / a : ℝ) : ℂ) • H - F).PosSemidef := by
    have h := hPa.add (posSemidef_smul_one_sub hF hb)
    rwa [sub_add_sub_cancel] at h
  have hp : (((b / a : ℝ) : ℂ) • H + F).PosSemidef := by
    have h := hPa.add (posSemidef_smul_one_sub hF.neg (b := b) (by simpa using hb))
    rwa [sub_add_sub_cancel, sub_neg_eq_add] at h
  refine (norm_trace_adjugate_mul_le hA hF hm hp).trans ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (trace_adjugate_mul_le_det_add hA hH) (div_nonneg hb0 ha.le)

/-- The integral of `f (maDensity u - maDensity v)` through the determinants of the Hessians. -/
private lemma integral_mul_maDensity_sub {f u v : Cn n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ∫ z, f z * (maDensity u z - maDensity v z) = n.factorial / Real.pi ^ n *
      (∫ z, (f z : ℂ) * ((complexHessian u z).det - (complexHessian v z).det)).re := by
  set F : Cn n → ℂ := fun z ↦
    (f z : ℂ) * ((complexHessian u z).det - (complexHessian v z).det) with hF
  have hFi : Integrable F := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (Complex.continuous_ofReal.comp hf.continuous).mul
        ((contDiff_det_complexHessian hu).continuous.sub
          (contDiff_det_complexHessian hv).continuous)
    · exact HasCompactSupport.intro hc.isCompact fun z hz ↦ by
        simp [hF, image_eq_zero_of_notMem_tsupport hz]
  have e := integral_re hFi
  simp only [RCLike.re_eq_complex_re] at e
  rw [← e, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [maDensity, hF, Complex.re_ofReal_mul, Complex.sub_re]
  ring

/-- The first variation at a plurisubharmonic `w` of growth `L`, in a direction `g` with `|g| ≤ δ`
on the support of `f`. Here `a` bounds the Hessian of `logWeight` from below on that support and `b`
bounds the Hessian of `f`. -/
private lemma norm_integral_mul_trace_adjugate_le {f g w : Cn n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hw : IsSmoothPsh w) {L : ℝ} (hL : 0 ≤ L) (hgw : HasLogGrowth L w) {a b δ : ℝ} (ha : 0 < a)
    (hb0 : 0 ≤ b) (hδ : 0 ≤ δ)
    (hℓ : ∀ z ∈ tsupport f,
      (complexHessian (logWeight : Cn n → ℝ) z - (a : ℂ) • 1).PosSemidef)
    (hb : ∀ z, ∑ i, ∑ j, ‖complexHessian f z i j‖ ≤ b) (hg : ∀ z ∈ tsupport f, |g z| ≤ δ) :
    ‖∫ z, ((g z : ℝ) : ℂ) * ((complexHessian w z).adjugate * complexHessian f z).trace‖ ≤
      δ * (b / a) * ((L + 1) ^ n / (n.factorial / Real.pi ^ n)) := by
  have hc0 : (0 : ℝ) < n.factorial / Real.pi ^ n := by positivity
  -- add `logWeight` to get a strictly positive Hessian
  set W : Cn n → ℝ := fun z ↦ 1 * w z + 1 * logWeight z with hW
  have hWs : IsSmoothPsh W := hw.combo isSmoothPsh_logWeight zero_le_one zero_le_one
  have hWg : HasLogGrowth (L + 1) W := by
    obtain ⟨Cw, hCw⟩ := hgw
    refine ⟨Cw, fun z ↦ ?_⟩
    simp only [hW]
    linear_combination hCw z
  obtain ⟨hWi, hWle⟩ := hWs.integral_maDensity_le (by positivity) hWg
  have hpt (z : Cn n) : ‖((g z : ℝ) : ℂ) *
      ((complexHessian w z).adjugate * complexHessian f z).trace‖ ≤
        δ * (b / a) / (n.factorial / Real.pi ^ n) * maDensity W z := by
    have hrhs : δ * (b / a) / (n.factorial / Real.pi ^ n) * maDensity W z =
        δ * (b / a * (complexHessian W z).det.re) := by
      rw [maDensity]
      field_simp
    rw [hrhs]
    have hdet : 0 ≤ (complexHessian W z).det.re := by
      simpa using (Complex.le_def.1 (hWs.posSemidef z).det_nonneg).1
    by_cases hz : z ∈ tsupport f
    swap
    · rw [complexHessian_eq_zero_of_notMem_tsupport hz]
      simp only [mul_zero, Matrix.trace_zero, norm_zero]
      positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (hg z hz) ?_ (norm_nonneg _) hδ
    have h2 {g : Cn n → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiffAt ℝ 2 g z :=
      (contDiff_infty.1 hg 2).contDiffAt
    have hsplit : complexHessian W z =
        complexHessian w z + complexHessian (logWeight : Cn n → ℝ) z := by
      have e : W = fun z ↦ w z + logWeight z := by
        funext z
        simp only [hW, one_mul]
      rw [e, complexHessian_add (h2 hw.contDiff) (h2 isSmoothPsh_logWeight.contDiff)]
    rw [hsplit]
    exact norm_trace_adjugate_mul_le_det_add (hw.posSemidef z)
      (isHermitian_complexHessian (h2 hf)) (isSmoothPsh_logWeight.posSemidef z) ha
      (hℓ z hz) (hb z)
  refine (norm_integral_le_of_norm_le (hWi.const_mul _) (Eventually.of_forall hpt)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hWle
    (div_nonneg (mul_nonneg hδ (div_nonneg hb0 ha.le)) hc0.le)).trans_eq ?_
  ring

/-- **Weak continuity** of the Monge–Ampère density: `|∫ f (maDensity u - maDensity v)| ≤ C δ` for
smooth plurisubharmonic `u`, `v` of growth at most `L` with `|u - v| ≤ δ` on the support of `f`. The
constant depends only on the smooth function `f` of compact support, on `L` and on `n`. -/
theorem exists_abs_integral_maDensity_sub_le {f : Cn n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : Cn n → ℝ, IsSmoothPsh u → HasLogGrowth L u → IsSmoothPsh v →
      HasLogGrowth L v → ∀ δ : ℝ, 0 ≤ δ → (∀ z ∈ tsupport f, |u z - v z| ≤ δ) →
        |∫ z, f z * (maDensity u z - maDensity v z)| ≤ C * δ := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Cn n)
  obtain ⟨a, ha, hℓ⟩ := exists_smul_one_le_complexHessian_logWeight (n := n) R
  have hHf (i j : Fin n) : Continuous fun z ↦ complexHessian f z i j :=
    (contDiff_complexHessian_apply hf i j).continuous
  have hHc : HasCompactSupport fun z ↦ ∑ i, ∑ j, ‖complexHessian f z i j‖ :=
    HasCompactSupport.intro hc.isCompact fun z hz ↦ by
      simp [complexHessian_eq_zero_of_notMem_tsupport hz]
  obtain ⟨b, hb⟩ := (show Continuous fun z ↦ ∑ i, ∑ j, ‖complexHessian f z i j‖ by
    fun_prop).bounded_above_of_compact_support hHc
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  have hc0 : (0 : ℝ) < n.factorial / Real.pi ^ n := by positivity
  refine ⟨b / a * (L + 1) ^ n, by positivity, fun u v hu hgu hv hgv δ hδ huv ↦ ?_⟩
  have hbound : ‖∫ z, (f z : ℂ) * ((complexHessian u z).det - (complexHessian v z).det)‖ ≤
      δ * (b / a) * ((L + 1) ^ n / (n.factorial / Real.pi ^ n)) := by
    rw [integral_mul_det_sub hu.contDiff hv.contDiff hf hc]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := δ * (b / a) * ((L + 1) ^ n / (n.factorial / Real.pi ^ n))) fun s hs ↦ ?_).trans
      (by simp)
    rw [uIoc_of_le zero_le_one] at hs
    -- the segment from `v` to `u`
    set ws : Cn n → ℝ := fun w ↦ v w + s * (u w - v w) with hws
    have hwss : IsSmoothPsh ws := by
      have h := hu.combo hv hs.1.le (sub_nonneg.2 hs.2)
      have e : ws = fun z ↦ s * u z + (1 - s) * v z := by
        funext z
        simp only [hws]
        ring
      rwa [e]
    have hwsg : HasLogGrowth L ws := by
      obtain ⟨Cu, hCu⟩ := hgu
      obtain ⟨Cv, hCv⟩ := hgv
      refine ⟨s * Cu + (1 - s) * Cv, fun z ↦ ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (hCu z) hs.1.le
      have h2 := mul_le_mul_of_nonneg_left (hCv z) (sub_nonneg.2 hs.2)
      simp only [hws]
      linear_combination h1 + h2
    exact norm_integral_mul_trace_adjugate_le (g := fun z ↦ u z - v z) hf hwss hL hwsg ha hb0 hδ
      (fun z hz ↦ hℓ z (by simpa using hR hz))
      (fun z ↦ (Real.le_norm_self _).trans (hb z)) huv
  rw [integral_mul_maDensity_sub hf hc hu.contDiff hv.contDiff, abs_mul, abs_of_pos hc0]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hbound) hc0.le).trans_eq ?_
  field_simp

end AnalysisToolkit.Pluripotential
