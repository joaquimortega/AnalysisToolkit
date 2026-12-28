/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Pluripotential.WeakContinuity
import AnalysisToolkit.Pluripotential.Envelope

/-!
# Localization of the weak continuity of the Monge–Ampère density

Let `u_j`, `v_j` be smooth plurisubharmonic functions on an open set `W` of `ℂⁿ` which converge
locally uniformly on `W` to the same function `V`. Then `∫ f (D u_j - D v_j) → 0` for every
continuous `f` with compact support in `W`, where `D` is the Monge–Ampère density
(`tendsto_integral_maDensity_sub`). The proof has three steps.

* Gluing on a ball (`exists_isSmoothPsh_eqOn_closedBall`): a bounded smooth plurisubharmonic
  function near a closed ball agrees on a smaller ball with a smooth plurisubharmonic function on
  `ℂⁿ` of logarithmic growth, namely a regularized maximum with a multiple of the logarithmic
  weight of the centre. The growth depends only on the two radii and on the bound.
* For functions on `ℂⁿ` of growth at most `L`, the integral of a continuous function with compact
  support against the density is continuous for the uniform distance on the support
  (`exists_forall_abs_integral_maDensity_sub_le_of_continuous`): approximate the test function by a
  smooth one.
* A partition of unity reduces the general case to a ball.

**Provenance.** `Pluripotential/Localization.lean` of MR4348905 (same author, Apache-2.0). The
continuity of the limit is not a hypothesis, the growth in `exists_isSmoothPsh_eqOn_closedBall` is
uniform in the centre and in the open set, the name
`exists_forall_abs_integral_maDensity_sub_le_of_continuous` had no `_of_continuous`, the step for a
ball is private, and the lemmas on `IsSmoothPshOn` are new.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace AnalysisToolkit.Pluripotential

variable {n : ℕ}

/-- The logarithmic weight of a translate exceeds that of the point by at most a constant. -/
theorem logWeight_sub_le (z a : Cn n) :
    logWeight (z - a) ≤ logWeight z + Real.log (2 + 2 * ‖a‖ ^ 2) := by
  rw [logWeight, logWeight, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have h1 := norm_sub_le z a
  have h2 : ‖z - a‖ ^ 2 ≤ (‖z‖ + ‖a‖) ^ 2 := by gcongr
  nlinarith [sq_nonneg (‖z‖ - ‖a‖), mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖a‖)]

/-- `u` is smooth and plurisubharmonic on the open set `W`. -/
@[expose] def IsSmoothPshOn (u : Cn n → ℝ) (W : Set (Cn n)) : Prop :=
  ContDiffOn ℝ ∞ u W ∧ ∀ z ∈ W, (complexHessian u z).PosSemidef

/-- On the whole space, `IsSmoothPshOn` is `IsSmoothPsh`. -/
@[simp]
theorem isSmoothPshOn_univ {u : Cn n → ℝ} : IsSmoothPshOn u univ ↔ IsSmoothPsh u :=
  ⟨fun h ↦ ⟨contDiffOn_univ.1 h.1, fun z ↦ h.2 z (mem_univ z)⟩,
    fun h ↦ ⟨h.contDiff.contDiffOn, fun z _ ↦ h.posSemidef z⟩⟩

/-- A smooth plurisubharmonic function on `ℂⁿ` is smooth plurisubharmonic on every set. -/
theorem IsSmoothPsh.isSmoothPshOn {u : Cn n → ℝ} (hu : IsSmoothPsh u) (W : Set (Cn n)) :
    IsSmoothPshOn u W :=
  ⟨hu.contDiff.contDiffOn, fun z _ ↦ hu.posSemidef z⟩

/-- A smooth plurisubharmonic function on `W` is smooth plurisubharmonic on every subset of `W`. -/
theorem IsSmoothPshOn.mono {u : Cn n → ℝ} {W W' : Set (Cn n)} (hu : IsSmoothPshOn u W)
    (h : W' ⊆ W) : IsSmoothPshOn u W' :=
  ⟨hu.1.mono h, fun z hz ↦ hu.2 z (h hz)⟩

/-- Gluing on a ball: if `w` is smooth plurisubharmonic on an open set which contains the closed
ball of radius `R`, `v` is smooth plurisubharmonic and `w - v < -1` on the sphere, then the
regularized maximum of `v` and `w` in the ball and `v` outside is smooth plurisubharmonic. -/
private lemma isSmoothPsh_ite_regularizedMax {W : Set (Cn n)} (hW : IsOpen W) {a : Cn n} {R : ℝ}
    (hb : closedBall a R ⊆ W) {v w : Cn n → ℝ} (hv : IsSmoothPsh v) (hw : IsSmoothPshOn w W)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h0 : ∀ s, 0 ≤ deriv θ s) (h1 : ∀ s, deriv θ s ≤ 1)
    (h2 : ∀ s, 0 ≤ deriv (deriv θ) s) (hl : ∀ s ≤ -1, θ s = 0)
    (hsphere : ∀ z, ‖z - a‖ = R → w z - v z < -1) :
    IsSmoothPsh fun z ↦ if ‖z - a‖ < R then v z + θ (w z - v z) else v z := by
  set f : Cn n → ℝ := fun z ↦ v z + θ (w z - v z) with hf
  set g : Cn n → ℝ := fun z ↦ if ‖z - a‖ < R then f z else v z with hg
  have hmem (z : Cn n) (hz : ‖z - a‖ ≤ R) : z ∈ W :=
    hb (by rwa [mem_closedBall, dist_eq_norm])
  have hwz (z : Cn n) (hz : ‖z - a‖ ≤ R) : ContDiffAt ℝ ∞ w z :=
    hw.1.contDiffAt (hW.mem_nhds (hmem z hz))
  have hcn : Continuous fun z : Cn n ↦ ‖z - a‖ := by fun_prop
  have hloc (z : Cn n) : (‖z - a‖ < R ∧ g =ᶠ[𝓝 z] f) ∨ g =ᶠ[𝓝 z] v := by
    rcases lt_trichotomy ‖z - a‖ R with h | h | h
    · refine Or.inl ⟨h, ?_⟩
      filter_upwards [(isOpen_lt hcn continuous_const).mem_nhds h] with y hy
      exact ite_eq_left hy
    · right
      have hc : ContinuousAt (fun y ↦ w y - v y) z :=
        (hwz z h.le).continuousAt.sub hv.contDiff.continuous.continuousAt
      filter_upwards [hc.eventually_lt_const (hsphere z h)] with y hy
      simp only [hg, hf, hl _ (le_of_lt hy), add_zero, ite_self]
    · right
      filter_upwards [(isOpen_lt continuous_const hcn).mem_nhds h] with y hy
      exact ite_eq_right (not_lt.2 (le_of_lt hy))
  refine ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_, fun z ↦ ?_⟩
  · rcases hloc z with ⟨hz, h⟩ | h
    · have h3 := hv.contDiff.contDiffAt (x := z)
      have h4 : ContDiffAt ℝ ∞ f z := h3.add (hθ.contDiffAt.comp z ((hwz z hz.le).sub h3))
      exact h4.congr_of_eventuallyEq h
    · exact hv.contDiff.contDiffAt.congr_of_eventuallyEq h
  · rcases hloc z with ⟨hz, h⟩ | h
    · rw [complexHessian_congr h]
      exact posSemidef_complexHessian_regularizedMax
        (hv.contDiff.contDiffAt.of_le (by norm_cast)) ((hwz z hz.le).of_le (by norm_cast))
        (hv.posSemidef z) (hw.2 z (hmem z hz.le)) hθ h0 h1 h2
    · rw [complexHessian_congr h]
      exact hv.posSemidef z

/-- A multiple of the translated `logWeight`, shifted so that it is below `-M - 1` on the ball of
radius `r` and above `M + 2` outside the ball of radius `R`. -/
private lemma exists_shifted_logWeight {r R M : ℝ} (hr : 0 < r) (hrR : r < R) (hM : 0 ≤ M) :
    ∃ L A : ℝ, 0 ≤ L ∧ ∀ a : Cn n, IsSmoothPsh (fun z ↦ L * logWeight (z - a) + -A) ∧
      (∀ z, ‖z - a‖ ≤ r → L * logWeight (z - a) + -A ≤ -M - 1) ∧
      ∀ z, R ≤ ‖z - a‖ → M + 2 ≤ L * logWeight (z - a) + -A := by
  set γ : ℝ := Real.log (1 + R ^ 2) - Real.log (1 + r ^ 2) with hγ
  have hγ0 : 0 < γ := sub_pos.2 (Real.log_lt_log (by positivity) (by gcongr))
  set L : ℝ := (2 * M + 3) / γ
  have hL : 0 < L := by positivity
  have hLγ : L * γ = 2 * M + 3 := div_mul_cancel₀ _ hγ0.ne'
  set A : ℝ := L * Real.log (1 + r ^ 2) + M + 1 with hA
  refine ⟨L, A, hL.le, fun a ↦ ⟨?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩
  · have h := (isSmoothPsh_logWeight.combo (isSmoothPsh_logWeight (n := n)) hL.le
      le_rfl).comp_sub a |>.add_const (-A)
    simpa using h
  · have h2 : logWeight (z - a) ≤ Real.log (1 + r ^ 2) :=
      Real.log_le_log (by positivity) (by gcongr)
    have h3 := mul_le_mul_of_nonneg_left h2 hL.le
    simp only [hA]
    linarith
  · have hR : 0 < R := hr.trans hrR
    have h2 : Real.log (1 + R ^ 2) ≤ logWeight (z - a) :=
      Real.log_le_log (by positivity) (by gcongr)
    have h3 := mul_le_mul_of_nonneg_left h2 hL.le
    have : L * Real.log (1 + R ^ 2) = L * γ + L * Real.log (1 + r ^ 2) := by rw [hγ]; ring
    simp only [hA]
    linarith

/-- A continuous function which equals a translated multiple of `logWeight` plus a constant outside
a ball has logarithmic growth. -/
private lemma exists_hasLogGrowth_of_eq_off_translated {g : Cn n → ℝ} (hg : Continuous g)
    {a : Cn n} {L A R : ℝ} (hL : 0 ≤ L)
    (hout : ∀ z, R ≤ ‖z - a‖ → g z = L * logWeight (z - a) + -A) : HasLogGrowth L g := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C (L * Real.log (2 + 2 * ‖a‖ ^ 2) - A), fun z ↦ ?_⟩
  rcases le_total ‖z - a‖ R with hz | hz
  · have h3 := (Real.le_norm_self _).trans (hC z (by rwa [mem_closedBall, dist_eq_norm]))
    have h4 := mul_nonneg hL (logWeight_nonneg z)
    linarith [le_max_left C (L * Real.log (2 + 2 * ‖a‖ ^ 2) - A)]
  · rw [hout z hz]
    have h3 := mul_le_mul_of_nonneg_left (logWeight_sub_le z a) hL
    linarith [le_max_right C (L * Real.log (2 + 2 * ‖a‖ ^ 2) - A)]

/-- A smooth plurisubharmonic function `w` on an open set `W` which contains a closed ball of
radius `R`, with `|w| ≤ M` there, agrees on the smaller ball of radius `r` with a smooth
plurisubharmonic function on `ℂⁿ` of logarithmic growth, which is at least `w` in the large ball
and at least `M` outside. The growth `L` depends only on `r`, `R`, `M`. -/
theorem exists_isSmoothPsh_eqOn_closedBall {r R : ℝ} (hr : 0 < r) (hrR : r < R) (M : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (a : Cn n) (W : Set (Cn n)), IsOpen W → closedBall a R ⊆ W →
      ∀ w : Cn n → ℝ, IsSmoothPshOn w W → (∀ z ∈ closedBall a R, |w z| ≤ M) →
        ∃ g : Cn n → ℝ, IsSmoothPsh g ∧ HasLogGrowth L g ∧ (∀ z ∈ closedBall a r, g z = w z) ∧
        (∀ z ∈ closedBall a R, w z ≤ g z) ∧ ∀ z ∉ closedBall a R, M ≤ g z := by
  obtain ⟨θ, hθ, h0, h1', h2', hl, hr', hmax⟩ := exists_smooth_convex_pos_part
  set M₁ : ℝ := |M|
  have : 0 ≤ M₁ := abs_nonneg M
  have hMM : M ≤ M₁ := le_abs_self M
  obtain ⟨L, A, hL, hweight⟩ := exists_shifted_logWeight (n := n) hr hrR this
  refine ⟨L, hL, fun a W hW hb w hw hwM ↦ ?_⟩
  obtain ⟨hvs, hvin, hvout⟩ := hweight a
  set v : Cn n → ℝ := fun z ↦ L * logWeight (z - a) + -A
  have hmem (z : Cn n) (ρ : ℝ) : z ∈ closedBall a ρ ↔ ‖z - a‖ ≤ ρ := by
    rw [mem_closedBall, dist_eq_norm]
  have hwb (z : Cn n) (hz : ‖z - a‖ ≤ R) : -M₁ ≤ w z ∧ w z ≤ M₁ :=
    abs_le.1 ((hwM z ((hmem z R).2 hz)).trans hMM)
  set f : Cn n → ℝ := fun z ↦ v z + θ (w z - v z) with hf
  set g : Cn n → ℝ := fun z ↦ if ‖z - a‖ < R then f z else v z with hg
  have hgs : IsSmoothPsh g :=
    isSmoothPsh_ite_regularizedMax hW hb hvs hw hθ h0 h1' h2' hl fun z hz ↦ by
      linarith [hvout z hz.ge, (hwb z hz.le).2]
  have hout (z : Cn n) (hz : R ≤ ‖z - a‖) : g z = v z := ite_eq_right (not_lt.2 hz)
  refine ⟨g, hgs, ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact exists_hasLogGrowth_of_eq_off_translated hgs.contDiff.continuous hL hout
  · have hz' := (hmem z r).1 hz
    have := hvin z hz'
    have h3 := (hwb z (hz'.trans hrR.le)).1
    simp only [hg, ite_eq_left (hz'.trans_lt hrR), hf, hr' (w z - v z) (by linarith)]
    ring
  · rcases ((hmem z R).1 hz).lt_or_eq with h | h
    · have := (le_max_left _ _).trans (hmax (w z - v z))
      simp only [hg, ite_eq_left h, hf]
      linarith
    · rw [hout z h.ge]
      linarith [hvout z h.ge, (hwb z h.le).2]
  · have hz' : R < ‖z - a‖ := not_le.1 fun h ↦ hz ((hmem z R).2 h)
    rw [hout z hz'.le]
    linarith [hvout z hz'.le]

/-- A continuous function with compact support times the density of a smooth plurisubharmonic
function is integrable. -/
private lemma integrable_mul_maDensity {f u : Cn n → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hu : IsSmoothPsh u) : Integrable fun z ↦ f z * maDensity u z :=
  (hf.mul (continuous_maDensity hu.contDiff)).integrable_of_hasCompactSupport hfc.mul_right

/-- Weak continuity of the Monge–Ampère density for a continuous test function `f` of compact
support: for every `ε > 0` there is `δ > 0` with `|∫ f maDensity u - ∫ f maDensity v| ≤ ε` for all
smooth plurisubharmonic `u`, `v` of growth at most `L` with `|u - v| ≤ δ` on the support of `f`. For
smooth `f` there is a Lipschitz bound: `exists_abs_integral_maDensity_sub_le`. -/
theorem exists_forall_abs_integral_maDensity_sub_le_of_continuous {f : Cn n → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) {L : ℝ} (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ u v : Cn n → ℝ, IsSmoothPsh u → HasLogGrowth L u → IsSmoothPsh v →
      HasLogGrowth L v → (∀ z ∈ tsupport f, |u z - v z| ≤ δ) →
        |(∫ z, f z * maDensity u z) - ∫ z, f z * maDensity v z| ≤ ε := by
  set η : ℝ := ε / (4 * (L ^ n + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηL : η * L ^ n ≤ ε / 4 := by
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨g, hg, hgf, hgs⟩ := hf.exists_contDiff_approx ⊤ (ε := fun _ ↦ η) continuous_const
    fun _ ↦ hη0
  have hgc : HasCompactSupport g := hfc.mono hgs
  obtain ⟨C, hC, H⟩ := exists_abs_integral_maDensity_sub_le hg hgc hL
  refine ⟨ε / (2 * (C + 1)), by positivity, fun u v hu hgu hv hgv huv ↦ ?_⟩
  have h1 := H u v hu hgu hv hgv (ε / (2 * (C + 1))) (by positivity)
    fun z hz ↦ huv z (closure_mono hgs hz)
  simp only [mul_sub] at h1
  rw [integral_sub (integrable_mul_maDensity hg.continuous hgc hu)
    (integrable_mul_maDensity hg.continuous hgc hv)] at h1
  have h2 : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have key (w : Cn n → ℝ) (hw : IsSmoothPsh w) (hgw : HasLogGrowth L w) :
      |(∫ z, f z * maDensity w z) - ∫ z, g z * maDensity w z| ≤ ε / 4 := by
    obtain ⟨hi, hle⟩ := hw.integral_maDensity_le hL hgw
    rw [← integral_sub (integrable_mul_maDensity hf hfc hw)
      (integrable_mul_maDensity hg.continuous hgc hw), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.const_mul η) (Eventually.of_forall fun z ↦ ?_)).trans ?_
    · rw [← sub_mul, norm_mul, Real.norm_of_nonneg (hw.maDensity_nonneg z), ← dist_eq_norm,
        dist_comm]
      exact mul_le_mul_of_nonneg_right (hgf z).le (hw.maDensity_nonneg z)
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hle hη0.le).trans hηL
  have h3 := abs_le.1 (key u hu hgu)
  have h4 := abs_le.1 (key v hv hgv)
  have h5 := abs_le.1 (h1.trans h2)
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

/-- A function close to `V` on the large ball is replaced by a global one without changing the
integrand `f maDensity`. -/
private lemma exists_glued_same_integrand {W : Set (Cn n)} {a : Cn n} {r R L M₀ : ℝ}
    {V w f : Cn n → ℝ}
    (H : ∀ w : Cn n → ℝ, IsSmoothPshOn w W → (∀ z ∈ closedBall a R, |w z| ≤ M₀ + 1) →
      ∃ g : Cn n → ℝ, IsSmoothPsh g ∧ HasLogGrowth L g ∧ (∀ z ∈ closedBall a r, g z = w z) ∧
        (∀ z ∈ closedBall a R, w z ≤ g z) ∧ ∀ z ∉ closedBall a R, M₀ + 1 ≤ g z)
    (hM₀ : ∀ z ∈ closedBall a R, ‖V z‖ ≤ M₀) (hfs : tsupport f ⊆ ball a r)
    (hw : IsSmoothPshOn w W) (hwV : ∀ z ∈ closedBall a R, dist (V z) (w z) < 1) :
    ∃ g, IsSmoothPsh g ∧ HasLogGrowth L g ∧ (∀ z ∈ tsupport f, g z = w z) ∧
      (fun z ↦ f z * maDensity w z) = fun z ↦ f z * maDensity g z := by
  obtain ⟨g, hg, hgL, hgw, -, -⟩ := H w hw fun z hz ↦ by
    have h1 := hwV z hz
    have h2 := hM₀ z hz
    rw [Real.dist_eq, abs_lt] at h1
    rw [Real.norm_eq_abs, abs_le] at h2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨g, hg, hgL, fun z hz ↦ hgw z (ball_subset_closedBall (hfs hz)), funext fun z ↦ ?_⟩
  by_cases hz : z ∈ tsupport f
  · have he : w =ᶠ[𝓝 z] g := by
      filter_upwards [isOpen_ball.mem_nhds (hfs hz)] with y hy
      exact (hgw y (ball_subset_closedBall hy)).symm
    rw [maDensity, maDensity, complexHessian_congr he]
  · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]

/-- The difference of the integrals against the densities of two sequences which converge locally
uniformly to the same limit tends to `0`, for test functions supported in a ball. -/
private theorem tendsto_integral_maDensity_sub_of_ball {W : Set (Cn n)} (hW : IsOpen W) {a : Cn n}
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hb : closedBall a R ⊆ W) {V : Cn n → ℝ}
    {u v : ℕ → Cn n → ℝ} (hu : ∀ j, IsSmoothPshOn (u j) W)
    (hv : ∀ j, IsSmoothPshOn (v j) W) (huV : TendstoLocallyUniformlyOn u V atTop W)
    (hvV : TendstoLocallyUniformlyOn v V atTop W) {f : Cn n → ℝ} (hf : Continuous f)
    (hfs : tsupport f ⊆ ball a r) :
    (∀ᶠ j in atTop, Integrable (fun z ↦ f z * maDensity (u j) z) ∧
      Integrable fun z ↦ f z * maDensity (v j) z) ∧
    Tendsto (fun j ↦ (∫ z, f z * maDensity (u j) z) - ∫ z, f z * maDensity (v j) z) atTop
      (𝓝 0) := by
  have hV : ContinuousOn V W :=
    huV.continuousOn (Eventually.of_forall fun j ↦ (hu j).1.continuousOn).frequently
  have hBc : IsCompact (closedBall a R) := isCompact_closedBall a R
  have hfc : HasCompactSupport f :=
    (isCompact_closedBall a r).of_isClosed_subset (isClosed_tsupport f)
      (hfs.trans ball_subset_closedBall)
  obtain ⟨M₀, hM₀⟩ := hBc.exists_bound_of_continuousOn (hV.mono hb)
  obtain ⟨L, hL, H⟩ := exists_isSmoothPsh_eqOn_closedBall (n := n) hr hrR (M₀ + 1)
  have hsub : ball a r ⊆ closedBall a R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hrR.le)
  -- the glued functions have the same integrals
  have hrep := fun (w : Cn n → ℝ) (hw : IsSmoothPshOn w W)
      (hwV : ∀ z ∈ closedBall a R, dist (V z) (w z) < 1) ↦
    exists_glued_same_integrand (H a W hW hb) hM₀ hfs hw hwV
  have hU (w : ℕ → Cn n → ℝ) (hw : TendstoLocallyUniformlyOn w V atTop W) :
      TendstoUniformlyOn w V atTop (closedBall a R) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hBc).1 (hw.mono hb)
  have hu1 := Metric.tendstoUniformlyOn_iff.1 (hU u huV)
  have hv1 := Metric.tendstoUniformlyOn_iff.1 (hU v hvV)
  refine ⟨?_, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  · filter_upwards [hu1 1 one_pos, hv1 1 one_pos] with j h1 h2
    obtain ⟨g, hg, -, -, hgi⟩ := hrep _ (hu j) h1
    obtain ⟨g', hg', -, -, hgi'⟩ := hrep _ (hv j) h2
    rw [hgi, hgi']
    exact ⟨integrable_mul_maDensity hf hfc hg, integrable_mul_maDensity hf hfc hg'⟩
  · obtain ⟨δ, hδ, HH⟩ := exists_forall_abs_integral_maDensity_sub_le_of_continuous hf hfc hL
      (half_pos hε)
    filter_upwards [hu1 1 one_pos, hv1 1 one_pos, hu1 _ (half_pos hδ), hv1 _ (half_pos hδ)]
      with j h1 h2 h3 h4
    obtain ⟨g, hg, hgL, hgu, hgi⟩ := hrep _ (hu j) h1
    obtain ⟨g', hg', hgL', hgv, hgi'⟩ := hrep _ (hv j) h2
    rw [hgi, hgi', dist_zero_right, Real.norm_eq_abs]
    refine (HH g g' hg hgL hg' hgL' fun z hz ↦ ?_).trans_lt (half_lt_self hε)
    have h5 := h3 z (hsub (hfs hz))
    have h6 := h4 z (hsub (hfs hz))
    rw [hgu z hz, hgv z hz]
    rw [Real.dist_eq, abs_lt] at h5 h6
    rw [abs_le]
    constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]

/-- `∫ f maDensity (u_j) - ∫ f maDensity (v_j) → 0` if `u_j`, `v_j` are smooth plurisubharmonic
functions on the open set `W` which converge locally uniformly on `W` to the same function, and `f`
is continuous with compact support in `W`. -/
theorem tendsto_integral_maDensity_sub {W : Set (Cn n)} (hW : IsOpen W) {V : Cn n → ℝ}
    {u v : ℕ → Cn n → ℝ} (hu : ∀ j, IsSmoothPshOn (u j) W)
    (hv : ∀ j, IsSmoothPshOn (v j) W) (huV : TendstoLocallyUniformlyOn u V atTop W)
    (hvV : TendstoLocallyUniformlyOn v V atTop W) {f : Cn n → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfW : tsupport f ⊆ W) :
    Tendsto (fun j ↦ (∫ z, f z * maDensity (u j) z) - ∫ z, f z * maDensity (v j) z) atTop
      (𝓝 0) := by
  have hR (a : tsupport f) : ∃ R > 0, closedBall (a : Cn n) R ⊆ W :=
    nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds (hfW a.property))
  choose R hR0 hRW using hR
  obtain ⟨t, ht⟩ := hfc.isCompact.elim_finite_subcover
    (fun a : tsupport f ↦ ball (a : Cn n) (R a / 2)) (fun _ ↦ isOpen_ball)
    fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (half_pos (hR0 _))⟩
  let l : Fin t.card → tsupport f := fun m ↦ t.equivFin.symm m
  have hK : tsupport f ⊆ ⋃ m, ball (l m : Cn n) (R (l m) / 2) := fun y hy ↦ by
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
    have hj : l (t.equivFin ⟨i, hi⟩) = i := by simp [l]
    exact mem_iUnion.2 ⟨t.equivFin ⟨i, hi⟩, by rw [hj]; exact hyi⟩
  obtain ⟨ψ, hψe, hψ1, -, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (fun m ↦ isOpen_ball) hfc.isCompact hK
  have hfψ (z : Cn n) : f z = ∑ m, ψ m z * f z := by
    by_cases hz : z ∈ tsupport f
    · simpa [← Finset.sum_mul] using congrArg (· * f z) (hψ1 hz).symm
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have H (m : Fin t.card) := tendsto_integral_maDensity_sub_of_ball hW (half_pos (hR0 (l m)))
    (half_lt_self (hR0 (l m))) (hRW (l m)) hu hv huV hvV (f := fun z ↦ ψ m z * f z)
    ((ψ m).continuous.mul hf) (tsupport_mul_subset_left.trans (hψe m))
  have hsum := tendsto_finsetSum Finset.univ fun m _ ↦ (H m).2
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_all.2 fun m ↦ (H m).1] with j hj
  have hsplit (w : Cn n → ℝ) (hw : ∀ m, Integrable fun z ↦ ψ m z * f z * maDensity w z) :
      ∫ z, f z * maDensity w z = ∑ m, ∫ z, ψ m z * f z * maDensity w z := by
    rw [← integral_finsetSum _ fun m _ ↦ hw m]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    beta_reduce
    rw [← Finset.sum_mul, ← hfψ z]
  rw [hsplit _ fun m ↦ (hj m).1, hsplit _ fun m ↦ (hj m).2, Finset.sum_sub_distrib]

end AnalysisToolkit.Pluripotential
