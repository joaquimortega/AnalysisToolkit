/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Spectral.ApproxHeatKernel
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic

/-!
# The mean value inequality for subsolutions of the heat equation

On a compact Riemannian manifold without boundary, a nonnegative subsolution of
`∂_t w - Δ w ≤ K w` satisfies `w(T, y) ≤ C T^{-m/2} ∫ w(T/2) + C √T sup w` for small `T`. The proof
differentiates `t ↦ ∫ w(t) g(y, T - t)` for an approximate heat kernel `g`.

## Main results

* `IsApproxHeatKernel.hasDerivAt_integral_mul`, `IsApproxHeatKernel.tendsto_integral_mul`: the
  function `t ↦ ∫ w(t) g(y, T - t)`; also used for the Weyl law.
* `exists_le_of_heat_subsolution`: the mean value inequality.

**Provenance.** First part of `BeurlingLandau/Manifold/MeanValue.lean` of MR2956935 (same author,
Apache-2.0); three lemmas of `IsApproxHeatKernel` renamed, long proof divided.
-/

public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace AnalysisToolkit.Spectral

open RiemannianManifold

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- Green's formula for `∫ (Δv + K v) g - v g'`, with `g'` compared to `Δg`. -/
theorem integral_laplaceBeltrami_add_mul_sub (K : ℝ) {v g g' : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) 2 v) (hg : ContMDiff I 𝓘(ℝ) 2 g) (hg' : Continuous g') :
    ∫ x, ((laplaceBeltrami I v x + K * v x) * g x - v x * g' x) ∂riemannianVolume I M =
      K * (∫ x, v x * g x ∂riemannianVolume I M) -
        ∫ x, v x * (g' x - laplaceBeltrami I g x) ∂riemannianVolume I M := by
  have hi : ∀ u : M → ℝ, Continuous u → Integrable u (riemannianVolume I M) := fun u hu ↦
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvc : Continuous v := hv.continuous
  have hgc : Continuous g := hg.continuous
  have hΔg : Continuous (laplaceBeltrami I g) := continuous_laplaceBeltrami hg
  have hΔv : Continuous (laplaceBeltrami I v) := continuous_laplaceBeltrami hv
  have green : ∫ x, v x * laplaceBeltrami I g x ∂riemannianVolume I M =
      ∫ x, laplaceBeltrami I v x * g x ∂riemannianVolume I M :=
    integral_mul_laplaceBeltrami_right_eq_left hv (HasCompactSupport.of_compactSpace _) hg
  have j1 : Integrable (fun x ↦ laplaceBeltrami I v x * g x) (riemannianVolume I M) :=
    hi _ (hΔv.mul hgc)
  have j2 : Integrable (fun x ↦ v x * laplaceBeltrami I g x) (riemannianVolume I M) :=
    hi _ (hvc.mul hΔg)
  have j3 : Integrable (fun x ↦ v x * g x) (riemannianVolume I M) := hi _ (hvc.mul hgc)
  have j4 : Integrable (fun x ↦ v x * (g' x - laplaceBeltrami I g x)) (riemannianVolume I M) :=
    hi _ (hvc.mul (hg'.sub hΔg))
  have : ∀ x, (laplaceBeltrami I v x + K * v x) * g x - v x * g' x =
      (laplaceBeltrami I v x * g x - v x * laplaceBeltrami I g x) +
        (K * (v x * g x) - v x * (g' x - laplaceBeltrami I g x)) := fun x ↦ by ring
  simp only [this]
  have k1 : Integrable (fun x ↦ laplaceBeltrami I v x * g x - v x * laplaceBeltrami I g x)
      (riemannianVolume I M) := j1.sub j2
  have k2 : Integrable (fun x ↦ K * (v x * g x) - v x * (g' x - laplaceBeltrami I g x))
      (riemannianVolume I M) := (j3.const_mul K).sub j4
  rw [integral_add k1 k2, integral_sub j1 j2, integral_sub (j3.const_mul K) j4, integral_const_mul,
    green, sub_self, zero_add]

namespace IsApproxHeatKernel

variable {C s₀ : ℝ} {g g' : M → ℝ → M → ℝ}

omit [T2Space M] in
/-- An approximate heat kernel is continuous in space at each time. -/
theorem continuous (hg : IsApproxHeatKernel I C s₀ g g') (y : M) {s : ℝ} (hs : 0 < s)
    (hs' : s < s₀) :
    Continuous (g y s) :=
  (hg.contMDiff y s hs hs').continuous

omit [T2Space M] in
/-- The time derivative of an approximate heat kernel is continuous in space at each time. -/
theorem continuous_deriv (hg : IsApproxHeatKernel I C s₀ g g') (y : M) {s : ℝ} (hs : 0 < s)
    (hs' : s < s₀) :
    Continuous (g' y s) :=
  (hg.continuousOn' y).comp_continuous (f := fun x ↦ (s, x)) (by fun_prop)
    fun _ ↦ ⟨⟨hs, hs'⟩, trivial⟩

omit [T2Space M] in
/-- Differentiation of `t ↦ ∫ w(t) g(y, T - t)` under the integral. -/
theorem hasDerivAt_integral_mul (hg : IsApproxHeatKernel I C s₀ g g') (y : M) {w w' : ℝ → M → ℝ}
    (hw : Continuous (fun p : ℝ × M ↦ w p.1 p.2)) (hw' : Continuous (fun p : ℝ × M ↦ w' p.1 p.2))
    (hd : ∀ t x, HasDerivAt (fun t ↦ w t x) (w' t x) t) {T t₀ : ℝ} (ht : t₀ < T)
    (ht' : T - t₀ < s₀) :
    HasDerivAt (fun t ↦ ∫ x, w t x * g y (T - t) x ∂riemannianVolume I M)
      (∫ x, (w' t₀ x * g y (T - t₀) x - w t₀ x * g' y (T - t₀) x) ∂riemannianVolume I M) t₀ := by
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < T - t₀ ∧ ε < s₀ - (T - t₀) := by
    have h1 : 0 < min (T - t₀) (s₀ - (T - t₀)) := lt_min (by linarith) (by linarith)
    refine ⟨_, half_pos h1, ?_, ?_⟩
    · linarith [min_le_left (T - t₀) (s₀ - (T - t₀))]
    · linarith [min_le_right (T - t₀) (s₀ - (T - t₀))]
  have hmem : ∀ t ∈ Metric.closedBall t₀ ε, 0 < T - t ∧ T - t < s₀ := by
    intro t h
    rw [Real.closedBall_eq_Icc] at h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  set F' : ℝ × M → ℝ := fun p ↦
    w' p.1 p.2 * g y (T - p.1) p.2 - w p.1 p.2 * g' y (T - p.1) p.2 with hF'
  have hcont : ContinuousOn F' (Metric.closedBall t₀ ε ×ˢ Set.univ) := by
    have hmap : Set.MapsTo (fun p : ℝ × M ↦ (T - p.1, p.2))
        (Metric.closedBall t₀ ε ×ˢ Set.univ) (Set.Ioo 0 s₀ ×ˢ Set.univ) :=
      fun p hp ↦ ⟨hmem _ hp.1, trivial⟩
    have hc : Continuous (fun p : ℝ × M ↦ (T - p.1, p.2)) := by fun_prop
    exact (hw'.continuousOn.mul ((hg.continuousOn y).comp hc.continuousOn hmap)).sub
      (hw.continuousOn.mul ((hg.continuousOn' y).comp hc.continuousOn hmap))
  refine hasDerivAt_integral_of_compactSpace (riemannianVolume I M)
    (F' := fun t x ↦ F' (t, x)) (Metric.closedBall_mem_nhds t₀ hε)
    (fun t h ↦ (hw.comp (f := fun x ↦ (t, x)) (by fun_prop)).mul
      (hg.continuous y (hmem t h).1 (hmem t h).2)) hcont fun t h x ↦ ?_
  have h1 := (hg.hasDerivAt y _ (hmem t h).1 (hmem t h).2 x).comp t
    ((hasDerivAt_id t).const_sub T)
  refine ((hd t x).mul h1).congr_deriv ?_
  simp only [hF', Function.comp_apply]
  ring

/-- `∫ w(t) g(y, T - t) → w(T, y)` as `t → T` from below. -/
theorem tendsto_integral_mul (hg : IsApproxHeatKernel I C s₀ g g') (y : M) {w : ℝ → M → ℝ}
    (hw : Continuous (fun p : ℝ × M ↦ w p.1 p.2)) (T : ℝ) :
    Tendsto (fun t ↦ ∫ x, w t x * g y (T - t) x ∂riemannianVolume I M) (𝓝[<] T)
      (𝓝 (w T y)) := by
  have hs : Tendsto (fun t ↦ T - t) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun t ↦ T - t) (𝓝 T) (𝓝 (T - T)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.2 ht
  have hwc : ∀ t, Continuous (w t) := fun t ↦ hw.comp (f := fun x ↦ (t, x)) (by fun_prop)
  have h1 : Tendsto (fun t ↦ ∫ x, w T x * g y (T - t) x ∂riemannianVolume I M) (𝓝[<] T)
      (𝓝 (w T y)) := (hg.tendsto y (w T) (hwc T)).comp hs
  have h2 : Tendsto (fun t ↦ (∫ x, w t x * g y (T - t) x ∂riemannianVolume I M) -
      ∫ x, w T x * g y (T - t) x ∂riemannianVolume I M) (𝓝[<] T) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hC := hg.C_pos
    let : UniformSpace M := uniformSpaceOfCompactR1
    have hu := Metric.tendstoUniformly_iff.1
      (Continuous.tendstoUniformly w (by exact hw) T) (ε / (2 * C)) (by positivity)
    have hlt : ∀ᶠ t in 𝓝[<] T, T - t < s₀ :=
      (hs.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hg.s₀_pos)
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds, hlt, self_mem_nhdsWithin] with t h h' ht
    have h0 : 0 < T - t := sub_pos.2 ht
    have hgc := hg.continuous y h0 h'
    have hi : ∀ v : M → ℝ, Continuous v → Integrable v (riemannianVolume I M) := fun v hv ↦
      hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [dist_zero_right, ← integral_sub (hi _ (by exact (hwc t).mul hgc))
      (hi _ (by exact (hwc T).mul hgc))]
    have h3 : ‖∫ x, (w t x * g y (T - t) x - w T x * g y (T - t) x) ∂riemannianVolume I M‖
        ≤ ∫ x, ε / (2 * C) * g y (T - t) x ∂riemannianVolume I M := by
      refine norm_integral_le_of_norm_le ((hi _ hgc).const_mul _)
        (Eventually.of_forall fun x ↦ ?_)
      have hx := h x
      rw [dist_comm, Real.dist_eq] at hx
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg y _ h0 h' x)]
      exact mul_le_mul_of_nonneg_right hx.le (hg.nonneg y _ h0 h' x)
    rw [integral_const_mul] at h3
    refine h3.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hg.integral_le y _ h0 h')
      (by positivity)) ?_)
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have h3 := h2.add h1
  rw [zero_add] at h3
  exact h3.congr fun t ↦ sub_add_cancel _ _

omit [T2Space M] in
/-- The error of an approximate heat kernel in the heat equation against a bounded
function is `O(s^{-1/2})`. -/
theorem abs_integral_mul_error_le_of_abs_le (hg : IsApproxHeatKernel I C s₀ g g') (y : M)
    {v : M → ℝ} {B : ℝ} (hB : ∀ x, |v x| ≤ B) {s : ℝ} (hs0 : 0 < s)
    (hs : s < s₀) :
    |∫ x, v x * (g' y s x - laplaceBeltrami I (g y s) x) ∂riemannianVolume I M| ≤
      B * (C * (√s)⁻¹) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y)
  have hg2 : ContMDiff I 𝓘(ℝ) 2 (g y s) := (hg.contMDiff y _ hs0 hs).of_le (by
    exact WithTop.coe_le_coe.2 le_top)
  set e : M → ℝ := fun x ↦ g' y s x - laplaceBeltrami I (g y s) x
  have hec : Continuous e := (hg.continuous_deriv y hs0 hs).sub (continuous_laplaceBeltrami hg2)
  change |∫ x, v x * e x ∂riemannianVolume I M| ≤ _ -- unfold `e`
  have h7 : ‖∫ x, v x * e x ∂riemannianVolume I M‖ ≤
      ∫ x, B * |e x| ∂riemannianVolume I M := by
    refine norm_integral_le_of_norm_le
      ((hec.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul B)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)
  rw [integral_const_mul] at h7
  refine h7.trans (mul_le_mul_of_nonneg_left ?_ hB0)
  refine (hg.integral_error y _ hs0 hs).trans_eq ?_
  rw [neg_div, Real.rpow_neg hs0.le, ← Real.sqrt_eq_rpow]

/-- For a nonnegative subsolution `v ≤ B`, the derivative of `t ↦ ∫ v g(y, T - t)` at `s = T - t` is
at most `C s^{-1/2}`. -/
private theorem integral_subsolution_le (hg : IsApproxHeatKernel I C s₀ g g') (y : M) (K : ℝ)
    {v v' : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hv' : Continuous v') (hv0 : ∀ x, 0 ≤ v x) {B : ℝ}
    (hB : ∀ x, v x ≤ B) (hsub : ∀ x, v' x - laplaceBeltrami I v x ≤ K * v x) {s : ℝ}
    (hs0 : 0 < s) (hs : s < s₀) (hs1 : s ≤ 1) :
    ∫ x, (v' x * g y s x - v x * g' y s x) ∂riemannianVolume I M ≤
      (1 + |K|) * C * B * (√s)⁻¹ := by
  have hC := hg.C_pos
  have hB0 : 0 ≤ B := (hv0 y).trans (hB y)
  have hi : ∀ u : M → ℝ, Continuous u → Integrable u (riemannianVolume I M) := fun u hu ↦
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgc := hg.continuous y hs0 hs
  have hg'c := hg.continuous_deriv y hs0 hs
  have hwc : Continuous v := hv.continuous
  have hg2 : ContMDiff I 𝓘(ℝ) 2 (g y s) := (hg.contMDiff y _ hs0 hs).of_le (by
    exact WithTop.coe_le_coe.2 le_top)
  have hw2 : ContMDiff I 𝓘(ℝ) 2 v := hv.of_le (by exact WithTop.coe_le_coe.2 le_top)
  have hΔw : Continuous (laplaceBeltrami I v) := continuous_laplaceBeltrami hw2
  set e : M → ℝ := fun x ↦ g' y s x - laplaceBeltrami I (g y s) x
  have i1 : Integrable (fun x ↦ (laplaceBeltrami I v x + K * v x) * g y s x -
      v x * g' y s x) (riemannianVolume I M) :=
    hi _ (((hΔw.add (continuous_const.mul hwc)).mul hgc).sub (hwc.mul hg'c))
  have h3 : ∫ x, (v' x * g y s x - v x * g' y s x) ∂riemannianVolume I M ≤
      ∫ x, ((laplaceBeltrami I v x + K * v x) * g y s x -
      v x * g' y s x) ∂riemannianVolume I M := by
    refine integral_mono (hi _ ((hv'.mul hgc).sub (hwc.mul hg'c))) i1 fun x ↦ ?_
    have := hsub x
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith)
      (hg.nonneg y _ hs0 hs x)) _
  have j3 : Integrable (fun x ↦ v x * g y s x) (riemannianVolume I M) :=
    hi _ (hwc.mul hgc)
  have h4 : ∫ x, ((laplaceBeltrami I v x + K * v x) * g y s x -
      v x * g' y s x) ∂riemannianVolume I M =
      K * (∫ x, v x * g y s x ∂riemannianVolume I M) -
        ∫ x, v x * e x ∂riemannianVolume I M :=
    integral_laplaceBeltrami_add_mul_sub K hw2 hg2 hg'c
  have h5 : ∫ x, v x * g y s x ∂riemannianVolume I M ≤ B * C := by
    refine (integral_mono j3 ((hi _ hgc).const_mul B) fun x ↦ ?_).trans ?_
    · exact mul_le_mul_of_nonneg_right (hB x) (hg.nonneg y _ hs0 hs x)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hg.integral_le y _ hs0 hs) hB0
  have h5' : 0 ≤ ∫ x, v x * g y s x ∂riemannianVolume I M :=
    integral_nonneg fun x ↦ mul_nonneg (hv0 x) (hg.nonneg y _ hs0 hs x)
  have h6 : |∫ x, v x * e x ∂riemannianVolume I M| ≤ B * (C * (√s)⁻¹) :=
    hg.abs_integral_mul_error_le_of_abs_le y (fun x ↦ (abs_of_nonneg (hv0 x)).trans_le (hB x))
      hs0 hs
  have hr : 1 ≤ (√s)⁻¹ :=
    (one_le_inv₀ (Real.sqrt_pos.2 hs0)).2 (Real.sqrt_le_one.2 (by linarith))
  have h8 : K * (∫ x, v x * g y s x ∂riemannianVolume I M) ≤
      |K| * (B * C) * (√s)⁻¹ := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hr)
    exact (mul_le_mul_of_nonneg_right (le_abs_self K) h5').trans
      (mul_le_mul_of_nonneg_left h5 (abs_nonneg K))
  refine h3.trans (h4.le.trans ?_)
  have h9 := (neg_le_abs _).trans h6
  linear_combination h8 + h9

omit [T2Space M] in
/-- At the time `T / 2` the pairing of a nonnegative function with an approximate heat kernel is
bounded by `T^{-m/2}` times its integral. -/
private theorem integral_mul_half_le (hg : IsApproxHeatKernel I C s₀ g g') (y : M) {u : M → ℝ}
    (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x) {T : ℝ} (hT : 0 < T) (hs : T / 2 < s₀) :
    ∫ x, u x * g y (T / 2) x ∂riemannianVolume I M ≤
      C * (2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2) * T ^ (-(finrank ℝ E : ℝ) / 2) *
        ∫ x, u x ∂riemannianVolume I M := by
  have hs0 : 0 < T / 2 := by linarith
  have hi : ∀ v : M → ℝ, Continuous v → Integrable v (riemannianVolume I M) := fun v hv ↦
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpow : C * (T / 2) ^ (-(finrank ℝ E : ℝ) / 2) =
      C * (2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2) * T ^ (-(finrank ℝ E : ℝ) / 2) := by
    rw [Real.div_rpow hT.le two_pos.le, neg_div, Real.rpow_neg two_pos.le, div_inv_eq_mul]
    ring
  rw [← hpow, ← integral_const_mul]
  refine integral_mono (hi _ (hu.mul (hg.continuous y hs0 hs))) ((hi _ hu).const_mul _)
    fun x ↦ ?_
  rw [mul_comm (C * _)]
  exact mul_le_mul_of_nonneg_left (hg.le y _ hs0 hs x) (hu0 _)

end IsApproxHeatKernel

/-- If `F' t ≤ A (T - t)^{-1/2}` on `[a, T)` and `F → L` at `T`, then `L ≤ F a + 2 A √(T - a)`. -/
theorem le_add_sqrt_of_deriv_le {F F' : ℝ → ℝ} {a T A L : ℝ} (haT : a < T)
    (hderiv : ∀ t, a ≤ t → t < T → HasDerivAt F (F' t) t)
    (hbound : ∀ t, a ≤ t → t < T → F' t ≤ A * (√(T - t))⁻¹) (hF : Tendsto F (𝓝[<] T) (𝓝 L)) :
    L ≤ F a + 2 * A * √(T - a) := by
  have hanti : AntitoneOn (fun t ↦ F t + 2 * A * √(T - t)) (Set.Ico a T) := by
    have hd' : ∀ t ∈ Set.Ico a T, HasDerivAt (fun t ↦ F t + 2 * A * √(T - t))
        (F' t - A * (√(T - t))⁻¹) t := by
      intro t ht
      have h0 : T - t ≠ 0 := (sub_pos.2 ht.2).ne'
      have h1 := (((hasDerivAt_id t).const_sub T).sqrt h0).const_mul (2 * A)
      refine ((hderiv t ht.1 ht.2).add h1).congr_deriv ?_
      simp only [id]
      ring
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico _ _)
      (f' := fun t ↦ F' t - A * (√(T - t))⁻¹)
      (fun t ht ↦ (hd' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd' t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have ht' := interior_subset ht
    exact sub_nonpos.2 (hbound t ht'.1 ht'.2)
  have hsqrt : Tendsto (fun t ↦ 2 * A * √(T - t)) (𝓝[<] T) (𝓝 0) := by
    have h : Continuous fun t ↦ 2 * A * √(T - t) := by fun_prop
    simpa using (h.tendsto T).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (by simpa using hF.add hsqrt) ?_
  filter_upwards [Ioo_mem_nhdsLT haT] with t ht
  exact hanti ⟨le_rfl, haT⟩ ⟨ht.1.le, ht.2⟩ ht.1.le

variable (I M) in
/-- The mean value inequality for nonnegative subsolutions of the heat equation: there are `C` and
`T₀ ≤ 1` such that for `T ≤ T₀`, if `w` is differentiable in time with `w` and `∂_t w` continuous
and, on `[T/2, T] × M`, `w` is smooth in space, `0 ≤ w ≤ B` and `∂_t w - Δ w ≤ K w`, then
`w(T, y) ≤ C T^{-m/2} ∫ w(T/2) + C √T B` for all `y`, where `m` is the dimension. -/
theorem exists_le_of_heat_subsolution (K : ℝ) :
    ∃ C T₀ : ℝ, 0 < C ∧ 0 < T₀ ∧ T₀ ≤ 1 ∧ ∀ T : ℝ, 0 < T → T ≤ T₀ → ∀ (w w' : ℝ → M → ℝ) (B : ℝ),
      Continuous (fun p : ℝ × M ↦ w p.1 p.2) → Continuous (fun p : ℝ × M ↦ w' p.1 p.2) →
      (∀ t x, HasDerivAt (fun t ↦ w t x) (w' t x) t) →
      (∀ t ∈ Set.Icc (T / 2) T, ContMDiff I 𝓘(ℝ) ∞ (w t)) →
      (∀ t ∈ Set.Icc (T / 2) T, ∀ x, 0 ≤ w t x) →
      (∀ t ∈ Set.Icc (T / 2) T, ∀ x, w' t x - laplaceBeltrami I (w t) x ≤ K * w t x) →
      (∀ t ∈ Set.Icc (T / 2) T, ∀ x, w t x ≤ B) → ∀ y,
        w T y ≤ C * T ^ (-(finrank ℝ E : ℝ) / 2) * ∫ x,
          w (T / 2) x ∂riemannianVolume I M + C * √T * B := by
  obtain ⟨C₀, s₀, g, g', hg⟩ := exists_isApproxHeatKernel I M
  have hC₀ := hg.C_pos
  set m : ℝ := (finrank ℝ E : ℝ)
  set C₁ : ℝ := (1 + |K|) * C₀
  have : 0 < C₁ := by positivity
  refine ⟨C₀ * (2 : ℝ) ^ (m / 2) + 2 * C₁, min (s₀ / 2) 1,
    add_pos (mul_pos hC₀ (Real.rpow_pos_of_pos two_pos _)) (by positivity),
    lt_min (half_pos hg.s₀_pos) one_pos, min_le_right _ _, ?_⟩
  intro T hT hTle w w' B hw hw' hd hsm hw0 hsub hB y
  have hTs : T < s₀ := by linarith [hTle.trans (min_le_left _ _), hg.s₀_pos]
  have hT1 : T ≤ 1 := hTle.trans (min_le_right _ _)
  have hmemT : T ∈ Set.Icc (T / 2) T := ⟨by linarith, le_rfl⟩
  have hmem2 : T / 2 ∈ Set.Icc (T / 2) T := ⟨le_rfl, by linarith⟩
  have hB0 : 0 ≤ B := (hw0 T hmemT y).trans (hB T hmemT y)
  have hwct : ∀ t, Continuous (w t) := fun t ↦ hw.comp (f := fun x ↦ (t, x)) (by fun_prop)
  set F : ℝ → ℝ := fun t ↦ ∫ x, w t x * g y (T - t) x ∂riemannianVolume I M with hF
  set F' : ℝ → ℝ := fun t ↦
    ∫ x, (w' t x * g y (T - t) x - w t x * g' y (T - t) x) ∂riemannianVolume I M
  have hderiv : ∀ t, T / 2 ≤ t → t < T → HasDerivAt F (F' t) t := fun t h1 h2 ↦
    hg.hasDerivAt_integral_mul y hw hw' hd h2 (by linarith)
  have hbound : ∀ t, T / 2 ≤ t → t < T → F' t ≤ C₁ * B * (√(T - t))⁻¹ := fun t h1 h2 ↦
    hg.integral_subsolution_le y K (hsm t ⟨h1, h2.le⟩)
      (hw'.comp (f := fun x ↦ (t, x)) (by fun_prop)) (hw0 t ⟨h1, h2.le⟩) (hB t ⟨h1, h2.le⟩)
      (hsub t ⟨h1, h2.le⟩) (by linarith) (by linarith) (by linarith)
  have hlim : w T y ≤ F (T / 2) + 2 * (C₁ * B) * √(T / 2) := by
    have h := le_add_sqrt_of_deriv_le (show T / 2 < T by linarith) hderiv hbound
      (hg.tendsto_integral_mul y hw T)
    rwa [show T - T / 2 = T / 2 by ring] at h
  have hF0 : F (T / 2) ≤ C₀ * (2 : ℝ) ^ (m / 2) * T ^ (-m / 2) *
      ∫ x, w (T / 2) x ∂riemannianVolume I M := by
    simp only [hF, show T - T / 2 = T / 2 by ring]
    exact hg.integral_mul_half_le y (hwct _) (hw0 _ hmem2) hT (by linarith)
  have hI : 0 ≤ ∫ x, w (T / 2) x ∂riemannianVolume I M := integral_nonneg fun x ↦ hw0 _ hmem2 x
  have hTm : 0 ≤ T ^ (-m / 2) := Real.rpow_nonneg hT.le _
  have h2m : (0 : ℝ) ≤ (2 : ℝ) ^ (m / 2) := Real.rpow_nonneg two_pos.le _
  have hsq : √(T / 2) ≤ √T := Real.sqrt_le_sqrt (by linarith)
  refine hlim.trans (add_le_add (hF0.trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hTm) hI
  · calc 2 * (C₁ * B) * √(T / 2) ≤ 2 * C₁ * √T * B := by
          have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * (C₁ * B) by positivity)
          linear_combination this
      _ ≤ (C₀ * (2 : ℝ) ^ (m / 2) + 2 * C₁) * √T * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (mul_nonneg hC₀.le h2m)) (Real.sqrt_nonneg _)) hB0

end AnalysisToolkit.Spectral
