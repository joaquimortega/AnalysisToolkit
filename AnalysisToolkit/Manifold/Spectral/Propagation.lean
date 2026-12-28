/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Spectral.Laplace
public import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic

/-!
# Finite propagation speed

Smooth approximation of Lipschitz functions with bounded gradient, and finite propagation speed of
`cos (t √Δ)` by the energy method.

## Implementation notes

* The energy `∫ θ(ψ - at) (u_t² + |∇u|²)` is differentiated under the integral sign, with `|∇u|²`
  expanded in the finite sum. The sign of the derivative is a separate lemma,
  `integral_energyDeriv_nonpos`, stated for general functions `w = u_t`, `u`, `Δu`.
* The speed obtained in `exists_hasPropagation` is the gradient bound of `exists_smooth_approx`, not
  the optimal speed `1`.
* The mollification is Tau Ceti's `LipschitzWith.exists_contDiff_lipschitzWith_dist_lt`, so the
  approximation in `exists_smooth_approx` is at distance `min 1 δ`.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace AnalysisToolkit.Spectral

open RiemannianManifold

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Around each point there is a chart ball on which both the distance and the gradient are
controlled by those of the chart. -/
private theorem exists_chart_dist_mgradient [IsRiemannianManifold I M] (p : M) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    Metric.closedBall (extChartAt I p p) (2 * r) ⊆ (extChartAt I p).target ∧
    (∀ x ∈ Metric.closedBall (extChartAt I p p) (2 * r),
      ∀ y ∈ Metric.closedBall (extChartAt I p p) (2 * r),
      dist ((extChartAt I p).symm x) ((extChartAt I p).symm y) ≤ C * ‖x - y‖) ∧
    (∀ x ∈ Metric.closedBall (extChartAt I p p) (2 * r), ∀ f : M → ℝ,
      MDifferentiableAt I 𝓘(ℝ) f ((extChartAt I p).symm x) →
      ‖mgradient I f ((extChartAt I p).symm x)‖ ≤
        C * ‖fderiv ℝ (f ∘ (extChartAt I p).symm) x‖) := by
  obtain ⟨r₁, C₁, hr₁, -, hsub, h1⟩ := exists_dist_chart (I := I) p
  obtain ⟨r₂, C₂, hr₂, hC₂, -, h2⟩ := exists_norm_mgradient_le_chart (I := I) p
  have hmin : 2 * (min r₁ r₂ / 2) = min r₁ r₂ := by ring
  have s1 := Metric.closedBall_subset_closedBall (x := extChartAt I p p) (min_le_left r₁ r₂)
  have s2 := Metric.closedBall_subset_closedBall (x := extChartAt I p p) (min_le_right r₁ r₂)
  refine ⟨min r₁ r₂ / 2, max C₁ C₂, half_pos (lt_min hr₁ hr₂),
    lt_max_of_lt_right hC₂, ?_, ?_, ?_⟩
  · rw [hmin]
    exact s1.trans hsub
  · rw [hmin]
    intro x hx y hy
    exact (h1 x (s1 hx) y (s1 hy)).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [hmin]
    intro x hx f hf
    exact (h2 x (s2 hx) f hf).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

omit [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The gradient of a function glued by a partition of unity `χ` from local functions `g k` that are
close to a common value `c`. -/
private theorem norm_mgradient_sum_mul_le {κ : Type*} [Fintype κ] {χ g : κ → M → ℝ}
    (hχs : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k)) (hχ0 : ∀ k x, 0 ≤ χ k x) (hsum : ∀ x, ∑ k, χ k x = 1)
    (hgs : ∀ (k : κ) x, x ∈ tsupport (χ k) → ContMDiffAt I 𝓘(ℝ) ∞ (g k) x) (x : M) {c A : ℝ}
    {D : κ → ℝ} (hA : ∀ k, x ∈ tsupport (χ k) → ‖mgradient I (g k) x‖ ≤ A)
    (hgc : ∀ k, x ∈ tsupport (χ k) → |g k x - c| ≤ 1) (hD : ∀ k, ‖mgradient I (χ k) x‖ ≤ D k) :
    ‖mgradient I (fun y ↦ ∑ k, χ k y * g k y) x‖ ≤ A + ∑ k, D k := by
  have hD0 : ∀ k, 0 ≤ D k := fun k ↦ (norm_nonneg _).trans (hD k)
  have hχd : ∀ k, MDifferentiableAt I 𝓘(ℝ) (χ k) x := fun k ↦
    (hχs k x).mdifferentiableAt (by simp)
  have hprod : ∀ k, MDifferentiableAt I 𝓘(ℝ) (fun y ↦ χ k y * g k y) x := by
    intro k
    by_cases hx : x ∈ tsupport (χ k)
    · exact ((hχs k x).mul (hgs k x hx)).mdifferentiableAt (by simp)
    · refine (mdifferentiableAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
  have hzero : ∑ k, mgradient I (χ k) x = 0 := by
    rw [← mgradient_finsetSum _ fun k _ ↦ hχd k]
    simp only [hsum, mgradient_const, Pi.zero_apply]
  have hterm : ∀ k, mgradient I (fun y ↦ χ k y * g k y) x =
      χ k x • mgradient I (g k) x + (g k x - c) • mgradient I (χ k) x +
        c • mgradient I (χ k) x := by
    intro k
    rw [add_assoc, ← add_smul, sub_add_cancel]
    by_cases hx : x ∈ tsupport (χ k)
    · exact mgradient_mul_apply (hχd k) ((hgs k x hx).mdifferentiableAt (by simp))
    · have h0 : (fun y ↦ χ k y * g k y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
        simp [hy]
      have h1 : mgradient I (fun y ↦ χ k y * g k y) x = 0 := by
        rw [mgradient_def, h0.mvfderiv_eq, mvfderiv_const, LinearIsometryEquiv.map_zero]
      rw [h1, mgradient_eq_zero_of_notMem_tsupport hx,
        image_eq_zero_of_notMem_tsupport hx, zero_smul, smul_zero, add_zero]
  have e : mgradient I (fun y ↦ ∑ k, χ k y * g k y) x = ∑ k, (χ k x • mgradient I (g k) x +
      (g k x - c) • mgradient I (χ k) x) := by
    rw [mgradient_finsetSum _ fun k _ ↦ hprod k, Finset.sum_congr rfl fun k _ ↦ hterm k,
      Finset.sum_add_distrib, ← Finset.smul_sum, hzero, smul_zero, add_zero]
  rw [e]
  have hb : ∀ k, ‖χ k x • mgradient I (g k) x + (g k x - c) • mgradient I (χ k) x‖ ≤
      χ k x * A + D k := by
    intro k
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (hχ0 k x)]
      by_cases hx : x ∈ tsupport (χ k)
      · exact mul_le_mul_of_nonneg_left (hA k hx) (hχ0 k x)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · rw [norm_smul, Real.norm_eq_abs]
      by_cases hx : x ∈ tsupport (χ k)
      · exact (mul_le_mul (hgc k hx) (hD k) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [mgradient_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero]
        exact hD0 k
  calc _ ≤ ∑ k, (χ k x * A + D k) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hb k)
    _ = A + ∑ k, D k := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]

omit [FiniteDimensional ℝ E] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [I.Boundaryless] in
/-- A function with Lipschitz constant `1`, read in a chart in which the distance is controlled, is
close near the centre to a smooth Lipschitz function on the model space. -/
private theorem exists_contDiff_lipschitzWith_near_chart [FiniteDimensional ℝ E] {f : M → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ dist x y) (p : M) {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hdist : ∀ x ∈ Metric.closedBall (extChartAt I p p) (2 * r),
      ∀ y ∈ Metric.closedBall (extChartAt I p p) (2 * r),
        dist ((extChartAt I p).symm x) ((extChartAt I p).symm y) ≤ C * ‖x - y‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : E → ℝ, ContDiff ℝ ∞ G ∧ LipschitzWith C.toNNReal G ∧
      ∀ x ∈ (extChartAt I p).source ∩ extChartAt I p ⁻¹' Metric.ball (extChartAt I p p) r,
        |G (extChartAt I p x) - f x| ≤ ε := by
  have hlip : LipschitzOnWith C.toNNReal (f ∘ (extChartAt I p).symm)
      (Metric.closedBall (extChartAt I p p) (2 * r)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ hC, dist_eq_norm x y, Real.dist_eq]
    exact (hf _ _).trans (hdist x hx y hy)
  obtain ⟨g, hg, hgf⟩ := hlip.extend_real
  obtain ⟨G, hG, hGl, hGg⟩ := hg.exists_contDiff_lipschitzWith_dist_lt hε
  refine ⟨G, hG, hGl, fun x hx ↦ ?_⟩
  have hmem : extChartAt I p x ∈ Metric.closedBall (extChartAt I p p) (2 * r) :=
    Metric.mem_closedBall.2 ((Metric.mem_ball.1 hx.2).le.trans (by linarith))
  have e : f x = g (extChartAt I p x) := by
    rw [← hgf hmem, Function.comp_apply, (extChartAt I p).left_inv hx.1]
  rw [e]
  exact (hGg (extChartAt I p x)).le

omit [MeasurableSpace M] [BorelSpace M] in
variable (I M) in
/-- Functions with Lipschitz constant 1 are uniformly approximated by smooth functions with a
uniform bound for the gradient. -/
theorem exists_smooth_approx [IsRiemannianManifold I M] :
    ∃ C : ℝ, 0 < C ∧ ∀ f : M → ℝ, (∀ x y, |f x - f y| ≤ dist x y) → ∀ δ : ℝ, 0 < δ →
      ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ ∧ (∀ x, |ψ x - f x| ≤ δ) ∧ ∀ x, ‖mgradient I ψ x‖ ≤ C := by
  choose r C hr hC htarget hdist hgrad using exists_chart_dist_mgradient (I := I) (M := M)
  set U : M → Set M := fun p ↦
    (extChartAt I p).source ∩ extChartAt I p ⁻¹' Metric.ball (extChartAt I p p) (r p)
  have hUo : ∀ p, IsOpen (U p) := fun p ↦
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      Metric.isOpen_ball
  have hpU : ∀ p, p ∈ U p := fun p ↦ ⟨mem_extChartAt_source p, Metric.mem_ball_self (hr p)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun p _ ↦ Set.mem_iUnion.2 ⟨p, hpU p⟩)
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (isClosed_univ (X := M))
    (fun k : t ↦ U k) (fun k ↦ hUo k) (fun x hx ↦ by
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (ht hx)
      exact Set.mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩)
  have hχs : ∀ k : t, ContMDiff I 𝓘(ℝ) ∞ (χ k) := fun k ↦ (χ k).contMDiff
  have hsum : ∀ x, ∑ k : t, χ k x = 1 := fun x ↦ by
    rw [← finsum_eq_sum_of_fintype]
    exact χ.sum_eq_one (Set.mem_univ x)
  have hbound : ∀ k : t, ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖mgradient I (χ k) x‖ ≤ D := by
    intro k
    obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_norm_mgradient (I := I) ((hχs k).of_le (by simp))).continuousOn
    refine ⟨max D 0, le_max_right _ _, fun x ↦ le_trans ?_ (le_max_left _ _)⟩
    simpa only [norm_norm] using hD x (Set.mem_univ x)
  choose D hD0 hD using hbound
  set C₀ : ℝ := ∑ k : t, C k
  have hC₀0 : 0 ≤ C₀ := Finset.sum_nonneg fun k _ ↦ (hC k).le
  have hCle : ∀ k : t, C k ≤ C₀ := fun k ↦
    Finset.single_le_sum (f := fun k : t ↦ C k) (fun k _ ↦ (hC k).le) (Finset.mem_univ k)
  set D₀ : ℝ := ∑ k : t, D k
  have hD₀0 : 0 ≤ D₀ := Finset.sum_nonneg fun k _ ↦ hD0 k
  refine ⟨C₀ * C₀ + D₀ + 1, by positivity, fun f hf δ hδ ↦ ?_⟩
  set ε : ℝ := min 1 δ
  have hε : 0 < ε := lt_min one_pos hδ
  have hF : ∀ k : t, ∃ G : E → ℝ, ContDiff ℝ ∞ G ∧ LipschitzWith C₀.toNNReal G ∧
      ∀ x ∈ U k, |G (extChartAt I (k : M) x) - f x| ≤ ε := fun k ↦
    exists_contDiff_lipschitzWith_near_chart hf (k : M) (hr k) hC₀0
      (fun x hx y hy ↦ (hdist k x hx y hy).trans
        (mul_le_mul_of_nonneg_right (hCle k) (norm_nonneg _))) hε
  choose G hG hGl hGf using hF
  set g : t → M → ℝ := fun k x ↦ G k (extChartAt I (k : M) x) with hgdef
  have hsupp : ∀ (k : t) x, x ∈ tsupport (χ k) → x ∈ U k := fun k x hx ↦ hχ k hx
  have hgs : ∀ (k : t) x, x ∈ tsupport (χ k) → ContMDiffAt I 𝓘(ℝ) ∞ (g k) x := by
    intro k x hx
    have hx' : x ∈ (chartAt H (k : M)).source := by
      simpa only [extChartAt_source] using (hsupp k x hx).1
    exact (hG k).contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' hx')
  have hprod : ∀ k : t, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ χ k x * g k x) := by
    intro k x
    by_cases hx : x ∈ tsupport (χ k)
    · exact (hχs k x).mul (hgs k x hx)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
  set ψ : M → ℝ := fun x ↦ ∑ k : t, χ k x * g k x with hψdef
  refine ⟨ψ, ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact contMDiff_finsetSum fun k _ ↦ hprod k
  · have e : ψ x - f x = ∑ k : t, χ k x * (g k x - f x) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, hψdef]
    rw [e]
    calc |∑ k : t, χ k x * (g k x - f x)| ≤ ∑ k : t, χ k x * ε := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (χ.nonneg k x)]
          by_cases hx : x ∈ tsupport (χ k)
          · exact mul_le_mul_of_nonneg_left (hGf k x (hsupp k x hx)) (χ.nonneg k x)
          · simp [image_eq_zero_of_notMem_tsupport hx]
      _ ≤ δ := by
          rw [← Finset.sum_mul, hsum, one_mul]
          exact min_le_right _ _
  · refine (norm_mgradient_sum_mul_le (I := I) hχs (fun k x ↦ χ.nonneg k x) hsum hgs x
      (c := f x) (A := C₀ * C₀) (D := D) (fun k hx ↦ ?_)
      (fun k hx ↦ (hGf k x (hsupp k x hx)).trans (min_le_left _ _)) fun k ↦ hD k x).trans
      (le_add_of_nonneg_right zero_le_one)
    have hxU := hsupp k x hx
    set z := extChartAt I (k : M) x
    have hzb : z ∈ Metric.ball (extChartAt I (k : M) k) (r k) := hxU.2
    have hzc : z ∈ Metric.closedBall (extChartAt I (k : M) k) (2 * r k) :=
      Metric.mem_closedBall.2 ((Metric.mem_ball.1 hzb).le.trans (by linarith [hr k]))
    have hzx : (extChartAt I (k : M)).symm z = x := (extChartAt I (k : M)).left_inv hxU.1
    have hd : MDifferentiableAt I 𝓘(ℝ) (g k) ((extChartAt I (k : M)).symm z) := by
      rw [hzx]
      exact (hgs k x hx).mdifferentiableAt (by simp)
    have h1 := hgrad k z hzc (g k) hd
    rw [hzx] at h1
    have h2 : g k ∘ (extChartAt I (k : M)).symm =ᶠ[𝓝 z] G k := by
      have hzt : (extChartAt I (k : M)).target ∈ 𝓝 z :=
        (isOpen_extChartAt_target (k : M)).mem_nhds (htarget k hzc)
      filter_upwards [hzt] with y hy
      simp only [hgdef, Function.comp_apply, (extChartAt I (k : M)).right_inv hy]
    rw [h2.fderiv_eq] at h1
    have h3 : ‖fderiv ℝ (G k) z‖ ≤ C₀ :=
      (norm_fderiv_le_of_lipschitz ℝ (hGl k)).trans_eq (Real.coe_toNNReal _ hC₀0)
    exact h1.trans (mul_le_mul (hCle k) h3 (norm_nonneg _) hC₀0)

/-- The sign of the derivative of the energy: Green's formula and `|⟨∇ψ, ∇u⟩| ≤ a |∇u|`. -/
private theorem integral_energyDeriv_nonpos {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) {a : ℝ}
    (ha : ∀ x, ‖mgradient I ψ x‖ ≤ a) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθm : Monotone θ)
    {w u L : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) 1 w) (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hΔu : ∀ x, laplaceBeltrami I u x = L x) (β : ℝ) :
    ∫ x, (deriv θ (ψ x - β) * (-a) * (w x ^ 2 + ‖mgradient I u x‖ ^ 2) +
      θ (ψ x - β) * (2 * w x * L x + 2 * inner ℝ (mgradient I w x) (mgradient I u x)))
      ∂riemannianVolume I M ≤ 0 := by
  let μ := riemannianVolume I M
  set χ : M → ℝ := fun x ↦ θ (ψ x - β)
  set χ' : M → ℝ := fun x ↦ deriv θ (ψ x - β)
  set P : M → ℝ := fun x ↦ inner ℝ (mgradient I w x) (mgradient I u x) with hPdef
  set R : M → ℝ := fun x ↦ inner ℝ (mgradient I ψ x) (mgradient I u x) with hRdef
  have hχs : ContMDiff I 𝓘(ℝ) ∞ χ :=
    (hθ.comp (contDiff_id.sub contDiff_const)).contMDiff.comp hψ
  have hχ1 : ContMDiff I 𝓘(ℝ) 1 χ := hχs.of_le (by simp)
  have hu1 : ContMDiff I 𝓘(ℝ) 1 u := hu.of_le one_le_two
  have hψ1 : ContMDiff I 𝓘(ℝ) 1 ψ := hψ.of_le (by simp)
  have hgχ : ∀ x, mgradient I χ x = χ' x • mgradient I ψ x := fun x ↦
    mgradient_comp_hasDerivAt (g := fun y ↦ θ (y - β)) (f := ψ)
      (((hθ.differentiable (by simp)) (ψ x - β)).hasDerivAt.comp_sub_const (ψ x) β)
      ((hψ x).mdifferentiableAt (by simp))
  have hgreen := integral_mul_laplaceBeltrami (I := I) (f := χ * w) (g := u)
    (hχ1.mul hw) (HasCompactSupport.of_compactSpace _) hu
  have hprod : ∀ x, inner ℝ (mgradient I (χ * w) x) (mgradient I u x) =
      χ x * P x + w x * χ' x * R x := by
    intro x
    rw [mgradient_mul_apply ((hχ1 x).mdifferentiableAt one_ne_zero)
      ((hw x).mdifferentiableAt one_ne_zero), hgχ, inner_add_left]
    simp only [real_inner_smul_left, hPdef, hRdef, mul_assoc]
  simp only [hprod, hΔu, Pi.mul_apply] at hgreen
  have hχc : Continuous χ := hχs.continuous
  have hχ'c : Continuous χ' :=
    (hθ.continuous_deriv (WithTop.coe_le_coe.2 le_top)).comp
      (hψ.continuous.sub continuous_const)
  have hwc : Continuous w := hw.continuous
  have hLc : Continuous L := by
    rw [← funext hΔu]
    exact continuous_laplaceBeltrami hu
  have hQc : Continuous fun x ↦ ‖mgradient I u x‖ ^ 2 := continuous_norm_sq_mgradient hu1
  have hPc : Continuous P := continuous_inner_mgradient hw hu1
  have hRc : Continuous R := continuous_inner_mgradient hψ1 hu1
  have hint : ∀ f : M → ℝ, Continuous f → Integrable f μ := fun f hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i1 : Integrable (fun x ↦ χ x * w x * L x) μ := hint _ ((hχc.mul hwc).mul hLc)
  have i2 : Integrable (fun x ↦ χ x * P x + w x * χ' x * R x) μ :=
    hint _ ((hχc.mul hPc).add ((hwc.mul hχ'c).mul hRc))
  set N : M → ℝ := fun x ↦
    -(χ' x * (a * (w x ^ 2 + ‖mgradient I u x‖ ^ 2) + 2 * w x * R x)) with hNdef
  have iN : Integrable N μ := hint _ (hχ'c.mul
    ((continuous_const.mul ((hwc.pow 2).add hQc)).add ((continuous_const.mul hwc).mul hRc))).neg
  have hsplit : ∀ x, χ' x * (-a) * (w x ^ 2 + ‖mgradient I u x‖ ^ 2) +
      χ x * (2 * w x * L x + 2 * P x) = N x + (2 * (χ x * w x * L x) +
      2 * (χ x * P x + w x * χ' x * R x)) := by
    intro x
    simp only [hNdef]
    ring
  have hzero : ∫ x, (2 * (χ x * w x * L x) + 2 * (χ x * P x + w x * χ' x * R x)) ∂μ = 0 := by
    rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul,
      integral_const_mul, hgreen]
    ring
  have i3 : Integrable (fun x ↦ 2 * (χ x * w x * L x) +
      2 * (χ x * P x + w x * χ' x * R x)) μ := (i1.const_mul 2).add (i2.const_mul 2)
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_add iN i3, hzero, add_zero]
  refine integral_nonpos fun x ↦ ?_
  have hχ'0 : 0 ≤ χ' x := hθm.deriv_nonneg
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha x)
  have hR : |R x| ≤ a * ‖mgradient I u x‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _))
  have hkey : 0 ≤ a * (w x ^ 2 + ‖mgradient I u x‖ ^ 2) + 2 * w x * R x := by
    have h3 : |w x * R x| ≤ |w x| * (a * ‖mgradient I u x‖) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hR (abs_nonneg _)
    have h4 := mul_nonneg ha0 (sq_nonneg (|w x| - ‖mgradient I u x‖))
    have h5 := neg_abs_le (w x * R x)
    rw [sub_sq, sq_abs] at h4
    linarith
  exact neg_nonpos.2 (mul_nonneg hχ'0 hkey)

variable {S : SpectralSystem M (riemannianVolume I M)}

/-- The primitive of `s ↦ cos (s l)` that vanishes at `0`. -/
private noncomputable def cosPrimitive (l s : ℝ) : ℝ := if l = 0 then s else Real.sin (s * l) / l

/-- The derivative of `cosPrimitive`. -/
private theorem hasDerivAt_cosPrimitive (l s : ℝ) :
    HasDerivAt (cosPrimitive l) (Real.cos (s * l)) s := by
  unfold cosPrimitive
  by_cases hl : l = 0
  · simp only [hl, ite_true, mul_zero, Real.cos_zero]
    exact hasDerivAt_id' s
  · simp only [ite_eq_right hl]
    have := (((hasDerivAt_id' s).mul_const l).sin).div_const l
    rwa [one_mul, mul_div_cancel_right₀ _ hl] at this

/-- `cosPrimitive` vanishes at `0`. -/
private theorem cosPrimitive_zero (l : ℝ) : cosPrimitive l 0 = 0 := by simp [cosPrimitive]

/-- The derivative of `s ↦ cos (s l)` is `-l²` times the primitive of the cosine. -/
private theorem hasDerivAt_cos_mul (l s : ℝ) :
    HasDerivAt (fun τ ↦ Real.cos (τ * l)) (-l ^ 2 * cosPrimitive l s) s := by
  refine (((hasDerivAt_id' s).mul_const l).cos).congr_deriv ?_
  unfold cosPrimitive
  by_cases hl : l = 0
  · simp [hl]
  · simp only [ite_eq_right hl]
    field_simp

/-- The energy does not increase: the integral of its derivative, for the finite sums of
eigenfunctions with coefficients `d` and `e`, is nonpositive. -/
private theorem integral_energyDeriv_sum_nonpos (h : S.IsLaplace I) {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) {a : ℝ} (ha : ∀ x, ‖mgradient I ψ x‖ ≤ a) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθm : Monotone θ) (F : Finset S.ι) (d e : S.ι → ℝ) (β : ℝ) :
    ∫ x, (deriv θ (ψ x - β) * (-a) * ((∑ i ∈ F, d i * S.φ i x) ^ 2 +
        ‖∑ i ∈ F, e i • mgradient I (S.φ i) x‖ ^ 2) +
      θ (ψ x - β) * (2 * (∑ i ∈ F, d i * S.φ i x) *
          (∑ i ∈ F, e i * (-S.freq i ^ 2) * S.φ i x) +
        2 * inner ℝ (∑ i ∈ F, d i • mgradient I (S.φ i) x)
          (∑ i ∈ F, e i • mgradient I (S.φ i) x))) ∂riemannianVolume I M ≤ 0 := by
  have h1 : ∀ i, ContMDiff I 𝓘(ℝ) 1 (S.φ i) := fun i ↦ (h.contMDiff i).of_le (by simp)
  have h2 : ∀ i, ContMDiff I 𝓘(ℝ) 2 (S.φ i) := fun i ↦
    (h.contMDiff i).of_le (WithTop.coe_le_coe.2 le_top)
  set u : M → ℝ := fun x ↦ ∑ i ∈ F, e i * S.φ i x with hudef
  set w : M → ℝ := fun x ↦ ∑ i ∈ F, d i * S.φ i x
  have hws : ContMDiff I 𝓘(ℝ) 1 w :=
    contMDiff_finsetSum fun i _ ↦ (contMDiff_const (c := d i)).mul (h1 i)
  have hus : ContMDiff I 𝓘(ℝ) 2 u :=
    contMDiff_finsetSum fun i _ ↦ (contMDiff_const (c := e i)).mul (h2 i)
  have hΔu : ∀ x, laplaceBeltrami I u x = ∑ i ∈ F, e i * (-S.freq i ^ 2) * S.φ i x := by
    intro x
    rw [hudef, h.laplaceBeltrami_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hgrad : ∀ (b : S.ι → ℝ) x, mgradient I (fun y ↦ ∑ i ∈ F, b i * S.φ i y) x =
      ∑ i ∈ F, b i • mgradient I (S.φ i) x := fun b x ↦
    mgradient_sum_mul F b fun i ↦ (h1 i x).mdifferentiableAt one_ne_zero
  have eu : ∀ x, mgradient I u x = ∑ i ∈ F, e i • mgradient I (S.φ i) x := hgrad e
  have ew : ∀ x, mgradient I w x = ∑ i ∈ F, d i • mgradient I (S.φ i) x := hgrad d
  have key := integral_energyDeriv_nonpos hψ ha hθ hθm hws hus hΔu β
  simp only [eu, ew] at key
  exact key

/-- Differentiation in time of the energy `∫ θ(ψ - at) (w² + Q)`, where `∂_t w = L` and
`∂_t Q = 2P`. -/
private theorem hasDerivAt_weighted_energy {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {ψ : X → ℝ}
    (hψ : Continuous ψ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (a : ℝ) {w L Q P : ℝ → X → ℝ}
    (hw : Continuous fun p : ℝ × X ↦ w p.1 p.2) (hL : Continuous fun p : ℝ × X ↦ L p.1 p.2)
    (hQ : Continuous fun p : ℝ × X ↦ Q p.1 p.2) (hP : Continuous fun p : ℝ × X ↦ P p.1 p.2)
    (hwd : ∀ s x, HasDerivAt (fun τ ↦ w τ x) (L s x) s)
    (hQd : ∀ s x, HasDerivAt (fun τ ↦ Q τ x) (2 * P s x) s) (s : ℝ) :
    HasDerivAt (fun s ↦ ∫ x, θ (ψ x - a * s) * (w s x ^ 2 + Q s x) ∂μ)
      (∫ x, (deriv θ (ψ x - a * s) * (-a) * (w s x ^ 2 + Q s x) +
        θ (ψ x - a * s) * (2 * w s x * L s x + 2 * P s x)) ∂μ) s := by
  have hθc : Continuous θ := hθ.continuous
  have hθ' : Continuous (deriv θ) := hθ.continuous_deriv (WithTop.coe_le_coe.2 le_top)
  have harg : Continuous fun p : ℝ × X ↦ ψ p.2 - a * p.1 :=
    (hψ.comp continuous_snd).sub (continuous_const.mul continuous_fst)
  have hE : Continuous fun p : ℝ × X ↦ θ (ψ p.2 - a * p.1) * (w p.1 p.2 ^ 2 + Q p.1 p.2) :=
    (hθc.comp harg).mul ((hw.pow 2).add hQ)
  refine hasDerivAt_integral_of_compactSpace μ
    (F := fun s x ↦ θ (ψ x - a * s) * (w s x ^ 2 + Q s x))
    (F' := fun s x ↦ deriv θ (ψ x - a * s) * (-a) * (w s x ^ 2 + Q s x) +
      θ (ψ x - a * s) * (2 * w s x * L s x + 2 * P s x))
    (Metric.closedBall_mem_nhds s one_pos) (isCompact_closedBall s 1)
    (fun t _ ↦ hE.comp (Continuous.prodMk_right t))
    (Continuous.continuousOn ?_) fun s _ x ↦ ?_
  · exact (((hθ'.comp harg).mul continuous_const).mul ((hw.pow 2).add hQ)).add
      ((hθc.comp harg).mul (((continuous_const.mul hw).mul hL).add (continuous_const.mul hP)))
  · have harg : HasDerivAt (fun τ ↦ ψ x - a * τ) (-a) s := by
      simpa using ((hasDerivAt_id' s).const_mul a).const_sub (ψ x)
    have hθa := ((hθ.differentiable (by simp) (ψ x - a * s)).hasDerivAt).comp s harg
    have hw2 := ((hwd s x).fun_pow 2).add (hQd s x)
    refine (hθa.mul hw2).congr_deriv ?_
    simp only [Function.comp_apply, Pi.add_apply, Nat.cast_ofNat, pow_one, Nat.add_one_sub_one]

/-- The energy estimate for the finite sums `u = ∑ c_i (sin (t λ_i) / λ_i) φ_i`. -/
theorem SpectralSystem.IsLaplace.energy_le (h : S.IsLaplace I) {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) {a : ℝ} (ha : ∀ x, ‖mgradient I ψ x‖ ≤ a) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθm : Monotone θ) (hθ0 : ∀ x, 0 ≤ θ x)
    (F : Finset S.ι) (c : S.ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, θ (ψ x - a * t) * (∑ i ∈ F,
      c i * Real.cos (t * S.freq i) * S.φ i x) ^ 2 ∂riemannianVolume I M ≤
      ∫ x, θ (ψ x) * (∑ i ∈ F, c i * S.φ i x) ^ 2 ∂riemannianVolume I M := by
  let μ := riemannianVolume I M
  have h1 : ∀ i, ContMDiff I 𝓘(ℝ) 1 (S.φ i) := fun i ↦ (h.contMDiff i).of_le (by simp)
  set σ : S.ι → ℝ → ℝ := fun i ↦ cosPrimitive (S.freq i)
  have hσ : ∀ i s, HasDerivAt (σ i) (Real.cos (s * S.freq i)) s := fun i s ↦
    hasDerivAt_cosPrimitive _ s
  have hσ0 : ∀ i, σ i 0 = 0 := fun i ↦ cosPrimitive_zero _
  have hσc : ∀ i, Continuous (σ i) := fun i ↦
    continuous_iff_continuousAt.2 fun s ↦ (hσ i s).continuousAt
  -- `w = ∂_t u`, `L = Δ u`, `Q = |∇u|²`, `P = ⟨∇u_t, ∇u⟩`
  set w : ℝ → M → ℝ := fun s x ↦ ∑ i ∈ F, c i * Real.cos (s * S.freq i) * S.φ i x with hwdef
  set L : ℝ → M → ℝ := fun s x ↦ ∑ i ∈ F, (c i * σ i s) * (-S.freq i ^ 2) * S.φ i x
  set V : ℝ → (x : M) → TangentSpace I x := fun s x ↦
    ∑ i ∈ F, (c i * σ i s) • mgradient I (S.φ i) x with hVdef
  set W : ℝ → (x : M) → TangentSpace I x := fun s x ↦
    ∑ i ∈ F, (c i * Real.cos (s * S.freq i)) • mgradient I (S.φ i) x
  set Q : ℝ → M → ℝ := fun s x ↦ ‖V s x‖ ^ 2 with hQdef
  set P : ℝ → M → ℝ := fun s x ↦ inner ℝ (W s x) (V s x)
  have hQeq : ∀ s x, Q s x = ∑ i ∈ F, ∑ j ∈ F, (c i * σ i s) * (c j * σ j s) *
      inner ℝ (mgradient I (S.φ i) x) (mgradient I (S.φ j) x) := fun s x ↦ by
    simp only [hQdef, hVdef, ← real_inner_self_eq_norm_sq]
    exact real_inner_sum_smul_sum_smul _ _ _ _
  have hPeq : ∀ s x, P s x = ∑ i ∈ F, ∑ j ∈ F,
      (c i * Real.cos (s * S.freq i)) * (c j * σ j s) *
      inner ℝ (mgradient I (S.φ i) x) (mgradient I (S.φ j) x) := fun s x ↦
    real_inner_sum_smul_sum_smul _ _ _ _
  have hQd : ∀ s x, HasDerivAt (fun τ ↦ Q τ x) (2 * P s x) s := by
    intro s x
    have hV : HasDerivAt (fun τ ↦ V τ x) (W s x) s :=
      HasDerivAt.fun_sum fun i _ ↦ ((hσ i s).const_mul (c i)).smul_const _
    refine hV.norm_sq.congr_deriv ?_
    rw [real_inner_comm]
  have hwd : ∀ s x, HasDerivAt (fun τ ↦ w τ x) (L s x) s := fun s x ↦
    (HasDerivAt.fun_sum fun i _ ↦
      ((hasDerivAt_cos_mul (S.freq i) s).const_mul (c i)).mul_const (S.φ i x)).congr_deriv
      (Finset.sum_congr rfl fun i _ ↦ by ring)
  -- continuity
  have hθc : Continuous θ := hθ.continuous
  have hψc : Continuous ψ := hψ.continuous
  have hcφ : ∀ i, Continuous (S.φ i) := S.continuous_φ
  have hg : ∀ i j, Continuous fun x ↦
      inner ℝ (mgradient I (S.φ i) x) (mgradient I (S.φ j) x) := fun i j ↦
    continuous_inner_mgradient (h1 i) (h1 j)
  have hcosc : ∀ i, Continuous fun p : ℝ × M ↦ c i * Real.cos (p.1 * S.freq i) := fun i ↦
    continuous_const.mul (Real.continuous_cos.comp (continuous_fst.mul continuous_const))
  have hσc' : ∀ i, Continuous fun p : ℝ × M ↦ c i * σ i p.1 := fun i ↦
    continuous_const.mul ((hσc i).comp continuous_fst)
  have hφc : ∀ i, Continuous fun p : ℝ × M ↦ S.φ i p.2 := fun i ↦ (hcφ i).comp continuous_snd
  have hwc : Continuous fun p : ℝ × M ↦ w p.1 p.2 :=
    continuous_finsetSum F fun i _ ↦ (hcosc i).mul (hφc i)
  have hLc : Continuous fun p : ℝ × M ↦ L p.1 p.2 :=
    continuous_finsetSum F fun i _ ↦ ((hσc' i).mul continuous_const).mul (hφc i)
  have hQc : Continuous fun p : ℝ × M ↦ Q p.1 p.2 := by
    simp only [hQeq]
    exact continuous_finsetSum F fun i _ ↦ continuous_finsetSum F fun j _ ↦
      ((hσc' i).mul (hσc' j)).mul ((hg i j).comp continuous_snd)
  have hPc : Continuous fun p : ℝ × M ↦ P p.1 p.2 := by
    simp only [hPeq]
    exact continuous_finsetSum F fun i _ ↦ continuous_finsetSum F fun j _ ↦
      ((hcosc i).mul (hσc' j)).mul ((hg i j).comp continuous_snd)
  have hsc : ∀ G : ℝ → M → ℝ, (Continuous fun p : ℝ × M ↦ G p.1 p.2) → ∀ s, Continuous (G s) :=
    fun G hG s ↦ hG.comp (Continuous.prodMk_right s)
  have hint : ∀ f : M → ℝ, Continuous f → Integrable f μ := fun f hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the energy and its derivative
  set 𝓔 : ℝ → ℝ := fun s ↦ ∫ x, θ (ψ x - a * s) * (w s x ^ 2 + Q s x) ∂μ with h𝓔
  set D : ℝ → M → ℝ := fun s x ↦ deriv θ (ψ x - a * s) * (-a) * (w s x ^ 2 + Q s x) +
    θ (ψ x - a * s) * (2 * w s x * L s x + 2 * P s x)
  have h𝓔d : ∀ s, HasDerivAt 𝓔 (∫ x, D s x ∂μ) s :=
    hasDerivAt_weighted_energy μ hψc hθ a hwc hLc hQc hPc hwd hQd
  have hD : ∀ s, ∫ x, D s x ∂μ ≤ 0 := fun s ↦
    integral_energyDeriv_sum_nonpos h hψ ha hθ hθm F (fun i ↦ c i * Real.cos (s * S.freq i))
      (fun i ↦ c i * σ i s) (a * s)
  have hanti : Antitone 𝓔 :=
    antitone_of_hasDerivAt_nonpos h𝓔d fun s ↦ hD s
  have hmono := hanti ht
  have hQ0 : ∀ x, Q 0 x = 0 := fun x ↦ by simp [hQdef, hVdef, hσ0]
  have hw0 : ∀ x, w 0 x = ∑ i ∈ F, c i * S.φ i x := fun x ↦ by simp [hwdef]
  have h0 : 𝓔 0 = ∫ x, θ (ψ x) * (∑ i ∈ F, c i * S.φ i x) ^ 2 ∂μ := by
    simp only [h𝓔, hQ0, hw0, mul_zero, sub_zero, add_zero]
  refine le_trans ?_ (hmono.trans_eq h0)
  have hwt := hsc w hwc t
  have hQt := hsc Q hQc t
  have hθt : Continuous fun x ↦ θ (ψ x - a * t) := hθc.comp (hψc.sub continuous_const)
  refine integral_mono (hint _ (hθt.mul (hwt.pow 2)))
    (hint _ (hθt.mul ((hwt.pow 2).add hQt))) fun x ↦ ?_
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (hθ0 _)

omit [I.Boundaryless] in
/-- The pairing of a finite sum of eigenfunctions with an `L²` function. -/
private theorem integral_sum_mul_eq_sum_mul_coef (S : SpectralSystem M (riemannianVolume I M))
    {g : M → ℝ} (hg : MemLp g 2 (riemannianVolume I M)) (F : Finset S.ι) (d : S.ι → ℝ) :
    ∫ x, (∑ i ∈ F, d i * S.φ i x) * g x ∂riemannianVolume I M = ∑ i ∈ F, d i * S.coef g i := by
  have hφ : ∀ i, MemLp (S.φ i) 2 (riemannianVolume I M) := fun i ↦
    (S.continuous_φ i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : ∀ i, Integrable (fun x ↦ d i * (g x * S.φ i x)) (riemannianVolume I M) := fun i ↦
    (hg.integrable_mul (hφ i)).const_mul (d i)
  have e : ∀ x, (∑ i ∈ F, d i * S.φ i x) * g x = ∑ i ∈ F, d i * (g x * S.φ i x) := by
    intro x
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [integral_congr_ae (ae_of_all _ e), integral_finsetSum F fun i _ ↦ hi i]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, SpectralSystem.coef]

omit [I.Boundaryless] in
/-- The error of a partial sum of the expansion of `f`, as in Bessel's identity. -/
private theorem integral_sq_partialSum_sub (S : SpectralSystem M (riemannianVolume I M))
    {f : M → ℝ} (hf : MemLp f 2 (riemannianVolume I M)) (F : Finset S.ι) :
    ∫ x, ((∑ i ∈ F, S.coef f i * S.φ i x) - f x) ^ 2 ∂riemannianVolume I M =
      (∫ x, f x ^ 2 ∂riemannianVolume I M) - ∑ i ∈ F, S.coef f i ^ 2 := by
  let μ := riemannianVolume I M
  set a : S.ι → ℝ := fun i ↦ S.coef f i
  set Sf : M → ℝ := fun x ↦ ∑ i ∈ F, a i * S.φ i x with hSf
  change ∫ x, (Sf x - f x) ^ 2 ∂μ = (∫ x, f x ^ 2 ∂μ) - ∑ i ∈ F, a i ^ 2
  have hcφ : ∀ i, Continuous (S.φ i) := S.continuous_φ
  have hφ : ∀ i, MemLp (S.φ i) 2 μ := fun i ↦
    (hcφ i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hSfc : Continuous Sf := by simp only [hSf]; fun_prop
  have hSfL : MemLp Sf 2 μ :=
    hSfc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hself : ∫ x, Sf x * Sf x ∂μ = ∑ i ∈ F, a i ^ 2 := by
    rw [integral_sum_mul_eq_sum_mul_coef S hSfL F a]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hco : S.coef Sf i = a i := by
      refine (integral_sum_mul_eq_sum_mul_coef S (hφ i) F a).trans ?_
      simp only [SpectralSystem.coef, S.integral_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, ite_eq_left hi]
    rw [hco, sq]
  have hcross : ∫ x, Sf x * f x ∂μ = ∑ i ∈ F, a i ^ 2 := by
    rw [integral_sum_mul_eq_sum_mul_coef S hf F a]
    exact Finset.sum_congr rfl fun i _ ↦ (sq (a i)).symm
  have i1 : Integrable (fun x ↦ Sf x * Sf x) μ := hSfL.integrable_mul hSfL
  have i2 : Integrable (fun x ↦ Sf x * f x) μ := hSfL.integrable_mul hf
  have i3 : Integrable (fun x ↦ f x ^ 2) μ := hf.integrable_sq
  have e : ∀ x, (Sf x - f x) ^ 2 = Sf x * Sf x - 2 * (Sf x * f x) + f x ^ 2 := fun x ↦ by ring
  have i4 : Integrable (fun x ↦ Sf x * Sf x - 2 * (Sf x * f x)) μ := i1.sub (i2.const_mul 2)
  rw [integral_congr_ae (ae_of_all _ e), integral_add i4 i3, integral_sub i1 (i2.const_mul 2),
    integral_const_mul, hself, hcross]
  ring

/-- If `|d| ≤ (q⁻¹ e + q V) / 2` for all `q > 0` and `e` tends to `0`, then so does `d`. -/
private theorem tendsto_zero_of_forall_abs_le {α : Type*} {l : Filter α} {d e : α → ℝ} {V : ℝ}
    (hV : 0 ≤ V) (he : Tendsto e l (𝓝 0))
    (h : ∀ q : ℝ, 0 < q → ∀ i, |d i| ≤ (q⁻¹ * e i + q * V) / 2) : Tendsto d l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set q : ℝ := ε / (V + 1) with hqdef
  have hq : 0 < q := div_pos hε (by linarith)
  have hqV : q * V ≤ ε := by
    rw [hqdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  filter_upwards [he.eventually_lt_const (mul_pos hq hε)] with i hi
  rw [Real.dist_eq, sub_zero]
  have h1 : q⁻¹ * e i < ε := (inv_mul_lt_iff₀ hq).2 hi
  exact (h q hq i).trans_lt (by linarith)

/-- A weighted Young inequality: if the weight `χ ≥ 0` is `1` where `v ≠ 0`, then
`|∫ w v| ≤ (q⁻¹ ∫ χ w² + q ∫ v²) / 2`. -/
private theorem abs_integral_mul_le_of_cutoff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {χ w v : X → ℝ} (hw : Integrable (fun x ↦ χ x * w x ^ 2) μ) (hv : MemLp v 2 μ)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, v x ≠ 0 → χ x = 1) {q : ℝ} (hq : 0 < q) :
    |∫ x, w x * v x ∂μ| ≤ (q⁻¹ * ∫ x, χ x * w x ^ 2 ∂μ + q * ∫ x, v x ^ 2 ∂μ) / 2 := by
  have i1 : Integrable (fun x ↦ q⁻¹ * (χ x * w x ^ 2)) μ := hw.const_mul _
  have i2 : Integrable (fun x ↦ q * v x ^ 2) μ := hv.integrable_sq.const_mul _
  have hle : ∀ x, ‖w x * v x‖ ≤ (q⁻¹ * (χ x * w x ^ 2) + q * v x ^ 2) / 2 := by
    intro x
    by_cases hx : v x = 0
    · rw [hx, mul_zero, norm_zero]
      have := mul_nonneg (inv_nonneg.2 hq.le) (mul_nonneg (hχ0 x) (sq_nonneg (w x)))
      positivity
    · rw [hχ1 x hx, one_mul, Real.norm_eq_abs, abs_mul, le_div_iff₀ two_pos]
      have h1 := mul_nonneg (inv_nonneg.2 hq.le) (sq_nonneg (|w x| - q * |v x|))
      have h2 : q⁻¹ * (|w x| - q * |v x|) ^ 2 =
          q⁻¹ * w x ^ 2 + q * v x ^ 2 - |w x| * |v x| * 2 := by
        rw [← sq_abs (w x), ← sq_abs (v x)]
        field_simp
        ring
      linarith
  have i3 : Integrable (fun x ↦ (q⁻¹ * (χ x * w x ^ 2) + q * v x ^ 2) / 2) μ :=
    (i1.add i2).div_const 2
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le i3 (ae_of_all _ hle)).trans_eq ?_
  rw [integral_div, integral_add i1 i2, integral_const_mul, integral_const_mul]

omit [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A smooth cut-off `θ ∘ ψ` adapted to the distance to a set `A`, with `‖∇ψ‖ ≤ C`: it vanishes on
`A`, and `θ (ψ - b) = 1` where the distance to `A` is at least `b + 3δ`. -/
private theorem exists_cutoff_of_smooth_approx {C : ℝ}
    (happ : ∀ f : M → ℝ, (∀ x y, |f x - f y| ≤ dist x y) → ∀ δ : ℝ, 0 < δ →
      ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ ∧ (∀ x, |ψ x - f x| ≤ δ) ∧ ∀ x, ‖mgradient I ψ x‖ ≤ C)
    (A : Set M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ψ : M → ℝ) (θ : ℝ → ℝ), ContMDiff I 𝓘(ℝ) ∞ ψ ∧ (∀ x, ‖mgradient I ψ x‖ ≤ C) ∧
      ContDiff ℝ ∞ θ ∧ Monotone θ ∧ (∀ y, 0 ≤ θ y) ∧ (∀ y, θ y ≤ 1) ∧
      (∀ x ∈ A, θ (ψ x) = 0) ∧ ∀ x b, b + 3 * δ ≤ Metric.infDist x A → θ (ψ x - b) = 1 := by
  obtain ⟨ψ₀, hψ₀, happrox, hgrad⟩ := happ (fun x ↦ Metric.infDist x A) (fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
      (Metric.lipschitz_infDist_pt A).dist_le_mul x y) δ hδ
  refine ⟨fun x ↦ ψ₀ x - δ, fun y ↦ Real.smoothTransition (y / δ), hψ₀.sub contMDiff_const,
    fun x ↦ ?_, Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ),
    fun a b hab ↦ Real.smoothTransition.monotone (div_le_div_of_nonneg_right hab hδ.le),
    fun y ↦ Real.smoothTransition.nonneg _, fun y ↦ Real.smoothTransition.le_one _,
    fun x hx ↦ ?_, fun x b hb ↦ ?_⟩
  · rw [mgradient_sub_const]
    exact hgrad x
  · refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hδ.le)
    have := (abs_le.1 (happrox x)).2
    rw [Metric.infDist_zero_of_mem hx] at this
    linarith
  · refine Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 ?_)
    have h1 := (abs_le.1 (happrox x)).1
    linarith

/-- A product of two square summable families and a bounded one is summable. -/
private theorem summable_mul_mul_of_abs_le_one {ι : Type*} {c a b : ι → ℝ}
    (ha : Summable fun i ↦ a i ^ 2) (hb : Summable fun i ↦ b i ^ 2) (hc : ∀ i, |c i| ≤ 1) :
    Summable fun i ↦ c i * a i * b i := by
  refine Summable.of_norm_bounded ((ha.add hb).div_const 2) fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 : |c i| * |a i| * |b i| ≤ |a i| * |b i| :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (hc i)) (abs_nonneg _)
  have h2 := two_mul_le_add_sq (|a i|) (|b i|)
  rw [sq_abs, sq_abs] at h2
  linarith

/-- Finite propagation speed for `cos (t √Δ)`. -/
theorem SpectralSystem.IsLaplace.exists_hasPropagation [IsRiemannianManifold I M]
    (h : S.IsLaplace I) :
    ∃ c : ℝ, 0 < c ∧ S.HasPropagation c := by
  obtain ⟨C, hC, happ⟩ := exists_smooth_approx I M
  refine ⟨C, hC, fun f v hf hv t r htr hsep ↦ ?_⟩
  -- the cosine is even
  obtain ⟨s, hs, hsr, hcos⟩ : ∃ s : ℝ, 0 ≤ s ∧ C * s < r ∧
      ∀ i, Real.cos (t * S.freq i) = Real.cos (s * S.freq i) := by
    refine ⟨|t|, abs_nonneg t, htr, fun i ↦ ?_⟩
    rcases abs_choice t with e | e
    · rw [e]
    · rw [e, neg_mul, Real.cos_neg]
  simp only [hcos]
  let μ := riemannianVolume I M
  rcases Set.eq_empty_or_nonempty {x | f x ≠ 0} with hA | hA
  · have hf0 : ∀ x, f x = 0 := fun x ↦ by
      by_contra hx
      exact Set.notMem_empty x (hA ▸ hx)
    simp [SpectralSystem.coef, hf0]
  set A : Set M := {x | f x ≠ 0}
  set δ : ℝ := (r - C * s) / 4 with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]
    linarith
  obtain ⟨ψ, θ, hψ, hψa, hθ, hθm, hθ0, hθ1, hθψ, hθψv⟩ :=
    exists_cutoff_of_smooth_approx happ A hδ
  have hθf : ∀ x, f x ≠ 0 → θ (ψ x) = 0 := hθψ
  have hθv : ∀ x, v x ≠ 0 → θ (ψ x - C * s) = 1 := fun x hx ↦
    hθψv x (C * s) ((Metric.le_infDist hA).2 fun y hy ↦ by
      have := hsep y x hy hx
      rw [dist_comm]
      linarith)
  -- the partial sums
  set a : S.ι → ℝ := fun i ↦ S.coef f i
  set b : S.ι → ℝ := fun i ↦ S.coef v i with hbdef
  set Sf : Finset S.ι → M → ℝ := fun F x ↦ ∑ i ∈ F, a i * S.φ i x with hSf
  set w : Finset S.ι → M → ℝ := fun F x ↦
    ∑ i ∈ F, a i * Real.cos (s * S.freq i) * S.φ i x with hwdef
  have hint : ∀ g : M → ℝ, Continuous g → Integrable g μ := fun g hg ↦
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcφ : ∀ i, Continuous (S.φ i) := S.continuous_φ
  have hSfc : ∀ F, Continuous (Sf F) := fun F ↦ by simp only [hSf]; fun_prop
  have hwc : ∀ F, Continuous (w F) := fun F ↦ by simp only [hwdef]; fun_prop
  have hSfL : ∀ F, MemLp (Sf F) 2 μ := fun F ↦
    (hSfc F).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set e : Finset S.ι → ℝ := fun F ↦ ∫ x, θ (ψ x - C * s) * w F x ^ 2 ∂μ
  have hθt : Continuous fun x ↦ θ (ψ x - C * s) :=
    hθ.continuous.comp (hψ.continuous.sub continuous_const)
  have he0 : ∀ F, 0 ≤ e F := fun F ↦ integral_nonneg fun x ↦ mul_nonneg (hθ0 _) (sq_nonneg _)
  have hele : ∀ F, e F ≤ (∫ x, f x ^ 2 ∂μ) - ∑ i ∈ F, a i ^ 2 := by
    intro F
    refine (h.energy_le hψ hψa hθ hθm hθ0 F a hs).trans ?_
    rw [← integral_sq_partialSum_sub S hf F]
    have hle : ∀ x, θ (ψ x) * (∑ i ∈ F, a i * S.φ i x) ^ 2 ≤ (Sf F x - f x) ^ 2 := by
      intro x
      by_cases hx : f x = 0
      · rw [hx, sub_zero]
        exact mul_le_of_le_one_left (sq_nonneg _) (hθ1 _)
      · rw [hθf x hx, zero_mul]
        exact sq_nonneg _
    have hi : Integrable (fun x ↦ θ (ψ x) * (∑ i ∈ F, a i * S.φ i x) ^ 2) μ :=
      hint _ ((hθ.continuous.comp hψ.continuous).mul ((hSfc F).pow 2))
    exact integral_mono hi ((hSfL F).sub hf).integrable_sq hle
  have hetend : Tendsto e atTop (𝓝 0) := by
    have hsub : Tendsto (fun F : Finset S.ι ↦ (∫ x, f x ^ 2 ∂μ) - ∑ i ∈ F, a i ^ 2) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun F : Finset S.ι ↦ ∑ i ∈ F, a i ^ 2) atTop (𝓝 (∫ x, f x ^ 2 ∂μ)) :=
        h.complete f hf
      have h2 := h1.const_sub (∫ x, f x ^ 2 ∂μ)
      rwa [sub_self] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsub he0 hele
  set V : ℝ := ∫ x, v x ^ 2 ∂μ
  have hV : 0 ≤ V := integral_nonneg fun x ↦ sq_nonneg _
  have hbound : ∀ q : ℝ, 0 < q → ∀ F : Finset S.ι,
      |∑ i ∈ F, Real.cos (s * S.freq i) * a i * b i| ≤ (q⁻¹ * e F + q * V) / 2 := by
    intro q hq F
    have hsumeq : ∑ i ∈ F, Real.cos (s * S.freq i) * a i * b i = ∫ x, w F x * v x ∂μ := by
      rw [integral_sum_mul_eq_sum_mul_coef S hv F fun i ↦ a i * Real.cos (s * S.freq i)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hbdef]; ring
    rw [hsumeq]
    exact abs_integral_mul_le_of_cutoff (hint _ (hθt.mul ((hwc F).pow 2))) hv
      (fun x ↦ hθ0 _) hθv hq
  have htend : Tendsto (fun F : Finset S.ι ↦ ∑ i ∈ F, Real.cos (s * S.freq i) * a i * b i)
      atTop (𝓝 0) := tendsto_zero_of_forall_abs_le hV hetend hbound
  have hsummable : Summable fun i ↦ Real.cos (s * S.freq i) * a i * b i :=
    summable_mul_mul_of_abs_le_one (h.complete f hf).summable (h.complete v hv).summable
      fun i ↦ Real.abs_cos_le_one _
  exact tendsto_nhds_unique hsummable.hasSum htend

end AnalysisToolkit.Spectral
