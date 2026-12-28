/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Charts
public import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic

/-!
# Smooth approximation of Lipschitz functions with bounded gradient

On a compact Riemannian manifold without boundary there is `C` such that every function with
Lipschitz constant `1` is uniformly approximated by smooth functions with `‖∇ψ‖ ≤ C`.

## Main results

* `exists_contMDiff_norm_mgradient_le_of_lipschitzWith`.

## Implementation notes

* The mollification is Tau Ceti's `LipschitzWith.exists_contDiff_lipschitzWith_dist_lt`, so the
  approximation is at distance `min 1 δ`.
* The constant is not the optimal one, `1`.

**Provenance.** First part of `BeurlingLandau/Manifold/Propagation.lean` of MR2956935 (same author,
Apache-2.0); long proof divided.
-/

public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal NNReal Topology Manifold InnerProductSpace

namespace AnalysisToolkit.Spectral

open RiemannianManifold

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [CompactSpace M] in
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

omit [I.Boundaryless] [CompactSpace M]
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

omit [FiniteDimensional ℝ E] [CompactSpace M]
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

omit [I.Boundaryless] in
/-- A compact manifold has a finite smooth partition of unity subordinate to a finite subfamily of
an open cover `U p ∋ p`, with a uniform bound for the gradients. -/
private theorem exists_partition_norm_mgradient_le (U : M → Set M)
    (hUo : ∀ p, IsOpen (U p)) (hpU : ∀ p, p ∈ U p) :
    ∃ (t : Finset M) (χ : SmoothPartitionOfUnity t I M Set.univ) (D : t → ℝ),
      χ.IsSubordinate (fun k : t ↦ U k) ∧ (∀ x, ∑ k : t, χ k x = 1) ∧
        ∀ (k : t) x, ‖mgradient I (χ k) x‖ ≤ D k := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun p _ ↦ Set.mem_iUnion.2 ⟨p, hpU p⟩)
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (isClosed_univ (X := M))
    (fun k : t ↦ U k) (fun k ↦ hUo k) (fun x hx ↦ by
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (ht hx)
      exact Set.mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩)
  have hsum : ∀ x, ∑ k : t, χ k x = 1 := fun x ↦ by
    rw [← finsum_eq_sum_of_fintype]
    exact χ.sum_eq_one (Set.mem_univ x)
  have hbound : ∀ k : t, ∃ D : ℝ, ∀ x, ‖mgradient I (χ k) x‖ ≤ D := by
    intro k
    obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_norm_mgradient (I := I) ((χ k).contMDiff.of_le (by simp))).continuousOn
    exact ⟨D, fun x ↦ by simpa only [norm_norm] using hD x (Set.mem_univ x)⟩
  choose D hD using hbound
  exact ⟨t, χ, D, hχ, hsum, hD⟩

omit [CompactSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The gradient of a `K`-Lipschitz smooth function of the chart is bounded by `C K`, where `C`
bounds the gradient by the derivative in the chart. -/
private theorem norm_mgradient_comp_extChartAt_le {p x : M} (hx : x ∈ (extChartAt I p).source)
    {G : E → ℝ} (hG : ContDiff ℝ ∞ G) {K : ℝ≥0} (hGl : LipschitzWith K G) {C : ℝ} (hC : 0 ≤ C)
    (hgrad : ∀ f : M → ℝ, MDifferentiableAt I 𝓘(ℝ) f ((extChartAt I p).symm (extChartAt I p x)) →
      ‖mgradient I f ((extChartAt I p).symm (extChartAt I p x))‖ ≤
        C * ‖fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p x)‖) :
    ‖mgradient I (fun y ↦ G (extChartAt I p y)) x‖ ≤ C * K := by
  set g : M → ℝ := fun y ↦ G (extChartAt I p y) with hg
  have hzx : (extChartAt I p).symm (extChartAt I p x) = x := (extChartAt I p).left_inv hx
  have hzt := (extChartAt I p).map_source hx
  have hd : MDifferentiableAt I 𝓘(ℝ) g ((extChartAt I p).symm (extChartAt I p x)) := by
    rw [hzx]
    have hx' : x ∈ (chartAt H p).source := by simpa only [extChartAt_source] using hx
    exact (hG.contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' (n := ∞) hx')
      ).mdifferentiableAt (by simp)
  have h1 := hgrad g hd
  rw [hzx] at h1
  have h2 : g ∘ (extChartAt I p).symm =ᶠ[𝓝 (extChartAt I p x)] G := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hzt] with y hy
    simp only [hg, Function.comp_apply, (extChartAt I p).right_inv hy]
  rw [h2.fderiv_eq] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hGl) hC)

omit [CompactSpace M] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Functions that are smooth and `ε`-close to `f` on the supports of a partition of unity `χ` glue
to a smooth function `∑ χ g` that is `ε`-close to `f`. -/
private theorem contMDiff_sum_mul_and_abs_sub_le {κ : Type*} [Fintype κ] {χ g : κ → M → ℝ}
    (hχs : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k)) (hχ0 : ∀ k x, 0 ≤ χ k x) (hsum : ∀ x, ∑ k, χ k x = 1)
    (hgs : ∀ (k : κ) x, x ∈ tsupport (χ k) → ContMDiffAt I 𝓘(ℝ) ∞ (g k) x) {f : M → ℝ} {ε : ℝ}
    (hgf : ∀ (k : κ) x, x ∈ tsupport (χ k) → |g k x - f x| ≤ ε) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ∑ k, χ k x * g k x) ∧
      ∀ x, |(∑ k, χ k x * g k x) - f x| ≤ ε := by
  have hprod : ∀ k : κ, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ χ k x * g k x) := by
    intro k x
    by_cases hx : x ∈ tsupport (χ k)
    · exact (hχs k x).mul (hgs k x hx)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
  refine ⟨contMDiff_finsetSum fun k _ ↦ hprod k, fun x ↦ ?_⟩
  have e : (∑ k, χ k x * g k x) - f x = ∑ k, χ k x * (g k x - f x) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [e]
  calc |∑ k, χ k x * (g k x - f x)| ≤ ∑ k, χ k x * ε := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hχ0 k x)]
        by_cases hx : x ∈ tsupport (χ k)
        · exact mul_le_mul_of_nonneg_left (hgf k x hx) (hχ0 k x)
        · simp [image_eq_zero_of_notMem_tsupport hx]
    _ = ε := by rw [← Finset.sum_mul, hsum, one_mul]

variable (I M) in
/-- Functions with Lipschitz constant 1 are uniformly approximated by smooth functions with a
uniform bound for the gradient. -/
theorem exists_contMDiff_norm_mgradient_le_of_lipschitzWith [IsRiemannianManifold I M] :
    ∃ C : ℝ, 0 < C ∧ ∀ f : M → ℝ, LipschitzWith 1 f → ∀ δ : ℝ, 0 < δ →
      ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ ∧ (∀ x, |ψ x - f x| ≤ δ) ∧ ∀ x, ‖mgradient I ψ x‖ ≤ C := by
  choose r C hr hC _ hdist hgrad using exists_chart_dist_mgradient (I := I) (M := M)
  set U : M → Set M := fun p ↦
    (extChartAt I p).source ∩ extChartAt I p ⁻¹' Metric.ball (extChartAt I p p) (r p)
  have hUo : ∀ p, IsOpen (U p) := fun p ↦
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      Metric.isOpen_ball
  have hpU : ∀ p, p ∈ U p := fun p ↦ ⟨mem_extChartAt_source p, Metric.mem_ball_self (hr p)⟩
  obtain ⟨t, χ, D, hχ, hsum, hD⟩ := exists_partition_norm_mgradient_le (I := I) U hUo hpU
  have hχs : ∀ k : t, ContMDiff I 𝓘(ℝ) ∞ (χ k) := fun k ↦ (χ k).contMDiff
  have hD0 : ∀ k, 0 ≤ D k := fun k ↦ (norm_nonneg _).trans (hD k k)
  set C₀ : ℝ := ∑ k : t, C k
  have hC₀0 : 0 ≤ C₀ := Finset.sum_nonneg fun k _ ↦ (hC k).le
  have hCle : ∀ k : t, C k ≤ C₀ := fun k ↦
    Finset.single_le_sum (f := fun k : t ↦ C k) (fun k _ ↦ (hC k).le) (Finset.mem_univ k)
  set D₀ : ℝ := ∑ k : t, D k
  have hD₀0 : 0 ≤ D₀ := Finset.sum_nonneg fun k _ ↦ hD0 k
  refine ⟨C₀ * C₀ + D₀ + 1, by positivity, fun f hf δ hδ ↦ ?_⟩
  have hf' : ∀ x y, |f x - f y| ≤ dist x y := fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using hf.dist_le_mul x y
  set ε : ℝ := min 1 δ
  have hε : 0 < ε := lt_min one_pos hδ
  have hF : ∀ k : t, ∃ G : E → ℝ, ContDiff ℝ ∞ G ∧ LipschitzWith C₀.toNNReal G ∧
      ∀ x ∈ U k, |G (extChartAt I (k : M) x) - f x| ≤ ε := fun k ↦
    exists_contDiff_lipschitzWith_near_chart hf' (k : M) (hr k) hC₀0
      (fun x hx y hy ↦ (hdist k x hx y hy).trans
        (mul_le_mul_of_nonneg_right (hCle k) (norm_nonneg _))) hε
  choose G hG hGl hGf using hF
  set g : t → M → ℝ := fun k x ↦ G k (extChartAt I (k : M) x)
  have hsupp : ∀ (k : t) x, x ∈ tsupport (χ k) → x ∈ U k := fun k x hx ↦ hχ k hx
  have hgs : ∀ (k : t) x, x ∈ tsupport (χ k) → ContMDiffAt I 𝓘(ℝ) ∞ (g k) x := by
    intro k x hx
    have hx' : x ∈ (chartAt H (k : M)).source := by
      simpa only [extChartAt_source] using (hsupp k x hx).1
    exact (hG k).contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' hx')
  obtain ⟨hψs, hψf⟩ := contMDiff_sum_mul_and_abs_sub_le (I := I) (f := f) (ε := ε) hχs
    (fun k x ↦ χ.nonneg k x) hsum hgs fun k x hx ↦ hGf k x (hsupp k x hx)
  refine ⟨_, hψs, fun x ↦ (hψf x).trans (min_le_right _ _), fun x ↦ ?_⟩
  refine (norm_mgradient_sum_mul_le (I := I) hχs (fun k x ↦ χ.nonneg k x) hsum hgs x
    (c := f x) (A := C₀ * C₀) (D := D) (fun k hx ↦ ?_)
    (fun k hx ↦ (hGf k x (hsupp k x hx)).trans (min_le_left _ _)) fun k ↦ hD k x).trans
    (le_add_of_nonneg_right zero_le_one)
  have hxU := hsupp k x hx
  have hzc : extChartAt I (k : M) x ∈
      Metric.closedBall (extChartAt I (k : M) k) (2 * r k) :=
    Metric.mem_closedBall.2 ((Metric.mem_ball.1 hxU.2).le.trans (by linarith [hr k]))
  refine (norm_mgradient_comp_extChartAt_le hxU.1 (hG k) (hGl k) (hC k).le
    (hgrad k _ hzc)).trans ?_
  rw [Real.coe_toNNReal _ hC₀0]
  exact mul_le_mul_of_nonneg_right (hCle k) hC₀0

end AnalysisToolkit.Spectral
