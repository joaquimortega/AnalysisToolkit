/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Charts
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Seminorm
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# The Laplacian is continuous for the weak Whitney `C²` topology

## Main result

* `AnalysisToolkit.RiemannianManifold.eventually_nhds_zero_abs_laplaceBeltrami_lt`: for a compact
  set `L` and `ε > 0`, the functions `g` of class `C²` with `|g| < ε` and `|Δg| < ε` on `L` form a
  neighbourhood of `0` in the weak Whitney `C²` topology of `C^2⟮I, M; ℝ⟯`.

The proof reads the Laplacian in finitely many charts, where it is
`∑ g^{ij} ∂_i ∂_j F + ∑ b_j ∂_j F` with continuous coefficients
(`AnalysisToolkit.RiemannianManifold.exists_laplaceBeltrami_chart`).

**Provenance.** MR4929479, `Monotonicity/Geometry/LaplacianContinuity.lean`; the lemmas on the
Laplacian in a chart are now in `AnalysisToolkit.Manifold.Charts`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold TauCeti.ManifoldWeakWhitney

namespace AnalysisToolkit.RiemannianManifold

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### The estimate on a compact set -/

/-- A second directional derivative is bounded by the norm of the second derivative. -/
private theorem abs_fderiv_fderiv_apply_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → ℝ} {z : X} (hF : ContDiffAt ℝ 2 F z) {r : ℝ} (hr : ‖iteratedFDeriv ℝ 2 F z‖ ≤ r)
    (v w : X) : |fderiv ℝ (fun y ↦ fderiv ℝ F y w) z v| ≤ r * (‖v‖ * ‖w‖) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by rw [one_add_one_eq_two])).differentiableAt one_ne_zero
  have h : fderiv ℝ (fun y ↦ fderiv ℝ F y w) z v = iteratedFDeriv ℝ 2 F z ![v, w] := by
    rw [fderiv_clm_apply hD (differentiableAt_const _), iteratedFDeriv_two_apply]
    simp
  rw [h, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  rw [Fin.prod_univ_two]
  exact mul_le_mul_of_nonneg_right hr (by positivity)

/-- In the chart at `p`, on a compact set of the chart, the Laplacian is bounded by the first and
second derivatives of the function in the chart. -/
private theorem exists_abs_laplaceBeltrami_le (p : M) {K : Set E} (hK : IsCompact K)
    (hKp : K ⊆ (extChartAt I p).target) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ K, ∀ f : M → ℝ, ContMDiffAt I 𝓘(ℝ) 2 f ((extChartAt I p).symm z) →
      ∀ r : ℝ, ‖iteratedFDeriv ℝ 1 (f ∘ (extChartAt I p).symm) z‖ ≤ r →
        ‖iteratedFDeriv ℝ 2 (f ∘ (extChartAt I p).symm) z‖ ≤ r →
        |laplaceBeltrami I f ((extChartAt I p).symm z)| ≤ A * r := by
  have : IsManifold I (((⊤ : ℕ∞) : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I ((⊤ : ℕ∞) : ℕ∞ω) M)
  obtain ⟨b, hb, hΔ⟩ := exists_laplaceBeltrami_chart (I := I) p
  set bs := finBasis ℝ E
  set g := fun z i j ↦
    Riemannian.Tensor.chartInvGramMatrix (I := I) p ((extChartAt I p).symm z) i j
  have hbase : MapsTo (extChartAt I p).symm (extChartAt I p).target
      (trivializationAt E (TangentSpace I) p).baseSet :=
    fun _ hz ↦ TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz
  have hgc : ContinuousOn g K := by
    refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
    exact ((Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) p i j
      ).continuousOn.comp (continuousOn_extChartAt_symm p) hbase).mono hKp
  obtain ⟨Cg, hCg⟩ := hK.exists_bound_of_continuousOn hgc
  obtain ⟨Cb, hCb⟩ := hK.exists_bound_of_continuousOn (hb.mono hKp)
  refine ⟨∑ i, ∑ j, max Cg 0 * (‖bs i‖ * ‖bs j‖) + ∑ j, max Cb 0 * ‖bs j‖, by positivity,
    fun z hz f hf r h1 h2 ↦ ?_⟩
  set F := f ∘ (extChartAt I p).symm
  have : 0 ≤ r := (norm_nonneg _).trans h1
  have hF2 : ContDiffAt ℝ 2 F z :=
    ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_mem_target hf (hKp hz)
  have hfst (j) : |fderiv ℝ F z (bs j)| ≤ r * ‖bs j‖ := by
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    rwa [← norm_iteratedFDeriv_one]
  have hsnd (i j) : |fderiv ℝ (fun y ↦ fderiv ℝ F y (bs j)) z (bs i)| ≤
      r * (‖bs i‖ * ‖bs j‖) := abs_fderiv_fderiv_apply_le hF2 h2 _ _
  have hgb (i j) : |g z i j| ≤ max Cg 0 := by
    rw [← Real.norm_eq_abs]
    exact ((norm_le_pi_norm (g z i) j).trans (norm_le_pi_norm (g z) i)).trans
      ((hCg z hz).trans (le_max_left _ _))
  have hbb (j) : |b z j| ≤ max Cb 0 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (b z) j).trans ((hCb z hz).trans (le_max_left _ _))
  rw [hΔ z (hKp hz) f hf, add_mul, Finset.sum_mul, Finset.sum_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    refine (mul_le_mul (hgb i j) (hsnd i j) (abs_nonneg _) (le_max_right _ _)).trans_eq ?_
    ring
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    refine (mul_le_mul (hbb j) (hfst j) (abs_nonneg _) (le_max_right _ _)).trans_eq ?_
    ring

/-- The neighbourhood of `0` given by one chart: the function and its Laplacian are small on a
compact set of the chart. -/
private theorem eventually_nhds_zero_chart (p : M) {K : Set E} (hK : IsCompact K)
    (hKp : K ⊆ (extChartAt I p).target) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g : C^2⟮I, M; 𝓘(ℝ), ℝ⟯ in 𝓝 0, ∀ z ∈ K,
      |g ((extChartAt I p).symm z)| < ε ∧
        |laplaceBeltrami I g ((extChartAt I p).symm z)| < ε := by
  obtain ⟨A, hA, hle⟩ := exists_abs_laplaceBeltrami_le (I := I) p hK hKp
  set r : ℝ := ε / (A + 1) with hrdef
  have hr0 : 0 < r := div_pos hε (by linarith)
  have hrε : r ≤ ε := div_le_self hε.le (by linarith)
  have hAr : A * r < ε := by
    rw [hrdef, mul_div_assoc', div_lt_iff₀ (by linarith)]
    linarith [mul_comm A ε]
  set K' : TopologicalSpace.Compacts (extChartAt I p).target :=
    ⟨Subtype.val ⁻¹' K, Topology.IsInducing.subtypeVal.isCompact_preimage' hK
      (by rwa [Subtype.range_val])⟩
  have key (m : ℕ) (hm : (m : ℕ∞ω) ≤ 2) : ∀ᶠ g : C^2⟮I, M; 𝓘(ℝ), ℝ⟯ in 𝓝 0,
      ContMDiffMap.chartDerivativeSeminorm p K' m hm g < r := by
    have := (ContMDiffMap.continuous_chartDerivativeSeminorm (F := ℝ) (n := 2) p K' m
      hm).tendsto 0
    rw [map_zero] at this
    exact this.eventually_lt_const hr0
  filter_upwards [key 0 (by simp), key 1 one_le_two, key 2 le_rfl] with g h0 h1 h2 z hz
  have hzp := hKp hz
  have hzK : (⟨z, hzp⟩ : (extChartAt I p).target) ∈ K' := hz
  have hjet (m : ℕ) (hm : (m : ℕ∞ω) ≤ 2)
      (h : ContMDiffMap.chartDerivativeSeminorm p K' m hm g < r) :
      ‖ContMDiffMap.chartIteratedFDeriv g p m hm ⟨z, hzp⟩‖ < r :=
    (ContMDiffMap.chartDerivativeSeminorm_lt_iff p K' m hm g hr0).1 h _ hzK
  have hjet' (m : ℕ) (hm : (m : ℕ∞ω) ≤ 2)
      (h : ContMDiffMap.chartDerivativeSeminorm p K' m hm g < r) :
      ‖iteratedFDeriv ℝ m (g ∘ (extChartAt I p).symm) z‖ < r := by
    have := hjet m hm h
    rwa [ContMDiffMap.chartIteratedFDeriv_self_target_apply,
      iteratedFDerivWithin_of_isOpen m (isOpen_extChartAt_target p) hzp] at this
  constructor
  · have := hjet 0 (by simp) h0
    rw [ContMDiffMap.norm_chartIteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this.trans_le hrε
  · exact (hle z hz g (g.contMDiff _) r (hjet' 1 one_le_two h1).le
      (hjet' 2 le_rfl h2).le).trans_lt hAr

/-- **The Laplacian on a compact set is controlled by the weak Whitney `C²` topology.** For a
compact set `L` and `ε > 0`, the functions with `|g| < ε` and `|Δg| < ε` on `L` form a
neighbourhood of `0`. -/
theorem eventually_nhds_zero_abs_laplaceBeltrami_lt {L : Set M} (hL : IsCompact L) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ g : C^2⟮I, M; 𝓘(ℝ), ℝ⟯ in 𝓝 0, ∀ x ∈ L, |g x| < ε ∧ |laplaceBeltrami I g x| < ε := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  refine hL.induction_on (p := fun S ↦ ∀ᶠ g : C^2⟮I, M; 𝓘(ℝ), ℝ⟯ in 𝓝 0,
    ∀ x ∈ S, |g x| < ε ∧ |laplaceBeltrami I g x| < ε) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ _ h ↦ h.elim
  · exact fun S T hST h ↦ h.mono fun g hg x hx ↦ hg x (hST hx)
  · intro S T hS hT
    filter_upwards [hS, hT] with g h1 h2 x hx
    exact hx.elim (h1 x) (h2 x)
  · intro p _
    have htarget : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) :=
      (isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)
    obtain ⟨K, hK, hKp, hKc⟩ := local_compact_nhds htarget
    have hN : (extChartAt I p).source ∩ extChartAt I p ⁻¹' K ∈ 𝓝 p :=
      inter_mem (extChartAt_source_mem_nhds p) ((continuousAt_extChartAt p).preimage_mem_nhds hK)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds hN, ?_⟩
    filter_upwards [eventually_nhds_zero_chart (I := I) p hKc hKp hε] with g hg x hx
    have := hg _ hx.2
    rwa [(extChartAt I p).left_inv hx.1] at this

end AnalysisToolkit.RiemannianManifold
