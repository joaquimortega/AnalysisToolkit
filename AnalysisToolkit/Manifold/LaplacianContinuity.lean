/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Superlevel.Defs
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Seminorm
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence

/-!
# The Laplacian is continuous for the weak Whitney `C²` topology

On a compact set, a neighbourhood of `0` in the weak Whitney `C²` topology controls a function and
its Laplacian. The proof reads the Laplacian in finitely many charts, where it is
`∑ g^{ij} ∂_i ∂_j F + ∑ b_j ∂_j F` with continuous coefficients.

The formula in a chart is copied from the project `MR2956935`, file
`BeurlingLandau/Manifold/Chart.lean` (same author and license).
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold TauCeti.ManifoldWeakWhitney

namespace AnalysisToolkit.RiemannianManifold

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### The Laplacian in a chart -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A point of the chart at `p` is in the base set of the trivialization of the tangent bundle at
`p`. -/
private theorem extChartAt_symm_mem_baseSet (p : M) {x : E} (hx : x ∈ (extChartAt I p).target) :
    (extChartAt I p).symm x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet]
  exact extChartAt_symm_mem_chart_source hx

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] in
/-- The coefficients `√|g| g^{kj}` of the Laplacian are smooth in the chart. -/
private theorem contDiffOn_chartVolumeDensity_mul_chartInvGramMatrix (p : M)
    (k j : Fin (finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun z ↦ chartVolumeDensity (I := I) p ((extChartAt I p).symm z) *
      Riemannian.Tensor.chartInvGramMatrix (I := I) p ((extChartAt I p).symm z) k j)
      (extChartAt I p).target := by
  have : IsManifold I (((⊤ : ℕ∞) : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I ((⊤ : ℕ∞) : ℕ∞ω) M)
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I p).symm (extChartAt I p).target :=
    contMDiffOn_extChartAt_symm p
  have hρ : ContMDiffOn I 𝓘(ℝ) ∞ (chartVolumeDensity (I := I) p)
      (trivializationAt E (TangentSpace I) p).baseSet :=
    contMDiffOn_chartVolumeDensity (I := I) (n := ∞) p
  have hg : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ Riemannian.Tensor.chartInvGramMatrix (I := I) p y k j)
      (trivializationAt E (TangentSpace I) p).baseSet :=
    Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) p k j
  have hbase : Set.MapsTo (extChartAt I p).symm (extChartAt I p).target
      (trivializationAt E (TangentSpace I) p).baseSet :=
    fun _ hz ↦ extChartAt_symm_mem_baseSet p hz
  exact ((hρ.comp hsymm hbase).contDiffOn).mul (hg.comp hsymm hbase).contDiffOn

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The flux of the gradient through the coordinate hyperplanes, in the chart. -/
private theorem chartFlux_mgradient (p : M) (f : M → ℝ) {z : E}
    (hz : z ∈ (extChartAt I p).target) (k : Fin (finrank ℝ E)) :
    (finBasis ℝ E).chartFlux (chartVolumeDensity (I := I) p) p (mgradient I f) k z =
      ∑ j, chartVolumeDensity (I := I) p ((extChartAt I p).symm z) *
        Riemannian.Tensor.chartInvGramMatrix (I := I) p ((extChartAt I p).symm z) k j *
        fderiv ℝ (f ∘ (extChartAt I p).symm) z (finBasis ℝ E j) := by
  set φ := extChartAt I p
  set bs := finBasis ℝ E
  set g := fun y ↦ Riemannian.Tensor.chartInvGramMatrix (I := I) p y
  set D : Fin (finrank ℝ E) → E → ℝ := fun j z ↦ fderiv ℝ (f ∘ φ.symm) z (bs j)
  have hsrc : φ.symm z ∈ (chartAt H p).source := extChartAt_symm_mem_chart_source hz
  have hfr (j) : mvfderiv I f (φ.symm z)
      (Riemannian.Tensor.chartLocalFrame (I := I) p j (φ.symm z)) = D j z := by
    have := bs.fderivWithin_comp_extChartAt_symm_apply (I := I) p hz f j
    rw [I.range_eq_univ, fderivWithin_univ] at this
    rw [Riemannian.Tensor.chartLocalFrame_def]
    exact this.symm
  have hcoeff : (trivializationAt E (TangentSpace I) p).localFrameCoeff I bs k (φ.symm z)
      (mgradient I f (φ.symm z)) = ∑ j, g (φ.symm z) k j * D j z := by
    have hmem := extChartAt_symm_mem_baseSet (I := I) p hz
    rw [mgradient_def, Riemannian.Tensor.rieszDual_eq_sum_chartLocalFrame (I := I) p hsrc,
      map_sum]
    simp only [map_smul, smul_eq_mul, hfr]
    have hδ (i) : (trivializationAt E (TangentSpace I) p).localFrameCoeff I bs k (φ.symm z)
        (Riemannian.Tensor.chartLocalFrame (I := I) p i (φ.symm z)) =
        if i = k then 1 else 0 := by
      rw [Riemannian.Tensor.chartLocalFrame_def,
        (trivializationAt E (TangentSpace I) p).localFrameCoeff_apply_of_mem_baseSet bs hmem
          ((trivializationAt E (TangentSpace I) p).localFrame bs i) k,
        (trivializationAt E (TangentSpace I) p).localFrame_apply_of_mem_baseSet bs hmem]
      rw [Basis.repr_self, Finsupp.single_apply]
    simp only [hδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  rw [bs.chartFlux_apply_of_mem _ k hz, hcoeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm

omit [FiniteDimensional ℝ E] [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] in
/-- The expression in the chart at `p` of a function of class `C²` is of class `C²`. -/
private theorem contDiffAt_comp_extChartAt_symm (p : M) {x : E} (hx : x ∈ (extChartAt I p).target)
    {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f ((extChartAt I p).symm x)) :
    ContDiffAt ℝ 2 (f ∘ (extChartAt I p).symm) x :=
  (hf.comp x (((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hx)).of_le
      (WithTop.coe_le_coe.2 le_top))).contDiffAt

omit [FiniteDimensional ℝ E] [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] in
/-- The first derivatives of a function of class `C²`, read in the chart at `p`, are
differentiable. -/
private theorem differentiableAt_fderiv_comp_extChartAt_symm (p : M) {x : E}
    (hx : x ∈ (extChartAt I p).target) {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f ((extChartAt I p).symm x)) (v : E) :
    DifferentiableAt ℝ (fun z ↦ fderiv ℝ (f ∘ (extChartAt I p).symm) z v) x :=
  (((contDiffAt_comp_extChartAt_symm p hx hf).fderiv_right (m := 1)
    (by rw [one_add_one_eq_two])).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)

/-- The Laplacian in divergence form in the chart at `p`: `∑ ∂_k (√|g| g^{kj} ∂_j F) = √|g| Δ f`,
where `F = f ∘ φ⁻¹`. -/
private theorem sum_fderiv_chartVolumeDensity_mul_chartInvGramMatrix (p : M) {x : E}
    (hx : x ∈ (extChartAt I p).target) {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f ((extChartAt I p).symm x)) :
    ∑ k, ∑ j, fderiv ℝ (fun z ↦ chartVolumeDensity (I := I) p ((extChartAt I p).symm z) *
        Riemannian.Tensor.chartInvGramMatrix (I := I) p ((extChartAt I p).symm z) k j *
        fderiv ℝ (f ∘ (extChartAt I p).symm) z (finBasis ℝ E j)) x (finBasis ℝ E k) =
      chartVolumeDensity (I := I) p ((extChartAt I p).symm x) *
        laplaceBeltrami I f ((extChartAt I p).symm x) := by
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have : IsManifold I (((⊤ : ℕ∞) : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I ((⊤ : ℕ∞) : ℕ∞ω) M)
  set φ := extChartAt I p
  set bs := finBasis ℝ E
  set ρ : M → ℝ := chartVolumeDensity (I := I) p
  set A : Fin (finrank ℝ E) → Fin (finrank ℝ E) → E → ℝ :=
    fun k j z ↦ ρ (φ.symm z) * Riemannian.Tensor.chartInvGramMatrix (I := I) p (φ.symm z) k j
  set D : Fin (finrank ℝ E) → E → ℝ := fun j z ↦ fderiv ℝ (f ∘ φ.symm) z (bs j)
  have hopen : IsOpen φ.target := isOpen_extChartAt_target p
  have hDd (j) : DifferentiableAt ℝ (D j) x :=
    differentiableAt_fderiv_comp_extChartAt_symm p hx hf _
  have hAd (k j) : DifferentiableAt ℝ (A k j) x :=
    ((contDiffOn_chartVolumeDensity_mul_chartInvGramMatrix (I := I) p k j).differentiableOn
      (by simp)).differentiableAt (hopen.mem_nhds hx)
  have hX : MDiffAt (T% (mgradient I f)) (φ.symm x) :=
    (contMDiffAt_mgradient (I := I) (n := 1) (by rwa [one_add_one_eq_two])).mdifferentiableAt
      one_ne_zero
  have hflux (k) : bs.chartFlux ρ p (mgradient I f) k =ᶠ[𝓝 x]
      fun z ↦ ∑ j, A k j z * D j z := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    exact chartFlux_mgradient p f hz k
  have hder (k) : fderiv ℝ (bs.chartFlux ρ p (mgradient I f) k) x (bs k) =
      ∑ j, fderiv ℝ (fun z ↦ A k j z * D j z) x (bs k) := by
    rw [(hflux k).fderiv_eq, fderiv_fun_sum (A := fun j z ↦ A k j z * D j z)
      fun j _ ↦ (hAd k j).mul (hDd j), sum_apply]
  have hdiv := sum_fderiv_chartFlux_eq_chartVolumeDensity_mul_divergence (I := I) p hx hX
  rwa [Finset.sum_congr rfl fun k _ ↦ hder k, ← laplaceBeltrami_def] at hdiv

/-- The Laplacian in the chart at `p`: `Δ f = ∑ g^{ij} ∂_i ∂_j F + ∑ b_j ∂_j F`, `F = f ∘ φ⁻¹`,
with `b` continuous. -/
private theorem exists_laplaceBeltrami_chart (p : M) :
    ∃ b : E → Fin (finrank ℝ E) → ℝ, ContinuousOn b (extChartAt I p).target ∧
      ∀ x ∈ (extChartAt I p).target, ∀ f : M → ℝ, ContMDiffAt I 𝓘(ℝ) 2 f ((extChartAt I p).symm x) →
        laplaceBeltrami I f ((extChartAt I p).symm x) =
          ∑ i, ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := I) p ((extChartAt I p).symm x) i j *
            fderiv ℝ (fun y ↦ fderiv ℝ (f ∘ (extChartAt I p).symm) y (finBasis ℝ E j)) x
              (finBasis ℝ E i) +
          ∑ j, b x j * fderiv ℝ (f ∘ (extChartAt I p).symm) x (finBasis ℝ E j) := by
  have : IsManifold I (((⊤ : ℕ∞) : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I ((⊤ : ℕ∞) : ℕ∞ω) M)
  set φ := extChartAt I p
  set bs := finBasis ℝ E
  set ρ : M → ℝ := chartVolumeDensity (I := I) p
  set g := fun y ↦ Riemannian.Tensor.chartInvGramMatrix (I := I) p y
  set A : Fin (finrank ℝ E) → Fin (finrank ℝ E) → E → ℝ :=
    fun k j z ↦ ρ (φ.symm z) * g (φ.symm z) k j
  have hopen : IsOpen φ.target := isOpen_extChartAt_target p
  have hbase : Set.MapsTo φ.symm φ.target (trivializationAt E (TangentSpace I) p).baseSet :=
    fun _ hz ↦ extChartAt_symm_mem_baseSet p hz
  have hA (k j) : ContDiffOn ℝ ∞ (A k j) φ.target :=
    contDiffOn_chartVolumeDensity_mul_chartInvGramMatrix p k j
  refine ⟨fun x j ↦ (ρ (φ.symm x))⁻¹ * ∑ k, fderiv ℝ (A k j) x (bs k), ?_, ?_⟩
  · refine continuousOn_pi.2 fun j ↦ ContinuousOn.mul (ContinuousOn.inv₀ ?_ ?_) ?_
    · exact ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) p).continuousOn).comp
        (continuousOn_extChartAt_symm p) hbase
    · exact fun z hz ↦ (chartVolumeDensity_pos (I := I) p (hbase hz)).ne'
    · refine continuousOn_finsetSum _ fun k _ ↦ ContinuousOn.clm_apply ?_ continuousOn_const
      exact (hA k j).continuousOn_fderiv_of_isOpen hopen (WithTop.coe_le_coe.2 le_top)
  · intro x hx f hf
    set D : Fin (finrank ℝ E) → E → ℝ := fun j z ↦ fderiv ℝ (f ∘ φ.symm) z (bs j)
    have hDd (j) : DifferentiableAt ℝ (D j) x :=
      differentiableAt_fderiv_comp_extChartAt_symm p hx hf _
    have hAd (k j) : DifferentiableAt ℝ (A k j) x :=
      ((hA k j).differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hx)
    have hterm (k j) : fderiv ℝ (fun z ↦ A k j z * D j z) x (bs k) =
        A k j x * fderiv ℝ (D j) x (bs k) + D j x * fderiv ℝ (A k j) x (bs k) := by
      rw [fderiv_fun_mul (hAd k j) (hDd j)]
      rfl
    have hdiv := sum_fderiv_chartVolumeDensity_mul_chartInvGramMatrix p hx hf
    rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm k j] at hdiv
    have hρ0 : ρ (φ.symm x) ≠ 0 := (chartVolumeDensity_pos (I := I) p (hbase hx)).ne'
    refine mul_left_cancel₀ hρ0 (hdiv.symm.trans ?_)
    rw [mul_add, Finset.mul_sum]
    simp only [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, mul_inv_cancel_left₀ hρ0, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-! ### The estimate on a compact set -/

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
    fun _ hz ↦ extChartAt_symm_mem_baseSet p hz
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
  have hF2 : ContDiffAt ℝ 2 F z := contDiffAt_comp_extChartAt_symm p (hKp hz) hf
  have hD : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF2.fderiv_right (m := 1) (by rw [one_add_one_eq_two])).differentiableAt one_ne_zero
  have hfst (j) : |fderiv ℝ F z (bs j)| ≤ r * ‖bs j‖ := by
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    rwa [← norm_iteratedFDeriv_one]
  have hsnd (i j) : |fderiv ℝ (fun y ↦ fderiv ℝ F y (bs j)) z (bs i)| ≤
      r * (‖bs i‖ * ‖bs j‖) := by
    have h : fderiv ℝ (fun y ↦ fderiv ℝ F y (bs j)) z (bs i) =
        iteratedFDeriv ℝ 2 F z ![bs i, bs j] := by
      rw [fderiv_clm_apply hD (differentiableAt_const _), iteratedFDeriv_two_apply]
      simp
    rw [h, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Fin.prod_univ_two]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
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
