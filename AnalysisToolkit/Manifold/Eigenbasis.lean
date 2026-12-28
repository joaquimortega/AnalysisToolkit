/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module
public import AnalysisToolkit.Manifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenbasis
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.Order.Northcott.Enumeration

/-!
# Eigenbases of the Laplacian on Riemannian manifolds

Properties and existence of the orthonormal bases of real eigenfunctions of
`AnalysisToolkit.Manifold.Defs` (`IsLaplaceEigenbasis`). Outside the namespace these results need no
`open scoped`.

## Main results

* `IsLaplaceEigenbasis.hasSum_sq_integral_mul` (Parseval),
  `IsLaplaceEigenbasis.finite_setOf_le`, `IsLaplaceEigenbasis.tendsto_lam_atTop`,
  `IsLaplaceEigenbasis.preconnectedSpace`.
* `exists_isLaplaceEigenbasis`: a compact connected manifold of positive dimension has an
  eigenbasis.

**Provenance.** `VasersteinUncertainty/{Manifold,Eigenbasis}.lean` of MR4224354 and
`LinearStatistics/ManifoldElementary.lean` of MR4805837 (same author, Apache-2.0). Changes: weaker
assumptions on the space; `finite_setOf_lt` and `hasSum_sq_integral_mul` for any measure;
`integral_mul_zero_eq_zero_iff` is an equivalence; `memLp`, `finite_setOf_le`,
`tendsto_lam_atTop`, `preconnectedSpace` and `exists_eq_const` added.
-/

public section

open MeasureTheory Set Bundle Filter
open scoped ENNReal Manifold ContDiff Topology

namespace AnalysisToolkit.RiemannianManifold

section LocallyConstant

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)]

/-- A locally constant function is an eigenfunction with eigenvalue `0`. -/
private lemma isLaplaceEigenfunction_of_isLocallyConstant {f : M → ℝ} (hf : IsLocallyConstant f) :
    IsLaplaceEigenfunction d f 0 := by
  have hc : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ f := fun x ↦
    (contMDiffAt_const (c := f x)).congr_of_eventuallyEq (hf.eventually_eq x)
  refine ⟨hc, fun x ↦ ?_⟩
  rw [laplacian_eq_laplaceBeltrami, TauCeti.Manifold.laplaceBeltrami_congr_of_eventuallyEq _
    ((hc x).of_le (by simp)) (g := fun _ ↦ f x) (hf.eventually_eq x)]
  simp

end LocallyConstant

/-! ### Eigenbases -/

/-- The scalar product in `L²` of the classes of two real functions. -/
private lemma inner_toLp_eq_integral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u g : X → ℝ} (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hu.toLp u) (hg.toLp g) = ∫ x, g x * u x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  simp only [h1, h2, RCLike.inner_apply, conj_trivial]

section HilbertBasis

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
  {u : ι → X → ℝ}

/-- The integral of the product of two functions of a Hilbert basis of `L²`. -/
private lemma integral_mul_hilbertBasis (hu : ∀ i, (b i : X → ℝ) =ᵐ[μ] u i) (i j : ι) :
    ∫ x, u i x * u j x ∂μ = inner ℝ (b i) (b j) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu i, hu j] with x hi hj
  simp only [hi, hj, RCLike.inner_apply, conj_trivial, mul_comm]

/-- A function of `L²` that is orthogonal to a Hilbert basis vanishes. -/
private lemma ae_eq_zero_of_forall_integral_mul_hilbertBasis (hu : ∀ i, (b i : X → ℝ) =ᵐ[μ] u i)
    {g : X → ℝ} (hg : MemLp g 2 μ) (h0 : ∀ i, ∫ x, g x * u i x ∂μ = 0) : g =ᵐ[μ] 0 := by
  have hzero : hg.toLp g = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext i
    have hui : MemLp (u i) 2 μ := (Lp.memLp (b i)).ae_eq (hu i)
    have hbi : hui.toLp (u i) = b i := Lp.ext (hui.coeFn_toLp.trans (hu i).symm)
    rw [b.repr_apply_apply, ← hbi, inner_toLp_eq_integral_mul, h0 i]
    rfl
  exact hg.coeFn_toLp.symm.trans (hzero ▸ Lp.coeFn_zero _ _ _)

/-- The index set of a Hilbert basis of `L²` of an infinite space is infinite, if the measure is
finite and positive on the open sets. -/
private lemma infinite_of_hilbertBasis_Lp [TopologicalSpace X] [T2Space X] [BorelSpace X]
    [Infinite X] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) : Infinite ι := by
  refine not_finite_iff_infinite.mp fun _ ↦ ?_
  have := Fintype.ofFinite ι
  obtain ⟨U, hUinf, hUo, hUd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint X
  exact TauCeti.not_finiteDimensional_Lp_of_pairwise_disjoint (𝕜 := ℝ) (E := ℝ) (p := 2)
    (μ := μ) (s := U) (fun n ↦ (hUo n).measurableSet) (fun n ↦ measure_ne_top _ _)
    (fun n ↦ (hUo n).measure_ne_zero μ (hUinf n).nonempty) hUd
    (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)

end HilbertBasis

/-- A nonempty manifold of positive dimension is infinite. -/
private lemma infinite_of_chartedSpace {d : ℕ} (hd : 0 < d) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [Nonempty M] : Infinite M := by
  obtain ⟨p⟩ := ‹Nonempty M›
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨fun hfin ↦ ?_⟩
  have hmem : (extChartAt (𝓡 d) p).target ∈ 𝓝 (extChartAt (𝓡 d) p p) :=
    (isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)
  refine infinite_of_mem_nhds _ hmem ?_
  rw [← (extChartAt (𝓡 d) p).image_source_eq_target]
  exact (toFinite _).image _

section Eigenbasis

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [MeasurableSpace M] {V : Measure M} {φ : ℕ → M → ℝ} {lam : ℕ → ℝ}

/-- The eigenvalues of an eigenbasis are nonnegative. -/
theorem IsLaplaceEigenbasis.lam_nonneg (h : IsLaplaceEigenbasis d V φ lam) (i : ℕ) : 0 ≤ lam i :=
  h.lam_zero.symm.trans_le (h.monotone (Nat.zero_le i))

/-- The functions of an eigenbasis are in `L²(V)`, for any measure `V`. -/
theorem IsLaplaceEigenbasis.memLp [OpensMeasurableSpace M] (h : IsLaplaceEigenbasis d V φ lam)
    (i : ℕ) : MemLp (φ i) 2 V := by
  rw [memLp_two_iff_integrable_sq (h.eigenfunction i).contMDiff.continuous.aestronglyMeasurable]
  refine Integrable.of_integral_ne_zero ?_
  simp [sq, h.orthonormal i i]

/-- **Parseval's identity** for an eigenbasis: for `f` in `L²(V)`, the squares of the coefficients
`∫ f φ_i` sum to `∫ f²`. The manifold need not be compact, and `V` is any measure. -/
theorem IsLaplaceEigenbasis.hasSum_sq_integral_mul [OpensMeasurableSpace M]
    (h : IsLaplaceEigenbasis d V φ lam) {f : M → ℝ} (hf : MemLp f 2 V) :
    HasSum (fun i ↦ (∫ x, f x * φ i x ∂V) ^ 2) (∫ x, f x ^ 2 ∂V) := by
  have hφ : ∀ i, MemLp (φ i) 2 V := h.memLp
  set v : ℕ → Lp ℝ 2 V := fun i ↦ (hφ i).toLp (φ i)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_toLp_eq_integral_mul, h.orthonormal j i]
    simp only [eq_comm]
  have hbot : (Submodule.span ℝ (range v))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun g hg ↦ ?_
    refine (Lp.eq_zero_iff_ae_eq_zero).2 (h.complete g (Lp.memLp g) fun i ↦ ?_)
    have h1 := (Submodule.mem_orthogonal _ _).1 hg (v i) (Submodule.subset_span ⟨i, rfl⟩)
    have h2 := inner_toLp_eq_integral_mul (hφ i) (Lp.memLp g)
    rw [Lp.toLp_coeFn] at h2
    exact h2.symm.trans h1
  have hsum := (HilbertBasis.mkOfOrthogonalEqBot hv hbot).hasSum_inner_mul_inner
    (hf.toLp f) (hf.toLp f)
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot] at hsum
  simp only [sq]
  rw [← inner_toLp_eq_integral_mul hf hf]
  refine hsum.congr_fun fun i ↦ ?_
  rw [real_inner_comm, inner_toLp_eq_integral_mul]

variable [CompactSpace M] [T2Space M] [BorelSpace M]

/-- Each eigenvalue of an eigenbasis of a compact manifold occurs finitely many times. -/
private theorem IsLaplaceEigenbasis.finite_setOf_eq (h : IsLaplaceEigenbasis d V φ lam) (ν : ℝ) :
    {i | lam i = ν}.Finite := by
  let u : ℕ → C^∞⟮𝓡 d, M; ℝ⟯ := fun i ↦ ⟨φ i, (h.eigenfunction i).contMDiff⟩
  have hu : ∀ i, TauCeti.smoothLaplaceBeltrami (𝓡 d) M (u i) = -lam i • u i := fun i ↦ by
    ext x
    rw [TauCeti.smoothLaplaceBeltrami_apply]
    exact (h.eigenfunction i).laplaceBeltrami_eq x
  have hint : ∀ i j, Integrable (fun x ↦ φ i x * φ j x) V := fun i j ↦
    (h.memLp i).integrable_mul (h.memLp j)
  -- The functions are linearly independent, so each eigenvalue occurs finitely many times.
  have hli : LinearIndependent ℝ u := by
    refine linearIndependent_iff'.2 fun s c hc j hj ↦ ?_
    have h0 : ∀ x, ∑ i ∈ s, c i * φ i x = 0 := fun x ↦ by
      have h1 := DFunLike.congr_fun hc x
      simp only [ContMDiffMap.coe_sum, ContMDiffMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ContMDiffMap.coe_zero, Pi.zero_apply] at h1
      exact h1
    have h1 : ∫ x, ∑ i ∈ s, c i * (φ i x * φ j x) ∂V = c j := by
      rw [integral_finsetSum _ fun i _ ↦ (hint i j).const_mul (c i)]
      simp [integral_const_mul, h.orthonormal, hj]
    rw [← h1]
    simp [← mul_assoc, ← Finset.sum_mul, h0]
  let v : {i | lam i = ν} → Module.End.eigenspace (TauCeti.smoothLaplaceBeltrami (𝓡 d) M) (-ν) :=
    fun i ↦ ⟨u i, Module.End.mem_eigenspace_iff.2 (by rw [hu, i.property])⟩
  have hv : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (Submodule.subtype _) (hli.comp _ Subtype.val_injective)
  exact finite_coe_iff.1 hv.finite_of_isNoetherian

/-- Only finitely many eigenvalues of an eigenbasis of a compact manifold are at most `L`. Here `V`
is any measure, for instance the normalized volume. -/
theorem IsLaplaceEigenbasis.finite_setOf_le (h : IsLaplaceEigenbasis d V φ lam) (L : ℝ) :
    {i | lam i ≤ L}.Finite := by
  let u : ℕ → C^∞⟮𝓡 d, M; ℝ⟯ := fun i ↦ ⟨φ i, (h.eigenfunction i).contMDiff⟩
  have hu : ∀ i, TauCeti.smoothLaplaceBeltrami (𝓡 d) M (u i) = -lam i • u i := fun i ↦ by
    ext x
    rw [TauCeti.smoothLaplaceBeltrami_apply]
    exact (h.eigenfunction i).laplaceBeltrami_eq x
  have hfib : ∀ ν, {i | lam i = ν}.Finite := h.finite_setOf_eq
  -- One function for each eigenvalue, normalized: they are orthonormal for the Riemannian volume.
  choose e he using fun ν : range lam ↦ ν.property
  let w : ℕ → TauCeti.Manifold.SobolevH1 (𝓡 d) M := fun i ↦
    TauCeti.Manifold.SobolevH1.ofSmooth (u i)
  let T := TauCeti.Manifold.SobolevH1.toLp (I := 𝓡 d) (M := M)
  have hae : ∀ i, T (w i) =ᵐ[TauCeti.riemannianVolume (𝓡 d) M] φ i := fun i ↦
    TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq (u i)
  have hne : ∀ i, T (w i) ≠ 0 := fun i hi ↦ by
    have h0 : φ i = 0 := ((h.eigenfunction i).contMDiff.continuous.ae_eq_iff_eq _
      continuous_zero).1 ((hae i).symm.trans ((Lp.eq_zero_iff_ae_eq_zero).1 hi))
    simpa [h0] using h.orthonormal i i
  have hw : ∀ ν : range lam, ‖T (w (e ν))‖⁻¹ • w (e ν) ∈
      TauCeti.Manifold.SobolevH1.weakEigenspace (𝓡 d) M ν := fun ν ↦ by
    refine Submodule.smul_mem _ _ ?_
    rw [← he ν]
    exact TauCeti.Manifold.SobolevH1.ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq
      (hu _)
  have hon : Orthonormal ℝ (T ∘ fun ν : range lam ↦ ‖T (w (e ν))‖⁻¹ • w (e ν)) := by
    refine ⟨fun ν ↦ ?_, fun ν ν' hν ↦ ?_⟩
    · simp only [Function.comp_apply, map_smul]
      exact norm_smul_inv_norm (hne _)
    · have hlam : lam (e ν) ≠ lam (e ν') := by
        rw [he, he]
        exact Subtype.coe_injective.ne hν
      have h0 := (h.eigenfunction (e ν)).integral_mul_eq_zero
        isRiemannianVolume_riemannianVolume (h.eigenfunction (e ν')) hlam
      have h1 : inner ℝ (T (w (e ν))) (T (w (e ν'))) = 0 := by
        rw [← h0, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hae (e ν), hae (e ν')] with x hx hx'
        simp only [hx, hx', RCLike.inner_apply, conj_trivial, mul_comm]
      simp only [Function.comp_apply, map_smul, inner_smul_left, inner_smul_right, h1, mul_zero]
  have hval := (TauCeti.Manifold.SobolevH1.finite_setOf_le_of_orthonormal hon hw L).image
    ((↑) : range lam → ℝ)
  refine (hval.biUnion fun ν _ ↦ hfib ν).subset fun i hi ↦ ?_
  exact mem_biUnion ⟨⟨lam i, i, rfl⟩, hi, rfl⟩ rfl

/-- Only finitely many eigenvalues of an eigenbasis of a compact manifold are smaller than `L`. -/
theorem IsLaplaceEigenbasis.finite_setOf_lt (h : IsLaplaceEigenbasis d V φ lam) (L : ℝ) :
    {i | lam i < L}.Finite :=
  (h.finite_setOf_le L).subset fun i (hi : lam i < L) ↦ hi.le

/-- The eigenvalues of an eigenbasis of a compact manifold tend to infinity. -/
theorem IsLaplaceEigenbasis.tendsto_lam_atTop (h : IsLaplaceEigenbasis d V φ lam) :
    Tendsto lam atTop atTop := by
  refine h.monotone.tendsto_atTop_atTop fun L ↦ ?_
  obtain ⟨i, hi⟩ := (h.finite_setOf_lt L).exists_notMem
  exact ⟨i, not_lt.mp hi⟩

/-- A compact Hausdorff manifold whose volume has an eigenbasis is connected. -/
theorem IsLaplaceEigenbasis.preconnectedSpace (hV : IsRiemannianVolume d V)
    (h : IsLaplaceEigenbasis d V φ lam) : PreconnectedSpace M := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  -- Every eigenfunction with eigenvalue `0` is a multiple of `φ 0`.
  have key : ∀ f : M → ℝ, IsLaplaceEigenfunction d f 0 → ∃ c : ℝ, f = c • φ 0 := by
    intro f hf
    set c := ∫ x, f x * φ 0 x ∂V with hc
    have hfL := hf.memLp V (p := 2)
    have hz := h.complete _ (hfL.sub ((h.memLp 0).const_smul c)) fun i ↦ by
      have h1 : Integrable (fun x ↦ f x * φ i x) V := hfL.integrable_mul (h.memLp i)
      have h2 : Integrable (fun x ↦ φ 0 x * φ i x) V := (h.memLp 0).integrable_mul (h.memLp i)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc]
      rw [integral_sub h1 (h2.const_mul c), integral_const_mul, h.orthonormal 0 i]
      rcases eq_or_ne i 0 with rfl | hi
      · simp [hc]
      · have hlam := h.lam_one_pos.trans_le (h.monotone (Nat.one_le_iff_ne_zero.2 hi))
        rw [hf.integral_mul_eq_zero hV (h.eigenfunction i) hlam.ne]
        simp [hi.symm]
    have hcont : Continuous (f - c • φ 0) :=
      hf.contMDiff.continuous.sub ((h.eigenfunction 0).contMDiff.continuous.const_smul c)
    exact ⟨c, sub_eq_zero.1 ((hcont.ae_eq_iff_eq V continuous_zero).1 hz)⟩
  -- Apply it to `1` and to the indicator function of an open and closed set.
  obtain ⟨a, ha⟩ := key _ (isLaplaceEigenfunction_const 1)
  refine preconnectedSpace_iff_clopen.2 fun U hU ↦ ?_
  have hloc : IsLocallyConstant (U.indicator fun _ ↦ (1 : ℝ)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
    by_cases hx : x ∈ U
    · filter_upwards [hU.isOpen.mem_nhds hx] with y hy
      rw [indicator_of_mem hy, indicator_of_mem hx]
    · filter_upwards [hU.compl.isOpen.mem_nhds hx] with y hy
      rw [indicator_of_notMem hy, indicator_of_notMem hx]
  obtain ⟨b, hb⟩ := key _ (isLaplaceEigenfunction_of_isLocallyConstant hloc)
  rcases eq_or_ne b 0 with rfl | hb0
  · refine .inl (eq_empty_of_forall_notMem fun x hx ↦ one_ne_zero (α := ℝ) ?_)
    simpa [indicator_of_mem hx] using congrFun hb x
  · refine .inr (eq_univ_of_forall fun x ↦ by_contra fun hx ↦ ?_)
    have h1 := congrFun hb x
    have h2 := congrFun ha x
    simp only [indicator_of_notMem hx, Pi.smul_apply, smul_eq_mul] at h1 h2
    rcases mul_eq_zero.1 h1.symm with h3 | h3
    · exact hb0 h3
    · simp [h3] at h2

omit [BorelSpace M] in
/-- On a compact connected manifold, the first function of an eigenbasis is a constant `c` with
`c² V(M) = 1`. -/
theorem IsLaplaceEigenbasis.exists_eq_const [PreconnectedSpace M]
    (h : IsLaplaceEigenbasis d V φ lam) :
    ∃ c : ℝ, (∀ x, φ 0 x = c) ∧ c ^ 2 * V.real univ = 1 := by
  have h0 : IsLaplaceEigenfunction d (φ 0) 0 := h.lam_zero ▸ h.eigenfunction 0
  obtain ⟨c, hc⟩ := h0.exists_eq_const
  refine ⟨c, hc, ?_⟩
  have := h.orthonormal 0 0
  simp only [hc, integral_const, smul_eq_mul, ite_true] at this
  linarith

omit [BorelSpace M] in
/-- On a compact connected manifold, a function is orthogonal to the first function of an eigenbasis
if and only if its integral is `0`. If `V` is the volume, `IsLaplaceEigenbasis.preconnectedSpace`
gives the assumption that the manifold is connected. -/
theorem IsLaplaceEigenbasis.integral_mul_zero_eq_zero_iff [PreconnectedSpace M]
    (h : IsLaplaceEigenbasis d V φ lam) {f : M → ℝ} :
    ∫ x, f x * φ 0 x ∂V = 0 ↔ ∫ x, f x ∂V = 0 := by
  obtain ⟨c, hc, hc1⟩ := h.exists_eq_const
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc1
  simp [hc, integral_mul_const, hc0]

omit [BorelSpace M] in
/-- On a compact connected manifold, there are no two orthonormal eigenfunctions with eigenvalue
`0`. -/
private lemma false_of_orthonormal_eigenvalue_zero [PreconnectedSpace M]
    {f g : M → ℝ} (hf : IsLaplaceEigenfunction d f 0) (hg : IsLaplaceEigenfunction d g 0)
    (h11 : ∫ x, f x * f x ∂V = 1) (h22 : ∫ x, g x * g x ∂V = 1)
    (h12 : ∫ x, f x * g x ∂V = 0) : False := by
  obtain ⟨c₀, hc₀⟩ := hf.exists_eq_const
  obtain ⟨c₁, hc₁⟩ := hg.exists_eq_const
  simp only [hc₀, hc₁, integral_const, smul_eq_mul] at h11 h22 h12
  have : (1 : ℝ) = 0 := by
    linear_combination (-(V.real univ * (c₁ * c₁))) * h11 - h22 +
      (V.real univ * (c₀ * c₁)) * h12
  exact one_ne_zero this

/-- The Hilbert basis of eigenfunctions of Tau Ceti, in the terms of
`IsLaplaceEigenfunction`. -/
private lemma exists_hilbertBasis_isLaplaceEigenfunction (hV : IsRiemannianVolume d V) :
    ∃ (s : Set (Lp ℝ 2 V)) (b : HilbertBasis s ℝ (Lp ℝ 2 V)) (μ : s → ℝ) (u : s → M → ℝ),
      (∀ x : s, (b x : M → ℝ) =ᵐ[V] u x) ∧ (∀ x, IsLaplaceEigenfunction d (u x) (μ x)) ∧
      (∀ x, 0 ≤ μ x) ∧ ∀ C, {x | μ x ≤ C}.Finite := by
  obtain rfl := hV.eq_riemannianVolume
  obtain ⟨s, b, μ, u, hb, hbu, hΔ, hμ0, hμfin⟩ :=
    TauCeti.Manifold.SobolevH1.exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul
      (I := 𝓡 d) (M := M)
  refine ⟨s, b, μ, fun x ↦ u x, fun x ↦ ?_, fun x ↦ ⟨(u x).contMDiff, fun y ↦ ?_⟩, hμ0, hμfin⟩
  · have := TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq (u x)
    rw [hbu x] at this
    rwa [hb]
  · have := DFunLike.congr_fun (hΔ x) y
    rw [TauCeti.smoothLaplaceBeltrami_apply] at this
    rw [laplacian_eq_laplaceBeltrami, this]
    rw [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- A nonempty compact connected Riemannian manifold of positive dimension has an orthonormal
basis of `L²(V)`, where `V` is the Riemannian volume, of real eigenfunctions of the Laplacian,
ordered by the eigenvalue. For a manifold with a Riemannian distance,
`preconnectedSpace_of_isRiemannianManifold` gives the assumption that it is connected. -/
theorem exists_isLaplaceEigenbasis [PreconnectedSpace M] [Nonempty M] (hd : 0 < d)
    (hV : IsRiemannianVolume d V) :
    ∃ (φ : ℕ → M → ℝ) (lam : ℕ → ℝ), IsLaplaceEigenbasis d V φ lam := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  obtain ⟨s, b, μ, u, hbu, hΔ, hμ0, hμfin⟩ := exists_hilbertBasis_isLaplaceEigenfunction hV
  have := infinite_of_chartedSpace hd M
  have : Infinite s := infinite_of_hilbertBasis_Lp b
  -- Order the basis by the eigenvalue.
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le μ hμfin
  -- Some eigenvalue is `0`, because the constants are not orthogonal to all the basis.
  have h0 : ∃ x, μ x = 0 := by
    by_contra hne
    push Not at hne
    have h1 : (fun _ : M ↦ (1 : ℝ)) =ᵐ[V] 0 :=
      ae_eq_zero_of_forall_integral_mul_hilbertBasis b hbu (memLp_const 1) fun x ↦
        (isLaplaceEigenfunction_const 1).integral_mul_eq_zero hV (hΔ x) (hne x).symm
    have : (ae V).NeBot := ae_neBot.mpr (NeZero.ne V)
    obtain ⟨_, hy⟩ := h1.exists
    exact one_ne_zero hy
  have hlam0 : μ (e 0) = 0 := by
    obtain ⟨x, hx⟩ := h0
    refine le_antisymm ?_ (hμ0 _)
    have := he (Nat.zero_le (e.symm x))
    simpa [hx] using this
  have horth : ∀ i j, ∫ y, u (e i) y * u (e j) y ∂V = if i = j then 1 else 0 := fun i j ↦ by
    rw [integral_mul_hilbertBasis b hbu]
    split_ifs with hij
    · rw [hij, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]
    · exact b.orthonormal.2 (e.injective.ne hij)
  refine ⟨fun i ↦ u (e i), fun i ↦ μ (e i), ⟨fun i ↦ hΔ _, horth, fun g hg hg0 ↦ ?_, hlam0,
    ?_, he⟩⟩
  · refine ae_eq_zero_of_forall_integral_mul_hilbertBasis b hbu hg fun x ↦ ?_
    simpa using hg0 (e.symm x)
  · refine lt_of_le_of_ne (hμ0 _) fun h1 ↦ ?_
    exact false_of_orthonormal_eigenvalue_zero (V := V) (hlam0 ▸ hΔ (e 0)) (h1 ▸ hΔ (e 1))
      (by rw [horth, ite_eq_left rfl]) (by rw [horth, ite_eq_left rfl])
      (by rw [horth, ite_eq_right zero_ne_one])

end Eigenbasis

end AnalysisToolkit.RiemannianManifold
