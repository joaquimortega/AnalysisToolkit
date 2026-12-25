/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Volume and Laplacian on Riemannian manifolds: the link with Tau Ceti

The definitions of `AnalysisToolkit.Manifold.Defs` use Mathlib only. Here they are identified with
those of Tau Ceti, and the basic facts on eigenfunctions of compact manifolds are proved.

The instances that make a smooth metric `C¹` and continuous are scoped. Outside the namespace, write
`open scoped AnalysisToolkit.RiemannianManifold` to use the lemmas on the volume, and to state
anything with the Laplace–Beltrami operator of Tau Ceti. A full
`open` is not recommended: `gradient` is also a name of Mathlib.

## Main results

* `gradient_eq_mgradient`, `inner_gradient`, `laplacian_eq_laplaceBeltrami`.
* `isRiemannianVolume_riemannianVolume`, `IsRiemannianVolume.eq_riemannianVolume`: on a Lindelöf
  (for instance second countable) manifold with its Borel σ-algebra there is exactly one measure
  that satisfies `IsRiemannianVolume`, the Riemannian volume of Tau Ceti.
* `IsLaplaceEigenfunction.nonneg`, `IsLaplaceEigenfunction.exists_eq_const`,
  `IsLaplaceEigenfunction.integral_mul_eq_zero`.

**Provenance.** `VasersteinUncertainty/{ManifoldBasic,Manifold}.lean` of MR4224354 and
`LinearStatistics/ManifoldElementary.lean` of MR4805837 (same author, Apache-2.0). Changes: weaker
assumptions on the space; `inner_gradient`, `isOpenPosMeasure`, `nonneg`, `add` and `const_smul`
added.
-/

public section

open MeasureTheory Set Bundle Filter
open scoped ENNReal Manifold ContDiff Topology

namespace AnalysisToolkit.RiemannianManifold

/-! ### Gradient and Laplacian -/

section Laplace

variable (d : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]

/-- A smooth Riemannian metric is continuous. The instance is scoped, as
`isContMDiffRiemannianBundle_one`; the Riemannian volume of Tau Ceti needs it. -/
scoped instance isContinuousRiemannianBundle_of_smooth
    [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun x : M ↦ TangentSpace (𝓡 d) x)] :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : M ↦ TangentSpace (𝓡 d) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 d) (n := ∞)

/-- The gradient `gradient d` is the gradient `TauCeti.Manifold.mgradient` of Tau Ceti. -/
theorem gradient_eq_mgradient (φ : M → ℝ) :
    gradient d φ = TauCeti.Manifold.mgradient (𝓡 d) φ := by
  ext x : 1
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [TauCeti.Manifold.inner_mgradient]
  simp [gradient]

/-- The scalar product of the gradient of `φ` at `x` with a tangent vector `v` is the derivative of
`φ` at `x` in the direction `v`. -/
theorem inner_gradient (φ : M → ℝ) (x : M) (v : TangentSpace (𝓡 d) x) :
    inner ℝ (gradient d φ x) v = mvfderiv (𝓡 d) φ x v := by
  rw [gradient_eq_mgradient, TauCeti.Manifold.inner_mgradient]

/-- The Laplacian `laplacian d` is the Laplace–Beltrami operator of Tau Ceti. -/
theorem laplacian_eq_laplaceBeltrami
    [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun x : M ↦ TangentSpace (𝓡 d) x)] (φ : M → ℝ) (x : M) :
    laplacian d φ x = TauCeti.Manifold.laplaceBeltrami (𝓡 d) φ x := by
  rw [TauCeti.Manifold.laplaceBeltrami_def, TauCeti.Manifold.divergence_def, laplacian,
    gradient_eq_mgradient]

variable {d} [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
  (fun x : M ↦ TangentSpace (𝓡 d) x)]

/-- The equation `Δ φ = -lam φ` of an eigenfunction, for the Laplace–Beltrami operator of Tau
Ceti. -/
theorem IsLaplaceEigenfunction.laplaceBeltrami_eq {φ : M → ℝ} {lam : ℝ}
    (h : IsLaplaceEigenfunction d φ lam) (x : M) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 d) φ x = -lam * φ x := by
  have := h.neg_laplacian x
  rw [laplacian_eq_laplaceBeltrami] at this
  linarith

/-- A constant function is an eigenfunction with eigenvalue `0`. -/
theorem isLaplaceEigenfunction_const (c : ℝ) : IsLaplaceEigenfunction d (fun _ : M ↦ c) 0 :=
  ⟨contMDiff_const, fun x ↦ by
    rw [laplacian_eq_laplaceBeltrami, TauCeti.Manifold.laplaceBeltrami_const, neg_zero, zero_mul]⟩

/-- The sum of two eigenfunctions with the same eigenvalue is an eigenfunction with that
eigenvalue. -/
theorem IsLaplaceEigenfunction.add {φ ψ : M → ℝ} {lam : ℝ} (hφ : IsLaplaceEigenfunction d φ lam)
    (hψ : IsLaplaceEigenfunction d ψ lam) : IsLaplaceEigenfunction d (φ + ψ) lam :=
  ⟨hφ.contMDiff.add hψ.contMDiff, fun x ↦ by
    rw [laplacian_eq_laplaceBeltrami, TauCeti.Manifold.laplaceBeltrami_add _
      (hφ.contMDiff.of_le (by simp)) (hψ.contMDiff.of_le (by simp)), hφ.laplaceBeltrami_eq,
      hψ.laplaceBeltrami_eq, Pi.add_apply]
    ring⟩

/-- A multiple of an eigenfunction is an eigenfunction with the same eigenvalue. -/
theorem IsLaplaceEigenfunction.const_smul {φ : M → ℝ} {lam : ℝ}
    (h : IsLaplaceEigenfunction d φ lam) (c : ℝ) : IsLaplaceEigenfunction d (c • φ) lam :=
  ⟨(contMDiff_const (c := c)).mul h.contMDiff, fun x ↦ by
    rw [laplacian_eq_laplaceBeltrami, TauCeti.Manifold.laplaceBeltrami_smul _ _
      (h.contMDiff.of_le (by simp)), h.laplaceBeltrami_eq, Pi.smul_apply, smul_eq_mul]
    ring⟩

end Laplace

/-! ### The volume -/

/-- The integral with respect to the Haar measure of a basis does not depend on the instance of the
Borel σ-algebra. -/
private lemma setLIntegral_addHaar_congr {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] (b : Module.Basis ι ℝ V) (s : Set V) (f : V → ℝ≥0∞)
    (ms₁ ms₂ : MeasurableSpace V) (hb₁ : @BorelSpace V _ ms₁) (hb₂ : @BorelSpace V _ ms₂) :
    ∫⁻ v in s, f v ∂(@Module.Basis.addHaar _ _ _ _ _ ms₁ hb₁ b) =
      ∫⁻ v in s, f v ∂(@Module.Basis.addHaar _ _ _ _ _ ms₂ hb₂ b) := by
  obtain rfl : ms₁ = ms₂ := hb₁.measurable_eq.trans hb₂.measurable_eq.symm
  rfl

section Volume

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]

/-- The volume density of Tau Ceti in the coordinates of a chart is `√det(g_ij)`. -/
theorem stdChartVolumeDensity_eq_sqrt_det_metricMatrix (α : M)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ (extChartAt (𝓡 d) α).target) :
    TauCeti.stdChartVolumeDensity (I := 𝓡 d) α ((extChartAt (𝓡 d) α).symm y) =
      √(metricMatrix d α y).det := by
  have hx : (extChartAt (𝓡 d) α).symm y ∈ (chartAt (EuclideanSpace ℝ (Fin d)) α).source := by
    simpa only [extChartAt_source] using (extChartAt (𝓡 d) α).map_target hy
  have hx' : (extChartAt (𝓡 d) α).symm y ∈
      (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  rw [TauCeti.stdChartVolumeDensity_eq_sqrt_det_gram α hx', metricMatrix]
  congr 3
  ext i
  rw [TauCeti.Manifold.basisAt_apply, TangentBundle.symmL_trivializationAt hx,
    (extChartAt (𝓡 d) α).right_inv hy]
  rw [show range (𝓡 d) = univ from (𝓡 d).range_eq_univ, mfderivWithin_univ]
  congr 1
  simp

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)]

/-- The Riemannian volume of Tau Ceti satisfies `IsRiemannianVolume`: in the coordinates of every
preferred chart `chartAt α` it is `√det(g_ij) dy`. -/
theorem isRiemannianVolume_riemannianVolume :
    IsRiemannianVolume d (TauCeti.riemannianVolume (𝓡 d) M) := by
  intro α s hs hsα
  have hy : ∀ y ∈ extChartAt (𝓡 d) α '' s, y ∈ (extChartAt (𝓡 d) α).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt (𝓡 d) α).map_source (by simpa using hsα hx)
  have hm : MeasurableSet (extChartAt (𝓡 d) α '' s) := by
    rw [(extChartAt (𝓡 d) α).image_eq_target_inter_inv_preimage (by simpa using hsα)]
    rw [inter_comm]
    exact (continuousOn_extChartAt_symm α).measurableSet_preimage_inter
      (isOpen_extChartAt_target α).measurableSet hs
  rw [TauCeti.riemannianVolume_apply_eq_setLIntegral_of_subset hsα hs,
    setLIntegral_addHaar_congr _ _ _ _ inferInstance _ inferInstance,
    TauCeti.EuclideanSpace.finBasis_addHaar_eq_smul_volume, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_congr_fun hm fun y h ↦ ?_
  rw [← stdChartVolumeDensity_eq_sqrt_det_metricMatrix α (hy y h),
    TauCeti.stdChartVolumeDensity_def,
    ENNReal.ofReal_mul (TauCeti.EuclideanSpace.finBasisAddHaarFactor_pos d).le]

/-- `IsRiemannianVolume` determines the measure: it is the Riemannian volume of Tau Ceti. -/
theorem IsRiemannianVolume.eq_riemannianVolume {V : Measure M} (hV : IsRiemannianVolume d V) :
    V = TauCeti.riemannianVolume (𝓡 d) M := by
  rw [TauCeti.eq_riemannianVolume_iff]
  intro α
  rw [← TauCeti.riemannianVolume_restrict_source α]
  ext s hs
  have hm : MeasurableSet (s ∩ (chartAt (EuclideanSpace ℝ (Fin d)) α).source) :=
    hs.inter (chartAt _ α).open_source.measurableSet
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, hV α _ hm inter_subset_right,
    isRiemannianVolume_riemannianVolume α _ hm inter_subset_right]

omit [LindelofSpace M] in
/-- The volume of a compact Riemannian manifold is finite. -/
theorem IsRiemannianVolume.isFiniteMeasure [CompactSpace M] {V : Measure M}
    (hV : IsRiemannianVolume d V) : IsFiniteMeasure V := by
  rw [hV.eq_riemannianVolume]
  infer_instance

/-- Nonempty open sets of a Riemannian manifold have positive volume. -/
theorem IsRiemannianVolume.isOpenPosMeasure {V : Measure M}
    (hV : IsRiemannianVolume d V) : V.IsOpenPosMeasure := by
  rw [hV.eq_riemannianVolume]
  infer_instance

end Volume

/-- A Riemannian manifold whose distance is finite, as that of a (pseudo)metric space, is
preconnected: it is connected or empty. The results that assume `[PreconnectedSpace M]`, here and in
`AnalysisToolkit.Manifold.Eigenbasis`, can be used on such a manifold after
`have := preconnectedSpace_of_isRiemannianManifold d M`. -/
theorem preconnectedSpace_of_isRiemannianManifold (d : ℕ) (M : Type*) [PseudoMetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)] [IsRiemannianManifold (𝓡 d) M] :
    PreconnectedSpace M := by
  rcases isEmpty_or_nonempty M with h | h
  · infer_instance
  have : PathConnectedSpace M := ⟨h, fun x y ↦
    TauCeti.Manifold.joined_of_riemannianEDist_lt_top (I := 𝓡 d) (by
      rw [← IsRiemannianManifold.out (I := 𝓡 d) x y]; exact edist_lt_top x y)⟩
  infer_instance

/-! ### Eigenfunctions of a compact manifold -/

section Eigenfunction

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [CompactSpace M]

/-- The eigenfunctions of a compact manifold are integrable for every finite measure. -/
theorem IsLaplaceEigenfunction.integrable [MeasurableSpace M] [OpensMeasurableSpace M]
    {φ : M → ℝ} {lam : ℝ} (h : IsLaplaceEigenfunction d φ lam) (V : Measure M)
    [IsFiniteMeasure V] : Integrable φ V :=
  h.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The eigenfunctions of a compact manifold are in `L^p` of every finite measure. -/
theorem IsLaplaceEigenfunction.memLp [MeasurableSpace M] [OpensMeasurableSpace M]
    {φ : M → ℝ} {lam : ℝ} (h : IsLaplaceEigenfunction d φ lam) (V : Measure M)
    [IsFiniteMeasure V] {p : ℝ≥0∞} : MemLp φ p V :=
  h.contMDiff.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [T2Space M]

/-- Eigenfunctions of a compact manifold with different eigenvalues are orthogonal for the
Riemannian volume. -/
theorem IsLaplaceEigenfunction.integral_mul_eq_zero [MeasurableSpace M] [BorelSpace M]
    {V : Measure M} (hV : IsRiemannianVolume d V) {φ ψ : M → ℝ} {lam μ : ℝ}
    (hφ : IsLaplaceEigenfunction d φ lam) (hψ : IsLaplaceEigenfunction d ψ μ) (hne : lam ≠ μ) :
    ∫ x, φ x * ψ x ∂V = 0 := by
  rw [hV.eq_riemannianVolume]
  exact TauCeti.Manifold.integral_mul_eq_zero_of_laplaceBeltrami_eq_neg_mul
    (I := 𝓡 d) (lam₁ := lam) (lam₂ := μ) (hφ.contMDiff.of_le (by simp))
    (HasCompactSupport.of_compactSpace _) (hψ.contMDiff.of_le (by simp))
    hφ.laplaceBeltrami_eq hψ.laplaceBeltrami_eq hne

/-- The eigenvalue of an eigenfunction of a compact manifold that is not identically `0` is
nonnegative. -/
theorem IsLaplaceEigenfunction.nonneg {φ : M → ℝ} {lam : ℝ} (h : IsLaplaceEigenfunction d φ lam)
    (h0 : φ ≠ 0) : 0 ≤ lam := by
  borelize M
  have hint :=
    TauCeti.Manifold.integral_norm_sq_mgradient_eq_mul_integral_sq_of_laplaceBeltrami_eq_neg_mul
      (h.contMDiff.of_le (by simp)) (HasCompactSupport.of_compactSpace φ) h.laplaceBeltrami_eq
  have hpos : 0 < ∫ x, φ x ^ 2 ∂TauCeti.riemannianVolume (𝓡 d) M := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    exact (h.contMDiff.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _) (x := x) (by simpa using hx)
  refine nonneg_of_mul_nonneg_left ?_ hpos
  rw [← hint]
  positivity

/-- On a compact connected manifold, an eigenfunction with eigenvalue `0` is constant. For a
manifold with a Riemannian distance, `preconnectedSpace_of_isRiemannianManifold` gives the
assumption that it is connected. -/
theorem IsLaplaceEigenfunction.exists_eq_const [PreconnectedSpace M] {φ : M → ℝ}
    (h : IsLaplaceEigenfunction d φ 0) : ∃ c : ℝ, ∀ x, φ x = c := by
  borelize M
  have hu : ContMDiff (𝓡 d) 𝓘(ℝ) 2 φ := h.contMDiff.of_le (by simp)
  have hΔ : ∀ x, TauCeti.Manifold.laplaceBeltrami (𝓡 d) φ x = 0 := fun x ↦ by
    rw [h.laplaceBeltrami_eq, neg_zero, zero_mul]
  have hcont : Continuous fun y ↦ ‖TauCeti.Manifold.mgradient (𝓡 d) φ y‖ ^ 2 :=
    TauCeti.Manifold.continuous_norm_sq_mgradient (hu.of_le one_le_two)
  have hint := TauCeti.Manifold.integral_mul_laplaceBeltrami (hu.of_le one_le_two)
    (HasCompactSupport.of_compactSpace φ) hu
  simp only [hΔ, mul_zero, integral_zero, real_inner_self_eq_norm_sq, zero_eq_neg] at hint
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun y ↦ sq_nonneg ‖TauCeti.Manifold.mgradient (𝓡 d) φ y‖)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint
  have hzero := (hcont.ae_eq_iff_eq _ continuous_zero).mp hae
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ hM.elim x⟩
  refine ⟨φ x₀, fun x ↦ (hu.mdifferentiable (by norm_num)).apply_eq_of_mfderiv_eq_zero
    (fun z ↦ ?_) x x₀⟩
  exact TauCeti.mvfderiv_eq_zero_iff.mp (TauCeti.Manifold.mgradient_eq_zero_iff.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun hzero z))))

end Eigenfunction

end AnalysisToolkit.RiemannianManifold
