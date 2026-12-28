/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Manifold.Basic
public import AnalysisToolkit.Manifold.Coarea
public import AnalysisToolkit.Manifold.Superlevel.Comparison

/-!
# Superlevel sets of functions with Laplacian bounded below

The coarea formula and the comparison theorem for superlevel sets, for a Riemannian manifold `M`
modelled on `EuclideanSpace ℝ (Fin d)`, in the terms of `Manifold.Defs`: `gradient d`, `laplacian d`
and a measure `V` with `IsRiemannianVolume d V`. The statements use the definitions of the library
and Mathlib only. The versions for any model with corners without boundary are in `Manifold.Coarea`
and `Manifold.Superlevel.Comparison`.

In the comparison, `u` is of class `C²` on an open set `U`, the sets `{x ∈ U | t ≤ u x}` with
`t > τ` are compact, `-c ≤ Δu` where `u > τ`, and `M` satisfies an isoperimetric inequality
`h(V A) ≤ |∂A|²`. Then `μ(t) = V {x ∈ U | t ≤ u x}` satisfies `μ' ≤ -h(μ) / (c μ)`. Equality holds
for `u = -|x|²` in the plane, with `h x = 4πx` and `c = 4`.

## Main results

* `IsRiemannianVolume.lintegral_mul_enorm_gradient_eq`: the coarea formula.
* `IsRiemannianVolume.lintegral_mul_enorm_gradient_eq_lintegral_setOf_ne_zero`: the coarea formula
  with critical points.
* `IsRiemannianVolume.ae_deriv_superlevelVolume_le`: `μ' ≤ -h(μ) / (c μ)` at almost every level.
* `IsRiemannianVolume.sub_div_le_integral_superlevelVolume`: the integral form,
  `(t - s) / c ≤ ∫ y / h(y) dy` between `μ(t)` and `μ(s)`.
* `IsRiemannianVolume.exists_isProfileSolution_le_superlevelVolume`: `μ` is above the solution of
  `g' = -h(g) / (c g)` with the same value at a higher level.
* `IsRiemannianVolume.isProfileSolution_le_superlevelVolume`: `μ` stays above every solution which
  is below it at a higher level, in every dimension.

**Provenance.** New statements, corollaries of results taken from MR4929479.
-/

public section

open MeasureTheory Module Set Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold AnalysisToolkit.RiemannianManifold

namespace AnalysisToolkit.RiemannianManifold.IsRiemannianVolume

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T3Space M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun x : M ↦ TangentSpace (𝓡 d) x)]
  [MeasurableSpace M] [BorelSpace M] {V : Measure M}

/-- **The coarea formula**: `∫_U f |∇u| dV = ∫ (∫_{U ∩ {u = t}} f dσ) dt` for `u` of class `C¹`
without critical points on the open set `U` and `f ≥ 0` measurable, where `σ` is the hypersurface
measure. -/
theorem lintegral_mul_enorm_gradient_eq (hV : IsRiemannianVolume d V) {u : M → ℝ}
    {U : Set M} (hU : IsOpen U) (hu : ContMDiffOn (𝓡 d) 𝓘(ℝ) 1 u U)
    (hcrit : ∀ x ∈ U, gradient d u x ≠ 0) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in U, f x * ‖gradient d u x‖ₑ ∂V =
      ∫⁻ t : ℝ, ∫⁻ x in U ∩ u ⁻¹' {t}, f x ∂hypersurfaceMeasure (𝓡 d) M := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hU0 : U = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      hcrit x hx (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
    simp [hU0]
  have : NeZero d := ⟨hd.ne'⟩
  rw [hV.eq_riemannianVolume, gradient_eq_mgradient]
  exact RiemannianManifold.lintegral_mul_enorm_mgradient_eq hU hu
    (fun x hx ↦ gradient_eq_mgradient d u ▸ hcrit x hx) hf

/-- **The coarea formula with critical points**: for `u` of class `C¹` on the open set `U` and
`f ≥ 0` measurable, `∫_U f |∇u| dV` is the integral in `t` of the integrals of `f` over the points
of `U ∩ {u = t}` with `∇u ≠ 0`. -/
theorem lintegral_mul_enorm_gradient_eq_lintegral_setOf_ne_zero (hV : IsRiemannianVolume d V)
    {u : M → ℝ} {U : Set M} (hU : IsOpen U) (hu : ContMDiffOn (𝓡 d) 𝓘(ℝ) 1 u U) {f : M → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x in U, f x * ‖gradient d u x‖ₑ ∂V =
      ∫⁻ t : ℝ, ∫⁻ x in {x ∈ U | gradient d u x ≠ 0} ∩ u ⁻¹' {t}, f x
        ∂hypersurfaceMeasure (𝓡 d) M := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 (x : M) : gradient 0 u x = 0 :=
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
    simp [h0]
  have : NeZero d := ⟨hd.ne'⟩
  rw [hV.eq_riemannianVolume, gradient_eq_mgradient]
  exact RiemannianManifold.lintegral_mul_enorm_mgradient_eq_lintegral_setOf_ne_zero hU hu hf

variable {h : ℝ → ℝ} {u : M → ℝ} {U : Set M} {τ : EReal} {c : ℝ}

omit [T3Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- The hypotheses on `u` in the terms of `IsSuperlevelAdmissible`. -/
private theorem isSuperlevelAdmissible (hU : IsOpen U) (hu : ContMDiffOn (𝓡 d) 𝓘(ℝ) 2 u U)
    (hcpt : ∀ t : ℝ, τ < t → IsCompact {x ∈ U | t ≤ u x})
    (hlap : ∀ x ∈ U, τ < u x → -c ≤ laplacian d u x) : IsSuperlevelAdmissible (𝓡 d) u U τ c :=
  ⟨hU, hu, hcpt, fun x hx hτ ↦ laplacian_eq_laplaceBeltrami d u x ▸ hlap x hx hτ⟩

/-- **The differential inequality for the volume of superlevel sets**: `μ' ≤ -h(μ) / (c μ)` at
almost every level `t > τ` below the supremum of `u`, where `μ(t) = V {x ∈ U | t ≤ u x}`, if
`-c ≤ Δu` where `u > τ` and `h(V A) ≤ |∂A|²` on `M`. -/
theorem ae_deriv_superlevelVolume_le (hV : IsRiemannianVolume d V) (hd : 1 ≤ d)
    (hiso : IsoperimetricInequality (𝓡 d) V h) (hreg : IsRegularProfile (V univ) h) (hc : 0 < c)
    (hU : IsOpen U) (hu : ContMDiffOn (𝓡 d) 𝓘(ℝ) 2 u U)
    (hcpt : ∀ t : ℝ, τ < t → IsCompact {x ∈ U | t ≤ u x})
    (hlap : ∀ x ∈ U, τ < u x → -c ≤ laplacian d u x) :
    ∀ᵐ t : ℝ, τ < t → (∃ x ∈ U, t < u x) →
      ∃ m', HasDerivAt (superlevelVolume V u U) m' t ∧
        m' ≤ -(h (superlevelVolume V u U t) / (c * superlevelVolume V u U t)) := by
  have : NeZero d := ⟨by lia⟩
  obtain rfl := hV.eq_riemannianVolume
  exact (isSuperlevelAdmissible hU hu hcpt hlap).ae_deriv_le hiso hreg hc

/-- **The integral form of the comparison**: `(t - s) / c ≤ ∫ y / h(y) dy` between `μ(t)` and
`μ(s)`, for levels `τ < s < t` with `0 < μ(t)` and `μ(s) < V(M)`, where
`μ(t) = V {x ∈ U | t ≤ u x}`. -/
theorem sub_div_le_integral_superlevelVolume (hV : IsRiemannianVolume d V) (hd : 1 ≤ d)
    (hiso : IsoperimetricInequality (𝓡 d) V h) (hreg : IsRegularProfile (V univ) h) (hc : 0 < c)
    (hU : IsOpen U) (hu : ContMDiffOn (𝓡 d) 𝓘(ℝ) 2 u U)
    (hcpt : ∀ t : ℝ, τ < t → IsCompact {x ∈ U | t ≤ u x})
    (hlap : ∀ x ∈ U, τ < u x → -c ≤ laplacian d u x) {s t : ℝ} (hs : τ < s) (hst : s < t)
    (ht : 0 < superlevelVolume V u U t) (hsV : superlevelVolume V u U s ∈ massInterval (V univ)) :
    (t - s) / c ≤ ∫ y in (superlevelVolume V u U t)..(superlevelVolume V u U s), y / h y := by
  have : NeZero d := ⟨by lia⟩
  obtain rfl := hV.eq_riemannianVolume
  exact (isSuperlevelAdmissible hU hu hcpt hlap).sub_div_le_integral hiso hreg hc hs hst ht hsV

/-- **The comparison theorem**: for levels `τ < t₁ < t₂ < sup u` the equation `g' = -h(g) / (c g)`
has a solution on `[t₁, t₂]` with `g(t₂) = μ(t₂)`, and `0 < g ≤ μ` there, where
`μ(t) = V {x ∈ U | t ≤ u x}`. If `M` is compact, its dimension is assumed to be at least `2`, so
that the solution does not reach the value `V(M)`. If `μ(t₂) = V(M)` the solution given is the
constant `V(M)`. -/
theorem exists_isProfileSolution_le_superlevelVolume (hV : IsRiemannianVolume d V) (hd : 1 ≤ d)
    (hd' : CompactSpace M → 2 ≤ d) (hiso : IsoperimetricInequality (𝓡 d) V h)
    (hreg : IsRegularProfile (V univ) h) (hc : 0 < c)
    (hU : IsOpen U) (hu : ContMDiffOn (𝓡 d) 𝓘(ℝ) 2 u U)
    (hcpt : ∀ t : ℝ, τ < t → IsCompact {x ∈ U | t ≤ u x})
    (hlap : ∀ x ∈ U, τ < u x → -c ≤ laplacian d u x) {t₁ t₂ : ℝ} (h1 : τ < t₁) (h12 : t₁ < t₂)
    (h2 : ∃ x ∈ U, t₂ < u x) :
    ∃ g : ℝ → ℝ, g t₂ = superlevelVolume V u U t₂ ∧ IsProfileSolution h c g (Icc t₁ t₂) ∧
      ∀ t ∈ Icc t₁ t₂, 0 < g t ∧ g t ≤ superlevelVolume V u U t := by
  have : NeZero d := ⟨by lia⟩
  obtain rfl := hV.eq_riemannianVolume
  exact (isSuperlevelAdmissible hU hu hcpt hlap).exists_isProfileSolution hiso hreg hc
    (by simpa using hd') h1 h12 h2

/-- **Comparison with a given solution**, in every dimension `d ≥ 1`: for levels `τ < t₁ < t₂`, if
`g` solves `g' = -h(g) / (c g)` on `[t₁, t₂]` with values in `(0, V(M))` and `g(t₂) ≤ μ(t₂)`, then
`g(t₁) ≤ μ(t₁)`, where `μ(t) = V {x ∈ U | t ≤ u x}`. -/
theorem isProfileSolution_le_superlevelVolume (hV : IsRiemannianVolume d V) (hd : 1 ≤ d)
    (hiso : IsoperimetricInequality (𝓡 d) V h) (hreg : IsRegularProfile (V univ) h) (hc : 0 < c)
    (hU : IsOpen U) (hu : ContMDiffOn (𝓡 d) 𝓘(ℝ) 2 u U)
    (hcpt : ∀ t : ℝ, τ < t → IsCompact {x ∈ U | t ≤ u x})
    (hlap : ∀ x ∈ U, τ < u x → -c ≤ laplacian d u x) {t₁ t₂ : ℝ} (h1 : τ < t₁) (h12 : t₁ < t₂)
    {g : ℝ → ℝ} (hg : IsProfileSolution h c g (Icc t₁ t₂))
    (hgV : ∀ t ∈ Icc t₁ t₂, g t ∈ massInterval (V univ))
    (h2 : g t₂ ≤ superlevelVolume V u U t₂) : g t₁ ≤ superlevelVolume V u U t₁ := by
  have : NeZero d := ⟨by lia⟩
  obtain rfl := hV.eq_riemannianVolume
  exact (isSuperlevelAdmissible hU hu hcpt hlap).isProfileSolution_le hiso hreg hc h1 h12 hg hgV h2

end AnalysisToolkit.RiemannianManifold.IsRiemannianVolume
