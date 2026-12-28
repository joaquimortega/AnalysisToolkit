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
`h(V A) ≤ |∂A|²`. Then `μ(t) = V {x ∈ U | t ≤ u x}` satisfies `μ' ≤ -h(μ) / (c μ)`. This is sharp if
the level sets of `u` are the extremal sets and `Δu = -c`.

## Main results

* `IsRiemannianVolume.lintegral_mul_enorm_gradient_eq`: the coarea formula.
* `IsRiemannianVolume.ae_deriv_superlevelVolume_le`: `μ' ≤ -h(μ) / (c μ)` at almost every level.
* `IsRiemannianVolume.le_integral_superlevelVolume`: the integral form,
  `(t - s) / c ≤ ∫ y / h(y) dy` between `μ(t)` and `μ(s)`.
* `IsRiemannianVolume.exists_isODESolution_le_superlevelVolume`: `μ` is above the solution of
  `g' = -h(g) / (c g)` with the same value at a higher level.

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
theorem lintegral_mul_enorm_gradient_eq (hV : IsRiemannianVolume d V) (hd : 1 ≤ d) {u : M → ℝ}
    {U : Set M} (hU : IsOpen U) (hu : ContMDiffOn (𝓡 d) 𝓘(ℝ) 1 u U)
    (hcrit : ∀ x ∈ U, gradient d u x ≠ 0) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in U, f x * ‖gradient d u x‖ₑ ∂V =
      ∫⁻ t : ℝ, ∫⁻ x in U ∩ u ⁻¹' {t}, f x ∂hypersurfaceMeasure (𝓡 d) M := by
  have : NeZero d := ⟨by lia⟩
  rw [hV.eq_riemannianVolume, gradient_eq_mgradient]
  exact RiemannianManifold.lintegral_mul_enorm_mgradient_eq hU hu
    (fun x hx ↦ gradient_eq_mgradient d u ▸ hcrit x hx) hf

variable {h : ℝ → ℝ} {u : M → ℝ} {U : Set M} {τ : EReal} {c : ℝ}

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

/-- **The integral form of the comparison**: `(t - s) / c ≤ ∫ y / h(y) dy` between `μ(t)` and `μ(s)`,
for levels `τ < s < t` with `0 < μ(t)` and `μ(s) < V(M)`, where `μ(t) = V {x ∈ U | t ≤ u x}`. -/
theorem le_integral_superlevelVolume (hV : IsRiemannianVolume d V) (hd : 1 ≤ d)
    (hiso : IsoperimetricInequality (𝓡 d) V h) (hreg : IsRegularProfile (V univ) h) (hc : 0 < c)
    (hU : IsOpen U) (hu : ContMDiffOn (𝓡 d) 𝓘(ℝ) 2 u U)
    (hcpt : ∀ t : ℝ, τ < t → IsCompact {x ∈ U | t ≤ u x})
    (hlap : ∀ x ∈ U, τ < u x → -c ≤ laplacian d u x) {s t : ℝ} (hs : τ < s) (hst : s < t)
    (ht : 0 < superlevelVolume V u U t) (hsV : superlevelVolume V u U s ∈ massInterval (V univ)) :
    (t - s) / c ≤ ∫ y in (superlevelVolume V u U t)..(superlevelVolume V u U s), y / h y := by
  have : NeZero d := ⟨by lia⟩
  obtain rfl := hV.eq_riemannianVolume
  exact (isSuperlevelAdmissible hU hu hcpt hlap).le_integral hiso hreg hc hs hst ht hsV

/-- **The comparison theorem**: for levels `τ < t₁ < t₂ < sup u` the equation `g' = -h(g) / (c g)`
has a solution on `[t₁, t₂]` with `g(t₂) = μ(t₂)`, and `0 < g ≤ μ` there, where
`μ(t) = V {x ∈ U | t ≤ u x}`. If `M` is compact, its dimension is assumed to be at least `2`, so
that the solution does not reach the value `V(M)`. -/
theorem exists_isODESolution_le_superlevelVolume (hV : IsRiemannianVolume d V) (hd : 1 ≤ d)
    (hd' : CompactSpace M → 2 ≤ d) (hiso : IsoperimetricInequality (𝓡 d) V h)
    (hreg : IsRegularProfile (V univ) h) (hc : 0 < c)
    (hU : IsOpen U) (hu : ContMDiffOn (𝓡 d) 𝓘(ℝ) 2 u U)
    (hcpt : ∀ t : ℝ, τ < t → IsCompact {x ∈ U | t ≤ u x})
    (hlap : ∀ x ∈ U, τ < u x → -c ≤ laplacian d u x) {t₁ t₂ : ℝ} (h1 : τ < t₁) (h12 : t₁ < t₂)
    (h2 : ∃ x ∈ U, t₂ < u x) :
    ∃ g : ℝ → ℝ, g t₂ = superlevelVolume V u U t₂ ∧ IsODESolution h c g (Icc t₁ t₂) ∧
      ∀ t ∈ Icc t₁ t₂, 0 < g t ∧ g t ≤ superlevelVolume V u U t := by
  have : NeZero d := ⟨by lia⟩
  obtain rfl := hV.eq_riemannianVolume
  exact (isSuperlevelAdmissible hU hu hcpt hlap).exists_isODESolution hiso hreg hc
    (by simpa using hd') h1 h12 h2

end AnalysisToolkit.RiemannianManifold.IsRiemannianVolume
