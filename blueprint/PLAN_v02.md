# v0.2: weights and sequences

Paths of sources are relative to the folder of the papers. OC = `MR1949832/OrtegaCerdaMultipliers` (best copy; also in MR2006561, MR1612330, MR1340337, and, namespace `OCS`, in
`MR1682065/OrtegaCerdaSeip/Foundations`). BOC = `MR1655834/BerndtssonOrtegaCerda`. BD = `MR1655834/BeurlingDensity`. SM = `MR1676043/SamplingMeasures`.
Main theorems of papers stay in the papers: only definitions and tools enter.

## Conventions
- `Δ` is the standard Laplacian; `ddbar = ¼ Δ`. A subharmonic weight is a pair `(φ, μ)` with `Δφ = μ` for the standard Laplacian (`IsSubharmonicWeight Ω φ μ`, as in OC). Variants with
  `¼ Δφ = μ` are `IsSubharmonicWeight Ω φ (4 • μ)`: agreement lemma, no second definition.
- Unit disc: `ball (0 : ℂ) 1` written out (no notation `𝔻`). Pseudohyperbolic distance: `TauCeti.pseudoHyperbolicExpr`; hyperbolic: `TauCeti.hyperbolicDist` (`artanh` of it).
- A notion that exists for several distances takes the distance as an argument `d : X → X → ℝ` (not a `MetricSpace` instance), so that `dist`, `pseudoHyperbolicExpr`, `hyperbolicDist` and
  the scaled `fun z w ↦ dist z w / ρ z` are special cases. `dBall d z r = {w | d z w < r}`.
- Counting: sequences without multiplicity are sets `Γ`; their measure is `Measure.count.restrict Γ` (`= encard`). With multiplicity: any measure.
- Quantities that may be infinite live in `ℝ≥0∞`.

## Modules and owners
1. `disc` → `Disc/PseudoHyperbolic.lean`, `Disc/Hyperbolic.lean`, `Disc/Area.lean`: OC/Foundations/{DiscGeometry, Hyperbolic, HyperbolicExtra}, on top of Tau Ceti's API
   (Conformal/{PseudoHyperbolic, Hyperbolic/*}).
2. `weights` → `Weights/Subharmonic.lean` (definition and API: OC/Potential/Weyl, BD/Defs), `Weights/LocalEstimates.lean` (local holomorphic approximation of a weight, pointwise estimates of
   `|f|² e^{-φ}` and of its derivative: BOC/Complex/{LocalApprox, LocalEstimates}, BD/LocalEstimates, SM/LocalEstimates).
3. `kernels` → `Weights/RadialKernel.lean`, `Weights/LocalPotential.lean`: OC/Potential/{Radial, Fundamental (kernel part), Local, GlobalKernels}: radial averaging kernels, local potentials,
   every locally finite measure on `ℂ` or on the disc is the Laplacian of something (only what is proved there).
4. `sequences` → `Sequences/Separated.lean` (`IsSeparatedFor d Γ := ∃ δ > 0, ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ d a b`, relation with `Metric.IsSeparated`, counting in balls, finite unions),
   `Sequences/Carleson.lean` (measures with `ν (ball x r) ≤ C r` on the line, on the plane, sums over separated sequences), `Sequences/Density.lean` (below).
5. `doubling` → `Measures/LocallyDoubling.lean`, `Measures/MassRadius.lean`: OC/Doubling/{AbstractBase, Abstract, Plane, LineMeasure}, OC/Defs.
6. `logmodulus` → `Complex/LogModulus.lean` (holomorphic function with prescribed zeros and `|h| = e^v`: OC/LogModulus, LogModulusWeak), `Measures/MomentMatching.lean` (OC/Quadrature).

## Densities (module `Sequences/Density.lean`)
```lean
/-- upper density of a family of quotients `q r z` over the centres `z ∈ S` along the filter `l` of radii -/
def upperDensity (S : Set X) (q : ℝ → X → ℝ≥0∞) (l : Filter ℝ) : ℝ≥0∞ := limsup (fun r ↦ ⨆ z ∈ S, q r z) l
def lowerDensity (S : Set X) (q : ℝ → X → ℝ≥0∞) (l : Filter ℝ) : ℝ≥0∞ := liminf (fun r ↦ ⨅ z ∈ S, q r z) l
/-- `ν(B)/μ(B)` for the balls of `d` -/
def ballQuotient (d : X → X → ℝ) (ν μ : Measure X) (r : ℝ) (z : X) : ℝ≥0∞ := ν {w | d z w < r} / μ {w | d z w < r}
/-- general kernel and normalization -/
def kernelQuotient (k : ℝ → X → X → ℝ≥0∞) (ν : Measure X) (m : ℝ → X → ℝ≥0∞) (r : ℝ) (z : X) : ℝ≥0∞ := (∫⁻ w, k r z w ∂ν) / m r z
```
`ballQuotient` is the kernel quotient of an indicator. Beurling's densities are the case `S = univ`, `l = atTop`, `d = dist`. Agreement lemmas have the definition of each project, unfolded, on
the right-hand side: BD/Defs (`densityQuot`, upper, lower), SM (lower), MR2006561 (balls of radius `r · massRadius μ z`; closed balls in the numerator), MR2086705 (disc, logarithmic:
`(∑' a ∈ Λ, ρ(a,z) < r, 1 - ρ(a,z)) / log (1/(1-r))`, `l = 𝓝[<] 1`), MR1682065 (strips `|Im| < A`, intervals `[x, x+r)`, then `⨆ A`).
Then the API that the papers prove again and again: monotonicity in `ν`, `μ` and `l`, `lower ≤ upper`, scaling of `ν` and `μ`, characterizations
(`upperDensity < c ↔ …` for large `r`), invariance under isometries, change of a finite set of points, comparison under perturbation of `μ`.
