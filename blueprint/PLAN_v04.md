# Plan of v0.4.0

Same rules as `GUIDE_port.md` (read it first), with these additions.

- Sources are now on v4.37.0-rc2 and are modules: most files can be taken with a change of namespace. The work is to choose the best copy, to **generalize the carrier** (a result about
  the sphere or a torus that is true on a measure space is stated on a measure space), to use the library, Mathlib and Tau Ceti where they have the lemma, and to state it without the paper.
- Search by content and not only by name (`exact?` in a scratch file for short lemmas): the reports searched mostly by name. List in the report what you dropped and what replaces it.
- Root namespace `AnalysisToolkit`; inside, a namespace only for dot notation. Names must not collide with those of the library (`INDEX.md`), Mathlib and Tau Ceti. A file that
  imports everything is built at the merge.
- A public theorem has a docstring with the statement in words, without names of papers' theorems. Constants are explicit, or of the form `∃ C, ∀ …` with the types and spaces **outside** the
  quantifier. Statements with a free exponent: test `0` and `∞`. Real quantities in `∃ R₀ > 0` with their type. An identity with `∑'` also states `Summable`, or uses `HasSum`.
- Definitions are `@[expose]` and do not contain long proofs: paper statements copy them into a file that imports only Mathlib. Prefer definitions with Mathlib only; if Tau Ceti has the notion, add a lemma
  that relates both.
- Provenance line in the module docstring: which project and file, and what changed.
- Files below 600 lines. No linter warning in the **module build** (`scripts/lbuild AnalysisToolkit.X.Y`).

## Topics
| Branch | Modules | Sources (the best copy to start from first) | Finished users | Waiting papers |
|---|---|---|---|---|
| `dpp` | `Determinantal/{ProjectionKernel,Process,LinearStatistic,Concentration}` | `MR3742810/PeriodicRiesz/{Defs,Dpp/*}`, `MR3550366/HarmonicEnsemble/{Kernel/Projection,Dpp/{Intensities,LinearStatistic,Chernoff}}` | MR3550366, MR3742810 | MR4805837 |
| `chordal` | `Sphere/{Chordal,Rotations,Stereographic,PolynomialKernel}` | `MR3887776/SamplingPolynomials/{Defs,Chordal,Sections}`, `MR3831027/BetaEnsembles/{Defs,Sphere/*}`, `MR4188817/OptimalCondition/SphereCoordinates` | MR3887776, MR3831027, MR4188817 | MR4895872, MR5020447, MR4805837 |
| `rkernels` | `Kernels/{FiniteDimensional,Frames,LipschitzLimits}` | `MR4348905/PolyInterp/Hilbert/{Kernel,Transport}`, `MR3805019/RealSampling/Hilbert/{Kernel,Transport}`, `MR3887776/SamplingPolynomials/Frames` | MR3805019, MR4348905, MR3887776 | MR5020447, MR4895872, MR4492500 |
| `sphere` | `Sphere/Euclidean/{Defs,Geodesic,Surface,Caps,Polynomials,Harmonics,Dimension}` | `MR3550366/HarmonicEnsemble/{Defs,Sphere/*}`, `MR2726443/FeketeSphere/{Defs,Sphere/*}`, `MR2418285` | MR2418285, MR2726443, MR3550366 | MR4805837 |
| `bernstein` | `PaleyWiener/{BernsteinSharp,NormalFamily}` | `MR4802989/PointEvaluation/Variation/Bernstein`, `MR3223467/{BandlimitedLipschitz/BernsteinInequality,OrtegaCerdaSeip/Bernstein/NormalFamily}` | MR4802989, MR3223467, MR2500512 | MR5028029 |
| `weaksets` | `Sequences/WeakLimits`, `Special/PoissonTails` | `MR4019089/StrictDensity/{Defs,Abstract/WeakSets}`, `MR3336091/GaborDeformation/Localization/{Basic,WeakSets}`; `MR5032577/CountingStatistics/GinibreEdge/Poisson` | MR4019089, MR3336091; MR5032577 | MR4492500 |

## Notes for each topic
- **dpp**: a measurable space `X` with a σ-finite `μ`, `K : X → X → ℂ`. One definition of projection kernel, trace and process; the bridge to `TauCeti.determinantalEnsemble` is a lemma. Wanted: probability measure, simple points,
  joint intensities, mean and covariance of linear statistics (`½ ∬ (f-f)(g-g)|K|²`), variance of the number of points in a set, Chernoff's bound. The energies stay in the papers.
- **chordal**: the sphere in the plane model: `chord z w = |z-w|/(√(1+|z|²)√(1+|w|²))`, the probability measure `dA/(π(1+|z|²)²)`, the rotations `(az+b)/(-b̄z+ā)`, measure of the discs, `chord = ½ ‖·-·‖` of the stereographic images and the
  image of the measure; then polynomials of degree at most `n` with the weight `(1+|z|²)^{-n}`: reproducing kernel, coherent states, `|p|²/(1+|z|²)^n ≤ (n+1)‖p‖²`. Sampling and interpolation stay in the papers.
- **kernels**: for `V : Submodule 𝕜 (X → 𝕜)` with `RCLike 𝕜` (the sources have `ℝ`; the waiting papers need `ℂ`: put the conjugations), finite dimension, a measure for which `V` embeds in `L²`; kernel, uniqueness, extremal property, trace, dual frames and dual bases. Frames of a Hilbert space as in MR3887776.
  Compare with `Mathlib` and Tau Ceti (`RKHS`, `IsFrame`). Keep out what depends on spaces of polynomials.
- **sphere**: `𝕊^d` in `EuclideanSpace ℝ (Fin (d+1))`, geodesic distance, caps, surface measure, rotations, restrictions of polynomials, spherical harmonics, dimensions. No Jacobi polynomials in this version. First compare each definition with Tau Ceti.
- **bernstein**: for any type `t ≥ 0` (the source has `π`; rescale), with `IsExpTypeLE` of the library. Riesz's interpolation formula, `‖f'‖ ≤ t M`, the form of Duffin and Schaeffer, `L^p` if it is in the source. Compactness: locally uniform limits, subsequences, ultrafilters.
- **weaksets**: compare with `TauCeti.IsKuratowskiLimit` and prove the relation. `Sequences/Separated.lean` has the notions of separated set. Poisson tails: only the Chernoff-type bounds and the relation with `∫ t^n e^{-t}/n!`.
