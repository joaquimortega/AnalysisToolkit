# AnalysisToolkit

A Lean 4 library of tools of complex and harmonic analysis, in one variable and, for some topics, in `ℂⁿ`, on spheres, on the torus and on manifolds, common to the formalizations of the papers of J. Ortega-Cerdà and
coauthors: calculus with ∂ and ∂̄, weak solutions, Weyl's lemma, Cauchy transform, local estimates, Hörmander's weighted L² theorem, subharmonic weights and
their Riesz measure, geometry of the disc, separated sequences, Carleson measures, Beurling densities, doubling measures, Paley–Wiener spaces,
polynomials on the circle and on the sphere, reproducing kernels in finite dimension and frames, determinantal processes, Fourier analysis on the torus,
Monge–Ampère densities and Bergman measures in `ℂⁿ`, volume, Laplacian and eigenfunctions on Riemannian manifolds. Since v0.6 also Hörmander's theorem in `ℂⁿ`, Fekete points, the sphere of `ℂⁿ` and `ℂℙⁿ`,
Jacobi polynomials and zonal kernels, sets of finite perimeter, isoperimetric inequalities, the coarea formula, Weyl's law on compact manifolds, Gaussian analytic functions, and Blaschke products and Carleson's interpolation theorem in the half-plane. Since v0.7 also Hardy and weighted Bergman spaces of the unit disc, Forelli–Rudin estimates and the Bergman projection,
and the unit ball of `ℂⁿ` with its Poisson–Szegő kernel and its Hardy, Bergman and Bloch spaces.

**[INDEX.md](INDEX.md) lists every definition and theorem with a one-line statement**, and the results of Mathlib and Tau Ceti on the same topics.
Look there first.

It is built on [Mathlib](https://github.com/leanprover-community/mathlib4) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti), at the commits fixed in
`lakefile.toml`, with Lean `v4.37.0-rc2`. There is no `sorry`, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## What is in it, and what is not

A result enters if **at least two papers need it** and **neither Mathlib nor Tau Ceti has it**. When they have it, the library uses their version and the index
points to it. The main theorems of the papers stay in their own repositories. Plans and what was left out: [ROADMAP.md](ROADMAP.md).

Most of the contents were extracted from finished formalizations and generalized a little; each file says where it comes from. Some classical topics were written
here, such as the Plancherel–Pólya inequality for all exponents, the unit ball of `ℂⁿ`, and the Forelli–Rudin estimates with the Bergman projection; their files say so.

## Conventions

- `dz` and `dbar` have the factor `1/2`; `ddbar φ = ∂²φ/∂z∂z̄` is **one quarter** of Mathlib's Laplacian `Δ`. Many papers write `Δ` for `ddbar`: check it.
- `IsWeakDbarSol Ω u g` is `∂̄u = g` in the sense of distributions: `∫ u ∂̄α = -∫ g α`. It agrees with `TauCeti.HasWeakConjWirtingerDerivOn`.
- The Cauchy transform is Tau Ceti's, `π⁻¹ ∫ (w - z)⁻¹ f z`, so that `∂̄` of it is `f`.
- `hyperbolicDist` (Tau Ceti) is `artanh` of the pseudohyperbolic distance, and `hyperbolicArea` is `(1-|z|²)⁻² dA`, **without** the factor `1/π`.
- Tau Ceti's `hyperbolicDist` and `pseudoHyperbolicExpr` are functions on `ℂ × ℂ` that mean something only in the unit disc. Use them with sets, centres and
  measures in the disc, or use the type `PoincareDisc`.
- The upper and lower densities have one definition, for a quotient that depends on a centre and a scale, a set of centres and a filter of scales. The densities of
  the finished papers are special cases, with a lemma for each in `Sequences/Variants.lean`.
- Exponential type is in radians: `paleyWienerLp t p` has the functions of type at most `t`, `|f(z)| ≤ C_ε e^{(t+ε)|z|}`; many papers write `PW_τ` for `t = π τ`.
- Kernels are linear in the first variable: `K x y = ∑ e i x * conj (e i y)`, and `f x = ∫ K x y f y`. Mathlib's inner product is linear in the second one.
- The sphere `𝕊²` in the plane has the chordal distance with maximum `1` and the **probability** measure `chordalMeasure`. On `𝕊^d ⊂ ℝ^{d+1}`, `sphereMeasure` is the area and
  `normSphereMeasure` the probability measure; `geoDist` is the angle, and the caps `sphericalCap u r` are open with angular radius `r`.
- The complex derivatives in `ℂⁿ` are Tau Ceti's: `conjWirtingerDeriv u z v`, with the factor `1/2`, and `leviForm φ z v v`, which in one variable is `ddbar φ z * ‖v‖ ^ 2`.
- On the unit sphere of `ℂⁿ` the measure is Tau Ceti's **probability** measure `uniformSphereMeasure`, and `fubiniStudyMeasure` and `projectiveMeasure` are probability measures. The perimeter `spherePerimeter` is taken with the probability measure too: divide the usual
  perimeter by the area of the sphere. The Euclidean `perimeter` is not normalized.
- `carlesonDelta Z` and the Blaschke products of the half-plane are for families `Z : ι → ℂ`, with multiplicities; for a set take the inclusion.
- The coefficients of a Gaussian analytic function are standard complex Gaussians of density `π⁻¹ e^{-|z|²}`, so `E|a|² = 1`, and `zeroMeasure f` counts zeros with multiplicity.
- In `Pluripotential` the weights enter as `|p|² e^{-kφ}`, so the model weight is `log (1 + ‖z‖²)`, without the factor `½`, and the envelope of the weight `0` is twice the
  usual extremal function. `maDensity u = (n!/πⁿ) det (∂²u/∂zᵢ∂z̄ⱼ)` has mass `1` for the model weight.
- The torus is `ι → Circle` with `ι` countable, finite or infinite, and the Haar **probability** measure; `coeff f α = ∫ f conj(z^α)`, and `Torus.MemHardy p` is for `p ≥ 1`.
- In the unit disc, the Hardy norm is taken on circles with the normalized measure `dθ / 2π` (`MemHardy p`, `0 < p ≤ ∞`), the Bergman spaces with `(α+1)/π (1-|z|²)^α dA`, a probability measure for `α > -1`, and `szegoKernel z w = (1 - z w̄)⁻¹`.
- The unit ball of `ℂⁿ` is in `EuclideanSpace ℂ (Fin n)`, and `⟨w,z⟩` is `inner ℂ z w`, linear in `w`. The volume `ballVolume`, its weighted forms `ballWeightedVolume` (`c_α (1-‖z‖²)^α`, with `c_α` such that the mass is `1`, `α > -1`; zero for `α ≤ -1`)
  and the measure of the sphere are **probability** measures; the invariant measure is `(1-‖z‖²)^{-n-1}` times `ballVolume`; for `n = 1` it is `hyperbolicArea` divided by `π`. The function spaces are in the namespace `AnalysisToolkit.Ball`.
- On a Riemannian manifold the volume is not normalized and the Laplacian is `div grad`, so the eigenvalues are those of its negative.
- Quantities that may be infinite are in `ℝ≥0∞` (`∫⁻`), so that an infinite integral is not `0`.
- There is one definition for each notion, with its normalization in the docstring; variants are related by lemmas.
- Every module imports the whole of Mathlib, on purpose: a definition then elaborates to the same term in a file that imports only Mathlib, which is
  what the self-contained statement files of the papers need.

## Use

```toml
[[require]]
name = "AnalysisToolkit"
git = "https://github.com/joaquimortega/AnalysisToolkit"
rev = "v0.7.0"
```

The project must have the same toolchain. Releases are tags and are never moved. After `v0.1.0` public names are only added; a name that changes keeps a
deprecated alias. See [CHANGELOG.md](CHANGELOG.md).

`consumer/` has scripts for the papers (a paper copies the folder to `scripts/`, with `cp -r consumer/. scripts/`; nothing in them has to be edited): a build wrapper, the generator of the self-contained
statement file for `lake comparator`, which copies the definitions that the statements need from the paper, from this library and from Tau Ceti, worktrees and merges, and checks
of statements, names, axioms and long proofs, and a comparison of the numbered results of a paper with its list of theorems. The first lines of each script say how it is used.

## Maintenance

`scripts/gen_index.py` writes the index and fails if a public declaration is missing or has no docstring; `scripts/check_release.sh` runs all the checks that
a release must pass. `tests/scripts/run_challenge.sh` and `tests/scripts/run_tools.py` test the scripts of `consumer/`; both can be run with an older copy of the scripts, to see
which faults it has.

## How to cite

J. Ortega-Cerdà, *AnalysisToolkit: a Lean 4 library of tools of complex and harmonic analysis*, version of the tag used,
https://github.com/joaquimortega/AnalysisToolkit.

The proofs were written by Claude (Anthropic) under the direction of J. Ortega-Cerdà. License: Apache-2.0.
