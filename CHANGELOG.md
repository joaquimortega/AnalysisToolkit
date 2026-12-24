# Changelog

Releases are tags and are never moved. Public names are only added; a name that changes keeps a deprecated alias.

## v0.4.0 (2026-12-24): scripts for the papers; sphere, kernels, determinantal processes

Only additions in the library; the names of v0.3.0 do not change, and a paper of v0.3.0 builds without changes.

- **Exponential type**: M. Riesz's interpolation formula, Bernstein's inequality with the sharp constant in the uniform norm (also with values in a normed space) and in `L^p`, `1 ≤ p ≤ ∞`, the
  inequality of Duffin and Schaeffer, and compactness: bounded sequences in `PW_t^p` have subsequences that converge locally uniformly, with the limit in the space.
- **Weak limits of sets** in metric spaces: compactness, uniqueness, separation, counting and sums in the limit. Tails of the Poisson distribution.
- **Reproducing kernels of finite dimensional spaces** of functions, real or complex: orthonormal bases, extremal property of the diagonal, trace, off-diagonal estimate; frames, dual frames and
  biorthogonal families; one-sided weak limits of measures tested with Lipschitz functions.
- **Determinantal processes** of a projection kernel with finite trace: joint intensities, mean, covariance and variance of linear statistics, number of points in a set and its concentration.
- **The sphere `𝕊²` in the plane**: chordal distance, rotations, invariant measure, polynomials with weight and their reproducing kernel, relation with the unit sphere of `ℝ³`.
- **The sphere `𝕊^d`**: geodesic distance, caps and their measure, polynomials of degree at most `L`, spherical harmonics, dimensions, Bernstein's inequality with the constant `L`. Bernstein's
  inequality for trigonometric polynomials with the sharp constant. Balls of doubling measures.
- **Scripts for the papers**, with the repairs that the projects had made in their own copies, and tests (`tests/scripts/`). They work in any paper without editing them.
  - `make_challenge.py`: keeps `include`, `omit … in`, `variable … in`, `set_option … in`, local instances and local notations; removes from `open N (a b)` the names that are not copied; accepts
    `let … :=` and `by` in a statement; copies what a shared auxiliary proof needs; declares the namespaces that are only opened; new key `hidden` for definitions with a body that is not
    exposed; refuses to write over the root module. The definitions and theorems of a module are now together, so a challenge file made again looks different from the old one.
  - `run_comparator.sh`: temporary files on the disk of the project, `--split N` and lists of theorems for papers that do not fit in the memory cap, locks released while it waits for memory.
  - `lbuild --file` uses the options of the lakefile, linters included.
  - New: `check_statements.py`, `check_names.py`, `check_binders.py`, `long_proofs.py`, `rewrap.py`, `gen_root.py`, `new_worktree.sh`, `merge_impl.sh`, `set_identity.sh`,
    `build_tauceti_module`, `KernelProfile.lean`, `NatBinders.lean`.

## v0.3.0 (2026-12-22): Paley–Wiener spaces

Only additions; the names of v0.2.0 do not change, and a paper of v0.2.0 builds without changes.

- Entire functions of exponential type (`IsExpTypeLE`) and the spaces `paleyWienerLp t p`, `0 < p ≤ ∞`.
- The Paley–Wiener theorem for `p = 2`, with a proof that `lake comparator` can check within 12 GB (that of Tau Ceti cannot be checked), and for `1 ≤ p ≤ ∞` with the
  Fourier transform of tempered distributions.
- The Plancherel–Pólya inequality for `0 < p ≤ ∞` and its consequences: pointwise bounds, inclusions, sums over separated sets and families, and Bernstein's inequality in `L^p` with a
  constant that is not sharp.
- For `PW_t²`: Parseval's identity and interpolation on a lattice. For all `p`: division by a zero and moving a zero. Jensen's inequality for finitely many zeros, also for functions of
  exponential type, and the uniqueness theorem for perturbed lattices.
- The comparison of dimensions of Ramanathan and Steger, the bound `∫ exp(-m{h ≤ h(a)}) dm(a) ≤ 1`, and the sum of `θ⁻²` over a separated family of real numbers.
- Polynomials on the unit circle: Bernstein's inequality in `L^p`, `0 < p ≤ ∞`, with the sharp constant; M. Riesz's theorem; Hardy's monotonicity of the integral means; the Plancherel–Pólya
  inequality for points on the circle or at distance `O(1/n)` from it, with a bounded number of points in each disc of radius `1/n`, and the converse, which says that the condition is necessary.
- `BallGeometry.secondCountableTopology` has low priority, so that a definition on `ℂ` finds the instance of Mathlib, as in a file that imports only Mathlib.
- Scripts for the papers: `make_challenge.py` copies definitions that contain proofs, also when the proof is private to its module; `check_constants.sh`, with
  `DumpConstants.lean`, replaces `CompareConstants.lean`: less memory, proofs inside definitions included, and it always ends with `OK` or `FAILED`. `lbuild` and `run_comparator.sh` wait until there is
  enough free memory.

## v0.2.0 (2026-12-22): weights and sequences

Only additions; the names of v0.1.0 do not change.

- Geometry of the disc: triangle inequalities and automorphisms for the pseudohyperbolic and the hyperbolic distance, hyperbolic area.
- Subharmonic weights with their Riesz measure (`IsSubharmonicWeight`), holomorphic approximation of a weight on a disc, local estimates of `|f|^p e^{-φ}`.
- Radial averaging and smoothing kernels, regularized weights, local potentials and their Laplacian, potentials in the disc and in the plane.
- Holomorphic functions with prescribed modulus and zeros (`IsWeakLogModulus`).
- Separated sequences for a distance given as a function, counting, sums over separated sequences, Carleson measures in the disc and on the line.
- Beurling densities in one general form, with a lemma for each definition of the finished papers.
- Locally doubling measures, porous sets, the radius of mass one, integrals against doubling measures, moment matching.
- Scripts for the papers: the generated challenge file separates the parts that come from different files (with the script of v0.1.0 the comparator could say
  `Const does not match` for definitions with numerals), and `CompareConstants.lean` lists all the constants that differ in a few seconds.

## v0.1.0 (2026-12-22): core

First release. Lean v4.37.0-rc2, Mathlib `a7bad5ae`, Tau Ceti `b1f62893`.

- Wirtinger calculus: `dz`, `dbar`, `ddbar`, second derivatives, integration by parts.
- Weak solutions of the d-bar equation, equivalence with Tau Ceti's notion, Weyl's lemma.
- Cauchy transform and Pompeiu's formula, for Tau Ceti's `cauchyTransform`.
- Integrals in polar coordinates and of radial functions.
- Weak Laplacian, Weyl's lemma in its classical form, logarithmic potentials.
- Local estimates of holomorphic functions, a removable singularity theorem.
- Hörmander's weighted L² theorem in one variable, with the Bochner–Kodaira identity and a corollary on holomorphic approximation.
- Index, checked against the compiled library; scripts for the papers that use the library.
