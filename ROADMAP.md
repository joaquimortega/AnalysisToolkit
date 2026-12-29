# Roadmap

A topic enters when a second paper needs it. The queue is the list of papers waiting to be formalized (identifiers of MathSciNet).

## Next

In this order, if nothing else is proposed:

- **The extremal problem for point evaluation in `PW^p`** (MR4802989, MR5028029), between 4000 and 7000 lines.
- **Fock spaces with doubling weights** (MR2006561, MR2538941, MR2754834, MR2914603, MR3254523), about 8600 lines: Bergman kernel and Fekete points; they use the radius of mass one, which is here. The multiplier theorem of MR1949832 (an entire
  function with `|h| ≍ e^φ` off its zeros) is a main theorem and stays in that project; if these papers need it, it should enter.
- **Submanifolds of `ℝ^m`, their volume and charts** (`RealSampling/Geometry` of MR3805019: MR3808652, MR4348905).
- **Equality of the Monge–Ampère measures under a holomorphic change of variables**, which MR3805019 needs to use `exists_mongeAmpereMeasure` with its definition of equilibrium measure (for all charts).
- **Weak products** (MR2993031, MR3885157).
- **Asymptotics of Jacobi polynomials with the main term** (MR3550366); the library has the maximum, decay estimates and the kernels.
- **The Riesz projection on the torus** (MR2993031), in the model `ι → Circle` of `Torus/`.

Small additions:

- **A potential for every locally finite measure**: for `μ` on the plane without atoms and with the local condition of continuity, a continuous weight whose Riesz
  measure is `μ`. No finished paper proves it, so it is not here; the potentials of the library ask for global integrability, or are local.
- **A counting bound for pseudohyperbolically separated sequences** with the constant that comes from the area of the discs.
- **Comparison of the radius of mass one at two points** by a power of `1 + |z - ζ| / ρ(z)`. It is in the project of MR2006561.
- **Parseval's formula for every function of `L²` of the torus** with countably many variables; `Torus/` has it for trigonometric polynomials, and Mathlib for finitely many variables.
- **The Bernstein–Markov property of Lebesgue measure on a convex body** (weight `0`), the hypothesis of `exists_tendsto_bergman` that the library does not give for any measure.
- **`Pluripotential`**: `bergmanFun` as the diagonal of a kernel of `Kernels.FiniteDimensional`, and the main theorems for a weight that is continuous only on `K`.

## Left out for now

- **`IsInterpolating` and `IsSampling`.** The finished papers have 7 and 6 different versions: values at points or weighted values, ℓ² or ℓ^p or ℓ^∞, one or
  several variables, sets or divisors, with or without uniform constants. A common form should be stated for a normed space of functions with a family of
  evaluation functionals (or, for p = 2, a reproducing kernel Hilbert space), so that sampling is a two-sided estimate and interpolation is surjectivity. Decide it with
  MR2439653, MR3887776, MR4019089 and MR5020447, which need it, and keep the existing versions as special cases.
- **More on Paley–Wiener spaces**: several variables with a convex set of frequencies (MR3264501), for which Tau Ceti has the band-limited tempered distributions; `Ê'(ℝ)` in MR2218984; the
  extremal problem in `PW^p` of MR4802989 (almost 5000 lines, one waiting paper).
- **Determinantal processes of infinite trace** (Ginibre, Bessel; MR4805837): only the identities for kernels apply to them. Energies stay in the papers.
- **Reproducing formula in `PW_t^p`, `1 ≤ p < ∞`, and Plancherel–Pólya for separated complex points in a strip** (MR5028029). For `p = 2` the formula is in Tau Ceti
  (`TauCeti.paleyWienerFunction_eq_integral_mul_conj_paleyWienerKernel`); the rest when a second paper asks for it.
- **Harmonic measure of a closed set in a domain, and superharmonic functions in the sense of Perron** (MR2297888). MR2914779 may need them; decide it when that paper starts.
- **A common form of the formulas of P. Jones for the disc and the half-plane.** The library has both for the half-plane; the disc (MR1682065 for measures far from the boundary) needs a new proof.
- **Hardy spaces of the polydisc**, and the link between `H^p` of the disc and `Torus.MemHardy` in one variable (MR2993031, MR3858278).
- **More on the function spaces of the disc**: almost everywhere radial convergence of Poisson integrals; the Bergman projection for `p = 1` and `p = ∞`, and duality; norms with derivatives; Carleson measures of Bergman spaces.
- **More on the unit ball of `ℂⁿ`**: the Bergman kernel and projection, completeness of `H^p` and `A^p_α`, boundary values.
- **Manifolds and several variables**: sections of positive line bundles (MR3459956); on a compact manifold, sampling and interpolation, which stay in their papers (MR2956935, MR3010851); isoperimetric inequalities on spheres and hyperbolic spaces of higher
  dimension in terms of the area of a smooth boundary; that balls are the only minimizers.
- **Gaussian analytic functions**: on a domain, hole probabilities, limit theorems (MR3254523).
- **Other densities**: the densities of Beurling–Malliavin and of Korenblum (MR2277823) are not of the general form of the library, which is uniform in the centre.
