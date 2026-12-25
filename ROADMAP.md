# Roadmap

A topic enters when a second paper needs it. The queue is the list of papers waiting to be formalized (identifiers of MathSciNet).

## Next

In this order, if nothing else is proposed (`TOOLKIT_PROPOSALS.md` in the workers' folder):

- **Spectral layer of a compact Riemannian manifold** (`BeurlingLandau/` of MR2956935: decay of the kernel from finite speed of propagation, local Weyl law), copied in MR3010851 and MR3403969. It is large,
  and no paper of the queue asks for it.
- **Submanifolds of `ℝ^m`, their volume and charts** (`RealSampling/Geometry` of MR3805019: MR3808652, MR4348905).
- **Equality of the Monge–Ampère measures under a holomorphic change of variables**, which MR3805019 needs to use `exists_mongeAmpereMeasure` with its definition of equilibrium measure (for all charts).
- **The folder `Monotonicity/`** of MR4929479 (three users, with MR3885157 and MR4895872; between 5000 and 12000 lines, and no paper of the queue asks for it), and weak products (MR2993031, MR3885157).
- **Jacobi polynomials and zonal kernels on the sphere** (peak functions, sub-mean value property; MR2418285, MR2726443, MR3550366), the part of the sphere that is not here.
- **The Riesz projection on the torus** (MR2993031), in the model `ι → Circle` of `Torus/`, and Poisson means (MR3858278, MR4198688).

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
- **The formula of P. Jones for `∂̄` with a Carleson measure as datum** (MR1949832, MR1682065 for measures far from the boundary, MR2346540 for functions). A common form needs a new proof, and no
  paper of the queue asks for it.
- **Weighted Fock spaces with doubling weights** (MR2538941, MR2754834, MR2956927): Bergman kernel and Fekete points; they use the radius of mass one, which is here. The
  multiplier theorem of MR1949832 (an entire function with `|h| ≍ e^φ` off its zeros) is a main theorem and stays in that project; if these papers need it, it should enter.
- **Hardy spaces of holomorphic functions** on the disc and on the polydisc, and their boundary values (MR2993031, MR3240999, MR3858278). The spaces `H^p` of functions on the torus are in `Torus/`.
- **Several variables and manifolds** (MR2217685, MR2956935, MR3010851, MR3459956): the d-bar equation for forms and Hörmander's theorem in `ℂⁿ`.
- **Other densities**: the densities of Beurling–Malliavin and of Korenblum (MR2277823) are not of the general form of the library, which is uniform in the centre.
