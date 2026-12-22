# Roadmap

A topic enters when a second paper needs it. The queue is the list of papers waiting to be formalized (identifiers of MathSciNet).

## Next

Nothing is fixed. The candidates are below; a proposal from a paper (`TOOLKIT_PROPOSALS.md` in the workers' folder) goes first. The first two have two papers of the queue each: the sharp
Bernstein inequality for functions of exponential type and compactness in Bernstein's space (see "More on Paley–Wiener spaces"). Bernstein's inequality for trigonometric polynomials with the
sharp constant would follow from the first; from the inequality for polynomials that is here one gets `3n` in the place of `n`. Small additions:

- **A potential for every locally finite measure**: for `μ` on the plane without atoms and with the local condition of continuity, a continuous weight whose Riesz
  measure is `μ`. No finished paper proves it, so it is not here; the potentials of the library ask for global integrability, or are local.
- **A counting bound for pseudohyperbolically separated sequences** with the constant that comes from the area of the discs.
- **Comparison of the radius of mass one at two points** by a power of `1 + |z - ζ| / ρ(z)`. It is in the project of MR2006561.

## Left out for now

- **`IsInterpolating` and `IsSampling`.** The finished papers have 7 and 6 different versions: values at points or weighted values, ℓ² or ℓ^p or ℓ^∞, one or
  several variables, sets or divisors, with or without uniform constants. A common form should be stated for a normed space of functions with a family of
  evaluation functionals (or, for p = 2, a reproducing kernel Hilbert space), so that sampling is a two-sided estimate and interpolation is surjectivity. Decide it with
  MR2439653, MR3887776, MR4019089 and MR5020447, which need it, and keep the existing versions as special cases.
- **Polynomials on the sphere** and Marcinkiewicz–Zygmund families (MR2312468, MR2418285, MR2726443, MR3403969, MR4289270, MR4492500): zonal kernels, spherical
  harmonics and Bernstein inequalities. Many papers of the queue use them; it is the first candidate for a new part. The circle is here since
  `v0.3.0`.
- **More on Paley–Wiener spaces** (the spaces themselves are here since `v0.3.0`): Bernstein's inequality `‖f'‖_∞ ≤ t ‖f‖_∞` with the sharp constant, which MR4802989 and MR3223467
  use (here and in Tau Ceti the constant is not sharp); several variables with a convex set of frequencies (MR3264501), for which Tau Ceti has the band-limited tempered
  distributions; `Ê'(ℝ)` in MR2218984.
- **Compactness in Bernstein's space** (locally uniform limits of functions of type at most `t` bounded on `ℝ`): the existence of extremal functions in MR4802989 and MR5028029 uses it, and MR1682065
  has a proof (`OrtegaCerdaSeip/Bernstein/NormalFamily.lean`). First candidate for the next version, with the sharp Bernstein inequality.
- **Reproducing formula in `PW_t^p`, `1 ≤ p < ∞`, and Plancherel–Pólya for separated complex points in a strip** (MR5028029). For `p = 2` the formula is in Tau Ceti
  (`TauCeti.paleyWienerFunction_eq_integral_mul_conj_paleyWienerKernel`); the rest when a second paper asks for it.
- **Harmonic measure of a closed set in a domain, and superharmonic functions in the sense of Perron** (MR2297888). MR2914779 may need them; decide it when that paper starts.
- **The formula of P. Jones for `∂̄` with a Carleson measure as datum** (MR1949832, MR1682065 for measures far from the boundary, MR2346540 for functions). A common form needs a new proof, and no
  paper of the queue asks for it.
- **Weighted Fock spaces with doubling weights** (MR2538941, MR2754834, MR2956927): Bergman kernel and Fekete points; they use the radius of mass one, which is here. The
  multiplier theorem of MR1949832 (an entire function with `|h| ≍ e^φ` off its zeros) is a main theorem and stays in that project; if these papers need it, it should enter.
- **Hardy spaces**, on the disc and on the polydisc (MR2993031, MR3240999, MR3858278, MR4386412, MR4608510).
- **Determinantal processes** (MR3550366, MR3742810, MR4188817, MR4805837, MR3831027): correlation functions, linear statistics, energies.
- **Several variables and manifolds** (MR2217685, MR2956935, MR3010851, MR3459956): the d-bar equation for forms and Hörmander's theorem in `ℂⁿ`.
- **Other densities**: the densities of Beurling–Malliavin and of Korenblum (MR2277823) are not of the general form of the library, which is uniform in the centre.
