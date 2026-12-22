# Roadmap

A topic enters when a second paper needs it. The queue is the list of papers waiting to be formalized (identifiers of MathSciNet).

## Next

Nothing is fixed. The candidates are below; a proposal from a paper (`TOOLKIT_PROPOSALS.md` in the workers' folder) goes first. Small additions to `v0.2`:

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
  harmonics and Bernstein inequalities. Many papers of the queue use them; it is the first candidate for a new part.
- **Paley–Wiener spaces** (MR3264501, MR4802989, MR5028029; `Ê'(ℝ)` in MR2218984): definition through the Fourier transform or by growth, Plancherel–Pólya.
- **Weighted Fock spaces with doubling weights** (MR2538941, MR2754834, MR2956927): Bergman kernel and Fekete points; they use the radius of mass one, which is here. The
  multiplier theorem of MR1949832 (an entire function with `|h| ≍ e^φ` off its zeros) is a main theorem and stays in that project; if these papers need it, it should enter.
- **Hardy spaces**, on the disc and on the polydisc (MR2993031, MR3240999, MR3858278, MR4386412, MR4608510).
- **Determinantal processes** (MR3550366, MR3742810, MR4188817, MR4805837, MR3831027): correlation functions, linear statistics, energies.
- **Several variables and manifolds** (MR2217685, MR2956935, MR3010851, MR3459956): the d-bar equation for forms and Hörmander's theorem in `ℂⁿ`.
- **Other densities**: the densities of Beurling–Malliavin and of Korenblum (MR2277823) are not of the general form of the library, which is uniform in the centre.
