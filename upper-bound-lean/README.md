# Four-Dimensional Sphere Packing Density Upper Bound ($\Delta_4 \le 627283 / 1000000 = 0.627283$)

This directory contains a self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving

$$\Delta_4 \le \frac{627283}{1000000} = 0.627283$$

for the optimal sphere packing density in $\mathbb{R}^4$ (`teorth/optimizationproblems` constant `36a`), where `spherePackingDensity4D` is defined in `Challenge.lean` using Mathlib's Lebesgue measure on `EuclideanSpace ℝ (Fin 4)`.

The bound couples a 2-point Laguerre–Gaussian radial function, a truncated 3-point harmonic kernel on $\mathbb{R}^4$, and a 4-point Bachoc–Vallentin kernel on the $S^3$ link (supported on a smooth-tapered spherical shell around each sphere center, constraining triples of neighbors relative to a fixed center).

## Benchmark Context

| Bound | Value | Reference / Status |
| :--- | :--- | :--- |
| $D_4$ lattice lower bound | $\pi^2 / 16 \approx 0.616850$ | Known best lower bound in $\mathbb{R}^4$ |
| Three-point SDP upper bound | $\approx 0.636108$ | Cohn–de Laat–Salmon (2022, arXiv:2206.15373) |
| Prior benchmark upper bound | $0.6331567404^*$ | `teorth/optimizationproblems` constant `36a` |
| **This formalization** | **$627283 / 1000000 = 0.627283$** | Kernel-checked Lean 4.36.0 (`Solution.lean`) |

## Proof Architecture

`Solution.lean` does not import `Challenge.lean` and assembles the following modules:

- `Challenge.lean` & `C36aUB/Defs.lean`: Definitions of 4D sphere packings (`IsSpherePacking4D`), upper packing density (`packingUpperDensity`), optimal density `spherePackingDensity4D`, and `targetUpperBound = 627283 / 1000000`.
- `C36aUB/PeriodicReduction.lean`, `C36aUB/PeriodicNeighborSum.lean`, `C36aUB/HermiteFourier1D.lean`, `C36aUB/FourierPoisson4D.lean`, `C36aUB/PoissonSum4D.lean`: Reduction from arbitrary packings to periodic packings, exact 4D Fourier transform of Laguerre–Gaussian radial functions, and Poisson summation in $\mathbb{R}^4$.
- `C36aUB/SU2Harmonics.lean`, `C36aUB/LegendreS2PosDef.lean`, `C36aUB/DomainGeom.lean`, `C36aUB/ExpTaylorUpper.lean`, `C36aUB/JointMasterTheorem.lean`, `C36aUB/MasterBound.lean`: Positive-definiteness of the 3-point harmonic kernel on $\mathbb{R}^4$ and the 4-point ($S^3$-link) Bachoc–Vallentin kernel, plus the master density bound under the scale $r_0 = \sqrt{9 / (2\pi)}$ chosen so that $2\pi r_0^2 = 9$ and $\operatorname{vol}(B_{r_0/2}) = 81/128$ are rational.
- `C36aUB/Laguerre1DSOS.lean`, `C36aUB/LaguerrePolyBridge.lean`, `C36aUB/ChebSOSCore.lean`, `C36aUB/Cheb1Accum.lean`, `C36aUB/Cheb3Accum.lean`, `C36aUB/Grid3Accum.lean`, `C36aUB/Cheb3TargetEval.lean`, `C36aUB/ProdTriePoly.lean`, `C36aUB/PutinarDomainBridge.lean`, `C36aUB/CertBridge.lean`, `C36aUB/FastDomainBridge.lean`: Exact integer Stieltjes, Lukács, and 3D Chebyshev Putinar sum-of-squares evaluators and verification bridges.
- `C36aUB/Cert/*`: Rationalized witness parameters (`Params.lean`) and kernel-checked certificates for all eight analytic domains — `C0` (`DomainC0`), `C1` (`DomainC1`), `C2_seg0` & `C2_seg1` (`DomainC2`), `S_far` (`DomainSfar`), `S_mid` (`DomainSmid`), `S_in` (`DomainSin`), and `D_BV` (`DomainDBV`) — together with their sharded Cholesky–Gram submodules.
- `Solution.lean`: Final assembly of `SpherePacking4DC36a.spherePackingDensity4D_upper_bound` (axioms: `propext`, `Classical.choice`, `Quot.sound`).
- `AxiomAudit.lean`: Standalone `#print axioms` audit script (outside the `Solution` dependency closure).

## Building

```bash
lake exe cache get
lake build
```

## Authorship and Automation

Human author G. Du designed the mathematical framework (coupled 2-, 3-, and 4-point $S^3$-link bound, eight-domain decomposition, and rational scale choice), audited the problem definitions and boundary hypotheses, and reviewed and verified the final builds. Automated numerical SDP solvers and AI coding assistants were used for offline witness search, rational Cholesky factor extraction, and drafting Lean 4.36.0 proof scripts and sharded certificate modules checked by the Lean kernel.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
