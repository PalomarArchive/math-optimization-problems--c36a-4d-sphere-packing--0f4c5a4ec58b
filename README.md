# Four-Dimensional Sphere Packing Density Upper Bound ($\Delta_4 \le 627283/1000000$)

Self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving $\Delta_4 \le 627283 / 1000000 = 0.627283$ for the sphere packing density in $\mathbb{R}^4$ (`teorth/optimizationproblems` constant `36a`), via a coupled 2-point, 3-point, and 4-point ($S^3$-link Bachoc–Vallentin) Putinar sum-of-squares certificate across eight analytic domains (`C0`, `C1`, `C2_seg0`, `C2_seg1`, `S_far`, `S_mid`, `S_in`, `D_BV`).

| Bound | Value | Reference |
| :--- | :--- | :--- |
| $D_4$ lattice lower bound | $\pi^2 / 16 \approx 0.616850$ | Best known lower bound in $\mathbb{R}^4$ |
| Three-point SDP upper bound | $\approx 0.636108$ | Cohn–de Laat–Salmon (2022, arXiv:2206.15373) |
| Prior benchmark upper bound | $0.6331567404^*$ | `teorth/optimizationproblems` constant `36a` |
| **This formalization** | **$627283 / 1000000 = 0.627283$** | `upper-bound-lean/Solution.lean` |

## Contents

| Directory | Palomar Config | Documentation |
| :--- | :--- | :--- |
| [`upper-bound-lean/`](upper-bound-lean/) | `upper-bound-lean/comparator.json` | [`upper-bound-lean/README.md`](upper-bound-lean/README.md) |

## Building

```bash
cd upper-bound-lean
lake exe cache get
lake build
```

## Authorship and Automation

Human author G. Du designed the mathematical framework, audited the problem statement and boundary conditions, and reviewed and verified the final builds; automated numerical SDP tooling and AI coding assistants were used for offline witness synthesis, rational Cholesky extraction, and drafting Lean 4.36.0 proof modules verified by the Lean kernel.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
