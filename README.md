# Math

Lean 4 formalizations and their papers. Each project pins its own toolchain. Build from inside the project directory.

## Difficulty bands

The Riemann hypothesis anchors this theoretical contribution scale at 100. Scores can exceed 100. The criteria are originality, breakthrough significance, theoretical depth, generality and academic impact. For scoring purposes, assume that each result has been formally verified. Scores are independent of research time and proof length.

| Tier | Score |
| --- | --- |
| `Low` | 20-49 |
| `Medium` | 50-74 |
| `High` | 75+ |

### Reference scores

| Problem or result | Score |
| --- | ---: |
| P vs. NP | 118 |
| Riemann hypothesis | 100 |
| Navier-Stokes equations (ABCD) | 98 |
| abc conjecture | 97 |
| VP ≠ VNP | 87 |
| Local smoothing in all dimensions | 83 |
| Unique Games Conjecture | 78 |
| Kakeya maximal function conjecture in all dimensions | 73 |
| Kakeya dimension conjecture in all dimensions | 68 |
| Refutation of the Exponential Time Hypothesis | 65 |
| Four-dimensional Kakeya | 49 |
| Three-dimensional Kakeya | 45 |

## Projects

| Project | Tier | Score | Result | Lean / Mathlib |
| --- | --- | ---: | --- | --- |
| [NuSeal](Low/NuSeal/) | Low | 32 | A reduction from gap exact cover to worst-case legal short-key recovery. The scalar CCA2 bound uses decisional LWE. The theoretical construction uses iO and two-message OT for its worst-case-to-average-case reduction and CCA2 bound. Both CCA2 results use the classical random-oracle model. [Paper](Low/NuSeal/paper.pdf) | Lean `v4.35.0-rc3` / Mathlib `728a93e` |

## Submission checks

1. Run `lake --wfail build` from the project directory. The default build must finish with zero warnings.
2. Build `Challenge` separately. Compare its theorem statements with the corresponding statements in the proved version.
3. Recheck the formal proofs and their dependencies with nanoda as an independent kernel. Use the project's documented axiom allowlist.
4. Match the paper's main results to their Lean declarations before submitting. Check the hypotheses and conclusions, and record where the argument relies on a cited result or a proof given in the paper.

## License

See the [repository license notices](LICENSE).
