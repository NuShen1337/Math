# Boundary Domains

What is the least dimension in which a family of projections can attain a given score?

## Papers

Three papers by NuShen (`nushen1337@gmail.com`) share one [Lean library](BoundaryDomains.lean).

| Paper | Subject | Lean import |
| --- | --- | --- |
| [Boundary Domains I](I/paper.pdf) | Foundations, three-domain structure, and resource complexity | [`BoundaryDomains.Foundations`](BoundaryDomains/Foundations.lean) |
| [Boundary Domains II](II/paper.pdf) | Unified inverse constructions | [`BoundaryDomains.Inverse`](BoundaryDomains/Inverse.lean) |
| [Boundary Domains III](III/paper.pdf) | Unified upper and lower bounds | [`BoundaryDomains.Bounds`](BoundaryDomains/Bounds.lean) |

The [proof index](Audit/ProofCoverage.md) links 175 numbered results and 537 arguments in the text to Lean proofs and their hypotheses.

## Use the library

Run `lake --keep-toolchain update` in this directory once. In a sibling project, use the same [Lean toolchain](lean-toolchain) and add the following dependency to `lakefile.toml`.

```toml
[[require]]
name = "BoundaryDomains"
path = "../Boundary-Domains"
```

Run `lake --keep-toolchain update` in your project. Import one volume or all three. If you also have a `Paper` or `Statement` target, use [distinct module names](Audit/ProofCoverage.md#client-module-names).

```lean
import BoundaryDomains

open BoundaryDomains

example (F : Coeff) :
    optimum F (fun i j : Bool => i ≠ j) 7 (1/3) = 1 :=
  single_edge F (by decide) (by norm_num) (by norm_num)
```

Save this example as `Example.lean` and run `lake --wfail lean Example.lean`.

## Lean proof

From the Boundary Domains directory, use Lean `v4.35.0-rc3` and the [pinned Mathlib revision](lakefile.toml).

```sh
lake --keep-toolchain update
lake exe cache get
lake --wfail build
lake build Challenge
lake env lean --run Audit/CompareStatements.lean
```

[Challenge](Challenge.lean) contains the exercises. Only that separate build issues `sorry` warnings. The [comparison](Audit/CompareStatements.lean) checks all 12,173 statements against [Solution](Solution.lean). See [Reproduction](Audit/ProofCoverage.md#reproduction) for the nanoda replay.

## License

See [LICENSE](LICENSE).
