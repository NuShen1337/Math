# Math

Research papers and their Lean 4 formalizations by NuShen. Each project has its own toolchain, build instructions and proof index.

## Cryptography

[NuSeal](Cryptography/NuSeal/) studies public-key encryption and short keys. The [paper](Cryptography/NuSeal/paper.pdf) gives separate security proofs for the scalar construction, which assumes decisional LWE, and the theoretical construction, which assumes indistinguishability obfuscation and two-message oblivious transfer. Both proofs use the classical random-oracle model.

## Computer science

[Alternation-Rank](Computer-Science/Alternation-Rank/) asks how often the output of an adaptive NP-oracle computation can change as more answers become certifiable. The [paper](Computer-Science/Alternation-Rank/paper.pdf) relates this number to the cost of parallel queries and to the complexity of computing the rank itself. The [proof index](Computer-Science/Alternation-Rank/Audit/ProofCoverage.md) lists the hypotheses of the conditional results.

## Graph theory

[One Missing Dimension](Graph-Theory/One-Missing-Dimension/) answers two questions of Mančinska and Roberson about projective rank. A finite graph can have irrational projective rank, and even a rational value can fail to be attained. The [paper](Graph-Theory/One-Missing-Dimension/paper.pdf) also gives one graph with exact minima at the same infinite sequence of ranks in several models. The [proof index](Graph-Theory/One-Missing-Dimension/Audit/ProofCoverage.md) links the results to Lean.

## Boundary domains

[Boundary Domains](Boundary-Domains/) studies the dimension needed to realize projection and frame constraints. [I](Boundary-Domains/I/paper.pdf) develops the three domains and their resource costs. [II](Boundary-Domains/II/paper.pdf) gives inverse constructions and [III](Boundary-Domains/III/paper.pdf) gives upper and lower bounds. All three share a [Lean library](Boundary-Domains/BoundaryDomains.lean) and a [proof index](Boundary-Domains/Audit/ProofCoverage.md).

## Checking a paper

All projects use Lean `v4.35.0-rc3`. NuSeal pins Mathlib at `728a93e`. Alternation-Rank, One Missing Dimension and Boundary Domains pin it at `c55e6e7`. Run the checks from the project directory. The [NuSeal instructions](Cryptography/NuSeal/README.md), [Alternation-Rank instructions](Computer-Science/Alternation-Rank/README.md), [One Missing Dimension instructions](Graph-Theory/One-Missing-Dimension/README.md) and [Boundary Domains instructions](Boundary-Domains/README.md) give the full commands.

1. Run `lake --wfail build`. The default targets must build without warnings.
2. Build `Challenge` separately and compare its statements with the proved declarations in `Solution`.
3. Replay the proofs and their dependencies in nanoda using the project's axiom allowlist.
4. Compare the hypotheses and conclusions in the paper with the Lean statements. Record which steps rely on cited results or on arguments given in the paper.

## License

The [license notices](LICENSE) identify the terms for each project and its bundled sources.
