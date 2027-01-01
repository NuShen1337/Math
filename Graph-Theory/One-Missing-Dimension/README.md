# One Missing Dimension

Must a finite-dimensional representation attain the infimum defining projective rank? Is that infimum always rational? One finite graph answers both questions of Mančinska and Roberson in the negative. A second graph has rational projective rank with no minimizer. The same fixed-rank formula also answers a later question of Ganz about the rate of approximation in several models.

## Paper

[paper.pdf](paper.pdf) by NuShen ([nushen1337@gmail.com](mailto:nushen1337@gmail.com)).

## Lean proof

All 32 numbered results have Lean counterparts. The [proof index](Audit/ProofCoverage.md) links each result to its proof and records the hypotheses of Corollary E.3.

**1. Read the statements.** [Statement.lean](Statement.lean) imports the definitions. [Paper.lean](Paper.lean) and [Theoretical.lean](Theoretical.lean) collect the main results and supporting lemmas. [Solution.lean](Solution.lean) imports both. The independent statements are in [Challenge.lean](Challenge.lean).

<details>
<summary>Numbered results in the paper</summary>

| Result | Lean counterparts |
| --- | --- |
| A.1 · Finite optima | [`PackingToRank.rankDimension_spec`](Theoretical/Packing.lean#L588), [`PackingToRank.xiF_eq_sInf`](Theoretical/Packing.lean#L611), [`PackingToRank.attained_iff_minimum`](Theoretical/Packing.lean#L623) |
| A.2 · Integer feasibility at fixed rank | [`PackingToRank.transfer_iff_packing`](Paper/PackingToRank.lean#L25), [`PackingToRank.rankDimension_transfer`](Paper/PackingToRank.lean#L52) |
| A.3 · Value and attainment | [`PackingToRank.xiF_transfer`](Paper/PackingToRank.lean#L76), [`PackingToRank.attained_transfer_iff`](Paper/PackingToRank.lean#L95) |
| B.1 · Complex compilation | [`PackingToRank.compile_packing`](Theoretical/Packing.lean#L681), [`PackingToRank.compile_numerator`](Theoretical/Packing.lean#L862) |
| B.2 · Five defects | [`PackingToRank.five_defects`](Theoretical/Packing.lean#L758) |
| B.3 · Exact ceiling | [`PackingToRank.seven_minimum`](Paper/PackingToRank.lean#L124) |
| B.4 · The packing function | [`PackingToRank.quadratic_packing`](Paper/PackingToRank.lean#L143), [`PackingToRank.irrational_profile`](Paper/PackingToRank.lean#L152) |
| B.5 · One counterexample to both questions | [`PackingToRank.irrational_example`](Paper/PackingToRank.lean#L236), [`PackingToRank.counterexample`](Paper/PackingToRank.lean#L248) |
| B.6 · Algebraic ceilings | [`PackingToRank.algebraic_ceiling`](Theoretical/Packing.lean#L904) |
| B.7 · One lost rank | [`PackingToRank.twist_minimum`](Theoretical/Packing.lean#L1319) |
| B.8 · Rational nonattainment | [`PackingToRank.rational_unattained`](Paper/PackingToRank.lean#L509) |
| C.1 · The fifteen-axis profile | [`Fifteen.exact_profile`](Paper/SpecifiedGraphs.lean#L14), [`Fifteen.common_tuple`](Theoretical/Charges.lean#L109) |
| C.2 · Changing questions | [`Fifteen.Reader.swap`](Theoretical/Panel.lean#L190), [`Fifteen.Reader.anti`](Theoretical/Reader.lean#L20), [`Fifteen.Reader.comm`](Theoretical/Reader.lean#L38) |
| C.3 · The specified graphs | [`Fifteen.specified_graph`](Paper/SpecifiedGraphs.lean#L123), [`Fifteen.specified_twist`](Paper/SpecifiedGraphs.lean#L141) |
| D.1 · Loss identity | [`PackingToRank.transfer_gap`](Paper/PackingToRank.lean#L310), [`PackingToRank.dimBudget_of_loss`](Paper/PackingToRank.lean#L350) |
| D.2 · A bounded positive loss | [`PackingToRank.reciprocal_scale_at`](Paper/PackingToRank.lean#L402), [`Fifteen.bounds_C`](Paper/SpecifiedRates.lean#L51) |
| D.3 · Quadratic separation | [`PackingToRank.quadratic_separation`](Theoretical/Packing.lean#L1365) |
| D.4 · Pell approximants | [`PackingToRank.pell_window`](Theoretical/Packing.lean#L1382), [`PackingToRank.ceiling_window`](Theoretical/Packing.lean#L1395) |
| D.5 · Quadratic approximation | [`PackingToRank.quadratic_scale_at`](Paper/PackingToRank.lean#L433), [`Fifteen.bounds_G`](Paper/SpecifiedRates.lean#L45) |
| D.6 · Disjoint union | [`PackingToRank.packingRank_union`](Theoretical/Packing.lean#L1443), [`PackingToRank.packingNumber_union`](Theoretical/Packing.lean#L1457) |
| D.7 · Different approximation rates | [`PackingToRank.two_speeds`](Paper/PackingToRank.lean#L561), [`Fifteen.different_budgets`](Paper/SpecifiedRates.lean#L85) |
| E.1 · Prescribed algebraic degree | [`PackingToRank.algebraic_field`](Paper/PackingToRank.lean#L611), [`PackingToRank.every_degree`](Paper/PackingToRank.lean#L624), [`PackingToRank.prescribed_degree`](Paper/PackingToRank.lean#L632) |
| E.2 · Preservation of Turing degree | [`PackingToRank.transfer_degree`](Paper/Computability.lean#L54) |
| E.3 · The halting degree, conditional | [`PackingToRank.halting_rank`](Paper/Computability.lean#L63) |
| F.1 · Exact minima at common ranks | [`TreeRank.section16`](Paper/TreeRank.lean#L156), [`TreeRank.same_ranks`](Paper/TreeRank.lean#L166) |
| F.2 · Adding private blocks | [`TreeRank.upper`](Theoretical/Transfer.lean#L278), [`TreeRank.Algebraic.fit`](Theoretical/Models.lean#L388) |
| F.3 · Clique deficits | [`TreeRank.extract`](Theoretical/Transfer.lean#L124), [`TreeRank.restrict_perfect`](Theoretical/Transfer.lean#L67), [`TreeRank.lower`](Theoretical/Transfer.lean#L183) |
| G.1 · Repeated halving | [`TreeRank.Shift.halving`](Theoretical/Shift.lean#L111), [`TreeRank.Shift.impossible`](Theoretical/Shift.lean#L128) |
| G.2 · Controlled comparison | [`TreeRank.Binary.local_commute`](Theoretical/Shift.lean#L344), [`TreeRank.Binary.Seed.Good.witness`](Theoretical/Witness.lean#L211) |
| H.1 · The conflict graph | [`TreeRank.Binary.obstructed`](Theoretical/Shift.lean#L391), [`TreeRank.Binary.packing`](Theoretical/Witness.lean#L584), [`TreeRank.Binary.graph_edges`](Paper/EdgeCount.lean#L268) |
| H.2 · Characteristic two | [`TreeRank.Binary.char_two_bound`](Theoretical/Parity.lean#L313), [`TreeRank.Binary.char_two_gap`](Paper/FiniteBounds.lean#L267) |
| H.3 · The first feasible dimension | [`TreeRank.Binary.bd_budget`](Paper/TreeRank.lean#L82), [`TreeRank.Binary.bd_gap`](Paper/TreeRank.lean#L103) |

</details>

Corollary E.3 takes the two inputs to [Boundary Domains II, Theorem 28.1](../../Boundary-Domains/II/paper.pdf#page=61) as explicit hypotheses. They are [Siegel's four-square theorem](../../Boundary-Domains/Statement/Inverse/ScalarExtension/SquareCitation.lean) and [the halting-game theorem](../../Boundary-Domains/Statement/Foundations/GameCoding/LiteratureGames.lean). The transfer in E.2 and the examples in B, C and F are independent of these hypotheses.

**2. Check the proofs.** With [elan](https://github.com/leanprover/elan) installed, run the following from this directory. Keep [Boundary Domains](../../Boundary-Domains/) in the same checkout. The [Lake file](lakefile.toml) loads its source modules by relative path and pins Mathlib at `c55e6e7`.

```sh
lake --keep-toolchain update
lake exe cache get
lake --wfail build
lake --wfail build Challenge
lake env lean --run Audit/CompareStatements.lean
```

The [comparison](Audit/CompareStatements.lean) loads the questions and proofs separately and checks 248 propositions. The default build includes the [axiom audit](Audit/PrintAxioms.lean) and [small examples](Audit/CheckNonvacuity.lean). To replay the solution and its imports from an empty Lean environment, run

```sh
lake env leanchecker --fresh --verbose Solution
```

**3. Recheck in nanoda.** Install the same revision as the companion library. Skip the installation if that revision is already in either project's `.lake/nanoda/bin`.

```sh
cargo install --locked --git https://github.com/ammkrn/nanoda_lib --rev 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929 --bin nanoda_bin --root .lake/nanoda
lake env lean --run Audit/CheckNanoda.lean all
```

The [runner](Audit/CheckNanoda.lean) exports all 1,762 local theorem declarations and their dependencies. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The [paper](Audit/PaperRoots.lean) and [theory](Audit/TheoreticalRoots.lean) lists identify the named results.

## License

See [LICENSE](LICENSE).
