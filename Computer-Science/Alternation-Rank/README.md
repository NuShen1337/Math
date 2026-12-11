# Alternation rank in adaptive NP-oracle computation

A verifier can demand a witness for every claimed yes. A transcript can still hide a yes, sending the computation down a different branch. Which transcripts can appear as more replies become certifiable? The paper gives a test on pairs of transcripts and shows how the number of output changes determines the cost of parallel queries.

## Paper

[paper.pdf](paper.pdf) by NuShen (`nushen1337@gmail.com`).

The example on page 1 has true transcript `10`, yet a verifier accepts `01`. Sections 2 and 3 use this example to derive the chain test and the classical query bound. Sections 4 to 6 apply the bound to SAT queries, two-prover games and parity counting. The proofs are in Appendices A to L. [Appendix M](paper.pdf#page=33) lists the complexity classifications and the hypotheses used in each reduction.

## Lean proof

The 58 numbered results have Lean counterparts. Definition E.2 states the general lowness hypothesis. The [proof index](Audit/ProofCoverage.md) maps 1,649 exported theorems to the paper. The audit covers 116 [core roots](Audit/PaperRoots.lean) and 1,533 [theoretical roots](Audit/TheoreticalRoots.lean). The source directories contain 153 modules in [Paper/](Paper/) and 1,515 in [Theoretical/](Theoretical/).

**1. Read the statements.** [Statement.lean](Statement.lean) defines the finite transcript, signed DAG, compatibility, and alternation-rank model. [Statement/ExternalHypotheses.lean](Statement/ExternalHypotheses.lean) collects every explicit `Prop` interface used for external theorems. [Paper.lean](Paper.lean) imports the finite core proofs, [Theoretical.lean](Theoretical.lean) imports the remaining proofs, and [Solution.lean](Solution.lean) exports all 1,649 verified statements in namespace `NPOracle`.

<details>
<summary>Numbered results in the paper</summary>

| Result | Lean counterparts |
| --- | --- |
| A.1 · Semantic signs | [`semanticSigns`](Paper/SemanticSigns.lean) |
| A.2 · Least enabling system | [`leastEnabling`](Paper/Transcript.lean) |
| A.3 · Compatible transcript chains | [`compatibleChains`](Paper/Transcript.lean) |
| A.4 · Rank witnesses and endpoint parity | [`rankThreshold`](Paper/Alternation.lean), [`rankParity`](Paper/Alternation.lean), [`rankLevels`](Theoretical/Rank/RankRealization.lean) |
| A.5 · Certificate-preserving completion | [`certificateCompletion`](Theoretical/Semantic/Completion.lean), [`certificateConflicts`](Theoretical/Semantic/Completion.lean), [`controlGraphOptimalRank`](Paper/CompressionGap.lean) |
| A.6 · Activation normal form and local capacity | [`activationNormalForm`](Paper/Activation.lean), [`activationValueRecurrence`](Paper/ActivationValue.lean), [`activationLocalCapacity`](Paper/ActivationCount.lean) |
| A.7 · Margin and exact certificate height | [`errorPropagation`](Paper/Propagation.lean), [`scoreMargin`](Paper/Score.lean), [`exactHeight`](Paper/Height.lean), [`parallelScoreRecovery`](Paper/ParallelScore.lean) |
| A.8 · Score-gap separation and projected counting | [`outputSeparation`](Paper/OutputSeparation.lean), [`relativeScoreGeometricSeparator`](Paper/ScoreGap.lean), [`projectionBucketMoments`](Paper/ProjectionCounting.lean) |
| A.9 · Singly signed in-tree | [`inTreeAlternation`](Paper/TreeCone.lean) |
| A.10 · Disjoint components and complete negative graph | [`disjointComponentGrid`](Paper/ComponentLayout.lean), [`completeNegativeRank`](Paper/CompleteNegative.lean), [`countingGadgetRank`](Paper/CompleteNegative.lean) |
| A.11 · Component-grid TM2 runtime | [`componentGridUniformRuntime`](Paper/GridRuntime.lean), [`componentGridFixedRankRuntime`](Paper/GridRuntime.lean), [`componentGridPaddedLayoutRankRuntime`](Paper/GridRuntime.lean) |
| B.1 · Exact deterministic batch budget (Q1) | [`orderedRoundCapacity`](Paper/ClassicalQuery.lean), [`balancedRoundCapacity`](Paper/BalancedCapacity.lean), [`q1MinBudgetExact`](Paper/RankPlanGen.lean) |
| B.2 · Randomized minimax (Q2) | [`orderedRandomizedMinimax`](Paper/RandomizedQuery.lean), [`orderedRandomizedUpperBounds`](Paper/RandomizedQuery.lean) |
| B.3 · Uniform balanced plans and circuits | [`q1UniformOptimalBalancedPlan`](Paper/RankPlanGen.lean), [`q1PolyOptimalRankBudgetCircuits`](Paper/RankPlanCircuit.lean) |
| B.4 · Unified multi-round simulators (Q2, Q3) | [`multiRoundCompileMachine`](Theoretical/Witness/MultiRoundSimTM.lean), [`q2SimulatorMachine`](Theoretical/Witness/Q2Simulator.lean), [`q3SimulatorMachine`](Theoretical/Witness/Q3Simulator.lean) |
| C.1 · Single-batch coherent bound and exact width (UQ4) | [`boundedOrderedPhaseLower`](Theoretical/Quantum/OrderedPhase.lean), [`orderedParityExactBitBatch`](Theoretical/Quantum/OrderedDeutschUpper.lean), [`deutschPairExact`](Theoretical/Quantum/DeutschPair.lean) |
| C.2 · Exact single-batch spectrum (UQ2) | [`orderedSingleBatchSpectralOptimum`](Theoretical/Quantum/OrderedSpectrumOptimum.lean), [`orderedSingleBatchSpectrumCone`](Theoretical/Quantum/OrderedSpectrumCone.lean) |
| C.3 · One-query closed form and asymptotics (UQ3) | [`orderedOneQueryCosecantOptimum`](Theoretical/Quantum/OrderedSpectrumOptimum.lean), [`orderedOneQueryLogError`](Theoretical/Quantum/OrderedSpectrumOptimum.lean) |
| C.4 · Multi-batch Gram SDP (UQ5) | [`orderedGramSDPOptimum`](Theoretical/Quantum/OrderedGramOptimum.lean), [`orderedGramSDPBit`](Theoretical/Quantum/OrderedBitGramSDP.lean) |
| C.5 · Fixed-round interval hybrid (UQ6) | [`orderedFixedRoundRate`](Theoretical/Quantum/OrderedFixedRoundRate.lean), [`quantumFixedRoundTotalLower`](Theoretical/Quantum/QuantumRoundBounds.lean) |
| C.6 · Growing-round weighted adversary (UQ7) | [`orderedPhaseRoundBudgetLower`](Theoretical/Quantum/QuantumRoundBounds.lean), [`orderedBitMixtureRoundBudgetLower`](Theoretical/Quantum/QuantumRoundBounds.lean), [`deferBitMeasurements`](Theoretical/Machines/BitOracle/BitInstrumentDeferred.lean) |
| C.7 · Elementary gate-library compilation | [`qgateLinearBitAchievesIffGateAchieves`](Theoretical/Quantum/QuantumCompile.lean), [`qgateUq4ElementaryExactIff`](Theoretical/Quantum/QuantumCompileUpper.lean), [`qgateUq6ElementaryBalancedUpper`](Theoretical/Quantum/QuantumCompileUpper.lean) |
| D.1 · Monotone minorant and simulation error (M1–M5) | [`hiddenWitnessEnvelope`](Theoretical/Witness/HiddenWitness.lean), [`coherentConditionalBatch`](Theoretical/Quantum/CoherentBatch.lean), [`classicalWitnessSimulation`](Theoretical/Witness/ClassicalWitnessLift.lean), [`hiddenWitnessBatchMinimax`](Theoretical/Witness/WitnessBatches.lean) |
| D.2 · Threshold lifting and optimum sandwich (M6) | [`orderedWitnessRealization`](Theoretical/Witness/WitnessThreshold.lean), [`hiddenWitnessOptimumCompare`](Theoretical/Witness/HiddenWitnessOptimum.lean), [`qrepM6GateSandwich`](Theoretical/Quantum/QuantumCompileM6.lean) |
| D.3 · Uniform gate-level replacement | [`qrepReplaceProgramElementarySpec`](Theoretical/Quantum/QuantumCompileReplace.lean), [`qrepUniformReplaceCode`](Theoretical/Quantum/QuantumCompileReplace.lean), [`qrepUniformLiftThresholdCode`](Theoretical/Quantum/QuantumCompileM6.lean) |
| D.4 · Bidirectional machine translation | [`qtransUniformLibraryCompileCode`](Theoretical/Quantum/QuantumTranslate.lean), [`qtransUniformVerifierCompileCode`](Theoretical/Quantum/QuantumTranslate.lean), [`qtransGeneratorToUniformCodeElementary`](Theoretical/Quantum/QuantumTranslateRel.lean) |
| D.5 · Relativized separations (M7, Q4) | [`classicalHiddenLayerDiagonalization`](Theoretical/Witness/HiddenLayerDiagonal.lean), [`relativeUniformCircuitSeparation`](Theoretical/Witness/UniformLayerSeparation.lean), [`growingRoundRandomizedLayerSeparation`](Theoretical/Witness/LayerTrialBounds.lean) |
| E.1 · Third-level collapse (H1) | [`amplifiedOracleThreeBlocks`](Theoretical/Hierarchy/Advice/RepeatedOracle.lean), [`h2H2CollapseUnconditionalThird`](Theoretical/Hierarchy/H2/H2Closure.lean) |
| E.3 · Safe empty advice in the AK02 checker argument | [`h2TwoSidedHasSafeEmpty`](Theoretical/Hierarchy/H2/H2Lowness.lean), [`h2Ak02Lemma19ZeroOnEmptyAdvice`](Theoretical/Hierarchy/H2/H2Lowness.lean), [`h2Ak02ClaimLiteralTrivial`](Theoretical/Hierarchy/H2/H2Lowness.lean), [`h2Ak02ClaimForcesAdviceFreeAmPerfect`](Theoretical/Hierarchy/H2/H2Lowness.lean) |
| E.4 · AK02 Theorems 16 and 20 | [`h2AkThm16Low`](Theoretical/Hierarchy/H2/H2Lowness.lean), [`h2AkThm20Low`](Theoretical/Hierarchy/H2/H2Lowness.lean), [`h2ParitySelfReducible`](Theoretical/Hierarchy/H2/H2LownessSelfRed.lean) |
| E.5 · O(log n)-advice and Theta_3^P bounds | [`h2ParityInAmLogAdvice`](Theoretical/Hierarchy/H2/H2LownessLogAdvice.lean), [`h2PhInSigmaTwoLogAdvice`](Theoretical/Hierarchy/H2/H2LownessLogAdvice.lean), [`h2PhInThetaThree`](Theoretical/Hierarchy/H2/H2LownessLogAdvice.lean) |
| E.6 · Second-level collapse and exact counting (H2) | [`h2ZppNpEqRestartSat`](Theoretical/Hierarchy/H2/H2Closure.lean), [`h2H2Collapse`](Theoretical/Hierarchy/H2/H2Closure.lean), [`h2H2ExactCountingMar25`](Theoretical/Hierarchy/H2/H2Closure.lean), [`h2RelativizedSharpPSimulation`](Theoretical/Hierarchy/H2/H2Closure.lean) |
| E.7 · Infinitely-many-length rank lower bounds | [`h2ParityNotBatchOfPhNeSigmaTwo`](Theoretical/Hierarchy/H2/H2RankLower.lean), [`h2StepMachineParityOverflowOfPhNeSigmaTwo`](Theoretical/Hierarchy/H2/H2RankLower.lean), [`h2StepMachineParityGlobalOfPhNeSigmaTwo`](Theoretical/Hierarchy/H2/H2RankLower.lean) |
| F.1 · Fixed-modulus Toda–Ogiwara and checker | [`fixedModDivisorReduction`](Theoretical/Hierarchy/FixedMod/FixedModUniform.lean), [`fixedModResidueFromNonzeroBatch`](Theoretical/Hierarchy/FixedMod/FixedModUniform.lean), [`fixedModTodaOgiwaraUniform`](Theoretical/Hierarchy/FixedMod/FixedModUniformToda.lean), [`fixedModCheckable`](Theoretical/Hierarchy/FixedMod/FixedModFieldCheck.lean) |
| F.2 · Fixed-modulus H1 and H2 collapses | [`fixedModH1Unconditional`](Theoretical/Hierarchy/FixedMod/FixedModH2.lean), [`fixedModH2SingleValued`](Theoretical/Hierarchy/FixedMod/FixedModH2.lean), [`fixedModBridgeFixedModH2Collapse`](Theoretical/Hierarchy/FixedMod/FixedModH2Bridge.lean) |
| G.1 · Timed verifiers and NEXP_2 upper bounds | [`actualRankNondeterministicClock`](Theoretical/Rank/RankNondeterministic.lean), [`globalRankNondeterministicClock`](Theoretical/Rank/RankNondeterministic.lean) |
| G.2 · Exponential tiling reduction (T1–T4) | [`fullTilingRankThresholds`](Theoretical/Tiling/TilingDAG.lean), [`tilingLastBitRank`](Theoretical/Tiling/TilingDAG.lean), [`tilingMathlibPolynomialReduction`](Theoretical/Tiling/TilingCompilationCleanTM.lean) |
| G.3 · Exact-rank search (T5) | [`actualRankExactValueMachine`](Theoretical/Rank/RankSearchValue.lean), [`globalRankExactValueMachine`](Theoretical/Rank/GlobalRankSearchTM.lean) |
| G.4 · Restricted graph classes | [`emptyRankComplete`](Theoretical/Rank/KrentelComplete.lean), [`positiveRankComplete`](Theoretical/Rank/KrentelComplete.lean) |
| H.1 · Full-history signs and minimal extraction (E1–E2) | [`sgPosSignSigmaTwoHard`](Theoretical/Semantic/SemanticGraphE1.lean), [`sgFullValidPiTwoHard`](Theoretical/Semantic/SemanticGraphE1.lean), [`sgExtractMinGraphFPParallelSigmaTwoComplete`](Theoretical/Semantic/SemanticGraphE2.lean) |
| H.2 · Exponential approximation gap (E3) | [`sgGapUniformReduction`](Theoretical/Semantic/SemanticGraphE3.lean), [`sgApproxBarrierBPPNP`](Theoretical/Semantic/SemanticGraphE3.lean) |
| H.3 · Relative validity and Sigma_3^P minimization (E4–E6) | [`sgCompletionProgramUniform`](Theoretical/Semantic/SemanticGraphE5.lean), [`sgRelValidPiTwoHard`](Theoretical/Semantic/SemanticGraphE5.lean), [`sgNonUniqueTwoMinima`](Theoretical/Semantic/SemanticGraphE5.lean), [`sgMinCertGraphSigmaThreeComplete`](Theoretical/Semantic/SemanticGraphE6.lean) |
| H.4 · Compression gap, CEGIS, short certificates (E7) | [`sgCompressionGapRawRankGap`](Theoretical/Semantic/SemanticGraphE7.lean), [`sgCegisTerminationBound`](Theoretical/Semantic/SemanticGraphE7.lean), [`sgCounterexampleSearchMachine`](Theoretical/Semantic/SemanticGraphE7.lean), [`sgShortRelValidCertCollapse`](Theoretical/Semantic/SemanticGraphE7.lean) |
| I.1 · Game-to-rank compilation (G1) | [`g1CompileGameRank`](Theoretical/Games/GameComplexityG1.lean), [`g1CompileGamePolytime`](Theoretical/Games/GameComplexityG1.lean) |
| I.2 · Global-rank gap barriers (G2) | [`g2PolyFactorGap`](Theoretical/Games/GameComplexityG2.lean), [`g2NoPolyApprox`](Theoretical/Games/GameComplexityG2.lean), [`g2NoShortNpCertificates`](Theoretical/Games/GameComplexityG2.lean), [`g2NoNsubexpSeparator`](Theoretical/Games/GameComplexityG2.lean) |
| I.3 · Semantic probe wrappers (G3) | [`g3ProbeSingleNodeCounterexample`](Theoretical/Games/GameComplexityG3.lean), [`g3ProbeNoLastMuEqRank`](Theoretical/Games/GameComplexityG3.lean), [`g3CompileProbeNoLastActualPolytime`](Theoretical/Games/GameComplexityG3Compile.lean) |
| I.4 · Optimal certified rank completeness (G4) | [`g4MinRankHighNexpComplete`](Theoretical/Games/GameComplexityG4.lean), [`g4MinRankLowConexpComplete`](Theoretical/Games/GameComplexityG4.lean) |
| I.5 · Projection reductions and ACC o THR barriers (G5) | [`g5NoQpAccthrGlobalGap`](Theoretical/Games/GameComplexityG5.lean), [`g5NoQpAccthrMinRankEstimator`](Theoretical/Games/GameComplexityG5.lean) |
| J.1 · Flip blocks and totalization (R1) | [`flipBlockNumber`](Theoretical/Machines/Core/Blocks.lean), [`r1TotalizeExact`](Theoretical/Reverse/ReverseGameR1.lean), [`r1BlockGraphCompilation`](Theoretical/Reverse/ReverseGameR1Emit.lean) |
| J.2 · Conflict game and strategy repair (R2) | [`reverseGameCount`](Theoretical/Games/Game.lean), [`reverseGameRepair`](Theoretical/Games/Game.lean), [`r2ConflictGameAndRepair`](Theoretical/Reverse/ReverseGameR2Emit.lean) |
| J.3 · Bidirectional affine and metric equivalence (R3) | [`r3BidirectionalAffineAndMetric`](Theoretical/Reverse/ReverseGameR3Metric.lean) |
| J.4 · Single-call FP^NEXP metric completeness (R4) | [`r4UniformMIPMixture`](Theoretical/Reverse/ReverseGameR4Mix.lean), [`r4MetricCompleteness`](Theoretical/Reverse/ReverseGameR4.lean), [`rgBridgeR4MetricCompleteMinRankDefault`](Theoretical/Reverse/ReverseGameBridge.lean) |
| J.5 · Variable-index bit decisions (R5) | [`r5BitDecisionCompleteness`](Theoretical/Reverse/ReverseGameR5.lean), [`rgBridgeR5PnexpCompleteMinRankDefault`](Theoretical/Reverse/ReverseGameBridge.lean) |
| K.1 · Executable F_(2^h) algebra, Sudan, pinned curves | [`wlGaussKernelSpec`](Theoretical/WeakList/WeakListGauss.lean), [`wlQuotientFastInv`](Theoretical/WeakList/WeakListAlgo.lean), [`wlCzRootsSpec`](Theoretical/WeakList/WeakListRoots.lean), [`wlSudanVanishing`](Theoretical/WeakList/WeakListAlgebra.lean), [`wlPinnedCurveWithZeroMarginalIndep`](Theoretical/WeakList/WeakListCurve.lean) |
| K.2 · Weak-list collapse and unpredictability (L1–L3) | [`wlL1TwoSidedAdvice`](Theoretical/WeakList/WeakListL1.lean), [`wlL1CollapsePh`](Theoretical/WeakList/WeakListL1.lean), [`wlL2TrajectoryUniqueness`](Theoretical/WeakList/WeakListL2.lean), [`wlL2CondMinEntropySuperlog`](Theoretical/WeakList/WeakListL2.lean), [`wlL3CollapseUnconditional`](Theoretical/WeakList/WeakListL3.lean), [`wlL3Collapse`](Theoretical/WeakList/WeakListL3.lean) |
| K.3 · Density shift and Goldreich–Levin | [`wlSignedDensityClipTransfer`](Theoretical/WeakList/WeakListShift.lean), [`wlGoldreichLevinListHit`](Theoretical/WeakList/WeakListShift.lean) |
| L.1 · Adaptive maximal coupling and error budget | [`lcTvTranscriptLeOccupancy`](Theoretical/LocalCert/LocalCertCoupling.lean), [`lcFuzzyTreeBound`](Theoretical/LocalCert/LocalCertCoupling.lean), [`lcLocalCertBudgetCombine`](Theoretical/LocalCert/LocalCertCoupling.lean), [`lcSoftErrorTvBound`](Theoretical/LocalCert/LocalCertOccupancy.lean) |
| L.2 · Public-coin protocols and occupancy bounds | [`lcGs86ComplementUpper`](Theoretical/LocalCert/LocalCertHash.lean), [`lcAmamSubsetAm`](Theoretical/LocalCert/LocalCertAMAM.lean), [`lcLocalCertCorollary1AmCoam`](Theoretical/LocalCert/LocalCertProtocol.lean), [`lcBhzOfNpHard`](Theoretical/LocalCert/LocalCertBHZ.lean), [`lcLocalCertEscapeConcentration`](Theoretical/LocalCert/LocalCertOccupancy.lean), [`lcLocalCertCorollary2`](Theoretical/LocalCert/LocalCertComplexity.lean), [`lcLocalCertCorollary2Npsv`](Theoretical/LocalCert/LocalCertComplexity.lean) |

</details>

The proofs use no custom axioms. Theorems that depend on a published result or on the general lowness claim take it as an explicit premise.

| Result | Verified in Lean | External hypothesis or open step |
| --- | --- | --- |
| E.3–E.7, F.2, K.2, L.2 | AK02 Theorems 16 (`NPMV_t/poly`) and 20 (`NPSV/poly`), `PH ⊆ Σ₂^P / O(log n)`, `PH ⊆ Θ₃^P`, third-level H1 collapses, and the full H2 collapse conditional on `ArvindKoblerNPMVLowness`. Theorem E.3 shows why safe empty advice prevents the certificate-based simulation from achieving perfect completeness. | `ArvindKoblerNPMVLowness` (Arvind and Köbler, JCSS 2002, Theorem 23) is an explicit premise. The counterexample concerns the simulation on page 18 of the Arvind and Köbler preprint. It leaves the lowness conclusion unresolved here. |
| I.2, I.4, J.4–J.5 | Polynomial-time reductions from succinct two-prover games to global rank, optimal certified rank `μ`, flip-block graphs, single-call metric completeness, and variable-index bit decisions. | `FeigeLovaszMIP` and `FeigeLovaszMIP₂` (`MIP(2,1) = NEXP₂` with soundness below `2^-n`), plus `NExpNotNSubexp` for the `NSUBEXP₂` gap barrier. |
| I.5 | [Fixed-topology compilation](Theoretical/Games/FixedTopologyMIP.lean) of uniform two-prover protocols, closure of layered `ACC ∘ THR` circuits under projections, and lower bounds for three gap problems and two estimators. | `FeigeLovaszMIP` and `WilliamsLowerBound` (`NEXP₂ ⊄ qp-ACC ∘ THR`). |

The five finite-machine checks are [Audit/CheckH1Machines.lean](Audit/CheckH1Machines.lean), [Audit/CheckPrefixSearch.lean](Audit/CheckPrefixSearch.lean), [Audit/CheckSharp.lean](Audit/CheckSharp.lean), [Audit/CheckToda.lean](Audit/CheckToda.lean), and [Audit/CheckTodaVote.lean](Audit/CheckTodaVote.lean).

**2. Check the proofs.** With [elan](https://github.com/leanprover/elan) installed, run the following from this directory. The update command writes the local Lake manifest against the pinned Mathlib commit (`c55e6e786f49471c72fbddbec5415808896aec1e`). The approximate counting proof in [ProjectionEstimate.lean](Paper/ProjectionEstimate.lean) uses the unmodified import closure of `Complexitylib.Classes.Randomized.ApproximateCounting.Relative` outside Mathlib and Lean. [Vendor/](Vendor) contains 50 modules from [Complexitylib V1](https://github.com/SamuelSchlesinger/complexitylib-v1/tree/3f4b5fee8bbd49721a5b70473c81bf3db2e7500d) and four from [CSLib](https://github.com/leanprover/cslib/tree/311d27ad8458b61e9b7461fc83a480e4be97aef2).

```sh
lake --keep-toolchain update
lake exe cache get
lake --wfail build
lake env lean Audit/CheckH1Machines.lean
lake env lean Audit/CheckPrefixSearch.lean
lake env lean Audit/CheckSharp.lean
lake env lean Audit/CheckToda.lean
lake env lean Audit/CheckTodaVote.lean
```

The default build checks `Statement`, `Solution`, `Paper`, `Theoretical`, and `Audit` (including [Audit/PrintAxioms.lean](Audit/PrintAxioms.lean), [Audit/CheckNonvacuity.lean](Audit/CheckNonvacuity.lean), and [Audit/TheoreticalSource.lean](Audit/TheoreticalSource.lean)). The strict build fails on any warning.

To compare the archived statements with the proofs, build the statement-only template separately.

```sh
lake build Challenge
lake env lean --run Audit/CompareStatements.lean
```

[Challenge.lean](Challenge.lean) produces 1,649 intentional `sorry` warnings in this separate build. [Audit/CompareStatements.lean](Audit/CompareStatements.lean) imports `Challenge` and `Solution` into separate environments, verifies that `Solution` does not import `Challenge`, and checks strict equality of all 1,649 theorem types together with every transitive auxiliary constant defined inside `Challenge` or `Solution`. [Audit/PrintAxioms.lean](Audit/PrintAxioms.lean) accepts only `propext`, `Classical.choice`, and `Quot.sound` for every exported root.

**3. Recheck in nanoda.** Install the upstream nanoda revision used for this replay, then run the audit after the default build. This revision includes the fix for excessive memory use on Lean 4.35 exports.

```sh
cargo install --locked --git https://github.com/ammkrn/nanoda_lib --rev 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929 --bin nanoda_bin --root .lake/nanoda
lake env lean --run Audit/CheckNanoda.lean
```

The runner exports the audited theorem roots with their transitive dependencies using the pinned Lean toolchain's `LeanExport.dumpEnv` (avoiding Windows command-line length limits for 1,649 roots) and selects `.lake/nanoda/bin/nanoda_bin` when present, falling back to the bundled `nanoda_bin`. The core roots come from [Audit/PaperRoots.lean](Audit/PaperRoots.lean) and the theoretical roots come from [Audit/TheoreticalRoots.lean](Audit/TheoreticalRoots.lean). Pass `paper`, `theoretical`, or `all` after the filename to select one group. Each group runs with a single worker thread and rejects any axiom outside `propext`, `Classical.choice`, and `Quot.sound`.

## License

See [LICENSE](LICENSE), [Vendor/Complexitylib/LICENSE](Vendor/Complexitylib/LICENSE), and [Vendor/Cslib/LICENSE](Vendor/Cslib/LICENSE).
