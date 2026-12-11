# Paper proof coverage

The [paper](../paper.pdf) has 58 numbered results and one numbered definition. The first table links each group to the page where its first statement begins. The [declaration index](#declaration-by-declaration-crosswalk) lists the 1,649 theorems exported by [Solution.lean](../Solution.lean) and compared with [Challenge.lean](../Challenge.lean) in the `NPOracle` namespace.

[PaperRoots.lean](PaperRoots.lean) lists 116 core theorems. [TheoreticalRoots.lean](TheoreticalRoots.lean) lists the other 1,533 and the 160 selected for the [headline audit](TheoreticalSource.lean). The axiom check permits only `propext`, `Classical.choice` and `Quot.sound`.

## Paper statements

| Results | First page | What the proofs establish |
| --- | ---: | --- |
| A.1–A.6 | [4](../paper.pdf#page=4) | A pair test characterizes the transcript lists that an increasing chain can realize. Upward closure constructs the least enabling system and the least completion on certified histories. The rank is monotone, its parity gives the output, and activating one rule at a time suffices. |
| A.7–A.11 | [6](../paper.pdf#page=6) | A weighted score separates the true transcript from every other certified one. Its span is the exact certificate height. The proofs also give projected counting, the signed tree formula, the complete negative graph construction and a timed algorithm for grids of disjoint components. |
| B.1–B.4 | [8](../paper.pdf#page=8) | Balanced batches maximize the number of intervals at fixed cost. Two bounds on the number of errors give the exact randomized success probability. Uniform machines and circuits generate the cuts without enumerating every branch. |
| C.1–C.7 | [10](../paper.pdf#page=10) | A single coherent batch has exact width `⌈A/2⌉`. The proofs give its optimal spectrum, the one-query formula and a Gram matrix program for several batches. An interval argument handles fixed rounds and a weighted adversary handles growing rounds. The gate constructions implement the upper bounds. |
| D.1–D.5 | [13](../paper.pdf#page=13) | Hiding each positive reply behind a random witness bounds the error of replacing oracle calls by monotone tests. Lifting thresholds, translating machines and fixing successive oracle layers give classical and coherent separations. |
| E.1–E.7 | [15](../paper.pdf#page=15) | The parity batch hypothesis gives H1, logarithmic advice for the second level and parallel second-level tests. Exact counting has its own stronger premise. E.2 states the general lowness claim, E.3 identifies a gap in its proposed proof, and E.4 proves two special cases. E.6 states exactly what H2 needs. E.7 converts separations into rank lower bounds at arbitrarily large lengths. |
| F.1–F.2 | [19](../paper.pdf#page=19) | Divisor reductions and shifted counts turn tests for nonzero residues into exact residues. The fixed-modulus reductions and checkers give H1 under the batch assumption. H2 also requires general lowness or the single-valued condition for a prime divisor. |
| G.1–G.4 | [20](../paper.pdf#page=20) | Timed verifiers and a tiling reduction prove completeness for binary thresholds and a strict separation of NP from NEXP₂. Threshold search recovers the exact value. The last result classifies unary thresholds and three restricted graph families. |
| H.1–H.4 | [22](../paper.pdf#page=22) | Testing a mandatory sign, checking validity and extracting a minimum graph depend on which histories are compared. The proofs cover the approximation gap, the sign budget, nonunique minima, rank compression and the search for unblocked conflicts. |
| I.1–I.5 | [24](../paper.pdf#page=24) | A game with optimal count `M` gives degree `2M`. Reachable probes force the required signs. The gap and minimum-rank reductions use the two-prover theorem. I.5 derives fixed topology from the ordinary protocol and uses the circuit lower bound for projections. |
| J.1–J.5 | [26](../paper.pdf#page=26) | Pairs of output changes give a conflict graph. Repairing a game strategy recovers an independent set. The affine identities hold on each instance. The public-threshold reduction gives single-call metric completeness and hardness of variable-index bits under the reverse-game two-prover hypothesis. |
| K.1–K.3 | [28](../paper.pdf#page=28) | A hidden checkpoint selects a root after polynomial interpolation. Predicting the positive counts of successive batches yields a candidate list. The advice, entropy and uniform parity results state their field and lowness assumptions separately. The last proof gives a density bound and one-batch inner-product decoding. |
| L.1–L.2 | [31](../paper.pdf#page=31) | Coupling the runs until their first disagreement bounds the error along the true path. Public-coin certification and occupancy estimates give two collapse criteria with different premises. |
| Tables 1–3 | [33](../paper.pdf#page=33) | The tables collect the complexity classifications, [external hypotheses](../Statement/ExternalHypotheses.lean) and proof counts. |

## References and assumptions

- `NPOracle.H2Lowness.ArvindKoblerNPMVLowness` ([H2LownessModel.lean](../Theoretical/Hierarchy/H2/H2LownessModel.lean)) states Arvind and Köbler's general `NPMV/poly` lowness claim (JCSS 2002, Theorem 23, cited as Theorem 22 in Theorem 11 of the CCC 2025 paper). The claim on page 18 of the Arvind and Köbler preprint quantifies over all safe advice strings, meaning those with no conflicting certificates. It asserts acceptance probability one on yes inputs. [H2Lowness.lean](../Theoretical/Hierarchy/H2/H2Lowness.lean) proves that every language in `NP/poly ∩ coNP/poly` admits an `AdviceTable` whose all-zero table `a₀` is safe yet empty (`h2TwoSidedHasSafeEmpty`), that Lemma 19's `MAM` simulation accepts on no random tape under `a₀` (`h2Ak02Lemma19ZeroOnEmptyAdvice`, `h2ZeroCountRefutesPerfect`), that the literal `∀ z` soundness clause holds trivially (`h2Ak02ClaimLiteralTrivial`), and that the intended `∃ z` clause on `a₀` collapses the language to advice-free `AM ∩ coAM` with perfect completeness (`h2Ak02ClaimForcesAdviceFreeAmPerfect`). The fixed-modulus specializations `AKLownessHypothesis`, `PrimeAKLownessHypothesis`, `ShiftAKLownessHypothesis`, and `PHAKLownessHypothesis` are derived from `ArvindKoblerNPMVLowness` in [FixedModH2Bridge.lean](../Theoretical/Hierarchy/FixedMod/FixedModH2Bridge.lean).
- `NPOracle.GameComplexity.FeigeLovaszMIP` ([GameComplexityG2Model.lean](../Theoretical/Games/GameComplexityG2Model.lean)) and `NPOracle.ReverseGame.FeigeLovaszMIP₂` ([ReverseGameComplexityModel.lean](../Theoretical/Reverse/ReverseGameComplexityModel.lean)) state Feige and Lovász's `MIP(2,1) = NEXP₂` theorem with perfect completeness and soundness below `2^-n`.
- `NPOracle.GameComplexity.NExpNotNSubexp` ([GameComplexityG2Model.lean](../Theoretical/Games/GameComplexityG2Model.lean)) states the nondeterministic time hierarchy separation `NEXP₂ ⊄ NSUBEXP₂`.
- `NPOracle.GameComplexity.WilliamsLowerBound` ([GameComplexityG5Model.lean](../Theoretical/Games/GameComplexityG5Model.lean)) states Williams's `NEXP₂ ⊄ qp-ACC ∘ THR` lower bound.
- [FixedTopologyMIP.lean](../Theoretical/Games/FixedTopologyMIP.lean) proves `fixedTopology_of_feigeLovasz`. For each input length, the compiler pads all five widths to a common polynomial bound `B`. A game with `r` random bits and optimum `M` then has optimum `M · 2^(B-r)` on `2^B` tapes. The input bits affect only the literal leaves of the initial circuit layer. All five lower bounds in [GameComplexityG5.lean](../Theoretical/Games/GameComplexityG5.lean) use ordinary `FeigeLovaszMIP` and `WilliamsLowerBound`. The five challenge signatures still name `FixedTopologyFeigeLovaszMIP`. [CompareStatements.lean](CompareStatements.lean) checks that each solution calls the compiler through the derived theorem.
- `NPOracle.ReverseGame.ProbePreservingCompiler` is discharged unconditionally via G3's `compileProbeNoLastActual` in [ReverseGameBridge.lean](../Theoretical/Reverse/ReverseGameBridge.lean).
- [TheoreticalSource.lean](TheoreticalSource.lean) checks that none of the 10 guarded constants (including the derived fixed-topology statement) appear in the types of 25 selected unconditional headline theorems.

## Declaration-by-declaration crosswalk

Links point to the primary proof module implementing each `Solution.lean` export (or `Solution.lean` when the proof is directly assembled there). All declarations live in namespace `NPOracle`. A range identifies the group of results using the lemma. Shared machine constructions are marked as supporting results.

### Core environment (116 roots)

| Lean declaration | Paper | Checked content |
| --- | --- | --- |
| [`errorPropagation`](../Paper/Propagation.lean) | A.7 | Error propagation. |
| [`scoreMargin`](../Paper/Score.lean) | A.7 | Height and margin. |
| [`exactHeight`](../Paper/Height.lean) | A.7 | Height and margin. |
| [`leastEnabling`](../Paper/Transcript.lean) | A.2 | Least enabling system. |
| [`compatibleChains`](../Paper/Transcript.lean) | A.3 | Compatible chains. |
| [`rankThreshold`](../Paper/Alternation.lean) | A.4 | Rank witnesses and parity. |
| [`rankParity`](../Paper/Alternation.lean) | A.4 | Rank witnesses and parity. |
| [`activationNormalForm`](../Paper/Activation.lean) | A.6 | Activation. |
| [`certificateCompletion`](../Theoretical/Semantic/Completion.lean) | A.5 | Certificate-preserving completion. |
| [`certificateConflicts`](../Theoretical/Semantic/Completion.lean) | A.5 | Certificate-preserving completion. |
| [`orderedRoundCapacity`](../Paper/ClassicalQuery.lean) | B.1 | Ordered intervals. |
| [`orderedRandomizedUpperBounds`](../Paper/RandomizedQuery.lean) | B.2 | Randomized minimax. |
| [`semanticSigns`](../Paper/SemanticSigns.lean) | A.1 | Signed comparisons. |
| [`outputSeparation`](../Paper/OutputSeparation.lean) | A.8 | Score separation. |
| [`negativeGraphOrder`](../Paper/GraphFamilies.lean) | A.10 | Graph families. |
| [`orderedRandomizedMinimax`](../Paper/RandomizedQuery.lean) | B.2 | Randomized minimax. |
| [`orderedRandomizedZero`](../Paper/RandomizedQuery.lean) | B.2 | Randomized minimax. |
| [`derivedPathCount`](../Paper/DerivedPaths.lean) | A.7 | Proof in `DerivedPaths.lean`. |
| [`normalizedScoreMargin`](../Paper/NormalizedMargin.lean) | A.7 | Proof in `NormalizedMargin.lean`. |
| [`completeNegativeRank`](../Paper/CompleteNegative.lean) | A.10 | Proof in `CompleteNegative.lean`. |
| [`countingGadgetRank`](../Paper/CompleteNegative.lean) | A.10 | Proof in `CompleteNegative.lean`. |
| [`balancedRoundCapacity`](../Paper/BalancedCapacity.lean) | B.1 | Proof in `BalancedCapacity.lean`. |
| [`exactMonotoneRounds`](../Paper/MonotoneBatches.lean) | B.1 | Proof in `MonotoneBatches.lean`. |
| [`randomizedMonotoneRounds`](../Paper/RandomizedMonotone.lean) | B.2 | Proof in `RandomizedMonotone.lean`. |
| [`rankLevels`](../Theoretical/Rank/RankRealization.lean) | A.4 | Proof in `RankRealization.lean`. |
| [`activationValueRecurrence`](../Paper/ActivationValue.lean) | A.6 | Proof in `ActivationValue.lean`. |
| [`activationLocalCapacity`](../Paper/ActivationCount.lean) | A.6 | Proof in `ActivationCount.lean`. |
| [`certificateCompressionGap`](../Paper/CompressionGap.lean) | H.4 | E7. |
| [`controlGraphCompletion`](../Paper/CompressionGap.lean) | H.4 | E7. |
| [`controlGraphNecessarySigns`](../Paper/CompressionGap.lean) | H.4 | E7. |
| [`realRandomizedMonotoneUpper`](../Paper/RandomizedReal.lean) | B.2 | Proof in `RandomizedReal.lean`. |
| [`realUniformMonotoneAttainment`](../Paper/RandomizedReal.lean) | B.2 | Proof in `RandomizedReal.lean`. |
| [`optimalCertificateRankExists`](../Paper/OptimalCertifiedRank.lean) | G.1 | Certified rank. |
| [`optimalCertificateRankInvariant`](../Paper/OptimalCertifiedRank.lean) | G.1 | Certified rank. |
| [`optimalCertificateRankParity`](../Paper/OptimalCertifiedRank.lean) | G.1 | Certified rank. |
| [`controlGraphOptimalRank`](../Paper/CompressionGap.lean) | A.5 | E7. |
| [`riseFallBalance`](../Paper/FlipCount.lean) | A.7–A.10 | Proof in `FlipCount.lean`. |
| [`downflipParentCharge`](../Paper/FlipCount.lean) | A.7–A.10 | Proof in `FlipCount.lean`. |
| [`inTreeAlternation`](../Paper/TreeCone.lean) | A.9 | Proof in `TreeCone.lean`. |
| [`disjointComponentGrid`](../Paper/ComponentLayout.lean) | A.10 | Proof in `ComponentLayout.lean`. |
| [`componentGridRecurrence`](../Paper/ComponentGridValue.lean) | A.10 | Proof in `ComponentGridValue.lean`. |
| [`componentGridSize`](../Paper/ComponentGridValue.lean) | A.10 | Proof in `ComponentGridValue.lean`. |
| [`boundedFairBlocks`](../Paper/FairSampling.lean) | B.2 | Bounded fair-bit sampling. |
| [`fairAcceptedUniform`](../Paper/FairSampling.lean) | B.2 | Bounded fair-bit sampling. |
| [`boundedFairRejectionError`](../Paper/FairSampling.lean) | B.2 | Bounded fair-bit sampling. |
| [`parallelScoreQueryCount`](../Paper/ParallelScore.lean) | A.7 | Finite score batch. |
| [`parallelScoreRecovery`](../Paper/ParallelScore.lean) | A.7 | Finite score batch. |
| [`exclusiveProjectionDifference`](../Paper/ProjectionCounting.lean) | A.8 | P1–P3. |
| [`projectionGapComparison`](../Paper/ProjectionCounting.lean) | A.8 | P1–P3. |
| [`projectionBucketMoments`](../Paper/ProjectionCounting.lean) | A.8 | P1–P3. |
| [`relativeScoreGeometricSeparator`](../Paper/ScoreGap.lean) | A.8 | P1–P3. |
| [`directionalRankBound`](../Paper/FlipCount.lean) | A.7–A.10 | Proof in `FlipCount.lean`. |
| [`vertexDirectionalRankBound`](../Paper/FlipCount.lean) | A.7–A.10 | Proof in `FlipCount.lean`. |
| [`rankScoreSpanBound`](../Paper/FlipCount.lean) | A.7–A.10 | Proof in `FlipCount.lean`. |
| [`rankThresholdEncodingRoundTrip`](../Theoretical/Machines/Core/ThresholdEncoding.lean) | G.1–G.2 | Encoded tiling reduction and witnesses. |
| [`componentGridCost`](../Paper/GridCost.lean) | A.11 | Component-grid TM2 runtime and mixed-radix addressing. |
| [`emptyRankRawNP`](../Paper/EmptyIndependentRaw.lean) | A.10, G.4 | Supporting result in `EmptyIndependentRaw.lean`. |
| [`emptyRankRejectMalformed`](../Paper/EmptyIndependentRaw.lean) | A.10, G.4 | Supporting result in `EmptyIndependentRaw.lean`. |
| [`emptyRankLogMachine`](../Paper/EmptyBisectionMachine.lean) | A.10, G.4 | Supporting result in `EmptyBisectionMachine.lean`. |
| [`emptyRankComplete`](../Theoretical/Rank/KrentelComplete.lean) | G.4 | Supporting result in `KrentelComplete.lean`. |
| [`positiveRankComplete`](../Theoretical/Rank/KrentelComplete.lean) | G.4 | Supporting result in `KrentelComplete.lean`. |
| [`q2FairApproximation`](../Theoretical/Witness/RandomCutSampling.lean) | B.4 | Supporting result in `RandomCutSampling.lean`. |
| [`q1UniformThresholdPlan`](../Theoretical/Witness/RankCutPlan.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q2SampleWriter`](../Theoretical/Witness/RandomCutClock.lean) | B.4 | Supporting result in `RandomCutClock.lean`. |
| [`q3RotationCount`](../Theoretical/Witness/WitnessBreakpointCount.lean) | B.4 | Supporting result in `WitnessBreakpointCount.lean`. |
| [`q3RotationBudget`](../Paper/RotationBudget.lean) | B.4 | Supporting result in `RotationBudget.lean`. |
| [`componentGridMixedRadix`](../Paper/GridRuntime.lean) | A.11 | A6, mixed-radix component-grid TM2 runtime. |
| [`componentGridBuildTable`](../Paper/GridRuntime.lean) | A.11 | A6, mixed-radix component-grid TM2 runtime. |
| [`componentGridExecuteCost`](../Paper/GridRuntime.lean) | A.11 | A6, mixed-radix component-grid TM2 runtime. |
| [`componentGridVariableRuntime`](../Paper/GridRuntime.lean) | A.11 | Component-grid TM2 runtime and mixed-radix addressing. |
| [`componentGridUniformRuntime`](../Paper/GridRuntime.lean) | A.11 | A6, mixed-radix component-grid TM2 runtime. |
| [`componentGridFixedRuntime`](../Paper/GridRuntime.lean) | A.11 | Component-grid TM2 runtime and mixed-radix addressing. |
| [`componentGridFixedRankRuntime`](../Paper/GridRuntime.lean) | A.11 | A6, mixed-radix component-grid TM2 runtime. |
| [`componentGridPaddedRuntime`](../Paper/GridRuntime.lean) | A.11 | Component-grid TM2 runtime and mixed-radix addressing. |
| [`componentGridPaddedLayoutRankRuntime`](../Paper/GridRuntime.lean) | A.11 | A6, mixed-radix component-grid TM2 runtime. |
| [`componentGridFixedEncodedRuntime`](../Paper/GridRuntime.lean) | A.11 | Component-grid TM2 runtime and mixed-radix addressing. |
| [`q1BalancedCapacitySucc`](../Paper/RankPlanGen.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1ScheduleSum`](../Paper/RankPlanGen.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1ScheduleProduct`](../Paper/RankPlanGen.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1FitsBudgetEq`](../Paper/RankPlanGen.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1BalancedCapacityClamp`](../Paper/RankPlanGen.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1MinBudgetSpec`](../Paper/RankPlanGen.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1MinBudgetExact`](../Paper/RankPlanGen.lean) | B.1 | Q1, uniform balanced batching plans and P-uniform circuits. |
| [`q1RunExact`](../Paper/RankPlanGen.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1CanonicalCutRealizes`](../Paper/RankPlanGen.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1BuildPlanEval`](../Paper/RankPlanGen.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1BuildPlanParity`](../Paper/RankPlanGen.lean) | B.1, B.3 | Q1, uniform balanced batching plans and P-uniform circuits. |
| [`q1ScheduleWriter`](../Paper/RankPlanGen.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1MinBudgetWriter`](../Paper/RankPlanGen.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1FitsBudgetWriter`](../Paper/RankPlanGen.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1CutWriter`](../Paper/RankPlanGen.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1StepWriter`](../Paper/RankPlanGen.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1SlotQueryWriter`](../Paper/RankPlanGen.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1RoundBatchWriter`](../Paper/RankPlanGen.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1TraceParityWriter`](../Paper/RankPlanGen.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1UniformBalancedPlan`](../Paper/RankPlanGen.lean) | B.1, B.3 | Q1, uniform balanced batching plans and P-uniform circuits. |
| [`q1UniformOptimalBalancedPlan`](../Paper/RankPlanGen.lean) | B.3 | Q1, uniform balanced batching plans and P-uniform circuits. |
| [`q1WordCircuitLowerEval`](../Paper/RankPlanCircuit.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1WordCircuitLowerGateCount`](../Paper/RankPlanCircuit.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1BatchOracleCircuitLoweredEval`](../Paper/RankPlanCircuit.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1BatchOracleCircuitLoweredGates`](../Paper/RankPlanCircuit.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1GeneratorWordCircuitFamily`](../Paper/RankPlanCircuit.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1GeneratorBoolCircuitFamily`](../Paper/RankPlanCircuit.lean) | B.1, B.3 | Q1, uniform balanced batching plans and P-uniform circuits. |
| [`q1ScheduleCircuitFamily`](../Paper/RankPlanCircuit.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1MinBudgetCircuitFamily`](../Paper/RankPlanCircuit.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1FitsBudgetCircuitFamily`](../Paper/RankPlanCircuit.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1CutCircuitFamily`](../Paper/RankPlanCircuit.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1StepCircuitFamily`](../Paper/RankPlanCircuit.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1RoundBatchCircuitFamily`](../Paper/RankPlanCircuit.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1SlotQueryCircuitFamily`](../Paper/RankPlanCircuit.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1StateQueryCircuitFamily`](../Paper/RankPlanCircuit.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1TraceParityCircuitFamily`](../Paper/RankPlanCircuit.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1BalancedBatchOracleCircuits`](../Paper/RankPlanCircuit.lean) | B.1, B.3 | Q1, uniform balanced batching plans and P-uniform circuits. |
| [`q1PolyRankBudgetCircuits`](../Paper/RankPlanCircuit.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |
| [`q1PolyOptimalRankBudgetCircuits`](../Paper/RankPlanCircuit.lean) | B.3 | Q1, uniform balanced batching plans and P-uniform circuits. |
| [`q1LengthIndexedOptimalCircuits`](../Paper/RankPlanCircuit.lean) | B.1, B.3 | Balanced batching plan, bit writer, or P-uniform circuit family. |

### Theoretical environment (1,533 roots)

| Lean declaration | Paper | Checked content |
| --- | --- | --- |
| [`flipBlockNumber`](../Theoretical/Machines/Core/Blocks.lean) | J.1 | Flip blocks. |
| [`reverseGameCount`](../Theoretical/Games/Game.lean) | J.2 | Integer game value. |
| [`hiddenWitnessEnvelope`](../Theoretical/Witness/HiddenWitness.lean) | D.1 | Envelope and conditional counting. |
| [`conditionalWitnessMismatch`](../Theoretical/Witness/HiddenWitness.lean) | D.1 | Envelope and conditional counting. |
| [`canonicalLexMaximum`](../Paper/Activation.lean) | J.4 | Threshold mixing. |
| [`thresholdMixDecoding`](../Theoretical/Reverse/Metric.lean) | J.4 | Threshold mixing. |
| [`phaseCountingLowerBound`](../Theoretical/Quantum/QuantumCounting.lean) | C.1 | Phase-word counting. |
| [`reverseGameRepair`](../Theoretical/Games/Game.lean) | J.2 | Strategy repair. |
| [`conditionalObservedMismatch`](../Theoretical/Witness/WitnessProbability.lean) | D.1 | Proof in `WitnessProbability.lean`. |
| [`classicalObservedCoupling`](../Theoretical/Witness/AdaptiveCoupling.lean) | D.1 | M5. |
| [`coherentConditionalBatch`](../Theoretical/Quantum/CoherentBatch.lean) | D.1 | M3. |
| [`optimalCompatibleRecords`](../Theoretical/Games/TwoProverGame.lean) | I.1 | G1. |
| [`publicMixValue`](../Theoretical/Games/TwoProverGame.lean) | J.4 | Publicly labeled mixtures. |
| [`dualRailCompatibility`](../Theoretical/Games/TwoProverGame.lean) | I.1 | G1. |
| [`coherentWitnessSchedule`](../Theoretical/Witness/WitnessSchedule.lean) | D.1 | M3. |
| [`coherentScheduleBudget`](../Theoretical/Witness/WitnessSchedule.lean) | D.1 | M3. |
| [`classicalWitnessSimulation`](../Theoretical/Witness/ClassicalWitnessLift.lean) | D.1 | M5. |
| [`twoProverGameRank`](../Theoretical/Games/GameDAG.lean) | I.1 | G1. |
| [`twoProverGraphSize`](../Theoretical/Games/GameDAG.lean) | I.1 | G1. |
| [`orderedWitnessRealization`](../Theoretical/Witness/WitnessThreshold.lean) | D.2 | Threshold realization. |
| [`exactOrderedPhaseLower`](../Theoretical/Quantum/OrderedPhase.lean) | C.1 | Single-batch phase lower bounds and two-address gate. |
| [`boundedOrderedPhaseLower`](../Theoretical/Quantum/OrderedPhase.lean) | C.1 | Single-batch phase lower bounds and two-address gate. |
| [`orderedPhaseSuccessUpper`](../Theoretical/Quantum/OrderedPhase.lean) | C.1 | Single-batch phase lower bounds and two-address gate. |
| [`orderedPhaseEvenExtension`](../Theoretical/Quantum/OrderedEven.lean) | C.1–C.2 | Even-length reduction for fixed phase schedules. |
| [`orderedPhaseEvenSuccess`](../Theoretical/Quantum/OrderedEven.lean) | C.1–C.2 | Even-length reduction for fixed phase schedules. |
| [`bitBatchResponseConjugacy`](../Theoretical/Quantum/ResponseHadamard.lean) | C.1–C.2 | Bit-query normal form, complete single-batch Gram set and bit lower bound. |
| [`orderedBitPlanPhaseForm`](../Theoretical/Quantum/OrderedBitPhase.lean) | C.1–C.2 | Bit-query normal form, complete single-batch Gram set and bit lower bound. |
| [`orderedBitBatchGram`](../Theoretical/Quantum/BitBatchGram.lean) | C.1–C.2 | Bit-query normal form, complete single-batch Gram set and bit lower bound. |
| [`boundedOrderedBitLower`](../Theoretical/Quantum/OrderedBitPhase.lean) | C.1–C.2 | Bit-query normal form, complete single-batch Gram set and bit lower bound. |
| [`orderedGramSDP`](../Theoretical/Quantum/OrderedGramSDP.lean) | C.4 | Fixed-schedule Gram SDP for phase and bit queries, attainment and total query budgets. |
| [`orderedGramSDPOptimum`](../Theoretical/Quantum/OrderedGramOptimum.lean) | C.4 | Fixed-schedule Gram SDP for phase and bit queries, attainment and total query budgets. |
| [`orderedGramSDPBestSchedule`](../Theoretical/Quantum/OrderedGramSchedule.lean) | C.4 | Fixed-schedule Gram SDP for phase and bit queries, attainment and total query budgets. |
| [`orderedParityExactBitBatch`](../Theoretical/Quantum/OrderedDeutschUpper.lean) | C.1 | Exact one-batch bit query complexity. |
| [`orderedGramSDPBit`](../Theoretical/Quantum/OrderedBitGramSDP.lean) | C.4 | Fixed-schedule Gram SDP for phase and bit queries, attainment and total query budgets. |
| [`binaryDensityHelstrom`](../Theoretical/Quantum/HelstromEffect.lean) | C.2 | Twisted Gram averaging and equal-prior discrimination of density matrices. |
| [`twistedPhaseGramClosure`](../Theoretical/Quantum/TwistedPhaseGram.lean) | C.2 | Twisted Gram averaging and equal-prior discrimination of density matrices. |
| [`twistedPhaseGramPeriod`](../Theoretical/Quantum/TwistedPhaseGram.lean) | C.2 | Twisted Gram averaging and equal-prior discrimination of density matrices. |
| [`twistedPhaseGramAveraging`](../Theoretical/Quantum/TwistedPhaseGram.lean) | C.2 | Twisted Gram averaging and equal-prior discrimination of density matrices. |
| [`twistedFourierBasis`](../Theoretical/Quantum/TwistedPhaseFourier.lean) | C.2 | Twisted Fourier spectrum and uniform readout. |
| [`twistedFourierEntries`](../Theoretical/Quantum/TwistedPhaseFourier.lean) | C.2 | Twisted Fourier spectrum and uniform readout. |
| [`twistedFourierDiagonal`](../Theoretical/Quantum/TwistedPhaseFourier.lean) | C.2 | Twisted Fourier spectrum and uniform readout. |
| [`twistedFourierWordSpectrum`](../Theoretical/Quantum/TwistedPhaseFourier.lean) | C.2 | Twisted Fourier spectrum and uniform readout. |
| [`twistedFourierConvexHull`](../Theoretical/Quantum/TwistedPhaseFourier.lean) | C.2 | Twisted Fourier spectrum and uniform readout. |
| [`twistedUniformReadout`](../Theoretical/Quantum/TwistedReadout.lean) | C.2 | Twisted Fourier spectrum and uniform readout. |
| [`twistedFourierSpectrumMass`](../Theoretical/Quantum/TwistedSpectrumMass.lean) | C.2 | Spectral normalization and parity pairing. |
| [`twistedFourierOppositeFrequency`](../Theoretical/Quantum/TwistedSpectrumMass.lean) | C.2 | Spectral normalization and parity pairing. |
| [`twistedFourierParityPair`](../Theoretical/Quantum/TwistedSpectrumMass.lean) | C.2 | Spectral normalization and parity pairing. |
| [`posetOrderedQuantumEquivalence`](../Theoretical/Quantum/PosetQueryEquivalence.lean) | Appendix C | Arbitrary finite posets with bottom. |
| [`posetRankChainExact`](../Theoretical/Quantum/PosetRankChain.lean) | Appendix C | Arbitrary finite posets with bottom. |
| [`posetRankDegreeExact`](../Theoretical/Quantum/PosetRankChain.lean) | Appendix C | Arbitrary finite posets with bottom. |
| [`orderedClassicalScheduleUpper`](../Theoretical/Witness/OrderedClassicalQuantumUpper.lean) | C.4–C.6 | Schedule padding and the matching fixed-round upper bound. |
| [`orderedClassicalBalancedUpper`](../Theoretical/Witness/OrderedClassicalQuantumUpper.lean) | C.4–C.6 | Schedule padding and the matching fixed-round upper bound. |
| [`orderedClassicalRootUpper`](../Theoretical/Witness/OrderedClassicalQuantumUpper.lean) | C.4–C.6 | Schedule padding and the matching fixed-round upper bound. |
| [`orderedFixedRoundRate`](../Theoretical/Quantum/OrderedFixedRoundRate.lean) | C.5 | Schedule padding and the matching fixed-round upper bound. |
| [`orderedVariableScheduleMixtureLower`](../Theoretical/Quantum/OrderedBitAdversary.lean) | D.5 | Randomized trials with differing schedules. |
| [`deferInstrumentMeasurements`](../Theoretical/Witness/AdaptiveInstrument.lean) | C.4 | Deferred finite instruments with history-dependent controls. |
| [`deferInstrumentMeasurementsBitPlan`](../Theoretical/Witness/AdaptiveInstrument.lean) | C.4 | Deferred finite instruments with history-dependent controls. |
| [`linearBitAchievesCompressEmpty`](../Theoretical/Quantum/ZeroQuerySchedule.lean) | D.1–D.2 | M6, arbitrary finite posets and removal of zero-width batches. |
| [`deferBitMeasurementsToPhase`](../Theoretical/Machines/BitOracle/BitInstrumentDeferred.lean) | C.4 | Deferred instruments with history-dependent bit-query layouts. |
| [`deferBitMeasurements`](../Theoretical/Machines/BitOracle/BitInstrumentDeferred.lean) | C.6 | Deferred instruments with history-dependent bit-query layouts. |
| [`purifyFiniteBitSchedules`](../Theoretical/Quantum/FiniteSchedulePurification.lean) | C.4–C.6 | Schedule padding and the matching fixed-round upper bound. |
| [`finiteScheduleMixturePadded`](../Theoretical/Quantum/FiniteSchedulePurification.lean) | C.4–C.6 | Schedule padding and the matching fixed-round upper bound. |
| [`orderedRetainedEvenLength`](../Theoretical/Quantum/OrderedSpectrumOptimum.lean) | C.2 | Exact single-batch optimum and cone formulation. |
| [`orderedSingleBatchSpectralFeasibility`](../Theoretical/Quantum/OrderedSpectrumOptimum.lean) | C.2 | Exact single-batch optimum and cone formulation. |
| [`orderedSingleBatchSpectralOptimum`](../Theoretical/Quantum/OrderedSpectrumOptimum.lean) | C.2 | Exact single-batch optimum and cone formulation. |
| [`orderedSingleBatchZeroRank`](../Theoretical/Quantum/OrderedSpectrumOptimum.lean) | C.2 | Exact single-batch optimum and cone formulation. |
| [`orderedOneQueryWordSpectrum`](../Theoretical/Quantum/OneQuerySpectrum.lean) | C.3 | One-query spectrum and exact and asymptotic scores. |
| [`orderedOneQueryCosecantOptimum`](../Theoretical/Quantum/OrderedSpectrumOptimum.lean) | C.3 | One-query spectrum and exact and asymptotic scores. |
| [`orderedOneQueryLogError`](../Theoretical/Quantum/OrderedSpectrumOptimum.lean) | C.3 | One-query spectrum and exact and asymptotic scores. |
| [`orderedSingleBatchSpectrumCone`](../Theoretical/Quantum/OrderedSpectrumCone.lean) | C.2 | Exact single-batch optimum and cone formulation. |
| [`orderedNormalizedPhaseWordCount`](../Theoretical/Quantum/OrderedSpectrumCone.lean) | C.2 | Exact single-batch optimum and cone formulation. |
| [`deutschPairExact`](../Theoretical/Quantum/DeutschPair.lean) | C.1 | Single-batch phase lower bounds and two-address gate. |
| [`coherentAddressLookup`](../Theoretical/Quantum/CoherentLookup.lean) | Appendix C | Coherent address lookup. |
| [`coherentScratchIsometry`](../Theoretical/Quantum/CoherentLookup.lean) | Appendix C | Coherent address lookup. |
| [`tilingGraphSize`](../Theoretical/Tiling/TilingDAG.lean) | G.1–G.2 | Finite reductions and verifier. |
| [`tilingRank`](../Theoretical/Tiling/TilingDAG.lean) | G.1–G.2 | Finite reductions and verifier. |
| [`tilingLastBitRank`](../Theoretical/Tiling/TilingDAG.lean) | G.2 | Finite reductions and verifier. |
| [`fullTilingRankThresholds`](../Theoretical/Tiling/TilingDAG.lean) | G.2 | Finite reductions and verifier. |
| [`conflictRefinementSound`](../Theoretical/Semantic/ConflictSearch.lean) | H.4 | Conflict-guided extraction. |
| [`minimumSemanticConflictSearch`](../Theoretical/Semantic/ConflictSearch.lean) | H.4 | Conflict-guided extraction. |
| [`executableRankThreshold`](../Paper/CertificateVerifier.lean) | G.1–G.2 | Finite reductions and verifier. |
| [`recursiveDownflipBound`](../Paper/FlipCount.lean) | A.7–A.10 | Proof in `FlipCount.lean`. |
| [`thresholdTrueFromDummy`](../Theoretical/Machines/Core/QueryEquivalence.lean) | Appendix C | Fixed-schedule quantum query equivalence. |
| [`orderedQuantumEquivalence`](../Theoretical/Machines/Core/QueryEquivalence.lean) | Appendix C | Fixed-schedule quantum query equivalence. |
| [`phaseWordNormalForm`](../Theoretical/Quantum/PhaseGram.lean) | C.1–C.2 | Diagonal phase-batch Gram form. |
| [`phaseWordRealization`](../Theoretical/Quantum/PhaseGram.lean) | C.1–C.2 | Diagonal phase-batch Gram form. |
| [`purePhaseGramNormalForm`](../Theoretical/Quantum/PhaseGram.lean) | C.1–C.2 | Diagonal phase-batch Gram form. |
| [`blockConflictIndependentSets`](../Theoretical/Reverse/BlockConflict.lean) | J.1 | Unordered block conflict graph. |
| [`blockConflictRankFormula`](../Theoretical/Reverse/BlockConflict.lean) | J.1 | Unordered block conflict graph. |
| [`traceHitOccupationBound`](../Theoretical/LocalCert/Occupancy.lean) | L.1–L.2 | Occupation and second-moment transport. |
| [`traceOccupationSum`](../Theoretical/LocalCert/Occupancy.lean) | L.1–L.2 | Occupation and second-moment transport. |
| [`centeredDensityTransport`](../Theoretical/LocalCert/Occupancy.lean) | L.1–L.2 | Occupation and second-moment transport. |
| [`boundedObservationVariance`](../Theoretical/LocalCert/Occupancy.lean) | L.1–L.2 | Occupation and second-moment transport. |
| [`boundedDensityTransport`](../Theoretical/LocalCert/Occupancy.lean) | L.1–L.2 | Occupation and second-moment transport. |
| [`sharpEventDensity`](../Theoretical/LocalCert/Occupancy.lean) | L.1–L.2 | Occupation and second-moment transport. |
| [`quantumIntervalHybrid`](../Theoretical/Quantum/QuantumIntervals.lean) | C.5 | Fixed-round interval hybrid and total queries. |
| [`quantumFixedRoundLower`](../Theoretical/Quantum/QuantumIntervals.lean) | C.5 | Fixed-round interval hybrid and total queries. |
| [`layerAddressEncoding`](../Theoretical/Witness/OracleDiagonal.lean) | D.5 | Length-local diagonal construction. |
| [`layerAddressInjective`](../Theoretical/Witness/OracleDiagonal.lean) | D.5 | Length-local diagonal construction. |
| [`freshLayerPreservesPrefix`](../Theoretical/Witness/OracleDiagonal.lean) | D.5 | Length-local diagonal construction. |
| [`oracleTreeLengthLocality`](../Theoretical/Witness/OracleDiagonal.lean) | D.5 | Length-local diagonal construction. |
| [`freshLayerDiagonalization`](../Theoretical/Witness/OracleDiagonal.lean) | D.5 | Length-local diagonal construction. |
| [`hiddenWitnessBatchMinimax`](../Theoretical/Witness/WitnessBatches.lean) | D.1 | Finite hidden-witness lower bound. |
| [`oracleOutputExistsForall`](../Theoretical/Hierarchy/Advice/OracleWitnessQuantifiers.lean) | E.1 | Alternating witness quantifiers for a deterministic oracle run. |
| [`oracleOutputForallExists`](../Theoretical/Hierarchy/Advice/OracleWitnessQuantifiers.lean) | E.1 | Alternating witness quantifiers for a deterministic oracle run. |
| [`oracleIndependentMajorityFailure`](../Theoretical/Hierarchy/Advice/OracleAmplification.lean) | E.1 | Majority amplification and the exact finite cover test. |
| [`amplifiedOracleThreeBlocks`](../Theoretical/Hierarchy/Advice/RepeatedOracle.lean) | E.1 | Amplified adaptive transcript in three quantifier blocks. |
| [`repeatedOracleMajority`](../Theoretical/Hierarchy/Advice/RepeatedOracle.lean) | E.1 | Amplified adaptive transcript in three quantifier blocks. |
| [`oracleMajorityShiftCover`](../Theoretical/Hierarchy/Advice/OracleAmplification.lean) | E.1 | Majority amplification and the exact finite cover test. |
| [`oracleShiftCoverQuantifiers`](../Theoretical/Hierarchy/Advice/OracleWitnessQuantifiers.lean) | E.1 | Three-block quantifier form of the translate cover. |
| [`adaptiveFullAnswerSimulation`](../Theoretical/Witness/AdaptiveCoupling.lean) | E.1 | Adaptive full-answer simulation and finite shift cover. |
| [`lautemannAcceptingShifts`](../Theoretical/Hierarchy/Advice/Lautemann.lean) | E.1 | Adaptive full-answer simulation and finite shift cover. |
| [`lautemannRejectingShifts`](../Theoretical/Hierarchy/Advice/Lautemann.lean) | E.1 | Adaptive full-answer simulation and finite shift cover. |
| [`rankVerifierCircuitSize`](../Theoretical/Rank/RankCircuit.lean) | G.1 | Threshold verification circuits. |
| [`rankVerifierCircuitCorrect`](../Theoretical/Rank/RankCircuit.lean) | G.1 | Threshold verification circuits. |
| [`binaryThresholdCircuitResources`](../Theoretical/Rank/RankCircuit.lean) | G.1 | Threshold verification circuits. |
| [`missingYesBudget`](../Theoretical/Hierarchy/Advice/BatchAdvice.lean) | Appendix E | Finite advice and sum-check arguments. |
| [`adviceMajority`](../Theoretical/Hierarchy/Advice/BatchAdvice.lean) | Appendix E | Finite advice and sum-check arguments. |
| [`sumCheckCompleteness`](../Theoretical/Hierarchy/Field/SumCheck.lean) | Appendix E | Finite advice and sum-check arguments. |
| [`sumCheckSoundness`](../Theoretical/Hierarchy/Field/SumCheck.lean) | Appendix E | Finite advice and sum-check arguments. |
| [`hilbertSchurRowBound`](../Theoretical/Quantum/HilbertBound.lean) | C.6 | Weighted adversary for phase batches. |
| [`orderedCutQuadraticBound`](../Theoretical/Quantum/OrderedCutTree.lean) | C.6 | Weighted adversary for phase batches. |
| [`adversaryInitialOddSum`](../Theoretical/Quantum/OrderedAdversary.lean) | C.6 | Weighted adversary for phase batches. |
| [`adversaryBatchProgress`](../Theoretical/Quantum/OrderedAdversary.lean) | C.6 | Weighted adversary for phase batches. |
| [`orderedPhaseAdversaryLower`](../Theoretical/Quantum/OrderedAdversary.lean) | C.6 | Weighted adversary for phase batches. |
| [`witnessLayerMembership`](../Theoretical/Witness/HiddenLayerDiagonal.lean) | D.5 | Encoded classical hidden-witness layers. |
| [`oracleBranchesLengthLocality`](../Theoretical/Witness/HiddenLayerDiagonal.lean) | D.5 | Encoded classical hidden-witness layers. |
| [`hiddenBatchRootOfCapacity`](../Theoretical/Witness/ClassicalWitnessAsymptotic.lean) | B.4, D.2 | Classical capacity, round bounds and matching algorithms. |
| [`orderedClassicalCapacityEventually`](../Theoretical/Witness/ClassicalWitnessAsymptotic.lean) | B.4, D.2 | Classical capacity, round bounds and matching algorithms. |
| [`orderedClassicalOneBatchLower`](../Theoretical/Witness/ClassicalWitnessAsymptotic.lean) | B.4, D.2 | Classical capacity, round bounds and matching algorithms. |
| [`orderedClassicalRoundLower`](../Theoretical/Witness/ClassicalWitnessAsymptotic.lean) | B.4, D.2 | Classical capacity, round bounds and matching algorithms. |
| [`classicalWitnessSearchRealization`](../Theoretical/Witness/ClassicalWitnessSearch.lean) | B.4, D.2 | Classical capacity, round bounds and matching algorithms. |
| [`binaryClassicalWitnessUpper`](../Theoretical/Witness/ClassicalWitnessSearch.lean) | B.4, D.2 | Classical capacity, round bounds and matching algorithms. |
| [`classicalHiddenRandomizedAttains`](../Theoretical/Witness/ClassicalHiddenOptimum.lean) | B.4, D.2 | Classical capacity, round bounds and matching algorithms. |
| [`classicalHiddenOptimumCompare`](../Theoretical/Witness/ClassicalHiddenOptimum.lean) | B.4, D.2 | Classical capacity, round bounds and matching algorithms. |
| [`classicalHiddenLayerDiagonalization`](../Theoretical/Witness/HiddenLayerDiagonal.lean) | D.5 | Encoded classical hidden-witness layers. |
| [`witnessMinimaxPositionBound`](../Theoretical/Witness/WitnessBatches.lean) | B.4 | Finite hidden-witness lower bound. |
| [`hiddenWitnessBatchCapacity`](../Theoretical/Witness/WitnessBatches.lean) | B.4 | Finite hidden-witness lower bound. |
| [`affineLineSampleCount`](../Theoretical/Hierarchy/Field/AffineSamples.lean) | A.8, E.6 | Finite affine sampling. |
| [`affineHashPairFiber`](../Theoretical/Hierarchy/Field/AffineSamples.lean) | A.8, E.6 | Finite affine sampling. |
| [`executableTilingIncidence`](../Theoretical/Tiling/TilingExecutable.lean) | G.1–G.2 | Finite reductions and verifier. |
| [`executableTilingKey`](../Theoretical/Tiling/TilingExecutable.lean) | G.1–G.2 | Finite reductions and verifier. |
| [`executableTilingOutput`](../Theoretical/Tiling/TilingExecutable.lean) | G.1–G.2 | Finite reductions and verifier. |
| [`compiledTilingSigns`](../Theoretical/Tiling/TilingExecutable.lean) | G.1–G.2 | Executable layout and circuit components. |
| [`compiledTilingRankThresholds`](../Theoretical/Tiling/TilingExecutable.lean) | G.1–G.2 | Executable layout and circuit components. |
| [`compiledTilingCertificateVerifier`](../Theoretical/Tiling/TilingVerifier.lean) | G.1–G.2 | Executable layout and circuit components. |
| [`tilingLegalCircuit`](../Theoretical/Tiling/TilingCircuit.lean) | G.1–G.2 | Executable layout and circuit components. |
| [`compiledTilingOutputCircuit`](../Theoretical/Tiling/TilingCircuit.lean) | G.1–G.2 | Compiled tiling output and threshold circuits. |
| [`compiledTilingThresholdCircuit`](../Theoretical/Tiling/TilingCircuit.lean) | G.1–G.2 | Compiled tiling output and threshold circuits. |
| [`tilingConstantDepthOutput`](../Theoretical/Tiling/TilingShallow.lean) | G.1–G.2 | Constant-depth tiling output. |
| [`tilingConstantDepthThresholds`](../Theoretical/Tiling/TilingShallow.lean) | G.1–G.2 | Constant-depth tiling output. |
| [`tilingBinaryReduction`](../Theoretical/Tiling/TilingEncoding.lean) | G.1–G.2 | Encoded tiling reduction and witnesses. |
| [`encodedRankVerifier`](../Theoretical/Machines/Core/EncodedRankVerifier.lean) | G.1–G.2 | Encoded tiling reduction and witnesses. |
| [`tilingInputEncodingRoundTrip`](../Theoretical/Tiling/TilingInput.lean) | G.1–G.2 | Encoded tiling reduction and witnesses. |
| [`tilingEncodedLanguageReduction`](../Theoretical/Tiling/TilingInput.lean) | G.1–G.2 | Encoded tiling reduction and witnesses. |
| [`booleanCircuitEvaluation`](../Theoretical/Machines/Circuits/BooleanCircuit.lean) | G.2 | General circuit-encoded actual systems. |
| [`actualRankEncodingRoundTrip`](../Theoretical/Rank/ActualRankEncoding.lean) | G.2 | General circuit-encoded actual systems. |
| [`actualRankSystemTests`](../Theoretical/Rank/ActualRankEncoding.lean) | G.2 | General circuit-encoded actual systems. |
| [`encodedActualRankVerifier`](../Theoretical/Rank/ActualRankEncoding.lean) | G.2 | General circuit-encoded actual systems. |
| [`tilingActualRankEncodingReduction`](../Theoretical/Tiling/TilingInput.lean) | G.2 | General circuit-encoded actual systems. |
| [`tilingGlobalRankEncodingReduction`](../Theoretical/Tiling/TilingInput.lean) | G.1–G.2 | Supporting result in `TilingInput.lean`. |
| [`tilingGlobalOutputLength`](../Theoretical/Tiling/TilingInput.lean) | G.1–G.2 | Supporting result in `TilingInput.lean`. |
| [`tilingInputMachine`](../Theoretical/Tiling/TilingInputTM.lean) | G.1–G.2 | Supporting result in `TilingInputTM.lean`. |
| [`tilingSidePredecessor`](../Theoretical/Tiling/TilingSideTM.lean) | G.1–G.2 | Supporting result in `TilingSideTM.lean`. |
| [`tilingSideArithmeticMachine`](../Theoretical/Tiling/TilingSideTM.lean) | G.1–G.2 | Supporting result in `TilingSideTM.lean`. |
| [`tilingRoleBlocks`](../Theoretical/Tiling/TilingSignWord.lean) | G.1–G.2 | Supporting result in `TilingSignWord.lean`. |
| [`tilingSignWordEncoding`](../Theoretical/Tiling/TilingSignWord.lean) | G.1–G.2 | Supporting result in `TilingSignWord.lean`. |
| [`tilingGraphStageClock`](../Theoretical/Tiling/TilingSignTM.lean) | G.1–G.2 | Supporting result in `TilingSignTM.lean`. |
| [`tilingSignMachinesFromWidths`](../Theoretical/Tiling/TilingSignTM.lean) | G.1–G.2 | Supporting result in `TilingSignTM.lean`. |
| [`formulaWireBlockMaskedTM`](../Theoretical/Machines/Circuits/FormulaWireBlockTM.lean) | Supporting | Supporting result in `FormulaWireBlockTM.lean`. |
| [`formulaComparisonPrefixTM`](../Theoretical/Machines/Circuits/FormulaWireBlockTM.lean) | Supporting | Supporting result in `FormulaWireBlockTM.lean`. |
| [`formulaCoordinateBorrowTM`](../Theoretical/Machines/Circuits/FormulaWireBlockTM.lean) | Supporting | Supporting result in `FormulaWireBlockTM.lean`. |
| [`tilingCompleteComparisonTM`](../Theoretical/Tiling/TilingComparisonTM.lean) | G.1–G.2 | Supporting result in `TilingComparisonTM.lean`. |
| [`tilingLegalFormulaTM`](../Theoretical/Tiling/TilingLegalTM.lean) | G.1–G.2 | Supporting result in `TilingLegalTM.lean`. |
| [`tilingLegalCompilerFromRawTM`](../Theoretical/Tiling/TilingLegalCompilerTM.lean) | G.1–G.2 | Composed side arithmetic, legality and matching-edge formulas. |
| [`tilingRecordFrameAssemblyTM`](../Theoretical/Tiling/TilingRecordFrameTM.lean) | G.1–G.2 | Row-major requests and complete record frame assembly. |
| [`tilingRunMatchingBlockTM`](../Theoretical/Tiling/TilingMatchingBlockTM.lean) | G.1–G.2 | Complete matching blocks and identity checks. |
| [`tilingRunIdentityChecksTM`](../Theoretical/Tiling/TilingIdentityChecksTM.lean) | G.1–G.2 | Complete matching blocks and identity checks. |
| [`tilingRunMatchingChecksTM`](../Theoretical/Tiling/TilingMatchingChecksTM.lean) | G.1–G.2 | Raw-table matching checks and sequential emission. |
| [`tilingPairScheduleTM`](../Theoretical/Tiling/TilingPairScheduleTM.lean) | G.1–G.2 | Raw-table matching checks and sequential emission. |
| [`tilingRunCheckStreamTM`](../Theoretical/Tiling/TilingCheckStreamTM.lean) | G.1–G.2 | Raw-table matching checks and sequential emission. |
| [`tilingCheckStreamTemplate`](../Theoretical/Tiling/TilingCheckStreamTM.lean) | G.1–G.2 | Raw-table matching checks and sequential emission. |
| [`tilingCheckStreamClock`](../Theoretical/Tiling/TilingCheckStreamTM.lean) | G.1–G.2 | Raw-table matching checks and sequential emission. |
| [`tilingPairRequestsTM`](../Theoretical/Tiling/TilingPairRequestsTM.lean) | G.1–G.2 | Row-major requests and complete record frame assembly. |
| [`tilingPredecessorFormulaTM`](../Theoretical/Tiling/TilingPredecessorTM.lean) | G.1–G.2 | Machine compilation of record predicates. |
| [`tilingSlotAgreementFormulaTM`](../Theoretical/Tiling/TilingAgreementTM.lean) | G.1–G.2 | Machine compilation of record predicates. |
| [`tilingKeyAddressFormulaTM`](../Theoretical/Tiling/TilingKeyAddressTM.lean) | G.1–G.2 | Machine compilation of record predicates. |
| [`tilingMatchingPresenceFormulaTM`](../Theoretical/Tiling/TilingLocalTestTM.lean) | G.1–G.2 | Machine compilation of record predicates. |
| [`tilingTileCheckFormulaTM`](../Theoretical/Tiling/TilingLocalTestTM.lean) | G.1–G.2 | Machine compilation of record predicates. |
| [`formulaSpliceTemplateTM`](../Theoretical/Machines/Circuits/FormulaSpliceTM.lean) | G.1–G.2 | Machine compilation of record predicates. |
| [`tilingMatchingEdgeFormulaTM`](../Theoretical/Tiling/TilingEdgeTM.lean) | G.1–G.2 | Composed side arithmetic, legality and matching-edge formulas. |
| [`tilingCircuitBytes`](../Theoretical/Tiling/TilingFormulaEncoding.lean) | G.1–G.2 | Supporting result in `TilingFormulaEncoding.lean`. |
| [`tilingReductionFields`](../Theoretical/Tiling/TilingFormulaEncoding.lean) | G.1–G.2 | Supporting result in `TilingFormulaEncoding.lean`. |
| [`tilingOutputAssemblerTM`](../Theoretical/Tiling/TilingOutputTM.lean) | G.1–G.2 | Supporting result in `TilingOutputTM.lean`. |
| [`rankFormulaParserConsumes`](../Theoretical/Rank/EncodingConsumption.lean) | G.1–G.2 | Parser consumption and verification work. |
| [`actualRankDecodedCircuitNodes`](../Theoretical/Rank/EncodingConsumption.lean) | G.1–G.2 | Parser consumption and verification work. |
| [`booleanCircuitEvaluationWork`](../Theoretical/Machines/Circuits/CircuitWork.lean) | G.1–G.2 | Parser consumption and verification work. |
| [`encodedActualRankWorkBound`](../Theoretical/Rank/ActualRankWork.lean) | G.1–G.2 | Parser consumption and verification work. |
| [`wordSuccessorCircuit`](../Theoretical/Machines/Circuits/BinaryFormula.lean) | G.1–G.2 | Executable layout and circuit components. |
| [`quantumFixedRoundTotalLower`](../Theoretical/Quantum/QuantumRoundBounds.lean) | C.5 | Fixed-round interval hybrid and total queries. |
| [`quantumFixedRoundPowerLower`](../Theoretical/Quantum/QuantumRoundBounds.lean) | C.5 | Fixed-round interval hybrid and total queries. |
| [`orderedPhaseRoundBudgetLower`](../Theoretical/Quantum/QuantumRoundBounds.lean) | C.6 | Logarithmic initial progress and round budget. |
| [`orderedAdversaryInitialLogError`](../Theoretical/Quantum/QuantumRoundBounds.lean) | C.6 | Logarithmic initial progress and round budget. |
| [`orderedPhasePolynomialBudgetLower`](../Theoretical/Quantum/QuantumRoundBounds.lean) | C.6 | Logarithmic initial progress and round budget. |
| [`quantumFixedRoundMixtureLower`](../Theoretical/Quantum/QuantumIntervals.lean) | C.5, D.2 | Mixtures and the hidden-witness interval bound. |
| [`hiddenQuantumIntervalLower`](../Theoretical/Witness/QuantumLayer.lean) | C.5, D.2 | Mixtures and the hidden-witness interval bound. |
| [`orderedLayerSearchTrace`](../Theoretical/Witness/OrderedLayer.lean) | D.5 | Unary target, clocked oracle interpretation and single-batch diagonalization. |
| [`encodedOrderedLayerLabel`](../Theoretical/Witness/OrderedLayer.lean) | D.5 | Unary target, clocked oracle interpretation and single-batch diagonalization. |
| [`rawLayerQueryCompiler`](../Theoretical/Witness/LayerQuery.lean) | D.5 | Unary target, clocked oracle interpretation and single-batch diagonalization. |
| [`quantumLayerScoreLocality`](../Theoretical/Witness/LayerTrial.lean) | D.5 | Unary target, clocked oracle interpretation and single-batch diagonalization. |
| [`clockedQuantumLayerSeparation`](../Theoretical/Witness/LayerTrial.lean) | D.5 | Unary target, clocked oracle interpretation and single-batch diagonalization. |
| [`polynomialSingleBatchLayerSeparation`](../Theoretical/Witness/LayerTrialBounds.lean) | D.5 | Unary target, clocked oracle interpretation and single-batch diagonalization. |
| [`orderedBitBatchProgress`](../Theoretical/Quantum/OrderedBitAdversary.lean) | C.6 | Bit-query mixtures and their round budget. |
| [`orderedBitMixtureAdversaryLower`](../Theoretical/Quantum/OrderedBitAdversary.lean) | C.6 | Bit-query mixtures and their round budget. |
| [`orderedBitMixtureRoundBudgetLower`](../Theoretical/Quantum/QuantumRoundBounds.lean) | C.6 | Bit-query mixtures and their round budget. |
| [`conditionalWeightedWitnessMismatch`](../Theoretical/Witness/ConditionalWitness.lean) | D.1 | Collision bounds for correlated hidden marks. |
| [`conditionalWeightedWitnessBatch`](../Theoretical/Witness/ConditionalWitness.lean) | D.1 | Collision bounds for correlated hidden marks. |
| [`conditionalWeightedQuantumEvent`](../Theoretical/Witness/ConditionalWitness.lean) | D.1 | Collision bounds for correlated hidden marks. |
| [`classicalHiddenOneQueryError`](../Theoretical/Witness/ClassicalOneQueryAdvantage.lean) | D.2 | Classical comparison and exact coherent one-batch rank parity. |
| [`classicalHiddenOneQueryAdvantage`](../Theoretical/Witness/ClassicalOneQueryAdvantage.lean) | D.2 | Classical comparison and exact coherent one-batch rank parity. |
| [`hiddenOneQueryAdvantageRatio`](../Theoretical/Witness/ClassicalOneQueryAdvantage.lean) | D.2 | Classical comparison and exact coherent one-batch rank parity. |
| [`hiddenExactSingleBatchLower`](../Theoretical/Witness/HiddenExactOneBatch.lean) | D.2 | Classical comparison and exact coherent one-batch rank parity. |
| [`binaryHiddenExactSingleBatchEventually`](../Theoretical/Witness/HiddenExactOneBatch.lean) | D.2 | Classical comparison and exact coherent one-batch rank parity. |
| [`orderedWitnessMinimaxTransfer`](../Theoretical/Witness/HiddenWitnessOptimum.lean) | D.1–D.2 | M6, quantitative transfer and comparison of optimal values. |
| [`hiddenAchievesOfLinearBit`](../Theoretical/Witness/HiddenWitnessOptimum.lean) | D.1–D.2 | M6, quantitative transfer and comparison of optimal values. |
| [`linearBitAchievesOfHidden`](../Theoretical/Witness/HiddenWitnessOptimum.lean) | D.1–D.2 | M6, quantitative transfer and comparison of optimal values. |
| [`posetWitnessMinimaxTransfer`](../Theoretical/Quantum/PosetWitnessMinimax.lean) | D.1–D.2 | M6, arbitrary finite posets and removal of zero-width batches. |
| [`hiddenOneQueryCosecantError`](../Theoretical/Witness/HiddenOneQueryAdvantage.lean) | D.2 | One-query advantage in the hidden ordered family. |
| [`hiddenOneQueryLogError`](../Theoretical/Witness/HiddenOneQueryAdvantage.lean) | D.2 | One-query advantage in the hidden ordered family. |
| [`hiddenOneQueryWeakAdvantage`](../Theoretical/Witness/HiddenOneQueryAdvantage.lean) | D.2 | One-query advantage in the hidden ordered family. |
| [`hiddenWitnessOptimumCompareCompact`](../Theoretical/Witness/HiddenWitnessCompactSchedule.lean) | D.1–D.2 | M6, arbitrary finite posets and removal of zero-width batches. |
| [`hiddenWitnessOptimumCompare`](../Theoretical/Witness/HiddenWitnessOptimum.lean) | D.2 | M6, quantitative transfer and comparison of optimal values. |
| [`hiddenQuantumAdversaryLower`](../Theoretical/Witness/QuantumLayer.lean) | D.2–D.5 | Hidden-witness adversary bound and growing-round diagonalization. |
| [`clockedQuantumAdversarySeparation`](../Theoretical/Witness/LayerTrial.lean) | D.2–D.5 | Hidden-witness adversary bound and growing-round diagonalization. |
| [`growingRoundRandomizedLayerSeparation`](../Theoretical/Witness/LayerTrialBounds.lean) | D.5 | Randomized trials with differing schedules. |
| [`growingRoundLayerSeparation`](../Theoretical/Witness/LayerTrialBounds.lean) | D.2–D.5 | Hidden-witness adversary bound and growing-round diagonalization. |
| [`orderedLayerThresholdVerifier`](../Theoretical/Witness/OrderedLayer.lean) | D.5 | One-test layer threshold verifier. |
| [`rankUnaryParserWork`](../Theoretical/Rank/RankParserWork.lean) | G.1–G.2 | Complete decoder and verification counters. |
| [`rankFormulaParserWork`](../Theoretical/Rank/RankParserWork.lean) | G.1–G.2 | Complete decoder and verification counters. |
| [`rankBinaryFieldHorner`](../Theoretical/Rank/RankParserWork.lean) | G.1–G.2 | Complete decoder and verification counters. |
| [`rankCircuitParserWork`](../Theoretical/Rank/RankParserWork.lean) | G.1–G.2 | Complete decoder and verification counters. |
| [`actualRankInstanceParserWork`](../Theoretical/Rank/RankParserWork.lean) | G.1–G.2 | Complete decoder and verification counters. |
| [`actualRankParserAndVerifierWork`](../Theoretical/Rank/RankParserWork.lean) | G.1–G.2 | Complete decoder and verification counters. |
| [`encodedActualRankCertificateWithParserWork`](../Theoretical/Rank/RankParserWork.lean) | G.1–G.2 | Complete decoder and verification counters. |
| [`rankUnaryParserTM`](../Theoretical/Machines/Core/UnaryParserTM.lean) | G.1–G.2 | Finite TM2 parsing and indexing routines. |
| [`rankBitLookupTM`](../Theoretical/Machines/Core/UnaryParserTM.lean) | G.1–G.2 | Finite TM2 parsing and indexing routines. |
| [`compiledCircuitPreservesGateValues`](../Theoretical/Machines/Circuits/CircuitEvalTM.lean) | G.1–G.2 | Finite TM2 evaluation of circuits with shared gates. |
| [`compiledCircuitTMOutput`](../Theoretical/Machines/Circuits/CircuitEvalTM.lean) | G.1–G.2 | Finite TM2 evaluation of circuits with shared gates. |
| [`compiledCircuitTokenLength`](../Theoretical/Machines/Circuits/CircuitEvalTM.lean) | G.1–G.2 | Finite TM2 evaluation of circuits with shared gates. |
| [`compiledCircuitTMQuadratic`](../Theoretical/Machines/Circuits/CircuitEvalTM.lean) | G.1–G.2 | Finite TM2 evaluation of circuits with shared gates. |
| [`compiledCircuitTMFragment`](../Theoretical/Machines/Circuits/CircuitEvalTM.lean) | G.1–G.2 | Sequential composition of circuit evaluations. |
| [`compiledCircuitTMBatch`](../Theoretical/Machines/Circuits/CircuitEvalTM.lean) | G.1–G.2 | Sequential composition of circuit evaluations. |
| [`rawRankFormulaCompilerTM`](../Theoretical/Machines/Circuits/FormulaCompilerTM.lean) | G.1–G.2 | Timed compilation from the original circuit bits. |
| [`decodedRankFormulaCompilerTM`](../Theoretical/Machines/Circuits/FormulaCompilerTM.lean) | G.1–G.2 | Timed compilation from the original circuit bits. |
| [`rawRankCircuitCompilerTM`](../Theoretical/Machines/Circuits/FormulaCompilerTM.lean) | G.1–G.2 | Timed compilation from the original circuit bits. |
| [`decodedRankCircuitCompilerTM`](../Theoretical/Machines/Circuits/FormulaCompilerTM.lean) | G.1–G.2 | Timed compilation from the original circuit bits. |
| [`compiledRankCircuitPipeline`](../Theoretical/Machines/Circuits/FormulaCompilerTM.lean) | G.1–G.2 | Timed compilation from the original circuit bits. |
| [`decodedRankCircuitSingleMachine`](../Theoretical/Machines/Circuits/RawCircuitTM.lean) | G.1–G.2 | Single TM2 from original circuit bits to output. |
| [`rawRankCircuitSingleMachine`](../Theoretical/Machines/Circuits/RawCircuitTM.lean) | G.1–G.2 | Single TM2 from original circuit bits to output. |
| [`decodedRankCircuitSingleMachineQuadratic`](../Theoretical/Machines/Circuits/RawCircuitTM.lean) | G.1–G.2 | Single TM2 from original circuit bits to output. |
| [`rawRankCircuitSingleMachineQuadratic`](../Theoretical/Machines/Circuits/RawCircuitTM.lean) | G.1–G.2 | Single TM2 from original circuit bits to output. |
| [`rankHeaderPrefixTM`](../Theoretical/Rank/RankHeaderTM.lean) | G.1–G.2 | Linear-time TM2 reading of the instance header. |
| [`rankHeaderRejectTM`](../Theoretical/Rank/RankHeaderTM.lean) | G.1–G.2 | Linear-time TM2 reading of the instance header. |
| [`rankHeaderReadTM`](../Theoretical/Rank/RankHeaderTM.lean) | G.1–G.2 | Linear-time TM2 reading of the instance header. |
| [`rankHeaderDecoder`](../Theoretical/Rank/RankHeaderTM.lean) | G.1–G.2 | Linear-time TM2 reading of the instance header. |
| [`rankInstanceHeaderBodyCompilation`](../Theoretical/Rank/RankInstanceTM.lean) | G.1–G.2 | Whole-instance TM2 circuit compilation. |
| [`rankInstanceCompile`](../Theoretical/Rank/RankInstanceTM.lean) | G.1–G.2 | Whole-instance TM2 circuit compilation. |
| [`rankInstanceCompileCubic`](../Theoretical/Rank/RankInstanceTM.lean) | G.1–G.2 | Whole-instance TM2 circuit compilation. |
| [`rankInstanceRejectBadHeader`](../Theoretical/Rank/RankInstanceTM.lean) | G.1–G.2 | Whole-instance TM2 circuit compilation. |
| [`rankWitnessLengthTM`](../Theoretical/Rank/RankWitnessLengthTM.lean) | G.1–G.2 | TM2 threshold and witness length checks. |
| [`rankWitnessGuardTM`](../Theoretical/Rank/RankWitnessLengthTM.lean) | G.1–G.2 | TM2 threshold and witness length checks. |
| [`rankWitnessLengthClockExp`](../Theoretical/Rank/RankWitnessLengthTM.lean) | G.1–G.2 | TM2 threshold and witness length checks. |
| [`rankCertificatePairTM`](../Theoretical/Rank/RankPairTM.lean) | Appendix G | Supporting result in `RankPairTM.lean`. |
| [`rawRankCircuitRejectTM`](../Theoretical/Machines/Circuits/FormulaCompilerTM.lean) | Supporting | Supporting result in `FormulaCompilerTM.lean`. |
| [`rankInstanceTotalTM`](../Theoretical/Rank/RankInstanceTM.lean) | Appendix G | Supporting result in `RankInstanceTM.lean`. |
| [`rankCertificateRowTM`](../Theoretical/Rank/RankRowTM.lean) | Appendix G | Supporting result in `RankRowTM.lean`. |
| [`decodedRankCertificateRowTM`](../Theoretical/Rank/RankRowTM.lean) | Appendix G | Supporting result in `RankRowTM.lean`. |
| [`rankCertificateRowsTM`](../Theoretical/Rank/RankRowsTM.lean) | Appendix G | Supporting result in `RankRowsTM.lean`. |
| [`rankCertificateRowsClock`](../Theoretical/Rank/RankRowsTM.lean) | Appendix G | Supporting result in `RankRowsTM.lean`. |
| [`rankCertificateCheckSplit`](../Theoretical/Rank/RankRowsTM.lean) | Appendix G | Supporting result in `RankRowsTM.lean`. |
| [`rankCertificatePairsTM`](../Theoretical/Rank/RankPairsTM.lean) | Appendix G | Supporting result in `RankPairsTM.lean`. |
| [`rankCertificatePairsClock`](../Theoretical/Rank/RankPairsTM.lean) | Appendix G | Supporting result in `RankPairsTM.lean`. |
| [`rankCertificateContentsTM`](../Theoretical/Rank/RankPairsTM.lean) | Appendix G | Supporting result in `RankPairsTM.lean`. |
| [`rankCoordinateSignEquivalence`](../Theoretical/Rank/RankSign.lean) | Appendix G | Supporting result in `RankSign.lean`. |
| [`rankCoordinateSignTM`](../Theoretical/Rank/RankCoordinateTM.lean) | Appendix G | Supporting result in `RankCoordinateTM.lean`. |
| [`rankLocalSignRowTM`](../Theoretical/Rank/RankSignRowTM.lean) | Appendix G | Supporting result in `RankSignRowTM.lean`. |
| [`rankLocalSignClocks`](../Theoretical/Rank/RankSignRowTM.lean) | Appendix G | Supporting result in `RankSignRowTM.lean`. |
| [`rankInstanceSignTM`](../Theoretical/Rank/RankSignInstanceTM.lean) | Appendix G | Supporting result in `RankSignInstanceTM.lean`. |
| [`rankDecodedSignsTM`](../Theoretical/Rank/RankSignInstanceTM.lean) | Appendix G | Supporting result in `RankSignInstanceTM.lean`. |
| [`rankSingleVerifierTM`](../Theoretical/Rank/RankVerifierTM.lean) | Appendix G | Supporting result in `RankVerifierTM.lean`. |
| [`rankExponentialWitnessTM`](../Theoretical/Rank/RankVerifierTM.lean) | Appendix G | Supporting result in `RankVerifierTM.lean`. |
| [`rankSingleTapeVerifier`](../Theoretical/Rank/RankVerifierTape.lean) | Appendix G | Supporting result in `RankVerifierTape.lean`. |
| [`rankSingleTapeExponentialWitness`](../Theoretical/Rank/RankVerifierTape.lean) | Appendix G | Supporting result in `RankVerifierTape.lean`. |
| [`globalRankExpansionCorrect`](../Theoretical/Rank/GlobalRankEncoding.lean) | Appendix G | Supporting result in `GlobalRankEncoding.lean`. |
| [`globalRankExpansionTM`](../Theoretical/Rank/GlobalRankExpandTM.lean) | Appendix G | Supporting result in `GlobalRankExpandTM.lean`. |
| [`globalRankVerifierTM`](../Theoretical/Rank/RankVerifierTM.lean) | Appendix G | Supporting result in `RankVerifierTM.lean`. |
| [`globalRankExponentialWitnessTM`](../Theoretical/Rank/RankVerifierTM.lean) | Appendix G | Supporting result in `RankVerifierTM.lean`. |
| [`globalRankSingleTapeVerifier`](../Theoretical/Rank/RankVerifierTape.lean) | Appendix G | Supporting result in `RankVerifierTape.lean`. |
| [`globalRankThresholdMachine`](../Theoretical/Rank/RankBisectionValue.lean) | G.3 | A polynomial-clock oracle machine after header preparation. |
| [`actualRankThresholdMachine`](../Theoretical/Rank/RankBisectionValue.lean) | G.3 | A polynomial-clock oracle machine after header preparation. |
| [`globalRankThresholdSearch`](../Theoretical/Rank/RankThresholdSearch.lean) | G.3 | Exact binary rank search and the reverse threshold comparison. |
| [`globalRankDecisionFromValue`](../Theoretical/Rank/RankThresholdSearch.lean) | G.3 | Exact binary rank search and the reverse threshold comparison. |
| [`actualRankThresholdSearch`](../Theoretical/Rank/RankThresholdSearch.lean) | G.3 | Exact binary rank search and the reverse threshold comparison. |
| [`actualRankDecisionFromValue`](../Theoretical/Rank/RankThresholdSearch.lean) | G.3 | Exact binary rank search and the reverse threshold comparison. |
| [`globalRankSingleTapeExponentialWitness`](../Theoretical/Rank/RankVerifierTape.lean) | Appendix G | Supporting result in `RankVerifierTape.lean`. |
| [`tilingRunAllChecksTM`](../Theoretical/Tiling/TilingAllChecksTM.lean) | G.1–G.2 | Complete matching blocks and identity checks. |
| [`hiddenExactSingleBatchUpper`](../Theoretical/Witness/HiddenExactOneBatchUpper.lean) | D.2 | Classical comparison and exact coherent one-batch rank parity. |
| [`binaryHiddenExactSingleBatchIffEventually`](../Theoretical/Witness/HiddenExactOneBatchUpper.lean) | D.2 | Classical comparison and exact coherent one-batch rank parity. |
| [`deferVariableBitMeasurements`](../Theoretical/Quantum/VariableInstrumentBudget.lean) | C.5–C.6 | Measured batches under a bound on each path. |
| [`variableInstrumentIntervalLower`](../Theoretical/Quantum/VariableInstrumentBudget.lean) | C.5–C.6 | Measured batches under a bound on each path. |
| [`variableInstrumentRoundLower`](../Theoretical/Quantum/VariableInstrumentRoundBound.lean) | C.5–C.6 | Measured batches under a bound on each path. |
| [`arithmetizedPartialSumDegree`](../Theoretical/Hierarchy/Field/LocalArithmetization.lean) | Appendix E | True partial sums and finite coordinate checking. |
| [`arithmetizedSumCheckComplete`](../Theoretical/Hierarchy/Field/LocalArithmetization.lean) | Appendix E | True partial sums and finite coordinate checking. |
| [`arithmetizedSumCheckSound`](../Theoretical/Hierarchy/Field/LocalArithmetization.lean) | Appendix E | True partial sums and finite coordinate checking. |
| [`gateArithmetizationInternalCount`](../Theoretical/Hierarchy/Field/GateArithmetization.lean) | Appendix E | Arithmetization of bounded-fan-in circuits. |
| [`gateArithmetizationWitnessCount`](../Theoretical/Hierarchy/Field/GateArithmetization.lean) | Appendix E | Arithmetization of bounded-fan-in circuits. |
| [`gateArithmetizationDegree`](../Theoretical/Hierarchy/Field/GateArithmetization.lean) | Appendix E | Arithmetization of bounded-fan-in circuits. |
| [`gateArithmetizationParity`](../Theoretical/Hierarchy/Field/GateArithmetization.lean) | Appendix E | Arithmetization of bounded-fan-in circuits. |
| [`arithmetizedCoordinateParity`](../Theoretical/Hierarchy/Field/CoordinateSumCheck.lean) | Appendix E | True partial sums and finite coordinate checking. |
| [`arithmetizedSampleInterpolation`](../Theoretical/Hierarchy/Field/CoordinateSumCheck.lean) | Appendix E | True partial sums and finite coordinate checking. |
| [`arithmetizedCoordinateCheckerComplete`](../Theoretical/Hierarchy/Field/CoordinateSumCheck.lean) | Appendix E | True partial sums and finite coordinate checking. |
| [`arithmetizedCoordinateCheckerSound`](../Theoretical/Hierarchy/Field/CoordinateSumCheck.lean) | Appendix E | True partial sums and finite coordinate checking. |
| [`arithmetizedInputLineDegree`](../Theoretical/Hierarchy/Field/AffineLocalArithmetization.lean) | Appendix E | Random self-reduction on an affine line. |
| [`arithmetizedInputLineEval`](../Theoretical/Hierarchy/Field/AffineLocalArithmetization.lean) | Appendix E | Random self-reduction on an affine line. |
| [`arithmetizedAffineReconstruction`](../Theoretical/Hierarchy/Field/AffineLocalArithmetization.lean) | Appendix E | Random self-reduction on an affine line. |
| [`arithmetizedAffineQueryMarginal`](../Theoretical/Hierarchy/Field/AffineLocalArithmetization.lean) | Appendix E | Random self-reduction on an affine line. |
| [`arithmetizedAffineReconstructionError`](../Theoretical/Hierarchy/Field/AffineLocalArithmetization.lean) | Appendix E | Random self-reduction on an affine line. |
| [`tilingRunEncodedKeyTestTM`](../Theoretical/Tiling/TilingKeyTestTM.lean) | G.1–G.2 | Generators for the three kinds of feature slots. |
| [`tilingRunEncodedFeatureMarkerTM`](../Theoretical/Tiling/TilingFeatureMarkerTM.lean) | G.1–G.2 | Generators for the three kinds of feature slots. |
| [`actualRankExactValueMachine`](../Theoretical/Rank/RankSearchValue.lean) | G.3 | Polynomial-time exact actual and global rank from raw input. |
| [`tilingRunEncodedKeyRowTM`](../Theoretical/Tiling/TilingKeyRowTM.lean) | G.1–G.2 | All key features in one coordinate axis. |
| [`fixedBatchAdviceTapes`](../Theoretical/Machines/Core/FixedBatchAdvice.lean) | Appendix E | Simultaneous fixed advice and two-sided certificates. |
| [`fixedBatchAdviceCertifiesBoth`](../Theoretical/Machines/Core/FixedBatchAdvice.lean) | Appendix E | Simultaneous fixed advice and two-sided certificates. |
| [`coordinateCircuitCertificate`](../Theoretical/Hierarchy/Field/CoordinateCircuitCompiler.lean) | Appendix E | Boolean circuit queries for field coordinates. |
| [`coordinateCircuitCount`](../Theoretical/Hierarchy/Field/CoordinateCircuitCompiler.lean) | Appendix E | Boolean circuit queries for field coordinates. |
| [`coordinateCircuitParity`](../Theoretical/Hierarchy/Field/CompiledCoordinateChecker.lean) | Appendix E | Boolean circuit queries for field coordinates. |
| [`compiledCoordinateCheckerComplete`](../Theoretical/Hierarchy/Field/CompiledCoordinateChecker.lean) | Appendix E | Boolean circuit queries for field coordinates. |
| [`compiledCoordinateCheckerSound`](../Theoretical/Hierarchy/Field/CompiledCoordinateChecker.lean) | Appendix E | Boolean circuit queries for field coordinates. |
| [`coordinateCircuitNodeBound`](../Theoretical/Hierarchy/Field/CompiledCoordinateChecker.lean) | Appendix E | Boolean circuit queries for field coordinates. |
| [`tilingRunFeatureBlockTM`](../Theoretical/Tiling/TilingFeatureBlockTM.lean) | G.1–G.2 | A matching's presence bit and both key rows. |
| [`globalRankExactValueMachine`](../Theoretical/Rank/GlobalRankSearchTM.lean) | G.3 | Polynomial-time exact actual and global rank from raw input. |
| [`certifiedCoordinateCheckerComplete`](../Theoretical/Hierarchy/Field/CertifiedCoordinateChecker.lean) | Appendix E | Certified checker paths and common testing tapes. |
| [`certifiedCoordinateCheckerSound`](../Theoretical/Hierarchy/Field/CertifiedCoordinateChecker.lean) | Appendix E | Certified checker paths and common testing tapes. |
| [`binarySumCheckFieldCardUpper`](../Theoretical/Hierarchy/Field/BinarySumCheckField.lean) | Appendix E | Selected binary field and bounded checker error. |
| [`binarySumCheckNodesNonzero`](../Theoretical/Hierarchy/Field/BinarySumCheckField.lean) | Appendix E | Selected binary field and bounded checker error. |
| [`binarySumCheckCircuitComplete`](../Theoretical/Hierarchy/Field/BinarySumCheckField.lean) | Appendix E | Selected binary field and bounded checker error. |
| [`binarySumCheckCircuitSound`](../Theoretical/Hierarchy/Field/BinarySumCheckField.lean) | Appendix E | Selected binary field and bounded checker error. |
| [`fixedCheckerTapesRejectWrongAdvice`](../Theoretical/Hierarchy/Advice/FixedCheckerTapes.lean) | Appendix E | Certified checker paths and common testing tapes. |
| [`coordinateCheckerQueryCount`](../Theoretical/Hierarchy/Field/CoordinateCheckerQueryBound.lean) | Appendix E | Query count and bit lengths. |
| [`coordinateCheckerQueryWordLength`](../Theoretical/Hierarchy/Field/CoordinateCheckerResources.lean) | Appendix E | Query count and bit lengths. |
| [`affineBatchAdviceMarginal`](../Theoretical/Hierarchy/Field/AffineBatchAdvice.lean) | Appendix E | One advised batch from affine samples. |
| [`affineBatchAdviceCertifiesBoth`](../Theoretical/Hierarchy/Field/AffineBatchAdvice.lean) | Appendix E | One advised batch from affine samples. |
| [`tilingReadFirstRuleTableTM`](../Theoretical/Rank/RankHeaderTM.lean) | G.1–G.2 | Copy of the first raw rule table. |
| [`tilingRunAllFeaturesTM`](../Theoretical/Tiling/TilingAllFeaturesTM.lean) | G.1–G.2 | Full feature stream and polynomial-clock per-tile compilation. |
| [`tilingRunTilePayloadTM`](../Theoretical/Tiling/TilingTilePayloadTM.lean) | G.1–G.2 | Full feature stream and polynomial-clock per-tile compilation. |
| [`tilingTilePayloadTimePolynomial`](../Theoretical/Tiling/TilingTilePayloadBounds.lean) | G.1–G.2 | Full feature stream and polynomial-clock per-tile compilation. |
| [`fixedBatchSATCertificate`](../Theoretical/Hierarchy/Advice/BatchSATCertificate.lean) | Appendix E | Concrete SAT certificates and bounds on checker certificates. |
| [`affineBatchSATCertificate`](../Theoretical/Hierarchy/Advice/BatchSATCertificate.lean) | Appendix E | Concrete SAT certificates and bounds on checker certificates. |
| [`certifiedCoordinatePathResources`](../Theoretical/Hierarchy/Advice/CertifiedCheckerResources.lean) | Appendix E | Concrete SAT certificates and bounds on checker certificates. |
| [`fixedTilingWrapLength`](../Theoretical/Rank/FixedTilingInput.lean) | G.1–G.2 | Fixed rules and one binary side length. |
| [`fixedTilingGlobalThreshold`](../Theoretical/Rank/FixedTilingInput.lean) | G.1–G.2 | Fixed rules and one binary side length. |
| [`fixedTilingActualThreshold`](../Theoretical/Rank/FixedTilingInput.lean) | G.1–G.2 | Fixed rules and one binary side length. |
| [`fixedTilingWrapMachine`](../Theoretical/Rank/FixedTilingInput.lean) | G.1–G.2 | Fixed rules and one binary side length. |
| [`actualRankExponentialWitnessClock`](../Theoretical/Rank/RankVerifierTape.lean) | G.3 | Exponential single-tape witness clocks. |
| [`globalRankExponentialWitnessClock`](../Theoretical/Rank/RankVerifierTape.lean) | G.3 | Exponential single-tape witness clocks. |
| [`binaryMonicCandidateCount`](../Theoretical/Hierarchy/Field/BinaryIrreducible.lean) | Appendix E | Executable binary fields and interpolation. |
| [`binaryMonicProductCount`](../Theoretical/Hierarchy/Field/BinaryIrreducible.lean) | Appendix E | Executable binary fields and interpolation. |
| [`binaryFindMonicIrreducible`](../Theoretical/Hierarchy/Field/BinaryIrreducible.lean) | Appendix E | Executable binary fields and interpolation. |
| [`binaryCoefficientReduction`](../Theoretical/Hierarchy/Field/BinaryResidue.lean) | Appendix E | Executable binary fields and interpolation. |
| [`binaryCoefficientAddition`](../Theoretical/Hierarchy/Field/BinaryResidue.lean) | Appendix E | Executable binary fields and interpolation. |
| [`binaryResidueMultiplication`](../Theoretical/Hierarchy/Field/BinaryResidue.lean) | Appendix E | Executable binary fields and interpolation. |
| [`binaryResidueEncoding`](../Theoretical/Hierarchy/Field/BinaryResidueEncoding.lean) | Appendix E | Executable binary fields and interpolation. |
| [`binaryResidueAddition`](../Theoretical/Hierarchy/Field/BinaryResidueEncoding.lean) | Appendix E | Executable binary fields and interpolation. |
| [`binaryResidueZero`](../Theoretical/Hierarchy/Field/BinaryResidueEncoding.lean) | Appendix E | Executable binary fields and interpolation. |
| [`binaryResidueOne`](../Theoretical/Hierarchy/Field/BinaryResidueEncoding.lean) | Appendix E | Executable binary fields and interpolation. |
| [`binaryResidueInverse`](../Theoretical/Hierarchy/Field/BinaryResidueEncoding.lean) | Appendix E | Executable binary fields and interpolation. |
| [`binaryResidueInterpolation`](../Theoretical/Hierarchy/Field/BinaryResidueInterpolation.lean) | Appendix E | Executable binary fields and interpolation. |
| [`actualRankNondeterministicClock`](../Theoretical/Rank/RankNondeterministic.lean) | G.1 | Starting the timed nondeterministic verifier on raw input. |
| [`globalRankNondeterministicClock`](../Theoretical/Rank/RankNondeterministic.lean) | G.1 | Starting the timed nondeterministic verifier on raw input. |
| [`tilingParsedFieldBounds`](../Theoretical/Tiling/TilingParsedRules.lean) | G.1–G.2 | Rule table extraction and copying the prepared stacks. |
| [`tilingParsedRulesExact`](../Theoretical/Tiling/TilingParsedRules.lean) | G.1–G.2 | Rule table extraction and copying the prepared stacks. |
| [`tilingSplitParsedRulesTM`](../Theoretical/Tiling/TilingParsedRules.lean) | G.1–G.2 | Rule table extraction and copying the prepared stacks. |
| [`finiteStackSnapshotTM`](../Theoretical/Machines/Core/StackSnapshotTM.lean) | G.1–G.2 | Rule table extraction and copying the prepared stacks. |
| [`binaryResidueLocalExtension`](../Theoretical/Hierarchy/Field/BinaryResidueChecker.lean) | Appendix E | Executable checker and concrete parity queries. |
| [`binaryResidueTraceValue`](../Theoretical/Hierarchy/Field/BinaryResidueChecker.lean) | Appendix E | Executable checker and concrete parity queries. |
| [`binaryResidueSumCheck`](../Theoretical/Hierarchy/Field/BinaryResidueChecker.lean) | Appendix E | Executable checker and concrete parity queries. |
| [`binaryResidueCoordinates`](../Theoretical/Hierarchy/Field/BinaryResidueCircuit.lean) | Appendix E | Executable checker and concrete parity queries. |
| [`binaryResidueCircuitCorrect`](../Theoretical/Hierarchy/Field/BinaryResidueCircuit.lean) | Appendix E | Executable checker and concrete parity queries. |
| [`binaryResidueCircuitAcceptingCount`](../Theoretical/Hierarchy/Field/BinaryResidueCircuit.lean) | Appendix E | Executable checker and concrete parity queries. |
| [`binaryResidueCircuitSampleCorrect`](../Theoretical/Hierarchy/Field/BinaryResidueCircuit.lean) | Appendix E | Executable checker and concrete parity queries. |
| [`binaryResidueCircuitSize`](../Theoretical/Hierarchy/Field/BinaryResidueCircuit.lean) | Appendix E | Executable checker and concrete parity queries. |
| [`tilingFourCornersForceBoundary`](../Theoretical/Tiling/TilingBoundary.lean) | G.1–G.2 | Four-corner tiling source. |
| [`tilingBorderedLanguage`](../Theoretical/Tiling/TilingBoundary.lean) | G.1–G.2 | Four-corner tiling source. |
| [`tilingAdvanceTileTM`](../Theoretical/Tiling/TilingTileAdvanceTM.lean) | G.1–G.2 | Polynomial-clock assembly of all tile rows from prepared stacks. |
| [`tilingFinishTilesTM`](../Theoretical/Tiling/TilingTileAdvanceTM.lean) | G.1–G.2 | Polynomial-clock assembly of all tile rows from prepared stacks. |
| [`tilingTileSeedLength`](../Theoretical/Tiling/TilingTileSeedBounds.lean) | G.1–G.2 | Polynomial-clock assembly of all tile rows from prepared stacks. |
| [`tilingTileRowsEncoding`](../Theoretical/Tiling/TilingTileRowsTM.lean) | G.1–G.2 | Polynomial-clock assembly of all tile rows from prepared stacks. |
| [`tilingRunTileRowsTM`](../Theoretical/Tiling/TilingTileRowsTM.lean) | G.1–G.2 | Polynomial-clock assembly of all tile rows from prepared stacks. |
| [`tilingRunTileRowsPolynomial`](../Theoretical/Tiling/TilingTileRowsBounds.lean) | G.1–G.2 | Polynomial-clock assembly of all tile rows from prepared stacks. |
| [`binaryResidueCheckerEvaluation`](../Theoretical/Hierarchy/Field/BinaryResidueClock.lean) | Appendix E | Query protocol and transfer of encoded queries. |
| [`binaryResidueCheckerQueryCount`](../Theoretical/Hierarchy/Field/BinaryResidueClock.lean) | Appendix E | Query protocol and transfer of encoded queries. |
| [`binaryResidueCheckerWordLength`](../Theoretical/Hierarchy/Field/BinaryResidueClock.lean) | Appendix E | Query protocol and transfer of encoded queries. |
| [`guardedParityQueryClock`](../Theoretical/Hierarchy/Field/BinaryResidueClock.lean) | Appendix E | Query protocol and transfer of encoded queries. |
| [`binaryResidueCheckerProtocolClock`](../Theoretical/Hierarchy/Field/BinaryResidueClock.lean) | Appendix E | Query protocol and transfer of encoded queries. |
| [`queryTapeDispatchClock`](../Theoretical/Hierarchy/Advice/QueryTapeDispatch.lean) | Appendix E | Query protocol and transfer of encoded queries. |
| [`binaryResidueCheckerQueryTransport`](../Theoretical/Hierarchy/Advice/QueryTapeDispatch.lean) | Appendix E | Query protocol and transfer of encoded queries. |
| [`renyiOccupationEventBound`](../Theoretical/LocalCert/OccupancyRenyi.lean) | L.1–L.2 | Rényi occupation and binary data processing. |
| [`renyiOccupationBinaryMoment`](../Theoretical/LocalCert/OccupancyRenyi.lean) | L.1–L.2 | Rényi occupation and binary data processing. |
| [`renyiOccupationBinaryDivergence`](../Theoretical/LocalCert/OccupancyRenyi.lean) | L.1–L.2 | Rényi occupation and binary data processing. |
| [`tilingFrameInterior`](../Theoretical/Tiling/TilingBoundaryInterior.lean) | G.1–G.2 | Equivalence between the framed square and its interior. |
| [`tilingExtractInterior`](../Theoretical/Tiling/TilingBoundaryInterior.lean) | G.1–G.2 | Equivalence between the framed square and its interior. |
| [`tilingInteriorLanguage`](../Theoretical/Tiling/TilingBoundaryInterior.lean) | G.1–G.2 | Equivalence between the framed square and its interior. |
| [`tilingRuleInputValidTM`](../Theoretical/Tiling/TilingRuleInputTM.lean) | G.1–G.2 | Raw tiling rule input and the prepared template. |
| [`tilingRuleInputInvalidTM`](../Theoretical/Tiling/TilingRuleInputTM.lean) | G.1–G.2 | Raw tiling rule input and the prepared template. |
| [`tilingRuleInputArithmeticOutput`](../Theoretical/Tiling/TilingRuleInputTM.lean) | G.1–G.2 | Raw tiling rule input and the prepared template. |
| [`tilingRuleInputHorizontalOutput`](../Theoretical/Tiling/TilingRuleInputTM.lean) | G.1–G.2 | Raw tiling rule input and the prepared template. |
| [`tilingRuleInputVerticalOutput`](../Theoretical/Tiling/TilingRuleInputTM.lean) | G.1–G.2 | Raw tiling rule input and the prepared template. |
| [`tilingRuleInputTileCountOutput`](../Theoretical/Tiling/TilingRuleInputTM.lean) | G.1–G.2 | Raw tiling rule input and the prepared template. |
| [`tilingRuleInputCornerOutput`](../Theoretical/Tiling/TilingRuleInputTM.lean) | G.1–G.2 | Raw tiling rule input and the prepared template. |
| [`tilingTileSeedRecipeExact`](../Theoretical/Tiling/TilingTileSeedRecipe.lean) | G.1–G.2 | Raw tiling rule input and the prepared template. |
| [`tilingRunPreparedSeedLoaderTM`](../Theoretical/Tiling/TilingTileSeedLoaderTM.lean) | G.1–G.2 | Raw tiling rule input and the prepared template. |
| [`tilingRunExactSeedLoaderTM`](../Theoretical/Tiling/TilingTileSeedLoaderTM.lean) | G.1–G.2 | Raw tiling rule input and the prepared template. |
| [`binaryResidueMultiplyBitTM`](../Theoretical/Hierarchy/Field/ResidueLookupTM.lean) | Appendix E | Timed field operations and query-template generation. |
| [`binaryResidueInverseBitTM`](../Theoretical/Hierarchy/Field/ResidueLookupTM.lean) | Appendix E | Timed field operations and query-template generation. |
| [`binaryResidueInterpolationRawWordLength`](../Theoretical/Hierarchy/Field/ResidueInterpolationRawTM.lean) | Appendix E | Timed field operations and query-template generation. |
| [`binaryResidueInterpolationRawTM`](../Theoretical/Hierarchy/Field/ResidueInterpolationRawTM.lean) | Appendix E | Timed field operations and query-template generation. |
| [`binaryResidueQueryTemplateCorrect`](../Theoretical/Hierarchy/Field/ResidueQueryTemplate.lean) | Appendix E | Timed field operations and query-template generation. |
| [`binaryResidueQueryTemplateTM`](../Theoretical/Hierarchy/Field/ResidueQueryTemplate.lean) | Appendix E | Timed field operations and query-template generation. |
| [`binaryResidueHistoryComparisonTM`](../Theoretical/Hierarchy/Field/ResidueHistoryCompareTM.lean) | Appendix E | Timed field operations and query-template generation. |
| [`clockedVerifierAcceptsIffTrace`](../Theoretical/Machines/Core/ClockedVerifier.lean) | D.5 | Clocked verifier and local gate semantics. |
| [`clockedVerifierTraceBounds`](../Theoretical/Machines/Core/ClockedVerifier.lean) | D.5 | Clocked verifier and local gate semantics. |
| [`clockedVerifierQueryTruth`](../Theoretical/Machines/Core/ClockedVerifier.lean) | D.5 | Clocked verifier and local gate semantics. |
| [`localQuantumCircuitIsometry`](../Theoretical/Quantum/QuantumGateCircuit.lean) | D.5 | Clocked verifier and local gate semantics. |
| [`localQuantumCircuitZero`](../Theoretical/Quantum/QuantumGateCircuit.lean) | D.5 | Clocked verifier and local gate semantics. |
| [`quantumCircuitQuerySemantics`](../Theoretical/Witness/QuantumOracleCircuit.lean) | D.5 | Clocked verifier and local gate semantics. |
| [`quantumCircuitRealizesTrial`](../Theoretical/Witness/QuantumOracleCircuit.lean) | D.5 | Clocked verifier and local gate semantics. |
| [`quantumProgramDescriptionsCountable`](../Theoretical/Witness/QuantumOracleCircuit.lean) | D.5 | Clocked verifier and local gate semantics. |
| [`uniformQuantumCircuitDecode`](../Theoretical/Witness/UniformQuantumCircuit.lean) | D.5 | Uniform circuit diagonalization including a single paid batch. |
| [`uniformQuantumCircuitSeparation`](../Theoretical/Witness/UniformQuantumCircuit.lean) | D.5 | Uniform circuit diagonalization including a single paid batch. |
| [`onePaidQuantumBatchSublog`](../Theoretical/Witness/UniformQuantumCircuit.lean) | D.5 | Uniform circuit diagonalization including a single paid batch. |
| [`relativeUniformCircuitSeparation`](../Theoretical/Witness/UniformLayerSeparation.lean) | D.5 | Uniform circuit diagonalization including a single paid batch. |
| [`relativeUniformOneBatchSeparation`](../Theoretical/Witness/UniformLayerSeparation.lean) | D.5 | Uniform circuit diagonalization including a single paid batch. |
| [`clockedOrderedLayerThreshold`](../Theoretical/Machines/Core/ClockedLayerThreshold.lean) | D.5 | The tagged classical oracle bisection on raw unary input. |
| [`clockedOrderedLayerOneTest`](../Theoretical/Machines/Core/ClockedLayerThreshold.lean) | D.5 | The tagged classical oracle bisection on raw unary input. |
| [`classicalLayerBisectionCalls`](../Theoretical/Witness/ClassicalLayerBisection.lean) | D.5 | The tagged classical oracle bisection on raw unary input. |
| [`rawOrderedLayerQueryReply`](../Theoretical/Machines/Core/RawClassicalLayerBisection.lean) | D.5 | The tagged classical oracle bisection on raw unary input. |
| [`rawOrderedLayerLanguageUnary`](../Theoretical/Machines/Core/RawClassicalLayerBisection.lean) | D.5 | The tagged classical oracle bisection on raw unary input. |
| [`rawClassicalOrderedLayerBisection`](../Theoretical/Machines/Core/RawClassicalLayerBisection.lean) | D.5 | The tagged classical oracle bisection on raw unary input. |
| [`tilingSeedCompilerTemplate`](../Theoretical/Tiling/TilingSeedCompilerTM.lean) | G.1–G.2 | One timed machine from raw input to the exact tile template. |
| [`tilingRunSeedCompilerTM`](../Theoretical/Tiling/TilingSeedCompilerTM.lean) | G.1–G.2 | One timed machine from raw input to the exact tile template. |
| [`tilingInvalidSeedCompilerTM`](../Theoretical/Tiling/TilingSeedCompilerTM.lean) | G.1–G.2 | One timed machine from raw input to the exact tile template. |
| [`binaryResidueQueryRuntimeClock`](../Theoretical/Hierarchy/Field/ResidueQueryRuntimeBounds.lean) | Appendix E | Timed history-dependent queries and executable checked parity. |
| [`binaryResidueCheckerModulusAndNodes`](../Theoretical/Hierarchy/Field/ConstructedResidueChecker.lean) | Appendix E | Timed history-dependent queries and executable checked parity. |
| [`binaryConstructedResidueCheckerComplete`](../Theoretical/Hierarchy/Field/ConstructedResidueChecker.lean) | Appendix E | Timed history-dependent queries and executable checked parity. |
| [`binaryConstructedResidueCheckerSound`](../Theoretical/Hierarchy/Field/ConstructedResidueChecker.lean) | Appendix E | Timed history-dependent queries and executable checked parity. |
| [`binaryExecutableParityGateCheckerComplete`](../Theoretical/Machines/Core/ExecutableParityGateChecker.lean) | Appendix E | Timed history-dependent queries and executable checked parity. |
| [`binaryExecutableParityGateCheckerSound`](../Theoretical/Machines/Core/ExecutableParityGateChecker.lean) | Appendix E | Timed history-dependent queries and executable checked parity. |
| [`tilingFullCompilationTM`](../Theoretical/Tiling/TilingCompilationTM.lean) | G.1–G.2 | Full polynomial-clock compilation from raw input. |
| [`tilingFullReductionTM`](../Theoretical/Tiling/TilingCompilationTM.lean) | G.1–G.2 | Full polynomial-clock compilation from raw input. |
| [`uniformQuantumWireOrderEncoding`](../Theoretical/Witness/UniformQuantumCircuitEncoding.lean) | D.5 | Encodings of the fixed-schedule circuit syntax. |
| [`uniformQuantumCircuitEncodingComplete`](../Theoretical/Witness/UniformQuantumCircuitEncoding.lean) | D.5 | Encodings of the fixed-schedule circuit syntax. |
| [`tilingTapeRowForm`](../Theoretical/Tiling/TilingTapeRow.lean) | G.1–G.2 | The local tape row and its unique head. |
| [`tilingTapeRowUniqueHead`](../Theoretical/Tiling/TilingTapeRow.lean) | G.1–G.2 | The local tape row and its unique head. |
| [`boundedFanInPreservesEvaluation`](../Theoretical/Hierarchy/Advice/BoundedFanInCompiler.lean) | Appendix E | Fan-in reduction and a checker for the original parity query. |
| [`boundedFanInGateCount`](../Theoretical/Hierarchy/Advice/BoundedFanInCompiler.lean) | Appendix E | Fan-in reduction and a checker for the original parity query. |
| [`boundedFanInAcceptingCount`](../Theoretical/Hierarchy/Advice/BoundedFanInCompiler.lean) | Appendix E | Fan-in reduction and a checker for the original parity query. |
| [`parityCheckerUsesOriginalQuery`](../Theoretical/Machines/Core/ExecutableParityCircuitChecker.lean) | Appendix E | Fan-in reduction and a checker for the original parity query. |
| [`binaryExecutableParityCircuitCheckerComplete`](../Theoretical/Machines/Core/ExecutableParityCircuitChecker.lean) | Appendix E | Fan-in reduction and a checker for the original parity query. |
| [`binaryExecutableParityCircuitCheckerSound`](../Theoretical/Machines/Core/ExecutableParityCircuitChecker.lean) | Appendix E | Fan-in reduction and a checker for the original parity query. |
| [`tilingTileClockExists`](../Theoretical/Tiling/TilingCompilationCertificate.lean) | G.1–G.2 | Fixed polynomial clock and the standard mathlib reduction. |
| [`tilingUniformFullCompilationTM`](../Theoretical/Tiling/TilingCompilationCertificate.lean) | G.1–G.2 | Fixed polynomial clock and the standard mathlib reduction. |
| [`tilingUniformFullReductionTM`](../Theoretical/Tiling/TilingCompilationCertificate.lean) | G.1–G.2 | Fixed polynomial clock and the standard mathlib reduction. |
| [`tilingMathlibPolynomialCompiler`](../Theoretical/Tiling/TilingCompilationCleanTM.lean) | G.1–G.2 | Fixed polynomial clock and the standard mathlib reduction. |
| [`tilingMathlibPolynomialReduction`](../Theoretical/Tiling/TilingCompilationCleanTM.lean) | G.2 | Fixed polynomial clock and the standard mathlib reduction. |
| [`tilingTapeWindowsConsistent`](../Theoretical/Tiling/TilingTapeWindow.lean) | G.1–G.2 | Local tape windows and tableau semantics. |
| [`tilingTapeWindowsDetermined`](../Theoretical/Tiling/TilingTapeWindow.lean) | G.1–G.2 | Local tape windows and tableau semantics. |
| [`tilingTapeWindowTableau`](../Theoretical/Tiling/TilingTapeWindow.lean) | G.1–G.2 | Local tape windows and tableau semantics. |
| [`rawParityCircuitDecodeEncode`](../Theoretical/Hierarchy/Advice/RawParityCircuitChecker.lean) | Appendix E | Arity-aware parity language and checker. |
| [`rawParityCircuitCanonical`](../Theoretical/Hierarchy/Advice/RawParityCircuitChecker.lean) | Appendix E | Arity-aware parity language and checker. |
| [`rawParityCircuitInjective`](../Theoretical/Hierarchy/Advice/RawParityCircuitChecker.lean) | Appendix E | Arity-aware parity language and checker. |
| [`internalParityCircuitEncodingCollision`](../Theoretical/Hierarchy/Advice/RawParityCircuitChecker.lean) | Appendix E | Arity-aware parity language and checker. |
| [`rawParityCircuitCheckerComplete`](../Theoretical/Hierarchy/Advice/RawParityCircuitChecker.lean) | Appendix E | Arity-aware parity language and checker. |
| [`rawParityCircuitCheckerSound`](../Theoretical/Hierarchy/Advice/RawParityCircuitChecker.lean) | Appendix E | Arity-aware parity language and checker. |
| [`rawResidueQueryDecodes`](../Theoretical/Hierarchy/Field/RawResidueQuery.lean) | Appendix E | Generated raw query words and oracle protocol. |
| [`rawResidueQueryMachineClock`](../Theoretical/Hierarchy/Field/RawResidueQuery.lean) | Appendix E | Generated raw query words and oracle protocol. |
| [`rawResidueProtocolEvaluation`](../Theoretical/Hierarchy/Field/RawResidueProtocol.lean) | Appendix E | Generated raw query words and oracle protocol. |
| [`rawResidueProtocolQueryCount`](../Theoretical/Hierarchy/Field/RawResidueProtocol.lean) | Appendix E | Generated raw query words and oracle protocol. |
| [`rawResidueProtocolWordLength`](../Theoretical/Hierarchy/Field/RawResidueProtocol.lean) | Appendix E | Generated raw query words and oracle protocol. |
| [`rawResidueProtocolTransport`](../Theoretical/Hierarchy/Field/RawResidueProtocol.lean) | Appendix E | Generated raw query words and oracle protocol. |
| [`rawParityDecisionEvaluation`](../Theoretical/Hierarchy/Advice/RawParityDecision.lean) | Appendix E | Generated raw query words and oracle protocol. |
| [`rawParityDecisionFirstQuery`](../Theoretical/Hierarchy/Advice/RawParityDecision.lean) | Appendix E | Generated raw query words and oracle protocol. |
| [`tilingMachineStep`](../Theoretical/Tiling/TilingMachineStep.lean) | G.1–G.2 | Supporting result in `TilingMachineStep.lean`. |
| [`tilingMachineExtractRun`](../Theoretical/Tiling/TilingMachineTableau.lean) | G.1–G.2 | Supporting result in `TilingMachineTableau.lean`. |
| [`tilingMachineEncodeRun`](../Theoretical/Tiling/TilingMachineTableau.lean) | G.1–G.2 | Supporting result in `TilingMachineTableau.lean`. |
| [`tilingMachineEndpointRun`](../Theoretical/Tiling/TilingMachineTableau.lean) | G.1–G.2 | Supporting result in `TilingMachineTableau.lean`. |
| [`rawParityDecisionQueryBounds`](../Theoretical/Hierarchy/Advice/RawParityDecisionBounds.lean) | Appendix E | Supporting result in `RawParityDecisionBounds.lean`. |
| [`rawParityFairCoinCount`](../Theoretical/Hierarchy/Advice/RawParityDecisionTape.lean) | Appendix E | Supporting result in `RawParityDecisionTape.lean`. |
| [`rawParityFairCoinComplete`](../Theoretical/Hierarchy/Advice/RawParityDecisionTape.lean) | Appendix E | Supporting result in `RawParityDecisionTape.lean`. |
| [`rawParityFairCoinSound`](../Theoretical/Hierarchy/Advice/RawParityDecisionTape.lean) | Appendix E | Supporting result in `RawParityDecisionTape.lean`. |
| [`tilingActualPackedExact`](../Theoretical/Tiling/TilingActualFields.lean) | G.1–G.2 | Supporting result in `TilingActualFields.lean`. |
| [`tilingActualSignPlanesClock`](../Theoretical/Tiling/TilingLastSignTM.lean) | G.1–G.2 | Supporting result in `TilingLastSignTM.lean`. |
| [`rawParityBoundedAddressCount`](../Theoretical/Hierarchy/Advice/RawParityAdvice.lean) | Appendix E | Supporting result in `RawParityAdvice.lean`. |
| [`rawParityUniformFixedTapes`](../Theoretical/Hierarchy/Advice/RawParityAdvice.lean) | Appendix E | Supporting result in `RawParityAdvice.lean`. |
| [`tilingFixedRuleMachineRun`](../Theoretical/Tiling/TilingMachineSquare.lean) | G.1–G.2 | Supporting result in `TilingMachineSquare.lean`. |
| [`rawParityWitnessPreservesCount`](../Theoretical/Hierarchy/Advice/RawParityWitness.lean) | Appendix E | Supporting result in `RawParityWitness.lean`. |
| [`rawParityWitnessCountInvalid`](../Theoretical/Hierarchy/Advice/RawParityWitness.lean) | Appendix E | Supporting result in `RawParityWitness.lean`. |
| [`rawParityWitnessParity`](../Theoretical/Hierarchy/Advice/RawParityWitness.lean) | Appendix E | Supporting result in `RawParityWitness.lean`. |
| [`tilingOppositeTrackRuns`](../Theoretical/Tiling/TilingMachineTracks.lean) | G.1–G.2 | Supporting result in `TilingMachineTracks.lean`. |
| [`tilingBlankStartAndHandoff`](../Theoretical/Tiling/TilingMachineTracks.lean) | G.1–G.2 | Supporting result in `TilingMachineTracks.lean`. |
| [`tilingBinaryClockDigits`](../Theoretical/Tiling/TilingBinaryClock.lean) | G.1–G.2 | Supporting result in `TilingBinaryClock.lean`. |
| [`tilingBinaryClockCost`](../Theoretical/Tiling/TilingBinaryClock.lean) | G.1–G.2 | Supporting result in `TilingBinaryClock.lean`. |
| [`tilingGeneratedSATQueryClock`](../Theoretical/Machines/Circuits/CircuitSATGeneratorTM.lean) | Supporting | Supporting result in `CircuitSATGeneratorTM.lean`. |
| [`tilingGeneratedSATReduction`](../Theoretical/Machines/Circuits/CircuitSATGeneratorTM.lean) | Supporting | Supporting result in `CircuitSATGeneratorTM.lean`. |
| [`rawParityWitnessPreparedClock`](../Theoretical/Hierarchy/Advice/RawParityWitnessTM.lean) | Appendix E | Supporting result in `RawParityWitnessTM.lean`. |
| [`tilingUniformActualCompilationTM`](../Theoretical/Tiling/TilingActualCompilerTM.lean) | G.1–G.2 | Supporting result in `TilingActualCompilerTM.lean`. |
| [`tilingMathlibActualReduction`](../Theoretical/Tiling/TilingActualCompilerCleanTM.lean) | G.1–G.2 | Supporting result in `TilingActualCompilerCleanTM.lean`. |
| [`tilingMathlibSATReduction`](../Theoretical/Tiling/TilingActualCompilerCleanTM.lean) | G.1–G.2 | Supporting result in `TilingActualCompilerCleanTM.lean`. |
| [`rawParityWitnessFullClock`](../Theoretical/Hierarchy/Advice/RawParityWitnessVerifierTM.lean) | Appendix E | Supporting result in `RawParityWitnessVerifierTM.lean`. |
| [`actualRankInNEXP`](../Theoretical/Rank/RankNondeterministicTime.lean) | Appendix G | Supporting result in `RankNondeterministicTime.lean`. |
| [`globalRankInNEXP`](../Theoretical/Rank/RankNondeterministicTime.lean) | Appendix G | Supporting result in `RankNondeterministicTime.lean`. |
| [`tilingBinaryClockIncrement`](../Theoretical/Tiling/TilingBinaryClockRun.lean) | G.1–G.2 | Supporting result in `TilingBinaryClockRun.lean`. |
| [`tilingBinaryClockRun`](../Theoretical/Tiling/TilingBinaryClockRun.lean) | G.1–G.2 | Supporting result in `TilingBinaryClockRun.lean`. |
| [`tilingCounterSquareAcceptance`](../Theoretical/Tiling/TilingDeterministicTrack.lean) | G.1–G.2 | Supporting result in `TilingDeterministicTrack.lean`. |
| [`circuitSATRankInNEXP`](../Theoretical/Machines/Circuits/CircuitSATRank.lean) | Supporting | Supporting result in `CircuitSATRank.lean`. |
| [`tilingToCircuitSATRank`](../Theoretical/Machines/Circuits/CircuitSATRank.lean) | Supporting | Supporting result in `CircuitSATRank.lean`. |
| [`uniformGeneratedSATCertificate`](../Theoretical/Machines/SAT/SATQueryCertificate.lean) | Supporting | Supporting result in `SATQueryCertificate.lean`. |
| [`boundedTM2FixedCapacity`](../Theoretical/Machines/Core/BoundedTM2.lean) | Supporting | Supporting result in `BoundedTM2.lean`. |
| [`boundedTM2ExactClock`](../Theoretical/Machines/Core/BoundedTM2.lean) | Supporting | Supporting result in `BoundedTM2.lean`. |
| [`tilingRawPayloadReduction`](../Theoretical/Tiling/TilingBinaryClockInput.lean) | G.1–G.2 | Supporting result in `TilingBinaryClockInput.lean`. |
| [`tilingPayloadTimeBounds`](../Theoretical/Tiling/TilingBinaryClockInput.lean) | G.1–G.2 | Supporting result in `TilingBinaryClockInput.lean`. |
| [`tilingRunPadAtAccept`](../Theoretical/Tiling/TilingRunPadding.lean) | G.1–G.2 | Supporting result in `TilingRunPadding.lean`. |
| [`tilingCounterSideEncoding`](../Theoretical/Tiling/TilingCounterSideWord.lean) | G.1–G.2 | Supporting result in `TilingCounterSideWord.lean`. |
| [`satProgramRankTrajectoryCertificates`](../Theoretical/Machines/SAT/SATProgramRank.lean) | Supporting | Supporting result in `SATProgramRank.lean`. |
| [`timedTM2CircuitSimulation`](../Theoretical/Machines/Core/TM2ClockCircuit.lean) | Supporting | Supporting result in `TM2ClockCircuit.lean`. |
| [`timedTM2CircuitFormulaSize`](../Theoretical/Machines/Core/TM2ClockCircuit.lean) | Supporting | Supporting result in `TM2ClockCircuit.lean`. |
| [`tilingFixedMachinePolynomialReduction`](../Theoretical/Tiling/TilingCounterInputTM.lean) | G.1–G.2 | Supporting result in `TilingCounterInputTM.lean`. |
| [`tilingCounterSideMachine`](../Theoretical/Tiling/TilingCounterSideTM.lean) | G.1–G.2 | Supporting result in `TilingCounterSideTM.lean`. |
| [`rawParityFixedTopologyEval`](../Theoretical/Hierarchy/Advice/RawParityFixedTopology.lean) | Appendix E | Supporting result in `RawParityFixedTopology.lean`. |
| [`rawParityFixedTopologySize`](../Theoretical/Hierarchy/Advice/RawParityFixedTopology.lean) | Appendix E | Supporting result in `RawParityFixedTopology.lean`. |
| [`rawParityFixedTopologyCount`](../Theoretical/Hierarchy/Advice/RawParityFixedTopology.lean) | Appendix E | Supporting result in `RawParityFixedTopology.lean`. |
| [`rawParityFixedTopologyExtension`](../Theoretical/Hierarchy/Advice/RawParityFixedTopology.lean) | Appendix E | Supporting result in `RawParityFixedTopology.lean`. |
| [`satRawWitnessMachine`](../Theoretical/Machines/SAT/SATWitnessMalformed.lean) | Supporting | Supporting result in `SATWitnessMalformed.lean`. |
| [`rawParityAffineExact`](../Theoretical/Hierarchy/Advice/RawParityAffine.lean) | Appendix E | Supporting result in `RawParityAffine.lean`. |
| [`rawParityAffineFixedLength`](../Theoretical/Hierarchy/Advice/RawParityAffineMarginal.lean) | Appendix E | Supporting result in `RawParityAffineMarginal.lean`. |
| [`rawParityAffineSlotMarginal`](../Theoretical/Hierarchy/Advice/RawParityAffineMarginal.lean) | Appendix E | Supporting result in `RawParityAffineMarginal.lean`. |
| [`rawParityAffineSATAdvice`](../Theoretical/Hierarchy/Advice/RawParityAffineAdvice.lean) | Appendix E | Supporting result in `RawParityAffineAdvice.lean`. |
| [`tilingFixedMachineLinearOutput`](../Theoretical/Tiling/TilingCounterInputTM.lean) | G.1–G.2 | Supporting result in `TilingCounterInputTM.lean`. |
| [`stackMicrostepsRunAtClock`](../Theoretical/Machines/Core/StackMicrostepRun.lean) | Supporting | Supporting result in `StackMicrostepRun.lean`. |
| [`stackMicrostepsCollapse`](../Theoretical/Machines/Core/StackMicrostep.lean) | Supporting | Supporting result in `StackMicrostep.lean`. |
| [`stackMicrostepsFiniteControl`](../Theoretical/Machines/Core/StackMicrostepFinite.lean) | Supporting | Supporting result in `StackMicrostepFinite.lean`. |
| [`stackMicrostepsLocalWrite`](../Theoretical/Machines/Core/StackMicrostepWindow.lean) | Supporting | Supporting result in `StackMicrostepWindow.lean`. |
| [`stackMicrostepsEncodeTableau`](../Theoretical/Machines/Core/StackMicrostepTableau.lean) | Supporting | Supporting result in `StackMicrostepTableau.lean`. |
| [`stackMicrostepsDecodeTableau`](../Theoretical/Machines/Core/StackMicrostepTableau.lean) | Supporting | Supporting result in `StackMicrostepTableau.lean`. |
| [`satRawExhaustiveMachine`](../Theoretical/Machines/SAT/SATExhaustiveTM.lean) | Supporting | Supporting result in `SATExhaustiveTM.lean`. |
| [`rawParityTimedAffineSATAdvice`](../Theoretical/Hierarchy/Advice/RawParityTimedAffine.lean) | Appendix E | Supporting result in `RawParityTimedAffine.lean`. |
| [`rawParityTimedAffineSATWitness`](../Theoretical/Hierarchy/Advice/RawParityTimedAffine.lean) | Appendix E | Supporting result in `RawParityTimedAffine.lean`. |
| [`stackMachinePolynomialTilingReduction`](../Theoretical/Machines/Core/StackMicrostepReduction.lean) | Supporting | Supporting result in `StackMicrostepReduction.lean`. |
| [`stackMachineTableauAcceptanceSound`](../Theoretical/Machines/Core/StackMicrostepReduction.lean) | Supporting | Supporting result in `StackMicrostepReduction.lean`. |
| [`stackMachineTableauAcceptanceComplete`](../Theoretical/Machines/Core/StackMicrostepReduction.lean) | Supporting | Supporting result in `StackMicrostepReduction.lean`. |
| [`stackMachineCounterTilingTrace`](../Theoretical/Machines/Core/StackMicrostepPayload.lean) | Supporting | Supporting result in `StackMicrostepPayload.lean`. |
| [`rawParityAmplifiedAffineSATAdvice`](../Theoretical/Hierarchy/Advice/RawParityAmplifiedAdvice.lean) | Appendix E | Supporting result in `RawParityAmplifiedAdvice.lean`. |
| [`rawParityConstructedNonadaptiveBatch`](../Theoretical/Hierarchy/Advice/RawParityConstructedAffine.lean) | Appendix E | Supporting result in `RawParityConstructedAffine.lean`. |
| [`rawParityConstructedAffineExact`](../Theoretical/Hierarchy/Advice/RawParityConstructedAffine.lean) | Appendix E | Supporting result in `RawParityConstructedAffine.lean`. |
| [`rawParityConstructedField`](../Theoretical/Hierarchy/Advice/RawParityConstructedAffine.lean) | Appendix E | Supporting result in `RawParityConstructedAffine.lean`. |
| [`generatedSATQueryInNEXP`](../Theoretical/Machines/SAT/SATGeneratedDecisionTime.lean) | Supporting | Supporting result in `SATGeneratedDecisionTime.lean`. |
| [`clockedStackTilingAcceptance`](../Theoretical/Machines/Core/ClockedTM2Tiling.lean) | Supporting | Supporting result in `ClockedTM2Tiling.lean`. |
| [`clockedStackFrameAcceptanceSound`](../Theoretical/Machines/Core/ClockedTM2InputRun.lean) | Supporting | Supporting result in `ClockedTM2InputRun.lean`. |
| [`clockedStackFrameAcceptanceComplete`](../Theoretical/Machines/Core/ClockedTM2InputRun.lean) | Supporting | Supporting result in `ClockedTM2InputRun.lean`. |
| [`rawSATFramedDispatch`](../Theoretical/Machines/SAT/RawSATFramedTransport.lean) | Supporting | Supporting result in `RawSATFramedTransport.lean`. |
| [`rawSATRandomizedParityBatch`](../Theoretical/Machines/SAT/RawSATIsolation.lean) | Supporting | Supporting result in `RawSATIsolation.lean`. |
| [`rawSATRandomizedParityResources`](../Theoretical/Machines/SAT/RawSATIsolation.lean) | Supporting | Supporting result in `RawSATIsolation.lean`. |
| [`rawSATRandomizedParityCoins`](../Theoretical/Hierarchy/Advice/ParityIsolationCoins.lean) | Appendix E | Supporting result in `ParityIsolationCoins.lean`. |
| [`satRawExponentialMachine`](../Theoretical/Machines/SAT/SATQueryEnumeration.lean) | Supporting | Supporting result in `SATQueryEnumeration.lean`. |
| [`satGeneratedExponentialMachine`](../Theoretical/Machines/SAT/SATQueryEnumeration.lean) | Supporting | Supporting result in `SATQueryEnumeration.lean`. |
| [`satProgramRankLocalFieldMachine`](../Theoretical/Machines/SAT/SATQueryEnumeration.lean) | Supporting | Supporting result in `SATQueryEnumeration.lean`. |
| [`tilingNEXPHard`](../Theoretical/Rank/RankComplexity.lean) | Appendix G | Supporting result in `RankComplexity.lean`. |
| [`globalRankNEXPComplete`](../Theoretical/Rank/RankComplexity.lean) | Appendix G | Supporting result in `RankComplexity.lean`. |
| [`actualRankNEXPComplete`](../Theoretical/Rank/RankComplexity.lean) | Appendix G | Supporting result in `RankComplexity.lean`. |
| [`actualRankLastBitNEXPHard`](../Theoretical/Rank/RankComplexity.lean) | Appendix G | Supporting result in `RankComplexity.lean`. |
| [`circuitSATRankNEXPComplete`](../Theoretical/Rank/RankComplexity.lean) | Appendix G | Supporting result in `RankComplexity.lean`. |
| [`rawSATRandomizedSingleParity`](../Theoretical/Machines/SAT/RawSATSingleParity.lean) | Supporting | Supporting result in `RawSATSingleParity.lean`. |
| [`rawSATRandomizedSingleParitySize`](../Theoretical/Machines/SAT/RawSATSingleParity.lean) | Supporting | Supporting result in `RawSATSingleParity.lean`. |
| [`todaSingleRawCount`](../Theoretical/Hierarchy/Toda/TodaCountCircuit.lean) | Appendix E | Supporting result in `TodaCountCircuit.lean`. |
| [`todaSingleRawCountSize`](../Theoretical/Hierarchy/Toda/TodaCountCircuitResources.lean) | Appendix E | Supporting result in `TodaCountCircuitResources.lean`. |
| [`satProgramRankLocalMonotonicityMachine`](../Theoretical/Machines/SAT/SATProgramFieldMonotoneTime.lean) | Supporting | Supporting result in `SATProgramFieldMonotoneTime.lean`. |
| [`singleFixedRuleTilingNEXPHard`](../Theoretical/Rank/RankComplexity.lean) | Appendix G | Supporting result in `RankComplexity.lean`. |
| [`actualRankShallowLastBitNEXPHard`](../Theoretical/Rank/RankComplexity.lean) | Appendix G | Supporting result in `RankComplexity.lean`. |
| [`clockedLayerMarkAcceptance`](../Theoretical/Machines/Core/ClockedLayerMarkTM.lean) | Supporting | Supporting result in `ClockedLayerMarkTM.lean`. |
| [`clockedLayerPreparedThreshold`](../Theoretical/Machines/Core/ClockedLayerMarkTM.lean) | Supporting | Supporting result in `ClockedLayerMarkTM.lean`. |
| [`rawLayerNondeterministicThreshold`](../Theoretical/Witness/RawLayerThresholdTM.lean) | Supporting | Supporting result in `RawLayerThresholdTM.lean`. |
| [`relativeUniformRawNPSeparation`](../Theoretical/Witness/RawLayerThresholdTM.lean) | Supporting | Supporting result in `RawLayerThresholdTM.lean`. |
| [`todaFairParityPrefix`](../Theoretical/Hierarchy/Toda/TodaPrefixCoins.lean) | Appendix E | Supporting result in `TodaPrefixCoins.lean`. |
| [`todaPrefixPolynomialResources`](../Theoretical/Hierarchy/Toda/TodaPrefixResources.lean) | Appendix E | Supporting result in `TodaPrefixResources.lean`. |
| [`todaPrefixVerifierCalls`](../Theoretical/Hierarchy/Toda/TodaPrefixWork.lean) | Appendix E | Supporting result in `TodaPrefixWork.lean`. |
| [`actualRankExactFPWithNEXP`](../Theoretical/Rank/RankOracleTime.lean) | Appendix G | Supporting result in `RankOracleTime.lean`. |
| [`globalRankExactFPWithNEXP`](../Theoretical/Rank/RankOracleTime.lean) | Appendix G | Supporting result in `RankOracleTime.lean`. |
| [`satProgramRankRawSignsMachine`](../Theoretical/Machines/SAT/SATProgramRawSignsTime.lean) | Supporting | Supporting result in `SATProgramRawSignsTime.lean`. |
| [`actualRankSingleExactValue`](../Theoretical/Rank/RankOracleTime.lean) | Appendix G | Supporting result in `RankOracleTime.lean`. |
| [`adaptiveSATThreeBinaryBlocks`](../Theoretical/Hierarchy/Advice/AdaptiveSATBlocks.lean) | Appendix E | Supporting result in `AdaptiveSATBlocks.lean`. |
| [`adaptiveSATUniformBlockSizes`](../Theoretical/Hierarchy/Advice/AdaptiveSATBlocks.lean) | Appendix E | Supporting result in `AdaptiveSATBlocks.lean`. |
| [`todaFixedModFairPrefix`](../Theoretical/Hierarchy/FixedMod/FixedModPrefix.lean) | Appendix F | Supporting result in `FixedModPrefix.lean`. |
| [`todaFixedPrimeWitnessBound`](../Theoretical/Hierarchy/FixedMod/FixedModPrefix.lean) | Appendix F | Supporting result in `FixedModPrefix.lean`. |
| [`todaStrictMajorityRawMachine`](../Theoretical/Hierarchy/Advice/StrictMajorityCompose.lean) | Appendix E | Supporting result in `StrictMajorityCompose.lean`. |
| [`todaUnframedMajorityRawMachine`](../Theoretical/Hierarchy/Advice/UnframedMajorityCompose.lean) | Appendix E | Supporting result in `UnframedMajorityCompose.lean`. |
| [`satProgramRankWitnessShapeMachine`](../Theoretical/Machines/SAT/SATProgramShapeVerifierTM.lean) | Supporting | Supporting result in `SATProgramShapeVerifierTM.lean`. |
| [`satProgramRankCertifyRowsMachine`](../Theoretical/Machines/SAT/SATProgramCertifyRowsTime.lean) | Supporting | Supporting result in `SATProgramCertifyRowsTime.lean`. |
| [`rawSATBatchFrameOracleMachine`](../Theoretical/Machines/SAT/RawSATBatchOracleTM.lean) | Supporting | Supporting result in `RawSATBatchOracleTM.lean`. |
| [`satProgramRankInNEXP`](../Theoretical/Machines/SAT/SATProgramRankNondeterministic.lean) | Supporting | Supporting result in `SATProgramRankNondeterministic.lean`. |
| [`satProgramRankMalformedMachine`](../Theoretical/Machines/SAT/SATProgramRankMalformed.lean) | Supporting | Supporting result in `SATProgramRankMalformed.lean`. |
| [`rawSATBatchTotalMachine`](../Theoretical/Machines/SAT/RawSATBatchOracleTotal.lean) | Supporting | Supporting result in `RawSATBatchOracleTotal.lean`. |
| [`rawSATTimedReplyMachine`](../Theoretical/Machines/SAT/RawSATBatchTimedReply.lean) | Supporting | Supporting result in `RawSATBatchTimedReply.lean`. |
| [`rawSATPaddedWitnessMachine`](../Theoretical/Machines/SAT/PaddedSATWitnessTM.lean) | Supporting | Supporting result in `PaddedSATWitnessTM.lean`. |
| [`adaptiveSATUniformOccurrenceMachine`](../Theoretical/Hierarchy/Advice/AdaptiveSATLocalCheck.lean) | Appendix E | Supporting result in `AdaptiveSATLocalCheck.lean`. |
| [`adaptiveSATDualBinaryBlocks`](../Theoretical/Hierarchy/Advice/AdaptiveSATDualBlocks.lean) | Appendix E | Supporting result in `AdaptiveSATDualBlocks.lean`. |
| [`adaptiveSATSelectRow`](../Theoretical/Hierarchy/Advice/AdaptiveSATRowSelect.lean) | Appendix E | Supporting result in `AdaptiveSATRowSelect.lean`. |
| [`adaptiveSATShiftedRandomMachine`](../Theoretical/Hierarchy/Advice/AdaptiveSATShiftTM.lean) | Appendix E | Supporting result in `AdaptiveSATShiftTM.lean`. |
| [`generatedSATReusableWitnessMachine`](../Theoretical/Machines/Core/GeneratedSATWitnessCall.lean) | Supporting | Supporting result in `GeneratedSATWitnessCall.lean`. |
| [`rawSATBatchSimulatorTrace`](../Theoretical/Machines/SAT/RawSATBatchMachineTrace.lean) | Supporting | Supporting result in `RawSATBatchMachineTrace.lean`. |
| [`rawSATTimedBatchInBPP`](../Theoretical/Hierarchy/Advice/PolynomialSATBatchDecision.lean) | Appendix E | Supporting result in `PolynomialSATBatchDecision.lean`. |
| [`actualRankValueDecidesNEXP`](../Theoretical/Rank/ActualRankValueQueryTM.lean) | Appendix G | Supporting result in `ActualRankValueQueryTM.lean`. |
| [`adaptiveSATLocalHistoryMachine`](../Theoretical/Hierarchy/Advice/AdaptiveSATTraceWord.lean) | Appendix E | Supporting result in `AdaptiveSATTraceWord.lean`. |
| [`actualRankFPWithNEXPComplete`](../Theoretical/Rank/RankOracleComplete.lean) | Appendix G | Supporting result in `RankOracleComplete.lean`. |
| [`globalRankFPWithNEXPComplete`](../Theoretical/Rank/GlobalRankOracleComplete.lean) | Appendix G | Supporting result in `GlobalRankOracleComplete.lean`. |
| [`rawSATUniformSimulatorTrace`](../Theoretical/Hierarchy/Advice/UniformSATBatch.lean) | Appendix E | Supporting result in `UniformSATBatch.lean`. |
| [`rawSATUniformBatchInBPP`](../Theoretical/Hierarchy/Advice/UniformSATBatch.lean) | Appendix E | Supporting result in `UniformSATBatch.lean`. |
| [`rawSATUniformQueryResources`](../Theoretical/Hierarchy/Advice/UniformSATBatch.lean) | Appendix E | Supporting result in `UniformSATBatch.lean`. |
| [`adaptiveSATRawOccurrenceMachine`](../Theoretical/Hierarchy/Advice/AdaptiveSATOccurrenceTime.lean) | Appendix E | Supporting result in `AdaptiveSATOccurrenceTime.lean`. |
| [`adaptiveSATTraceCursor`](../Theoretical/Hierarchy/Advice/AdaptiveSATTraceCursor.lean) | Appendix E | Supporting result in `AdaptiveSATTraceCursor.lean`. |
| [`adaptiveSATClaimStep`](../Theoretical/Machines/SAT/SATClaimStepTM.lean) | Supporting | Supporting result in `SATClaimStepTM.lean`. |
| [`adaptiveSATClaimRow`](../Theoretical/Machines/SAT/SATClaimRowTM.lean) | Supporting | Supporting result in `SATClaimRowTM.lean`. |
| [`rawSATRepeatedTimedBatch`](../Theoretical/Machines/SAT/RawSATBatchAmplify.lean) | Supporting | Supporting result in `RawSATBatchAmplify.lean`. |
| [`rawSATRepeatedTimedError`](../Theoretical/Machines/SAT/RawSATBatchAmplify.lean) | Supporting | Supporting result in `RawSATBatchAmplify.lean`. |
| [`polynomialWitnessReduction`](../Theoretical/Rank/PolynomialWitness.lean) | Appendix G | Supporting result in `PolynomialWitness.lean`. |
| [`rankWitnessCollapse`](../Theoretical/Rank/RankComplexity.lean) | Appendix G | Supporting result in `RankComplexity.lean`. |
| [`adaptiveSATAllClaims`](../Theoretical/Machines/SAT/SATClaimScanTM.lean) | Supporting | Supporting result in `SATClaimScanTM.lean`. |
| [`adaptiveSATRefutationIndex`](../Theoretical/Machines/SAT/SATRefuteLocateTM.lean) | Supporting | Supporting result in `SATRefuteLocateTM.lean`. |
| [`adaptiveSATRefutation`](../Theoretical/Machines/SAT/SATRefuteTM.lean) | Supporting | Supporting result in `SATRefuteTM.lean`. |
| [`adaptiveSATMajorityMachine`](../Theoretical/Machines/SAT/SATReportTM.lean) | Supporting | Supporting result in `SATReportTM.lean`. |
| [`adaptiveSATSelectedMatrix`](../Theoretical/Hierarchy/Advice/AdaptiveSATMatrixTM.lean) | Appendix E | Supporting result in `AdaptiveSATMatrixTM.lean`. |
| [`adaptiveSATSingleInputMatrix`](../Theoretical/Machines/SAT/SATMatrixCopyTM.lean) | Supporting | Supporting result in `SATMatrixCopyTM.lean`. |
| [`adaptiveSATSelectTables`](../Theoretical/Machines/SAT/SATSelectBundleTM.lean) | Supporting | Supporting result in `SATSelectBundleTM.lean`. |
| [`adaptiveSATTableMatrix`](../Theoretical/Machines/SAT/SATTableMatrixTM.lean) | Supporting | Supporting result in `SATTableMatrixTM.lean`. |
| [`adaptiveSATRawBlockMatrix`](../Theoretical/Machines/SAT/SATBlockMatrixTM.lean) | Supporting | Supporting result in `SATBlockMatrixTM.lean`. |
| [`adaptiveSATRawBlockValue`](../Theoretical/Machines/SAT/SATBlockDecision.lean) | Supporting | Supporting result in `SATBlockDecision.lean`. |
| [`adaptiveSATDualMachines`](../Theoretical/Machines/SAT/SATBlockDecision.lean) | Supporting | Supporting result in `SATBlockDecision.lean`. |
| [`unaryPolynomialSchedule`](../Theoretical/Machines/Core/UnaryScheduleTM.lean) | Supporting | Supporting result in `UnaryScheduleTM.lean`. |
| [`adaptiveSATUniformValue`](../Theoretical/Machines/SAT/SATUniformMatrixTM.lean) | Supporting | Supporting result in `SATUniformMatrixTM.lean`. |
| [`adaptiveSATUniformDual`](../Theoretical/Machines/SAT/SATUniformMatrixTM.lean) | Supporting | Supporting result in `SATUniformMatrixTM.lean`. |
| [`adaptiveSATThreeBlockContainment`](../Theoretical/Hierarchy/Advice/ThreeBlockTime.lean) | Appendix E | Supporting result in `ThreeBlockTime.lean`. |
| [`adaptiveOraclePaddedReplay`](../Theoretical/Machines/BitOracle/BitOracleReplay.lean) | Supporting | Supporting result in `BitOracleReplay.lean`. |
| [`adaptiveOracleReplayMachine`](../Theoretical/Machines/BitOracle/BitOracleReplayTM.lean) | Supporting | Supporting result in `BitOracleReplayTM.lean`. |
| [`rawSATBatchInAdaptive`](../Theoretical/Machines/BitOracle/BitOracleReplay.lean) | Supporting | Supporting result in `BitOracleReplay.lean`. |
| [`adaptiveOracleCompilation`](../Theoretical/Hierarchy/Advice/AdaptiveSATContainment.lean) | Appendix E | Supporting result in `AdaptiveSATContainment.lean`. |
| [`adaptiveOracleThreeBlockContainment`](../Theoretical/Hierarchy/Advice/AdaptiveSATContainment.lean) | Appendix E | Supporting result in `AdaptiveSATContainment.lean`. |
| [`batchOracleThreeBlockContainment`](../Theoretical/Hierarchy/Advice/AdaptiveSATContainment.lean) | Appendix E | Supporting result in `AdaptiveSATContainment.lean`. |
| [`adaptiveRepeatClock`](../Theoretical/Machines/BitOracle/BitOracleRepeat.lean) | Supporting | Supporting result in `BitOracleRepeat.lean`. |
| [`adaptiveSATAmplify`](../Theoretical/Machines/BitOracle/BitOracleAmplification.lean) | Supporting | Supporting result in `BitOracleAmplification.lean`. |
| [`adaptiveSATArbitraryError`](../Theoretical/Machines/BitOracle/BitOracleAmplification.lean) | Supporting | Supporting result in `BitOracleAmplification.lean`. |
| [`adaptiveSATThreeVotes`](../Theoretical/Machines/BitOracle/BitOracleThreeVotes.lean) | Supporting | Supporting result in `BitOracleThreeVotes.lean`. |
| [`adaptiveSATRestoreThird`](../Theoretical/Machines/BitOracle/BitOracleThreeVotes.lean) | Supporting | Supporting result in `BitOracleThreeVotes.lean`. |
| [`randomQueryClock`](../Theoretical/Hierarchy/Advice/RandomQuery.lean) | Appendix E | Supporting result in `RandomQuery.lean`. |
| [`randomQueryJointBound`](../Theoretical/Hierarchy/Advice/RandomQueryError.lean) | Appendix E | Supporting result in `RandomQueryError.lean`. |
| [`randomQueryClosed`](../Theoretical/Hierarchy/Advice/RandomQueryClosure.lean) | Appendix E | Supporting result in `RandomQueryClosure.lean`. |
| [`randomQueryThreeBlock`](../Theoretical/Hierarchy/Advice/RandomQueryClosure.lean) | Appendix E | Supporting result in `RandomQueryClosure.lean`. |
| [`adaptiveRepeatTranscript`](../Theoretical/Machines/BitOracle/BitOracleRepeat.lean) | Supporting | Supporting result in `BitOracleRepeat.lean`. |
| [`uniformBatchAmplification`](../Theoretical/Machines/BitOracle/BitOracleBatchAmplification.lean) | Supporting | Supporting result in `BitOracleBatchAmplification.lean`. |
| [`uniformBatchThreeVotes`](../Theoretical/Machines/BitOracle/BitOracleBatchAmplification.lean) | Supporting | Supporting result in `BitOracleBatchAmplification.lean`. |
| [`shortInputTable`](../Theoretical/Machines/BitOracle/BitOracleFinite.lean) | Supporting | Supporting result in `BitOracleFinite.lean`. |
| [`eventualAdaptiveSAT`](../Theoretical/Machines/BitOracle/BitOracleFinite.lean) | Supporting | Supporting result in `BitOracleFinite.lean`. |
| [`eventualBatchSAT`](../Theoretical/Machines/BitOracle/BitOracleFinite.lean) | Supporting | Supporting result in `BitOracleFinite.lean`. |
| [`randomQueryBatchClosed`](../Theoretical/Hierarchy/Advice/RandomQueryBatch.lean) | Appendix E | Supporting result in `RandomQueryBatch.lean`. |
| [`randomQueryEventualBatch`](../Theoretical/Hierarchy/Advice/RandomQueryBatch.lean) | Appendix E | Supporting result in `RandomQueryBatch.lean`. |
| [`randomQueryEventualAdaptive`](../Theoretical/Machines/BitOracle/BitOracleFinite.lean) | Supporting | Supporting result in `BitOracleFinite.lean`. |
| [`countTranscriptDecode`](../Theoretical/Machines/BitOracle/BitOracleCount.lean) | Supporting | Supporting result in `BitOracleCount.lean`. |
| [`exactCountParity`](../Theoretical/Machines/BitOracle/BitOracleCount.lean) | Supporting | Supporting result in `BitOracleCount.lean`. |
| [`countLowBitClock`](../Theoretical/Machines/BitOracle/BitOracleCountLowBit.lean) | Supporting | Supporting result in `BitOracleCountLowBit.lean`. |
| [`eventualCountParity`](../Theoretical/Machines/BitOracle/BitOracleCount.lean) | Supporting | Supporting result in `BitOracleCount.lean`. |
| [`parityReductionContainment`](../Theoretical/Machines/BitOracle/BitOracleCount.lean) | Supporting | Supporting result in `BitOracleCount.lean`. |
| [`todaVoteNetwork`](../Theoretical/Hierarchy/Toda/TodaScan.lean) | Appendix E | Supporting result in `TodaScan.lean`. |
| [`todaHashNetwork`](../Theoretical/Hierarchy/Toda/TodaScan.lean) | Appendix E | Supporting result in `TodaScan.lean`. |
| [`todaMatrixNetwork`](../Theoretical/Hierarchy/Toda/TodaPrefixNetwork.lean) | Appendix E | Supporting result in `TodaPrefixNetwork.lean`. |
| [`todaPrefixCircuitCount`](../Theoretical/Hierarchy/Toda/TodaPrefixQuery.lean) | Appendix E | Supporting result in `TodaPrefixQuery.lean`. |
| [`todaPrefixQueryExact`](../Theoretical/Hierarchy/Toda/TodaPrefixQuery.lean) | Appendix E | Supporting result in `TodaPrefixQuery.lean`. |
| [`todaPrefixQueryError`](../Theoretical/Hierarchy/Toda/TodaPrefixQuery.lean) | Appendix E | Supporting result in `TodaPrefixQuery.lean`. |
| [`todaPrefixQueryResources`](../Theoretical/Hierarchy/Toda/TodaPrefixQueryResources.lean) | Appendix E | Supporting result in `TodaPrefixQueryResources.lean`. |
| [`todaWordRoundtrip`](../Theoretical/Hierarchy/Toda/TodaWord.lean) | Appendix E | Supporting result in `TodaWord.lean`. |
| [`todaWordCanonical`](../Theoretical/Hierarchy/Toda/TodaWord.lean) | Appendix E | Supporting result in `TodaWord.lean`. |
| [`todaWordTape`](../Theoretical/Hierarchy/Toda/TodaWord.lean) | Appendix E | Supporting result in `TodaWord.lean`. |
| [`todaWordQueryValid`](../Theoretical/Hierarchy/Toda/TodaWord.lean) | Appendix E | Supporting result in `TodaWord.lean`. |
| [`todaMalformedWord`](../Theoretical/Hierarchy/Toda/TodaWord.lean) | Appendix E | Supporting result in `TodaWord.lean`. |
| [`todaWordLength`](../Theoretical/Hierarchy/Toda/TodaWord.lean) | Appendix E | Supporting result in `TodaWord.lean`. |
| [`todaWordError`](../Theoretical/Hierarchy/Toda/TodaWord.lean) | Appendix E | Supporting result in `TodaWord.lean`. |
| [`todaCircuitWordTruth`](../Theoretical/Hierarchy/Toda/TodaCircuitWord.lean) | Appendix E | Supporting result in `TodaCircuitWord.lean`. |
| [`todaCircuitWordLength`](../Theoretical/Hierarchy/Toda/TodaCircuitWord.lean) | Appendix E | Supporting result in `TodaCircuitWord.lean`. |
| [`todaClockOutput`](../Theoretical/Hierarchy/Toda/TodaClock.lean) | Appendix E | Supporting result in `TodaClock.lean`. |
| [`todaClockSize`](../Theoretical/Hierarchy/Toda/TodaClock.lean) | Appendix E | Supporting result in `TodaClock.lean`. |
| [`todaHierarchyWord`](../Theoretical/Hierarchy/Toda/TodaHierarchy.lean) | Appendix E | Supporting result in `TodaHierarchy.lean`. |
| [`todaHierarchyQuery`](../Theoretical/Hierarchy/Toda/TodaHierarchy.lean) | Appendix E | Supporting result in `TodaHierarchy.lean`. |
| [`todaWitnessFormulaCount`](../Theoretical/Hierarchy/Toda/TodaWitness.lean) | Appendix E | Supporting result in `TodaWitness.lean`. |
| [`todaWitnessSAT`](../Theoretical/Hierarchy/Toda/TodaWitness.lean) | Appendix E | Supporting result in `TodaWitness.lean`. |
| [`todaWitnessLengths`](../Theoretical/Hierarchy/Toda/TodaWitness.lean) | Appendix E | Supporting result in `TodaWitness.lean`. |
| [`todaNPInHierarchy`](../Theoretical/Hierarchy/Toda/TodaWitness.lean) | Appendix E | Supporting result in `TodaWitness.lean`. |
| [`todaSharpPCount`](../Theoretical/Hierarchy/Toda/TodaWitness.lean) | Appendix E | Supporting result in `TodaWitness.lean`. |
| [`indexedGeneratorClock`](../Theoretical/Machines/Core/IndexedGenerator.lean) | Supporting | Supporting result in `IndexedGenerator.lean`. |
| [`indexedGeneratorOutputs`](../Theoretical/Machines/Core/IndexedGenerator.lean) | Supporting | Supporting result in `IndexedGenerator.lean`. |
| [`finiteStreamClock`](../Theoretical/Machines/BitOracle/BitStream.lean) | Supporting | Supporting result in `BitStream.lean`. |
| [`generatorGather`](../Theoretical/Machines/BitOracle/BitEmit.lean) | Supporting | Supporting result in `BitEmit.lean`. |
| [`generatorAppend`](../Theoretical/Machines/BitOracle/BitEmit.lean) | Supporting | Supporting result in `BitEmit.lean`. |
| [`generatorPolynomialHeader`](../Theoretical/Machines/BitOracle/BitEmit.lean) | Supporting | Supporting result in `BitEmit.lean`. |
| [`generatorBranch`](../Theoretical/Machines/BitOracle/BitEmit.lean) | Supporting | Supporting result in `BitEmit.lean`. |
| [`generatorIndexedBlocks`](../Theoretical/Machines/Core/TraceGenerator.lean) | Supporting | Supporting result in `TraceGenerator.lean`. |
| [`gateTraceGenerators`](../Theoretical/Machines/Core/TraceGenerator.lean) | Supporting | Supporting result in `TraceGenerator.lean`. |
| [`timedOutputPolynomial`](../Theoretical/Hierarchy/Toda/TodaOutputPort.lean) | Appendix E | Supporting result in `TodaOutputPort.lean`. |
| [`timedTraceGenerators`](../Theoretical/Hierarchy/Toda/TodaTraceGenerator.lean) | Appendix E | Supporting result in `TodaTraceGenerator.lean`. |
| [`indexedWitnessQueries`](../Theoretical/Hierarchy/Toda/TodaTraceGenerator.lean) | Appendix E | Supporting result in `TodaTraceGenerator.lean`. |
| [`bitSkipClock`](../Theoretical/Machines/BitOracle/BitSkip.lean) | Supporting | Supporting result in `BitSkip.lean`. |
| [`generatorVariableLoop`](../Theoretical/Machines/BitOracle/BitWriterLoop.lean) | Supporting | Supporting result in `BitWriterLoop.lean`. |
| [`generatorLayerSlot`](../Theoretical/Machines/BitOracle/BitWriterLoop.lean) | Supporting | Supporting result in `BitWriterLoop.lean`. |
| [`writerTransition`](../Theoretical/Machines/Core/TransitionWriter.lean) | Supporting | Supporting result in `TransitionWriter.lean`. |
| [`timedGateWriter`](../Theoretical/Hierarchy/Toda/TodaGateWriter.lean) | Appendix E | Supporting result in `TodaGateWriter.lean`. |
| [`timedWitnessGenerators`](../Theoretical/Hierarchy/Toda/TodaGateWriter.lean) | Appendix E | Supporting result in `TodaGateWriter.lean`. |
| [`timedWitnessReductions`](../Theoretical/Hierarchy/Toda/TodaGateWriter.lean) | Appendix E | Supporting result in `TodaGateWriter.lean`. |
| [`timedNPToSAT`](../Theoretical/Hierarchy/Toda/TodaGateWriter.lean) | Appendix E | Supporting result in `TodaGateWriter.lean`. |
| [`timedSharpPToCount`](../Theoretical/Hierarchy/Toda/TodaGateWriter.lean) | Appendix E | Supporting result in `TodaGateWriter.lean`. |
| [`timedQuantifierWord`](../Theoretical/Hierarchy/Toda/TodaWordWriter.lean) | Appendix E | Supporting result in `TodaWordWriter.lean`. |
| [`timedPHToQuantifiedFormula`](../Theoretical/Hierarchy/Toda/TodaWordWriter.lean) | Appendix E | Supporting result in `TodaWordWriter.lean`. |
| [`timedNPSATAnswers`](../Theoretical/Hierarchy/Toda/TodaNPOracle.lean) | Appendix E | Supporting result in `TodaNPOracle.lean`. |
| [`timedNPOracleReplacement`](../Theoretical/Hierarchy/Toda/TodaNPOracle.lean) | Appendix E | Supporting result in `TodaNPOracle.lean`. |
| [`timedNPOraclePerTape`](../Theoretical/Hierarchy/Toda/TodaNPOracle.lean) | Appendix E | Supporting result in `TodaNPOracle.lean`. |
| [`timedBPPNPToSAT`](../Theoretical/Hierarchy/Toda/TodaNPOracle.lean) | Appendix E | Supporting result in `TodaNPOracle.lean`. |
| [`timedBPPNPThreeBlocks`](../Theoretical/Hierarchy/Toda/TodaNPOracle.lean) | Appendix E | Supporting result in `TodaNPOracle.lean`. |
| [`timedPrefixBits`](../Theoretical/Machines/BitOracle/BitWriterIndex.lean) | Supporting | Supporting result in `BitWriterIndex.lean`. |
| [`timedLeadingOnes`](../Theoretical/Machines/BitOracle/BitWriterIndex.lean) | Supporting | Supporting result in `BitWriterIndex.lean`. |
| [`todaAddressCode`](../Theoretical/Hierarchy/Toda/TodaEmit.lean) | Appendix E | Supporting result in `TodaEmit.lean`. |
| [`todaAddressRename`](../Theoretical/Hierarchy/Toda/TodaEmit.lean) | Appendix E | Supporting result in `TodaEmit.lean`. |
| [`todaRewireSuffix`](../Theoretical/Hierarchy/Toda/TodaRewire.lean) | Appendix E | Supporting result in `TodaRewire.lean`. |
| [`timedRewire`](../Theoretical/Hierarchy/Toda/TodaRewire.lean) | Appendix E | Supporting result in `TodaRewire.lean`. |
| [`timedPackedCoinWidth`](../Theoretical/Hierarchy/Toda/TodaEmitCoins.lean) | Appendix E | Supporting result in `TodaEmitCoins.lean`. |
| [`timedPrefixWidths`](../Theoretical/Hierarchy/Toda/TodaEmitShape.lean) | Appendix E | Supporting result in `TodaEmitShape.lean`. |
| [`timedMatrixRewire`](../Theoretical/Hierarchy/Toda/TodaEmitQuery.lean) | Appendix E | Supporting result in `TodaEmitQuery.lean`. |
| [`timedParityPrefix`](../Theoretical/Hierarchy/Toda/TodaEmitQuery.lean) | Appendix E | Supporting result in `TodaEmitQuery.lean`. |
| [`timedPHQueryGenerator`](../Theoretical/Hierarchy/Toda/TodaUniform.lean) | Appendix E | Supporting result in `TodaUniform.lean`. |
| [`timedPHRandomParity`](../Theoretical/Hierarchy/Toda/TodaUniform.lean) | Appendix E | Supporting result in `TodaUniform.lean`. |
| [`timedPHSimulation`](../Theoretical/Hierarchy/Toda/TodaUniform.lean) | Appendix E | Supporting result in `TodaUniform.lean`. |
| [`timedFiniteAlphabet`](../Theoretical/Hierarchy/Toda/TodaFiniteControl.lean) | Appendix E | Supporting result in `TodaFiniteControl.lean`. |
| [`timedPortGenerator`](../Theoretical/Hierarchy/Toda/TodaPortWriter.lean) | Appendix E | Supporting result in `TodaPortWriter.lean`. |
| [`timedFourPortCompiler`](../Theoretical/Hierarchy/Toda/TodaPortCompose.lean) | Appendix E | Supporting result in `TodaPortCompose.lean`. |
| [`timedAllAssignments`](../Theoretical/Hierarchy/Toda/TodaThreeBlocks.lean) | Appendix E | Supporting result in `TodaThreeBlocks.lean`. |
| [`timedThreeBlocksInPH`](../Theoretical/Hierarchy/Toda/TodaThreeBlocks.lean) | Appendix E | Supporting result in `TodaThreeBlocks.lean`. |
| [`timedAdaptiveSATInPH`](../Theoretical/Hierarchy/Toda/TodaCollapse.lean) | Appendix E | Supporting result in `TodaCollapse.lean`. |
| [`timedSATPortEvaluator`](../Theoretical/Hierarchy/Toda/TodaSATPorts.lean) | Appendix E | Supporting result in `TodaSATPorts.lean`. |
| [`timedSATInNP`](../Theoretical/Hierarchy/Toda/TodaSATPorts.lean) | Appendix E | Supporting result in `TodaSATPorts.lean`. |
| [`timedBPPNPIffSAT`](../Theoretical/Hierarchy/Toda/TodaH1.lean) | Appendix E | Supporting result in `TodaH1.lean`. |
| [`timedBPPNPUpper`](../Theoretical/Hierarchy/Toda/TodaH1.lean) | Appendix E | Supporting result in `TodaH1.lean`. |
| [`timedEventualNPIffSAT`](../Theoretical/Hierarchy/Toda/TodaH1.lean) | Appendix E | Supporting result in `TodaH1.lean`. |
| [`timedEventualCountIffSAT`](../Theoretical/Hierarchy/Toda/TodaH1.lean) | Appendix E | Supporting result in `TodaH1.lean`. |
| [`h1SATCollapse`](../Theoretical/Hierarchy/Toda/TodaH1.lean) | Appendix E | Supporting result in `TodaH1.lean`. |
| [`h1ParityCollapse`](../Theoretical/Hierarchy/Toda/TodaH1.lean) | Appendix E | Supporting result in `TodaH1.lean`. |
| [`h1EventualCollapse`](../Theoretical/Hierarchy/Toda/TodaH1.lean) | Appendix E | Supporting result in `TodaH1.lean`. |
| [`timedOneTranslatedCall`](../Theoretical/Machines/Core/GeneratedBitQuery.lean) | Supporting | Supporting result in `GeneratedBitQuery.lean`. |
| [`timedBatchTraceSubstitution`](../Theoretical/Machines/BitOracle/BitBatchSubstitution.lean) | Supporting | Supporting result in `BitBatchSubstitution.lean`. |
| [`timedBatchCompiler`](../Theoretical/Hierarchy/Toda/TodaBatch.lean) | Appendix E | Supporting result in `TodaBatch.lean`. |
| [`timedBatchNPIffSAT`](../Theoretical/Hierarchy/Toda/TodaBatch.lean) | Appendix E | Supporting result in `TodaBatch.lean`. |
| [`timedBatchInAdaptive`](../Theoretical/Hierarchy/Toda/TodaBatch.lean) | Appendix E | Supporting result in `TodaBatch.lean`. |
| [`h2BatchEqualities`](../Theoretical/Hierarchy/Toda/TodaBatch.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2EventualBatchEqualities`](../Theoretical/Hierarchy/Toda/TodaBatch.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`timedBatchOutputAgrees`](../Theoretical/Hierarchy/Toda/TodaPaddedBatch.lean) | Appendix E | Supporting result in `TodaPaddedBatch.lean`. |
| [`timedBatchLimits`](../Theoretical/Hierarchy/Toda/TodaPaddedBatch.lean) | Appendix E | Supporting result in `TodaPaddedBatch.lean`. |
| [`timedPaddedResponse`](../Theoretical/Hierarchy/Toda/TodaPaddedBatch.lean) | Appendix E | Supporting result in `TodaPaddedBatch.lean`. |
| [`h2SelectedAdvice`](../Theoretical/Hierarchy/Toda/TodaBatchAdvice.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2FieldEncodings`](../Theoretical/Hierarchy/Toda/TodaAdviceCheck.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2AdviceSize`](../Theoretical/Hierarchy/Toda/TodaAdviceCheck.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2WitnessSize`](../Theoretical/Hierarchy/Toda/TodaAdviceCheck.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2JointAdvice`](../Theoretical/Hierarchy/Toda/TodaAdviceCheck.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2FixedChecker`](../Theoretical/Hierarchy/Toda/TodaAdviceCheck.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2GuardedQueryBound`](../Theoretical/Hierarchy/Toda/TodaTwoBlocks.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2FirstBlockSize`](../Theoretical/Hierarchy/Toda/TodaTwoBlocks.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2SecondBlockSize`](../Theoretical/Hierarchy/Toda/TodaTwoBlocks.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2FiniteTwoBlocks`](../Theoretical/Hierarchy/Toda/TodaTwoBlocks.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PolynomialQueryBounds`](../Theoretical/Hierarchy/Toda/TodaPolynomial.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PolynomialFieldBounds`](../Theoretical/Hierarchy/Toda/TodaPolynomial.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PolynomialBatchPositions`](../Theoretical/Hierarchy/Toda/TodaPolynomial.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PolynomialTables`](../Theoretical/Hierarchy/Toda/TodaPolynomial.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PolynomialBlocks`](../Theoretical/Hierarchy/Toda/TodaPolynomial.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2DecodeBoundedWord`](../Theoretical/Hierarchy/Toda/TodaDecode.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2DecodeTables`](../Theoretical/Hierarchy/Toda/TodaDecode.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2DecodeBlocks`](../Theoretical/Hierarchy/Toda/TodaDecode.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2BitBlocks`](../Theoretical/Hierarchy/Toda/TodaBooleanBlocks.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2RawReduction`](../Theoretical/Hierarchy/Toda/TodaSource.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2SimultaneousPHSeeds`](../Theoretical/Hierarchy/Toda/TodaSource.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PHDirectTest`](../Theoretical/Hierarchy/Toda/TodaPHCertificates.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PHCheckedTest`](../Theoretical/Hierarchy/Toda/TodaPHCertificates.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PHCertificates`](../Theoretical/Hierarchy/Toda/TodaPHCertificates.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PrefixRequest`](../Theoretical/Hierarchy/Advice/PrefixSearch.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PrefixQuerySizes`](../Theoretical/Hierarchy/Advice/PrefixSearch.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PrefixExact`](../Theoretical/Hierarchy/Advice/PrefixSearch.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PrefixSafety`](../Theoretical/Hierarchy/Advice/PrefixSearch.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PrefixFailure`](../Theoretical/Hierarchy/Advice/PrefixSearch.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PrefixAmplification`](../Theoretical/Hierarchy/Advice/PrefixTester.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PrefixResources`](../Theoretical/Hierarchy/Advice/PrefixTester.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PrefixTester`](../Theoretical/Hierarchy/Advice/PrefixTester.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2RetryFailure`](../Theoretical/Hierarchy/Advice/PrefixRetry.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2RetryExpectation`](../Theoretical/Hierarchy/Advice/PrefixRetry.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PrefixRestart`](../Theoretical/Hierarchy/Advice/PrefixRetry.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ZeroErrorCutoff`](../Theoretical/Hierarchy/Advice/PrefixRetry.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`timedSATSequence`](../Theoretical/Machines/BitOracle/BitOracleSequence.lean) | Supporting | Supporting result in `BitOracleSequence.lean`. |
| [`h2TimedCertificateSearch`](../Theoretical/Hierarchy/Advice/PrefixFinder.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ExactCertificateVerdict`](../Theoretical/Hierarchy/Advice/PrefixZeroError.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2VerifiedCandidate`](../Theoretical/Hierarchy/Advice/PrefixZeroError.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2BatchRestart`](../Theoretical/Hierarchy/Advice/PrefixZeroError.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2RestartMachine`](../Theoretical/Hierarchy/Advice/PrefixZeroError.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2RestartBounded`](../Theoretical/Hierarchy/Advice/PrefixZeroError.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2RestartPH`](../Theoretical/Hierarchy/Advice/PrefixZeroError.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2RestartUnderCertificates`](../Theoretical/Hierarchy/Advice/PrefixZeroError.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`timedPHExists`](../Theoretical/Hierarchy/Toda/TodaProjection.lean) | Appendix E | Supporting result in `TodaProjection.lean`. |
| [`timedPHForall`](../Theoretical/Hierarchy/Toda/TodaProjection.lean) | Appendix E | Supporting result in `TodaProjection.lean`. |
| [`timedPNPInPH`](../Theoretical/Hierarchy/Toda/TodaSecondLevel.lean) | Appendix E | Supporting result in `TodaSecondLevel.lean`. |
| [`timedPNPComplement`](../Theoretical/Hierarchy/Toda/TodaSecondLevel.lean) | Appendix E | Supporting result in `TodaSecondLevel.lean`. |
| [`timedSigmaTwoInPH`](../Theoretical/Hierarchy/Toda/TodaSecondLevel.lean) | Appendix E | Supporting result in `TodaSecondLevel.lean`. |
| [`timedPiTwoInPH`](../Theoretical/Hierarchy/Toda/TodaSecondLevel.lean) | Appendix E | Supporting result in `TodaSecondLevel.lean`. |
| [`timedBPPAnswerLanguage`](../Theoretical/Hierarchy/Toda/TodaAnswerLanguage.lean) | Appendix E | Supporting result in `TodaAnswerLanguage.lean`. |
| [`h2ExtensionSigmaTwo`](../Theoretical/Hierarchy/Advice/PrefixExtensionPH.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ExtensionPH`](../Theoretical/Hierarchy/Advice/PrefixExtensionPH.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2VerifiedSearch`](../Theoretical/Hierarchy/Toda/TodaRestartCollapse.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2AnswerCertificates`](../Theoretical/Hierarchy/Advice/PrefixSecondLevel.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2SecondLevelCertificates`](../Theoretical/Hierarchy/Toda/TodaRestartCollapse.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2RestartFromSecondLevel`](../Theoretical/Hierarchy/Toda/TodaRestartCollapse.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`timedBPPPreimage`](../Theoretical/Hierarchy/Advice/AdaptiveBitError.lean) | Appendix E | Supporting result in `AdaptiveBitError.lean`. |
| [`timedAdaptiveBPPClosure`](../Theoretical/Hierarchy/Advice/AdaptiveBitClosure.lean) | Appendix E | Supporting result in `AdaptiveBitClosure.lean`. |
| [`countDecodedDigit`](../Theoretical/Hierarchy/Advice/CountDigitOutput.lean) | Appendix E | Supporting result in `CountDigitOutput.lean`. |
| [`countSelectRun`](../Theoretical/Hierarchy/Advice/CountDigit.lean) | Appendix E | Supporting result in `CountDigit.lean`. |
| [`sharpBitQuery`](../Theoretical/Hierarchy/Toda/TodaSharpBitInput.lean) | Appendix E | Supporting result in `TodaSharpBitInput.lean`. |
| [`countDigitBPP`](../Theoretical/Hierarchy/Toda/TodaSharpBitSimulation.lean) | Appendix E | Supporting result in `TodaSharpBitSimulation.lean`. |
| [`sharpBitReduction`](../Theoretical/Hierarchy/Toda/TodaSharpBits.lean) | Appendix E | Supporting result in `TodaSharpBits.lean`. |
| [`sharpDigitBPP`](../Theoretical/Hierarchy/Toda/TodaSharpBits.lean) | Appendix E | Supporting result in `TodaSharpBits.lean`. |
| [`h1SharpBitsSimulation`](../Theoretical/Hierarchy/Toda/TodaSharpBits.lean) | Appendix E | Supporting result in `TodaSharpBits.lean`. |
| [`h1SharpBitsPH`](../Theoretical/Hierarchy/Toda/TodaSharpBits.lean) | Appendix E | Supporting result in `TodaSharpBits.lean`. |
| [`sharpWidthBound`](../Theoretical/Hierarchy/Toda/TodaSharpDigits.lean) | Appendix E | Supporting result in `TodaSharpDigits.lean`. |
| [`sharpReplyLength`](../Theoretical/Hierarchy/Toda/TodaSharpDigits.lean) | Appendix E | Supporting result in `TodaSharpDigits.lean`. |
| [`sharpStreamBPP`](../Theoretical/Hierarchy/Toda/TodaSharpStream.lean) | Appendix E | Supporting result in `TodaSharpStream.lean`. |
| [`sharpValueCompiler`](../Theoretical/Hierarchy/Advice/CountReplayTime.lean) | Appendix E | Supporting result in `CountReplayTime.lean`. |
| [`h1SharpValueSimulation`](../Theoretical/Hierarchy/Toda/TodaSharp.lean) | Appendix E | Supporting result in `TodaSharp.lean`. |
| [`h1SharpValuePH`](../Theoretical/Hierarchy/Toda/TodaSharp.lean) | Appendix E | Supporting result in `TodaSharp.lean`. |
| [`todaRawWitnessTest`](../Theoretical/Hierarchy/Toda/TodaRawWriter.lean) | Appendix E | Supporting result in `TodaRawWriter.lean`. |
| [`todaValidTrials`](../Theoretical/Hierarchy/Toda/TodaVoteCount.lean) | Appendix E | Supporting result in `TodaVoteCount.lean`. |
| [`todaSuccessTrials`](../Theoretical/Hierarchy/Toda/TodaVoteCount.lean) | Appendix E | Supporting result in `TodaVoteCount.lean`. |
| [`todaThresholdDivisible`](../Theoretical/Hierarchy/Toda/TodaVote.lean) | Appendix E | Supporting result in `TodaVote.lean`. |
| [`todaMajorityResidue`](../Theoretical/Hierarchy/Toda/TodaVoteCount.lean) | Appendix E | Supporting result in `TodaVoteCount.lean`. |
| [`todaRecoverOddFibers`](../Theoretical/Hierarchy/Toda/TodaVoteCount.lean) | Appendix E | Supporting result in `TodaVoteCount.lean`. |
| [`todaPaddedWitnessCount`](../Theoretical/Hierarchy/Toda/TodaVotePad.lean) | Appendix E | Supporting result in `TodaVotePad.lean`. |
| [`todaSharpOfTests`](../Theoretical/Hierarchy/Toda/TodaVoteSharp.lean) | Appendix E | Supporting result in `TodaVoteSharp.lean`. |
| [`todaReadMajority`](../Theoretical/Hierarchy/Toda/TodaVoteRead.lean) | Appendix E | Supporting result in `TodaVoteRead.lean`. |
| [`todaRandomParityToCount`](../Theoretical/Hierarchy/Toda/TodaVoteRead.lean) | Appendix E | Supporting result in `TodaVoteRead.lean`. |
| [`todaOneCountingQuery`](../Theoretical/Hierarchy/Toda/TodaSharpEquality.lean) | Appendix E | Supporting result in `TodaSharpEquality.lean`. |
| [`todaPHCounting`](../Theoretical/Hierarchy/Toda/TodaSharpEquality.lean) | Appendix E | Supporting result in `TodaSharpEquality.lean`. |
| [`h1CountingEquality`](../Theoretical/Hierarchy/Toda/TodaSharpEquality.lean) | Appendix E | Supporting result in `TodaSharpEquality.lean`. |
| [`h1ExactCollapse`](../Theoretical/Hierarchy/Toda/TodaSharpEquality.lean) | Appendix E | Supporting result in `TodaSharpEquality.lean`. |
| [`npInPNP`](../Theoretical/Hierarchy/Toda/TodaUniformTwo.lean) | Appendix E | Supporting result in `TodaUniformTwo.lean`. |
| [`npFromUniformTests`](../Theoretical/Hierarchy/Toda/TodaUniformTwo.lean) | Appendix E | Supporting result in `TodaUniformTwo.lean`. |
| [`sigmaTwoFromGenerator`](../Theoretical/Hierarchy/Toda/TodaUniformTwo.lean) | Appendix E | Supporting result in `TodaUniformTwo.lean`. |
| [`sigmaTwoFromUniformTests`](../Theoretical/Hierarchy/Toda/TodaUniformTwo.lean) | Appendix E | Supporting result in `TodaUniformTwo.lean`. |
| [`polynomialWitnessesIffNP`](../Theoretical/Witness/WitnessFromNP.lean) | Supporting | Supporting result in `WitnessFromNP.lean`. |
| [`npPreimage`](../Theoretical/Witness/WitnessFromNP.lean) | Supporting | Supporting result in `WitnessFromNP.lean`. |
| [`coNPInNEXP`](../Theoretical/Rank/RankCoNP.lean) | Appendix G | Supporting result in `RankCoNP.lean`. |
| [`npBranchingMachine`](../Theoretical/Rank/RankBranchCompile.lean) | Appendix G | Supporting result in `RankBranchCompile.lean`. |
| [`exponentialDominatesPolynomial`](../Theoretical/Rank/RankDominates.lean) | Appendix G | Supporting result in `RankDominates.lean`. |
| [`diagonalUniformTiling`](../Theoretical/Rank/RankUniversal.lean) | Appendix G | Supporting result in `RankUniversal.lean`. |
| [`diagonalSelfInput`](../Theoretical/Rank/RankUniversal.lean) | Appendix G | Supporting result in `RankUniversal.lean`. |
| [`npEventualClock`](../Theoretical/Rank/RankHierarchy.lean) | Appendix G | Supporting result in `RankHierarchy.lean`. |
| [`diagonalOppositeNotNP`](../Theoretical/Rank/RankHierarchy.lean) | Appendix G | Supporting result in `RankHierarchy.lean`. |
| [`diagonalUniversalGlobal`](../Theoretical/Rank/RankHierarchy.lean) | Appendix G | Supporting result in `RankHierarchy.lean`. |
| [`npStrictNEXP`](../Theoretical/Rank/RankHierarchy.lean) | Appendix G | Supporting result in `RankHierarchy.lean`. |
| [`nexpHardNotNP`](../Theoretical/Rank/RankHierarchy.lean) | Appendix G | Supporting result in `RankHierarchy.lean`. |
| [`nexpHardNoShortWitnesses`](../Theoretical/Rank/RankHierarchy.lean) | Appendix G | Supporting result in `RankHierarchy.lean`. |
| [`t4NoPolynomialWitnesses`](../Theoretical/Rank/RankHierarchy.lean) | Appendix G | Supporting result in `RankHierarchy.lean`. |
| [`q4RunLocal`](../Theoretical/Witness/RelativeDirect.lean) | D.5 | Supporting result in `RelativeDirect.lean`. |
| [`q4Compile`](../Theoretical/Witness/RelativeCompiler.lean) | D.5 | Supporting result in `RelativeCompiler.lean`. |
| [`q4Fresh`](../Theoretical/Witness/RelativeCapacity.lean) | D.5 | Supporting result in `RelativeCapacity.lean`. |
| [`q4FreshFailure`](../Theoretical/Witness/RelativeTrial.lean) | D.5 | Supporting result in `RelativeTrial.lean`. |
| [`q4Diagonal`](../Theoretical/Witness/RelativeTrial.lean) | D.5 | Supporting result in `RelativeTrial.lean`. |
| [`q4Enumeration`](../Theoretical/Witness/RelativeEnumeration.lean) | D.5 | Supporting result in `RelativeEnumeration.lean`. |
| [`q4InfinitelyManyFailures`](../Theoretical/Witness/RelativeEnumeration.lean) | D.5 | Supporting result in `RelativeEnumeration.lean`. |
| [`q4OutsideBatch`](../Theoretical/Witness/RelativeEnumeration.lean) | D.5 | Supporting result in `RelativeEnumeration.lean`. |
| [`q4Threshold`](../Theoretical/Witness/RelativeMark.lean) | D.5 | Supporting result in `RelativeMark.lean`. |
| [`q4Search`](../Theoretical/Witness/RelativeSeparation.lean) | D.5 | Supporting result in `RelativeSeparation.lean`. |
| [`q4Adaptive`](../Theoretical/Witness/RelativeSeparation.lean) | D.5 | Supporting result in `RelativeSeparation.lean`. |
| [`q4Separation`](../Theoretical/Witness/RelativeSeparation.lean) | D.5 | Supporting result in `RelativeSeparation.lean`. |
| [`m7VerifierClock`](../Theoretical/Witness/RelativeCoherent.lean) | Supporting | Supporting result in `RelativeCoherent.lean`. |
| [`m7BasisQuery`](../Theoretical/Witness/RelativeCoherent.lean) | Supporting | Supporting result in `RelativeCoherent.lean`. |
| [`m7GenerationTicks`](../Theoretical/Witness/RelativePolynomial.lean) | Supporting | Supporting result in `RelativePolynomial.lean`. |
| [`m7GateResources`](../Theoretical/Witness/RelativeGateBounds.lean) | Supporting | Supporting result in `RelativeGateBounds.lean`. |
| [`m7StageBounds`](../Theoretical/Witness/RelativeGateBounds.lean) | Supporting | Supporting result in `RelativeGateBounds.lean`. |
| [`m7PolynomialClock`](../Theoretical/Witness/RelativePolynomial.lean) | Supporting | Supporting result in `RelativePolynomial.lean`. |
| [`m7ReplacementLoss`](../Theoretical/Witness/RelativeCharge.lean) | Supporting | Supporting result in `RelativeCharge.lean`. |
| [`m7AdversaryCost`](../Theoretical/Witness/RelativeCharge.lean) | Supporting | Supporting result in `RelativeCharge.lean`. |
| [`m7Enumerable`](../Theoretical/Witness/RelativeM7.lean) | Supporting | Supporting result in `RelativeM7.lean`. |
| [`m7SingleFew`](../Theoretical/Witness/RelativeM7.lean) | Supporting | Supporting result in `RelativeM7.lean`. |
| [`m7UniformFailures`](../Theoretical/Witness/RelativeM7.lean) | Supporting | Supporting result in `RelativeM7.lean`. |
| [`m7UniformSeparation`](../Theoretical/Witness/RelativeM7.lean) | Supporting | Supporting result in `RelativeM7.lean`. |
| [`h2CeilingLog`](../Theoretical/Machines/BitOracle/BitPowers.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2BoundedPower`](../Theoretical/Machines/BitOracle/BitPowers.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2WriteDigits`](../Theoretical/Machines/BitOracle/BitDigits.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2CoefficientOrder`](../Theoretical/Hierarchy/Field/ResidueUniformOrder.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2FactorTest`](../Theoretical/Hierarchy/Field/ResidueUniformFactor.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2SelectModulus`](../Theoretical/Hierarchy/Field/ResidueUniformFactor.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2FieldParameters`](../Theoretical/Hierarchy/Field/ResidueUniformField.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ConstructField`](../Theoretical/Hierarchy/Field/ResidueUniformField.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ResidueAdd`](../Theoretical/Hierarchy/Field/ResidueUniformBit.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ResidueSubtract`](../Theoretical/Hierarchy/Field/ResidueUniformInverse.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ResidueEqual`](../Theoretical/Hierarchy/Field/ResidueUniformInverse.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ResidueMultiply`](../Theoretical/Hierarchy/Field/ResidueUniformMultiply.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ResidueInverse`](../Theoretical/Hierarchy/Field/ResidueUniformInverse.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ClockedIteration`](../Theoretical/Machines/BitOracle/BitWriterIterate.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ClockedFoldRight`](../Theoretical/Machines/BitOracle/BitWriterFold.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ResidueSum`](../Theoretical/Hierarchy/Field/ResidueUniformInterpolation.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ResidueProduct`](../Theoretical/Hierarchy/Field/ResidueUniformInterpolation.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ResidueInterpolation`](../Theoretical/Hierarchy/Field/ResidueUniformInterpolation.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2SelectedModulus`](../Theoretical/Hierarchy/Field/ResidueUniformAffine.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2SelectedNodes`](../Theoretical/Hierarchy/Field/ResidueUniformAffine.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2AffinePoint`](../Theoretical/Hierarchy/Field/ResidueUniformAffine.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2AffineOutput`](../Theoretical/Hierarchy/Field/ResidueUniformAffine.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2LocalValueCode`](../Theoretical/Hierarchy/Field/ResidueUniformLocal.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ConstraintDegree`](../Theoretical/Hierarchy/Field/ResidueUniformConstraint.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2RawQueryWriter`](../Theoretical/Hierarchy/Field/ResidueUniformQuery.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityAffineQueries`](../Theoretical/Hierarchy/Field/ResidueUniformLine.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ClockedState`](../Theoretical/Machines/BitOracle/BitWriterState.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2UniformConstraints`](../Theoretical/Hierarchy/Advice/UniformLowerConstraints.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityConstraintTable`](../Theoretical/Hierarchy/Advice/UniformParityConstraints.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2AffineTimed`](../Theoretical/Hierarchy/Advice/UniformParityLine.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2AffinePackedCorrect`](../Theoretical/Hierarchy/Advice/UniformParityLine.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2AffinePackedMarginal`](../Theoretical/Hierarchy/Advice/UniformParityLine.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ResidueTraceWriter`](../Theoretical/Hierarchy/Field/ResidueUniformTrace.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2SumCheckBatchEq`](../Theoretical/Hierarchy/Field/ResidueRound.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2SumCheckBatchOracle`](../Theoretical/Hierarchy/Field/ResidueRoundBatch.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ProgramCheckComplete`](../Theoretical/Hierarchy/Advice/UniformParityCheck.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ProgramCheckSound`](../Theoretical/Hierarchy/Advice/UniformParityCheck.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ProgramCheckTimed`](../Theoretical/Hierarchy/Advice/UniformParityTimedCheck.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2BatchTraceWriter`](../Theoretical/Hierarchy/Advice/BatchReplayLog.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PaddedSimulatorQuery`](../Theoretical/Hierarchy/Advice/UniformPaddedBatch.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PaddedSimulatorOutput`](../Theoretical/Hierarchy/Advice/UniformPaddedBatch.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2SATCertificateEval`](../Theoretical/Hierarchy/Advice/UniformSATCheck.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2AdviceSizeWriter`](../Theoretical/Hierarchy/Advice/UniformAdviceSize.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2AdviceRowExact`](../Theoretical/Hierarchy/Advice/UniformAdviceCorrect.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2AdviceVerifier`](../Theoretical/Hierarchy/Advice/UniformAdviceClock.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityTwoSidedAdvice`](../Theoretical/Hierarchy/Advice/TimedAdvice.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2AdviceTableExact`](../Theoretical/Hierarchy/Advice/AdviceTable.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2AdviceTableStrong`](../Theoretical/Hierarchy/Advice/AdviceTable.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2CheckerLengthCap`](../Theoretical/Hierarchy/Advice/UniformParityCertificate.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2CheckerWrongCount`](../Theoretical/Hierarchy/Advice/UniformParityCertificate.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2CheckedPathError`](../Theoretical/Hierarchy/Advice/UniformParityCertificate.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2CheckedBlockIff`](../Theoretical/Hierarchy/Advice/UniformParityBlocks.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2CheckedBlockTime`](../Theoretical/Hierarchy/Advice/UniformParityMatrixTime.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2CheckedBlockPerfect`](../Theoretical/Hierarchy/Advice/UniformParityMatrix.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2CheckedBlockError`](../Theoretical/Hierarchy/Advice/UniformParityError.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2CheckedBlockCommonTape`](../Theoretical/Hierarchy/Advice/UniformParityMatrix.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PHUniformTable`](../Theoretical/Hierarchy/Advice/SourceAdviceCombine.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PHTwoSidedAdvice`](../Theoretical/Hierarchy/Advice/SourceAdvice.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ShiftClock`](../Theoretical/Hierarchy/Advice/ShiftBatch.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ShiftReduction`](../Theoretical/Hierarchy/Advice/ShiftBatch.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PHShiftBatch`](../Theoretical/Hierarchy/Advice/ShiftBatch.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`sigmaTwoPaddedTests`](../Theoretical/Hierarchy/Advice/UniformTwoPadded.lean) | Appendix E | Supporting result in `UniformTwoPadded.lean`. |
| [`h2ShiftQueryCap`](../Theoretical/Hierarchy/Advice/PublicProofClock.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ShiftSimulation`](../Theoretical/Hierarchy/Advice/PublicProofCorrect.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ShiftEliminate`](../Theoretical/Hierarchy/Advice/PublicProof.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2RestartFromCovering`](../Theoretical/Hierarchy/Advice/PublicProof.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2SingleValuedCovering`](../Theoretical/Hierarchy/Advice/ParityPublicProof.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2RestartFromSingleValued`](../Theoretical/Hierarchy/Advice/ParityPublicProof.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`a3ExactBatch`](../Theoretical/Rank/RankBatchExact.lean) | Appendix G | Supporting result in `RankBatchExact.lean`. |
| [`a3ExactBatchBPP`](../Theoretical/Rank/RankBatchExact.lean) | Appendix G | Supporting result in `RankBatchExact.lean`. |
| [`a3TailBatch`](../Theoretical/Rank/RankBatchTail.lean) | Appendix G | Supporting result in `RankBatchTail.lean`. |
| [`p2ZeroBucket`](../Paper/ProjectionBucket.lean) | A.8 | Supporting result in `ProjectionBucket.lean`. |
| [`p2RelativeError`](../Paper/ProjectionEstimate.lean) | A.8 | Supporting result in `ProjectionEstimate.lean`. |
| [`a3FirstBatch`](../Theoretical/Rank/RankFirstBatch.lean) | Appendix G | Supporting result in `RankFirstBatch.lean`. |
| [`p2NonemptyLower`](../Paper/ProjectionMoment.lean) | A.8 | Supporting result in `ProjectionMoment.lean`. |
| [`p3ExclusiveBatch`](../Paper/ProjectionCollapse.lean) | A.8 | Supporting result in `ProjectionCollapse.lean`. |
| [`p3RatioBatch`](../Paper/ProjectionRatio.lean) | A.8 | Supporting result in `ProjectionRatio.lean`. |
| [`p2SeedBudget`](../Paper/ProjectionBudget.lean) | A.8 | Supporting result in `ProjectionBudget.lean`. |
| [`p2ExactZero`](../Paper/ProjectionEmpty.lean) | A.8 | Supporting result in `ProjectionEmpty.lean`. |
| [`p2UniformProjectionCounter`](../Paper/ProjectionOutput.lean) | A.8 | Supporting result in `ProjectionOutput.lean`. |
| [`p1SeparatedBatch`](../Paper/ScoreBatch.lean) | A.8 | Supporting result in `ScoreBatch.lean`. |
| [`p1CanonicalBatch`](../Paper/ScoreBatch.lean) | A.8 | Supporting result in `ScoreBatch.lean`. |
| [`p1GridBatch`](../Paper/ScoreRelative.lean) | A.8 | Supporting result in `ScoreRelative.lean`. |
| [`p1VectorBatch`](../Paper/ScoreVectorClock.lean) | A.8 | Supporting result in `ScoreVectorClock.lean`. |
| [`a3ExactVector`](../Theoretical/Rank/RankVector.lean) | Appendix G | Supporting result in `RankVector.lean`. |
| [`baselinePublicCoin`](../Theoretical/Hierarchy/Advice/BaselineClock.lean) | Appendix E | Supporting result in `BaselineClock.lean`. |
| [`baselineAdvisedCoin`](../Theoretical/Hierarchy/Advice/BaselineAdvice.lean) | Appendix E | Supporting result in `BaselineAdvice.lean`. |
| [`c4WeightBits`](../Paper/ScoreWidth.lean) | A.7 | Supporting result in `ScoreWidth.lean`. |
| [`c4ScoreBatch`](../Paper/ScoreMachine.lean) | A.7 | Supporting result in `ScoreMachine.lean`. |
| [`c4CappedBatch`](../Paper/ScoreBudget.lean) | A.7 | Supporting result in `ScoreBudget.lean`. |
| [`a3EventualTail`](../Theoretical/Rank/RankTailLower.lean) | Appendix G | Supporting result in `RankTailLower.lean`. |
| [`a3FrequentOverflow`](../Theoretical/Rank/RankTailLower.lean) | Appendix G | Supporting result in `RankTailLower.lean`. |
| [`a3FrequentGlobal`](../Theoretical/Rank/RankTailLower.lean) | Appendix G | Supporting result in `RankTailLower.lean`. |
| [`h2ParityOverflowFromBPPSeparation`](../Theoretical/Rank/RankTailLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`ordinaryNPCompiler`](../Theoretical/Machines/BitOracle/NPProgramBridge.lean) | Supporting | Supporting result in `NPProgramBridge.lean`. |
| [`ordinaryRankThreshold`](../Theoretical/Machines/BitOracle/NPProgramBatch.lean) | Supporting | Supporting result in `NPProgramBatch.lean`. |
| [`ordinaryExactBatch`](../Theoretical/Machines/BitOracle/NPProgramBatch.lean) | Supporting | Supporting result in `NPProgramBatch.lean`. |
| [`ordinaryTailBatch`](../Theoretical/Machines/BitOracle/NPProgramBatch.lean) | Supporting | Supporting result in `NPProgramBatch.lean`. |
| [`c4AncestorBatch`](../Paper/AncestorOracle.lean) | A.7 | Supporting result in `AncestorOracle.lean`. |
| [`c4AncestorInvariant`](../Paper/AncestorInvariant.lean) | A.7 | Supporting result in `AncestorInvariant.lean`. |
| [`a4AntichainUpdate`](../Paper/AntichainCost.lean) | A.6 | Supporting result in `AntichainCost.lean`. |
| [`a4AntichainBitCost`](../Paper/AntichainCost.lean) | A.6 | Supporting result in `AntichainCost.lean`. |
| [`a4BestIndex`](../Paper/ActivationChoice.lean) | A.6 | Supporting result in `ActivationChoice.lean`. |
| [`rankClassBatch`](../Theoretical/Rank/RankClass.lean) | Appendix G | Supporting result in `RankClass.lean`. |
| [`rankClassTail`](../Theoretical/Rank/RankClass.lean) | Appendix G | Supporting result in `RankClass.lean`. |
| [`rankClassDeterministic`](../Theoretical/Rank/RankClass.lean) | Appendix G | Supporting result in `RankClass.lean`. |
| [`linearVersusExponential`](../Paper/LinearSeparation.lean) | Supporting | Supporting result in `LinearSeparation.lean`. |
| [`emptyIndependentThreshold`](../Paper/EmptyIndependent.lean) | A.10, G.4 | Supporting result in `EmptyIndependent.lean`. |
| [`emptyIndependentRank`](../Paper/EmptyIndependent.lean) | A.10, G.4 | Supporting result in `EmptyIndependent.lean`. |
| [`ordinaryFrequentRank`](../Theoretical/Rank/OrdinaryRankTail.lean) | Appendix G | Supporting result in `OrdinaryRankTail.lean`. |
| [`ordinaryLargeGraph`](../Theoretical/Rank/OrdinaryRankTail.lean) | Appendix G | Supporting result in `OrdinaryRankTail.lean`. |
| [`emptyIndependentNP`](../Paper/EmptyIndependentClock.lean) | A.10, G.4 | Supporting result in `EmptyIndependentClock.lean`. |
| [`negativeRankSharpP`](../Paper/NegativeSharp.lean) | A.10, G.4 | Supporting result in `NegativeSharp.lean`. |
| [`negativeRankValue`](../Paper/NegativeSharp.lean) | A.10, G.4 | Supporting result in `NegativeSharp.lean`. |
| [`positiveVertexRank`](../Paper/ExactFamilies.lean) | A.10, G.4 | Supporting result in `ExactFamilies.lean`. |
| [`signedPathRank`](../Paper/ExactFamilies.lean) | Supporting | Supporting result in `ExactFamilies.lean`. |
| [`negativeCompleteRank`](../Paper/ExactFamilies.lean) | A.10, G.4 | Supporting result in `ExactFamilies.lean`. |
| [`negativeCompleteWeight`](../Paper/ExactFamilies.lean) | A.10, G.4 | Supporting result in `ExactFamilies.lean`. |
| [`negativeChainRankWeight`](../Paper/ExactFamilies.lean) | A.10, G.4 | Supporting result in `ExactFamilies.lean`. |
| [`negativeSharpMetric`](../Paper/NegativeComplete.lean) | A.10, G.4 | Supporting result in `NegativeComplete.lean`. |
| [`negativeMetricMachine`](../Paper/NegativeComplete.lean) | A.10, G.4 | Supporting result in `NegativeComplete.lean`. |
| [`negativeCircuitThreshold`](../Paper/NegativeComplete.lean) | A.10, G.4 | Supporting result in `NegativeComplete.lean`. |
| [`negativeThresholdPPComplete`](../Paper/NegativeComplete.lean) | A.10, G.4 | Supporting result in `NegativeComplete.lean`. |
| [`negativeRawRank`](../Paper/NegativeComplete.lean) | A.10, G.4 | Supporting result in `NegativeComplete.lean`. |
| [`negativeInvalidZero`](../Paper/NegativeComplete.lean) | A.10, G.4 | Supporting result in `NegativeComplete.lean`. |
| [`emptyCircuitNP`](../Paper/EmptyRawNP.lean) | A.10, G.4 | Supporting result in `EmptyRawNP.lean`. |
| [`emptyCircuitHard`](../Paper/EmptyRawHard.lean) | A.10, G.4 | Supporting result in `EmptyRawHard.lean`. |
| [`positiveCubeEquivalence`](../Paper/EmptySearch.lean) | A.10, G.4 | Supporting result in `EmptySearch.lean`. |
| [`emptyLogQueries`](../Paper/EmptySearch.lean) | A.10, G.4 | Supporting result in `EmptySearch.lean`. |
| [`paddedNoAfterHalt`](../Theoretical/Machines/Core/HistoryReplay.lean) | Supporting | Supporting result in `HistoryReplay.lean`. |
| [`paddedTraceExact`](../Theoretical/Machines/Core/HistoryReplay.lean) | Supporting | Supporting result in `HistoryReplay.lean`. |
| [`compileAdaptiveHistory`](../Theoretical/Machines/Core/HistoryCompiler.lean) | Supporting | Supporting result in `HistoryCompiler.lean`. |
| [`stepMachineRankBatch`](../Theoretical/Machines/Core/HistoryCompiler.lean) | Supporting | Supporting result in `HistoryCompiler.lean`. |
| [`adaptiveHistoryRepresentation`](../Theoretical/Machines/Core/HistoryCompiler.lean) | Supporting | Supporting result in `HistoryCompiler.lean`. |
| [`unarySignedComplete`](../Paper/SignedUnaryComplete.lean) | A.10, G.4 | Supporting result in `SignedUnaryComplete.lean`. |
| [`independentCircuitEval`](../Paper/IndependentCircuit.lean) | A.10, G.4 | Supporting result in `IndependentCircuit.lean`. |
| [`independentGateCount`](../Paper/IndependentCircuit.lean) | A.10, G.4 | Supporting result in `IndependentCircuit.lean`. |
| [`independentFormulaNodes`](../Paper/IndependentCircuit.lean) | A.10, G.4 | Supporting result in `IndependentCircuit.lean`. |
| [`independentReduction`](../Paper/IndependentReduction.lean) | A.10, G.4 | Supporting result in `IndependentReduction.lean`. |
| [`emptyValueFPLogNP`](../Theoretical/Rank/KrentelClass.lean) | Appendix G | Supporting result in `KrentelClass.lean`. |
| [`emptyValueUniqueEncoding`](../Theoretical/Rank/KrentelClass.lean) | Appendix G | Supporting result in `KrentelClass.lean`. |
| [`krentelLayerRank`](../Theoretical/Rank/KrentelLayers.lean) | Appendix G | Supporting result in `KrentelLayers.lean`. |
| [`krentelParallelCount`](../Theoretical/Rank/KrentelCount.lean) | Appendix G | Supporting result in `KrentelCount.lean`. |
| [`krentelMetricHard`](../Theoretical/Rank/KrentelComplete.lean) | Appendix G | Supporting result in `KrentelComplete.lean`. |
| [`q3BreakpointTruth`](../Theoretical/Witness/WitnessBreakpoint.lean) | B.4 | Supporting result in `WitnessBreakpoint.lean`. |
| [`q3BreakpointCertificate`](../Theoretical/Witness/WitnessBreakpoint.lean) | B.4 | Supporting result in `WitnessBreakpoint.lean`. |
| [`q3BreakpointRequests`](../Theoretical/Witness/WitnessBreakpoint.lean) | B.4 | Supporting result in `WitnessBreakpoint.lean`. |
| [`q3BreakpointVerifier`](../Theoretical/Witness/WitnessBreakpoint.lean) | B.4 | Supporting result in `WitnessBreakpoint.lean`. |
| [`q3BreakpointClock`](../Theoretical/Witness/WitnessBreakpointClock.lean) | B.4 | Supporting result in `WitnessBreakpointClock.lean`. |
| [`multiRoundCompileMachine`](../Theoretical/Witness/MultiRoundSimTM.lean) | B.4 | Q2–Q3, unified multi-round bit-oracle batch simulators. |
| [`multiRoundBreakpointClocked`](../Theoretical/Witness/MultiRoundSim.lean) | B.4 | Q2–Q3, unified multi-round bit-oracle batch simulators. |
| [`q2SimulatorMachine`](../Theoretical/Witness/Q2Simulator.lean) | B.4 | Q2–Q3, unified multi-round bit-oracle batch simulators. |
| [`q2SimulatorMachineInstanceClock`](../Theoretical/Witness/Q2Simulator.lean) | B.4 | Q2–Q3, unified multi-round bit-oracle batch simulators. |
| [`q3SimulatorMachine`](../Theoretical/Witness/Q3Simulator.lean) | B.4 | Q2–Q3, unified multi-round bit-oracle batch simulators. |
| [`h2CoveringLowSigmaTwo`](../Theoretical/Hierarchy/H2/H2LownessReplay.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2AmToPerfect`](../Theoretical/Hierarchy/H2/H2LownessReplay.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2AmPerfectToAm`](../Theoretical/Hierarchy/H2/H2LownessReplay.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2AmInterCoamPerfect`](../Theoretical/Hierarchy/H2/H2LownessReplay.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2AmInterCoamLowSigmaTwo`](../Theoretical/Hierarchy/H2/H2LownessReplay.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ShiftBatchToSigmaTwoOracle`](../Theoretical/Hierarchy/H2/H2LownessReplay.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PhInSigmaTwoOracleParity`](../Theoretical/Hierarchy/H2/H2LownessReplay.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PublicCheckableToUniform`](../Theoretical/Hierarchy/H2/H2LownessReplay.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityPublicCheckable`](../Theoretical/Hierarchy/H2/H2LownessReplay.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityUniformCheckable`](../Theoretical/Hierarchy/H2/H2LownessReplay.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PadParityLength`](../Theoretical/Hierarchy/H2/H2LownessSelfRed.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PadParityParity`](../Theoretical/Hierarchy/H2/H2LownessSelfRed.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParitySelfReducible`](../Theoretical/Hierarchy/H2/H2LownessSelfRed.lean) | E.4 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2NpsvCheckableAm`](../Theoretical/Hierarchy/H2/H2Lowness.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2AkThm20Low`](../Theoretical/Hierarchy/H2/H2Lowness.lean) | E.4 | H2, Arvind–Köbler lowness (Thm. 16, Thm. 20), safe empty advice in the p. 18 argument, and `O(log n)` advice. |
| [`h2ParityNpsvCollapse`](../Theoretical/Hierarchy/H2/H2Lowness.lean) | E.3–E.6 | H2, Arvind–Köbler lowness (Thm. 16, Thm. 20), safe empty advice in the p. 18 argument, and `O(log n)` advice. |
| [`h2AkThm16Low`](../Theoretical/Hierarchy/H2/H2Lowness.lean) | E.4 | H2, Arvind–Köbler lowness (Thm. 16, Thm. 20), safe empty advice in the p. 18 argument, and `O(log n)` advice. |
| [`h2ParityNpmvtCollapse`](../Theoretical/Hierarchy/H2/H2Lowness.lean) | E.3–E.6 | H2, Arvind–Köbler lowness (Thm. 16, Thm. 20), safe empty advice in the p. 18 argument, and `O(log n)` advice. |
| [`h2TwoSidedHasSafeEmpty`](../Theoretical/Hierarchy/H2/H2Lowness.lean) | E.3 | H2, Arvind–Köbler lowness (Thm. 16, Thm. 20), safe empty advice in the p. 18 argument, and `O(log n)` advice. |
| [`h2Ak02ClaimForcesAdviceFreeAmPerfect`](../Theoretical/Hierarchy/H2/H2Lowness.lean) | E.3 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2Ak02ClaimForcesAdviceFreeAm`](../Theoretical/Hierarchy/H2/H2Lowness.lean) | E.3 | H2, Arvind–Köbler lowness (Thm. 16, Thm. 20), safe empty advice in the p. 18 argument, and `O(log n)` advice. |
| [`h2Ak02ClaimLiteralTrivial`](../Theoretical/Hierarchy/H2/H2Lowness.lean) | E.3 | H2, Arvind–Köbler lowness (Thm. 16, Thm. 20), safe empty advice in the p. 18 argument, and `O(log n)` advice. |
| [`h2Ak02Lemma19ZeroOnEmptyAdvice`](../Theoretical/Hierarchy/H2/H2Lowness.lean) | E.3 | H2, Arvind–Köbler lowness (Thm. 16, Thm. 20), safe empty advice in the p. 18 argument, and `O(log n)` advice. |
| [`h2ZeroCountRefutesPerfect`](../Theoretical/Hierarchy/H2/H2Lowness.lean) | E.3–E.6 | H2, Arvind–Köbler lowness (Thm. 16, Thm. 20), safe empty advice in the p. 18 argument, and `O(log n)` advice. |
| [`h2ArvindKoblerImpliesParityPhSigmaTwo`](../Theoretical/Hierarchy/H2/H2Lowness.lean) | E.3–E.6 | H2, Arvind–Köbler lowness (Thm. 16, Thm. 20), safe empty advice in the p. 18 argument, and `O(log n)` advice. |
| [`h2ParityAmLogAdviceBoth`](../Theoretical/Hierarchy/H2/H2LownessLogAdvice.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityInAmLogAdvice`](../Theoretical/Hierarchy/H2/H2LownessLogAdvice.lean) | E.5 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2PhInSigmaTwoLogAdvice`](../Theoretical/Hierarchy/H2/H2LownessLogAdvice.lean) | E.5 | H2, Arvind–Köbler lowness (Thm. 16, Thm. 20), safe empty advice in the p. 18 argument, and `O(log n)` advice. |
| [`h2PhInThetaThree`](../Theoretical/Hierarchy/H2/H2LownessLogAdvice.lean) | E.5 | H2, Arvind–Köbler lowness (Thm. 16, Thm. 20), safe empty advice in the p. 18 argument, and `O(log n)` advice. |
| [`h2ZppNpIffRestartSat`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ZppNpSubsetBppNp`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ZppNpPh`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ZppNpExpectedRuns`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2MarkovThree`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ZppNpOfExpectedSteps`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2InExactNpBatchEventually`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2EventuallyExactNpBatchImpliesEventuallyExact`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2EventuallyBatchNpIff`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2EventuallyExactNpBatchImpliesParityBatch`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ExactCountInSharpP`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityInPSharpP`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ZppNpEqRestartSat`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.6 | H2, PH collapse equalities, zero-error restart, exact counting, and relativized counting. |
| [`h2H2CollapseOfLower`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2H2Collapse`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.6 | H2, PH collapse equalities, zero-error restart, exact counting, and relativized counting. |
| [`h2H2CollapseEventualSat`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2H2CollapseEventualNp`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2H2CollapseNpsv`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.6 | H2, PH collapse equalities, zero-error restart, exact counting, and relativized counting. |
| [`h2H2CollapseNpmvt`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.6 | H2, PH collapse equalities, zero-error restart, exact counting, and relativized counting. |
| [`h2H2CollapseUnconditionalThird`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.1 | H2, PH collapse equalities, zero-error restart, exact counting, and relativized counting. |
| [`h2H2ExactCountingBatch`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2H2ExactCountingAll`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2H2ExactCountingPair`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2H2ExactCountingMar25`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.6 | H2, PH collapse equalities, zero-error restart, exact counting, and relativized counting. |
| [`h2H2ExactCountingBatchNpsv`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2H2ExactCountingBatchNpmvt`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2H2ExactCollapseChain`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.6 | H2, PH collapse equalities, zero-error restart, exact counting, and relativized counting. |
| [`h2SharpPSubsetSharpPRel`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2EventuallyExactWithBit`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2EventuallyExactNpBit`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2RelativizedBppAmplify`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2RelativizedBppClosed`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.6 | H2, PH collapse equalities, zero-error restart, exact counting, and relativized counting. |
| [`h2RelativizedCountSimulation`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2RelativizedSharpPSimulation`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.6 | H2, PH collapse equalities, zero-error restart, exact counting, and relativized counting. |
| [`h2SharpPAnyExactSim`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2SharpPAnyExactPh`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2SharpPAnyExactZpp`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2SharpPRelExactNpSim`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2SharpPBitEquivExact`](../Theoretical/Hierarchy/H2/H2Closure.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityNotBatchOfPhNeSigmaTwo`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.7 | Single-batch parity hardness and infinitely-many-lengths rank lower bounds. |
| [`h2ParityNotEventualBatchOfPhNeSigmaTwo`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityNotEventualBatchNpOfPhNeSigmaTwo`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityNotSmallOfPhNeSigmaTwo`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityNotSmallTailOfPhNeSigmaTwo`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityNotExactBatchOfPhNeSigmaTwo`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityNotBatchOfPhNeSigmaThree`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityNotBatchOfPhNeBppNp`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityNotBatchOfPhNotThetaThree`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityNotBatchOfNpsv`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityNotBatchOfNpmvt`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityOverflowOfPhNeSigmaTwo`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.7 | Single-batch parity hardness and infinitely-many-lengths rank lower bounds. |
| [`h2ParityGlobalOfPhNeSigmaTwo`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.7 | Single-batch parity hardness and infinitely-many-lengths rank lower bounds. |
| [`h2ParityOverflowOfPhNeSigmaThree`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityGlobalOfPhNeSigmaThree`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityOverflowOfNpsv`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2ParityOverflowOfNpmvt`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2OracleMachineFrequentOverflow`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2OracleMachineParityOverflowOfPhNeSigmaTwo`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.7 | Single-batch parity hardness and infinitely-many-lengths rank lower bounds. |
| [`h2OracleMachineParityGlobalOfPhNeSigmaTwo`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2StepMachineFrequentOverflow`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2StepMachineFrequentGlobal`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2StepMachineParityOverflowOfPhNeSigmaTwo`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.7 | Single-batch parity hardness and infinitely-many-lengths rank lower bounds. |
| [`h2StepMachineParityGlobalOfPhNeSigmaTwo`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.7 | Single-batch parity hardness and infinitely-many-lengths rank lower bounds. |
| [`h2StepMachineParityOverflowOfPhNeSigmaThree`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2StepMachineParityGlobalOfPhNeSigmaThree`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2StepMachineParityOverflowOfPhNeBppNp`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2StepMachineParityOverflowOfPhNotThetaThree`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2StepMachineParityOverflowOfNpsv`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`h2StepMachineParityOverflowOfNpmvt`](../Theoretical/Hierarchy/H2/H2RankLower.lean) | E.3–E.7 | H2 lowness, AK02 page 18 analysis, collapse closure, or rank lower bound. |
| [`fixedModParityEqMod2`](../Theoretical/Hierarchy/FixedMod/FixedModUniform.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModLanguageInModP`](../Theoretical/Hierarchy/FixedMod/FixedModUniform.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModInModPManyOne`](../Theoretical/Hierarchy/FixedMod/FixedModUniform.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModDivisorReduction`](../Theoretical/Hierarchy/FixedMod/FixedModUniform.lean) | F.1 | Fixed-modulus uniform Toda–Ogiwara, `𝔽_{p^h}` checker, and H2 collapse. |
| [`fixedModInModPOfDvd`](../Theoretical/Hierarchy/FixedMod/FixedModUniform.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModInBPPNPBatchOfDvd`](../Theoretical/Hierarchy/FixedMod/FixedModUniform.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModResidueShiftWriter`](../Theoretical/Hierarchy/FixedMod/FixedModUniform.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModResidueFromNonzeroBatch`](../Theoretical/Hierarchy/FixedMod/FixedModUniform.lean) | F.1 | Fixed-modulus uniform Toda–Ogiwara, `𝔽_{p^h}` checker, and H2 collapse. |
| [`fixedModTodaOgiwaraPrimeUniform`](../Theoretical/Hierarchy/FixedMod/FixedModUniformToda.lean) | F.1–F.2 | Fixed-modulus uniform Toda–Ogiwara, `𝔽_{p^h}` checker, and H2 collapse. |
| [`fixedModTodaOgiwaraUniform`](../Theoretical/Hierarchy/FixedMod/FixedModUniformToda.lean) | F.1 | Fixed-modulus uniform Toda–Ogiwara, `𝔽_{p^h}` checker, and H2 collapse. |
| [`fixedModShiftBatch`](../Theoretical/Hierarchy/FixedMod/FixedModUniformToda.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModPHToBatch`](../Theoretical/Hierarchy/FixedMod/FixedModUniformToda.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModOneBatchChecker`](../Theoretical/Hierarchy/FixedMod/FixedModFieldCheck.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModCheckable`](../Theoretical/Hierarchy/FixedMod/FixedModFieldCheck.lean) | F.1 | Fixed-modulus uniform Toda–Ogiwara, `𝔽_{p^h}` checker, and H2 collapse. |
| [`fixedModSelfReducible`](../Theoretical/Hierarchy/FixedMod/FixedModFieldCheck.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModOneBatchCheckerToUniform`](../Theoretical/Hierarchy/FixedMod/FixedModFieldCheck.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModTwoSidedAdvice`](../Theoretical/Hierarchy/FixedMod/FixedModH2Advice.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModTwoSidedAdviceOfRandomReduction`](../Theoretical/Hierarchy/FixedMod/FixedModH2Advice.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModPHTwoSidedAdvice`](../Theoretical/Hierarchy/FixedMod/FixedModH2Advice.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModCompositeTwoSidedAdvice`](../Theoretical/Hierarchy/FixedMod/FixedModH2Advice.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModSecondRestartGeneral`](../Theoretical/Hierarchy/FixedMod/FixedModH2.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModOneBatchCheckerCoveringSingle`](../Theoretical/Hierarchy/FixedMod/FixedModH2.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModH1Unconditional`](../Theoretical/Hierarchy/FixedMod/FixedModH2.lean) | F.2 | Fixed-modulus uniform Toda–Ogiwara, `𝔽_{p^h}` checker, and H2 collapse. |
| [`fixedModH1OfClass`](../Theoretical/Hierarchy/FixedMod/FixedModH2.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModH2SingleValued`](../Theoretical/Hierarchy/FixedMod/FixedModH2.lean) | F.2 | Fixed-modulus uniform Toda–Ogiwara, `𝔽_{p^h}` checker, and H2 collapse. |
| [`fixedModH2Equalities`](../Theoretical/Hierarchy/FixedMod/FixedModH2.lean) | F.1–F.2 | Fixed-modulus uniform Toda–Ogiwara, `𝔽_{p^h}` checker, and H2 collapse. |
| [`fixedModH2EqualitiesPrimeAK`](../Theoretical/Hierarchy/FixedMod/FixedModH2.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModH2EqualitiesShift`](../Theoretical/Hierarchy/FixedMod/FixedModH2.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModH2EqualitiesPH`](../Theoretical/Hierarchy/FixedMod/FixedModH2.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModH2EqualitiesOfClass`](../Theoretical/Hierarchy/FixedMod/FixedModH2.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModH2EqualitiesOfClassPH`](../Theoretical/Hierarchy/FixedMod/FixedModH2.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`qgateGateQueryProgramRekeyState`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateGateQueryProgramRekeyResources`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateGateQueryProgramEmbedState`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateGateQueryProgramEmbedSuccessProb`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateLinearBitAchievesOfProgram`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateLinearBitAchievesOfGateAchieves`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateGateQueryProgramConjugateResponseHadamardsSpec`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateLinearBitAchievesIffGateAchieves`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | UQ1–UQ7, general and elementary quantum gate compilation and resource accounting. |
| [`qgateUq1SignedDAGToOrdered`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | UQ1–UQ7, general and elementary quantum gate compilation and resource accounting. |
| [`qgateUq1OrderedToSignedDAG`](../Theoretical/Rank/RankQueries.lean) | C.7 | UQ1–UQ7, general and elementary quantum gate compilation and resource accounting. |
| [`qgateUq1PosetToOrdered`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateUq1OrderedToPoset`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | UQ1–UQ7, general and elementary quantum gate compilation and resource accounting. |
| [`qgateUq1PosetGateLeOrdered`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateUq1ReversibleAddressRemapGadget`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateUq2GateSingleBatchUpper`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateUq2AllUnitaryIffSpectrum`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | UQ1–UQ7, general and elementary quantum gate compilation and resource accounting. |
| [`qgateUq3GateOneQueryUpper`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateUq3AllUnitaryIffCosecant`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | UQ1–UQ7, general and elementary quantum gate compilation and resource accounting. |
| [`qgateUq4GateBoundedErrorLower`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateUq4GateExactLower`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateUq5GateGramSdpUpper`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateUq5AllUnitaryIffGramSdp`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | UQ1–UQ7, general and elementary quantum gate compilation and resource accounting. |
| [`qgateUq6GateIntervalLower`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateUq6GateBudgetLower`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateUq6GatePowerLower`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateUq7GateAdversaryLower`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateUq7GateRoundBudgetLower`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateUq7GatePolynomialRoundLower`](../Theoretical/Quantum/QuantumCompile.lean) | C.7 | UQ1–UQ7, general and elementary quantum gate compilation and resource accounting. |
| [`qgateDeutschProgramResources`](../Theoretical/Quantum/QuantumCompileUpper.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateDeutschProgramExact`](../Theoretical/Quantum/QuantumCompileUpper.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateDeutschProgramOrderedExact`](../Theoretical/Quantum/QuantumCompileUpper.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateUq4ElementaryExactIff`](../Theoretical/Quantum/QuantumCompileUpper.lean) | C.7 | UQ1–UQ7, general and elementary quantum gate compilation and resource accounting. |
| [`qgateCompileClassicalScheduleSpec`](../Theoretical/Quantum/QuantumCompileUpper.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateIntervalGateProgramExact`](../Theoretical/Quantum/QuantumCompileUpper.lean) | C.7 | General or elementary quantum gate compilation and resource bound. |
| [`qgateUq6ElementaryBalancedUpper`](../Theoretical/Quantum/QuantumCompileUpper.lean) | C.7 | UQ1–UQ7, general and elementary quantum gate compilation and resource accounting. |
| [`qrepReplaceProgramSpec`](../Theoretical/Quantum/QuantumTranslate.lean) | D.3 | Uniform gate-level monotone replacement or threshold-to-NP lift. |
| [`qrepReplaceProgramElementarySpec`](../Theoretical/Quantum/QuantumCompileReplace.lean) | D.3 | M4 and M6, uniform gate-level replacement, threshold-to-NP lift, and machine translation. |
| [`qrepProgramM4MinimaxTransfer`](../Theoretical/Quantum/QuantumCompileReplace.lean) | D.3 | Uniform gate-level monotone replacement or threshold-to-NP lift. |
| [`qrepGateWitnessM4PosetTransfer`](../Theoretical/Quantum/QuantumCompileReplace.lean) | D.3 | Uniform gate-level monotone replacement or threshold-to-NP lift. |
| [`qrepReadCircuitReplaceCircuitCode`](../Theoretical/Quantum/QuantumCompileReplace.lean) | D.3 | Uniform gate-level monotone replacement or threshold-to-NP lift. |
| [`qrepReplaceProgramWitnessSpec`](../Theoretical/Quantum/QuantumCompileReplace.lean) | D.3 | Uniform gate-level monotone replacement or threshold-to-NP lift. |
| [`qrepProgramM4OptimumBound`](../Theoretical/Quantum/QuantumCompileReplace.lean) | D.3–D.4 | M4 and M6, uniform gate-level replacement, threshold-to-NP lift, and machine translation. |
| [`qrepPrimrecReplaceCircuitCode`](../Theoretical/Quantum/QuantumCompileReplace.lean) | D.3 | Uniform gate-level monotone replacement or threshold-to-NP lift. |
| [`qrepUniformReplaceCode`](../Theoretical/Quantum/QuantumCompileReplace.lean) | D.3 | M4 and M6, uniform gate-level replacement, threshold-to-NP lift, and machine translation. |
| [`qrepThresholdVerifierLibraryAtMostOneTest`](../Theoretical/Quantum/QuantumCompileM6.lean) | D.3 | Uniform gate-level monotone replacement or threshold-to-NP lift. |
| [`qrepThresholdVerifierLibraryAnswer`](../Theoretical/Quantum/QuantumCompileM6.lean) | D.3 | Uniform gate-level monotone replacement or threshold-to-NP lift. |
| [`qrepFrameBatchGatesLength`](../Theoretical/Quantum/QuantumCompileM6.lean) | D.3 | Uniform gate-level monotone replacement or threshold-to-NP lift. |
| [`qrepLiftOrderedBinaryProgramSpec`](../Theoretical/Quantum/QuantumCompileM6.lean) | D.3 | Uniform gate-level monotone replacement or threshold-to-NP lift. |
| [`qrepLiftOrderedGeneralProgramSpec`](../Theoretical/Quantum/QuantumCompileM6.lean) | D.3 | Uniform gate-level monotone replacement or threshold-to-NP lift. |
| [`qrepM6GateSandwich`](../Theoretical/Quantum/QuantumCompileM6.lean) | D.2 | M4 and M6, uniform gate-level replacement, threshold-to-NP lift, and machine translation. |
| [`qrepM6DeutschCircuitSpec`](../Theoretical/Quantum/QuantumCompileM6.lean) | D.3 | Uniform gate-level monotone replacement or threshold-to-NP lift. |
| [`qrepReadCircuitLiftThresholdCircuitCode`](../Theoretical/Quantum/QuantumCompileM6.lean) | D.3 | Uniform gate-level monotone replacement or threshold-to-NP lift. |
| [`qrepPrimrecLiftThresholdCircuitCode`](../Theoretical/Quantum/QuantumCompileM6.lean) | D.3 | Uniform gate-level monotone replacement or threshold-to-NP lift. |
| [`qrepUniformLiftThresholdCode`](../Theoretical/Quantum/QuantumCompileM6.lean) | D.3 | M4 and M6, uniform gate-level replacement, threshold-to-NP lift, and machine translation. |
| [`qtransCompileProgramSpec`](../Theoretical/Quantum/QuantumTranslate.lean) | D.4 | Bidirectional translation across quantum gate, verifier, or generator models. |
| [`qtransCompileGateQueryProgramSpec`](../Theoretical/Quantum/QuantumTranslate.lean) | D.4 | Bidirectional translation across quantum gate, verifier, or generator models. |
| [`qtransUqGateCompileAttainability`](../Theoretical/Quantum/QuantumTranslate.lean) | D.4 | Bidirectional translation across quantum gate, verifier, or generator models. |
| [`qtransUqGateAchievesCompile`](../Theoretical/Quantum/QuantumTranslate.lean) | D.4 | Bidirectional translation across quantum gate, verifier, or generator models. |
| [`qtransReadCircuitCompileCircuitCode`](../Theoretical/Quantum/QuantumTranslate.lean) | D.4 | Bidirectional translation across quantum gate, verifier, or generator models. |
| [`qtransComputableCompileCircuitCode`](../Theoretical/Quantum/QuantumTranslate.lean) | D.4 | Bidirectional translation across quantum gate, verifier, or generator models. |
| [`qtransUniformLibraryCompileCode`](../Theoretical/Quantum/QuantumTranslate.lean) | D.4 | M4 and M6, uniform gate-level replacement, threshold-to-NP lift, and machine translation. |
| [`qtransUniformCircuitSeparationTransport`](../Theoretical/Quantum/QuantumTranslate.lean) | D.4 | Bidirectional translation across quantum gate, verifier, or generator models. |
| [`qtransCompileVerifierProgramSpec`](../Theoretical/Quantum/QuantumTranslate.lean) | D.4 | Bidirectional translation across quantum gate, verifier, or generator models. |
| [`qtransReadCircuitMapVerifierCircuitCode`](../Theoretical/Quantum/QuantumTranslate.lean) | D.4 | Bidirectional translation across quantum gate, verifier, or generator models. |
| [`qtransComputableMapVerifierCircuitCode`](../Theoretical/Quantum/QuantumTranslate.lean) | D.4 | Bidirectional translation across quantum gate, verifier, or generator models. |
| [`qtransUniformVerifierCompileCode`](../Theoretical/Quantum/QuantumTranslate.lean) | D.4 | M4 and M6, uniform gate-level replacement, threshold-to-NP lift, and machine translation. |
| [`qtransProgramToGateQuerySpec`](../Theoretical/Quantum/QuantumTranslate.lean) | D.4 | Bidirectional translation across quantum gate, verifier, or generator models. |
| [`qtransProgramToWitnessScheduleSpec`](../Theoretical/Quantum/QuantumTranslate.lean) | D.4 | Bidirectional translation across quantum gate, verifier, or generator models. |
| [`qtransGateQueryToPhasePlanSpec`](../Theoretical/Quantum/QuantumTranslate.lean) | D.4 | Bidirectional translation across quantum gate, verifier, or generator models. |
| [`qtransReadCircuitGeneratorCircuitCode`](../Theoretical/Quantum/QuantumTranslateRel.lean) | D.4 | Bidirectional translation across quantum gate, verifier, or generator models. |
| [`qtransComputableGeneratorCircuitCode`](../Theoretical/Quantum/QuantumTranslateRel.lean) | D.4 | Bidirectional translation across quantum gate, verifier, or generator models. |
| [`qtransGeneratorToUniformCode`](../Theoretical/Quantum/QuantumTranslateRel.lean) | D.4 | Bidirectional translation across quantum gate, verifier, or generator models. |
| [`qtransGeneratorToUniformCodeElementary`](../Theoretical/Quantum/QuantumTranslateRel.lean) | D.4 | M4 and M6, uniform gate-level replacement, threshold-to-NP lift, and machine translation. |
| [`qtransUniformSeparationImpliesRelativeFailures`](../Theoretical/Quantum/QuantumTranslateRel.lean) | D.3–D.4 | M4 and M6, uniform gate-level replacement, threshold-to-NP lift, and machine translation. |
| [`qtransCircuitTableSpecToGeneratorSpec`](../Theoretical/Quantum/QuantumTranslateRel.lean) | D.4 | Bidirectional translation across quantum gate, verifier, or generator models. |
| [`qtransSingleCircuitGeneratorSpec`](../Theoretical/Quantum/QuantumTranslateRel.lean) | D.4 | Bidirectional translation across quantum gate, verifier, or generator models. |
| [`sgRespectsIffHasSigns`](../Theoretical/Semantic/SemanticGraphE1.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgPosSignInSigmaTwo`](../Theoretical/Semantic/SemanticGraphE1.lean) | H.1–H.4 | E1–E7, semantic-graph PH completeness, approximation barriers, CEGIS, and witness transformers. |
| [`sgNegSignInSigmaTwo`](../Theoretical/Semantic/SemanticGraphE1.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgFullValidInPiTwo`](../Theoretical/Semantic/SemanticGraphE1.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgPosSignSigmaTwoHard`](../Theoretical/Semantic/SemanticGraphE1.lean) | H.1 | E1–E7, semantic-graph PH completeness, approximation barriers, CEGIS, and witness transformers. |
| [`sgNegSignSigmaTwoHard`](../Theoretical/Semantic/SemanticGraphE1.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgControlGraphPiTwoHard`](../Theoretical/Semantic/SemanticGraphE1.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgFullValidPiTwoHard`](../Theoretical/Semantic/SemanticGraphE1.lean) | H.1 | E1–E7, semantic-graph PH completeness, approximation barriers, CEGIS, and witness transformers. |
| [`sgMinSignGraphRespects`](../Theoretical/Semantic/SemanticGraphE2.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgMinSignGraphLe`](../Theoretical/Semantic/SemanticGraphE2.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgMinSignsGraphEq`](../Theoretical/Semantic/SemanticGraphE2.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgMinSignGraphUniqueMin`](../Theoretical/Semantic/SemanticGraphE2.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgSignExistsAnyInSigmaTwo`](../Theoretical/Semantic/SemanticGraphE2.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgExtractMinGraphParallelQueries`](../Theoretical/Semantic/SemanticGraphE2.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgExtractMinGraphInFPParallelSigmaTwo`](../Theoretical/Semantic/SemanticGraphE2.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgExtractMinGraphFPParallelSigmaTwoHard`](../Theoretical/Semantic/SemanticGraphE2.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgExtractMinGraphFPParallelSigmaTwoComplete`](../Theoretical/Semantic/SemanticGraphE2.lean) | H.1 | E1–E7, semantic-graph PH completeness, approximation barriers, CEGIS, and witness transformers. |
| [`sgEmptySignsCanonicalWeight`](../Theoretical/Semantic/SemanticGraphE3.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgEmptySignsGlobalRankLastBit`](../Theoretical/Semantic/SemanticGraphE3.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgGapSystemTrueCase`](../Theoretical/Semantic/SemanticGraphE3.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgAllDataNegBounds`](../Theoretical/Semantic/SemanticGraphE3.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgGapSystemFalseCase`](../Theoretical/Semantic/SemanticGraphE3.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgGapRawSystem`](../Theoretical/Semantic/SemanticGraphE3.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgGapUniformReduction`](../Theoretical/Semantic/SemanticGraphE3.lean) | H.2 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgApproxBarrierP`](../Theoretical/Semantic/SemanticGraphE3.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgApproxBarrierPNP`](../Theoretical/Semantic/SemanticGraphE3.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgApproxBarrierBPP`](../Theoretical/Semantic/SemanticGraphE3.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgApproxBarrierBPPNP`](../Theoretical/Semantic/SemanticGraphE3.lean) | H.2 | E1–E7, semantic-graph PH completeness, approximation barriers, CEGIS, and witness transformers. |
| [`sgCompletionLangInNp`](../Theoretical/Semantic/SemanticGraphE5.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgCompletionProgramSystem`](../Theoretical/Semantic/SemanticGraphE5.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgCompletionProgramUniform`](../Theoretical/Semantic/SemanticGraphE5.lean) | H.3 | E1–E7, semantic-graph PH completeness, approximation barriers, CEGIS, and witness transformers. |
| [`sgCompletionRankInvariant`](../Theoretical/Semantic/SemanticGraphE5.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgRelValidInPiTwo`](../Theoretical/Semantic/SemanticGraphE5.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgRelValidPiTwoHard`](../Theoretical/Semantic/SemanticGraphE5.lean) | H.3 | E1–E7, semantic-graph PH completeness, approximation barriers, CEGIS, and witness transformers. |
| [`sgNonUniqueTwoMinima`](../Theoretical/Semantic/SemanticGraphE5.lean) | H.3 | E1–E7, semantic-graph PH completeness, approximation barriers, CEGIS, and witness transformers. |
| [`sgMinCertGraphInSigmaThree`](../Theoretical/Semantic/SemanticGraphE6.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgMinCertGraphPrefixInSigmaThree`](../Theoretical/Semantic/SemanticGraphE6.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgE6GuardSignsForced`](../Theoretical/Semantic/SemanticGraphE6.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgE6TargetSignsForced`](../Theoretical/Semantic/SemanticGraphE6.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgE6ForcedPairs`](../Theoretical/Semantic/SemanticGraphE6.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgE6WitnessSignsCard`](../Theoretical/Semantic/SemanticGraphE6.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgE6BudgetLowerAndStructure`](../Theoretical/Semantic/SemanticGraphE6.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgE6BudgetIffQbf`](../Theoretical/Semantic/SemanticGraphE6.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgMinCertGraphSigmaThreeHard`](../Theoretical/Semantic/SemanticGraphE6.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgMinCertGraphSigmaThreeComplete`](../Theoretical/Semantic/SemanticGraphE6.lean) | H.3 | E1–E7, semantic-graph PH completeness, approximation barriers, CEGIS, and witness transformers. |
| [`sgCompressionGapRawComputes`](../Theoretical/Semantic/SemanticGraphE7.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgCompressionGapRawSystem`](../Theoretical/Semantic/SemanticGraphE7.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgCompressionGapRawMinSigns`](../Theoretical/Semantic/SemanticGraphE7.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgCompressionGapRawRankGap`](../Theoretical/Semantic/SemanticGraphE7.lean) | H.4 | E1–E7, semantic-graph PH completeness, approximation barriers, CEGIS, and witness transformers. |
| [`sgSemanticConflictCardLe`](../Theoretical/Semantic/SemanticGraphE7.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgCegisTerminationBound`](../Theoretical/Semantic/SemanticGraphE7.lean) | H.4 | E1–E7, semantic-graph PH completeness, approximation barriers, CEGIS, and witness transformers. |
| [`sgCounterexamplePrefixInSigmaTwo`](../Theoretical/Semantic/SemanticGraphE7.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgGreedyDeleteMinimal`](../Theoretical/Semantic/SemanticGraphE7.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgCounterexampleSearchMachine`](../Theoretical/Semantic/SemanticGraphE7.lean) | H.4 | E1–E7, semantic-graph PH completeness, approximation barriers, CEGIS, and witness transformers. |
| [`sgGreedyDeleteMachine`](../Theoretical/Semantic/SemanticGraphE7.lean) | H.1–H.4 | E1–E7, semantic-graph PH completeness, approximation barriers, CEGIS, and witness transformers. |
| [`sgSyntacticSignsRespects`](../Theoretical/Semantic/SemanticGraphE7.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgSyntacticGraphBitsComputes`](../Theoretical/Semantic/SemanticGraphE7.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgSyntacticParityExample`](../Theoretical/Semantic/SemanticGraphE7.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgWitnessTransformerSoundImpRelValid`](../Theoretical/Semantic/SemanticGraphE7.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgWitnessTransformerNotInNp`](../Theoretical/Semantic/SemanticGraphE7.lean) | H.1–H.4 | Semantic dependency extraction, approximation gap, completion, or CEGIS. |
| [`sgShortRelValidCertCollapse`](../Theoretical/Semantic/SemanticGraphE7.lean) | H.4 | E1–E7, semantic-graph PH completeness, approximation barriers, CEGIS, and witness transformers. |
| [`g1ReadGameEncode`](../Theoretical/Games/GameComplexityG1Bank.lean) | I.1 | Succinct two-prover game encoding and compilation to global rank. |
| [`g1CompileGameSize`](../Theoretical/Games/GameComplexityG1.lean) | I.1 | Succinct two-prover game encoding and compilation to global rank. |
| [`g1CompileOutputZero`](../Theoretical/Games/GameComplexityG1.lean) | I.1 | Succinct two-prover game encoding and compilation to global rank. |
| [`g1CompileOutputOnes`](../Theoretical/Games/GameComplexityG1.lean) | I.1 | Succinct two-prover game encoding and compilation to global rank. |
| [`g1CompileGameRank`](../Theoretical/Games/GameComplexityG1.lean) | I.1 | G1–G5, succinct games, probe wrappers, MIN-RANK completeness, and Williams `ACC ∘ THR` barriers. |
| [`g1CompileGamePolytime`](../Theoretical/Games/GameComplexityG1.lean) | I.1 | G1–G5, succinct games, probe wrappers, MIN-RANK completeness, and Williams `ACC ∘ THR` barriers. |
| [`g2NsubexpSubsetNexp`](../Theoretical/Games/GameComplexityG2.lean) | I.2 | Global-rank polynomial-factor gap, approximation, and certificate barriers. |
| [`g2NsubexpClosedUnderGenerator`](../Theoretical/Games/GameComplexityG2.lean) | I.2 | Global-rank polynomial-factor gap, approximation, and certificate barriers. |
| [`g2ExpGap`](../Theoretical/Games/GameComplexityG2.lean) | I.2 | Global-rank polynomial-factor gap, approximation, and certificate barriers. |
| [`g2PolyFactorGap`](../Theoretical/Games/GameComplexityG2.lean) | I.2 | Global-rank polynomial-factor gap, approximation, and certificate barriers. |
| [`g2NoPolyApprox`](../Theoretical/Games/GameComplexityG2.lean) | I.2 | G1–G5, succinct games, probe wrappers, MIN-RANK completeness, and Williams `ACC ∘ THR` barriers. |
| [`g2NoShortNpCertificates`](../Theoretical/Games/GameComplexityG2.lean) | I.2 | Global-rank polynomial-factor gap, approximation, and certificate barriers. |
| [`g2NoNsubexpSeparator`](../Theoretical/Games/GameComplexityG2.lean) | I.2 | G1–G5, succinct games, probe wrappers, MIN-RANK completeness, and Williams `ACC ∘ THR` barriers. |
| [`g3ProbeForcesCoreNoLast`](../Theoretical/Games/GameComplexityG3.lean) | I.3 | Semantic probe wrapper preserving optimal certified rank and q = 3 counterexample. |
| [`g3ProbeForcesCore`](../Theoretical/Games/GameComplexityG3.lean) | I.3 | Semantic probe wrapper preserving optimal certified rank and q = 3 counterexample. |
| [`g3ProbeH0NoLastRespects`](../Theoretical/Games/GameComplexityG3.lean) | I.3 | Semantic probe wrapper preserving optimal certified rank and q = 3 counterexample. |
| [`g3ProbeH0Respects`](../Theoretical/Games/GameComplexityG3.lean) | I.3 | Semantic probe wrapper preserving optimal certified rank and q = 3 counterexample. |
| [`g3ProbeCanonicalZero`](../Theoretical/Games/GameComplexityG3.lean) | I.3 | Semantic probe wrapper preserving optimal certified rank and q = 3 counterexample. |
| [`g3ProbeMuGeRank`](../Theoretical/Games/GameComplexityG3.lean) | I.3 | Semantic probe wrapper preserving optimal certified rank and q = 3 counterexample. |
| [`g3ProbeMuEqRankOfSeparated`](../Theoretical/Games/GameComplexityG3.lean) | I.3 | Semantic probe wrapper preserving optimal certified rank and q = 3 counterexample. |
| [`g3ProbeMuEqGameRank`](../Theoretical/Games/GameComplexityG3.lean) | I.3 | Semantic probe wrapper preserving optimal certified rank and q = 3 counterexample. |
| [`g3ProbeSingleNodeCounterexample`](../Theoretical/Games/GameComplexityG3.lean) | I.3 | G1–G5, succinct games, probe wrappers, MIN-RANK completeness, and Williams `ACC ∘ THR` barriers. |
| [`g3ProbeNoLastMuEqRank`](../Theoretical/Games/GameComplexityG3.lean) | I.3 | G1–G5, succinct games, probe wrappers, MIN-RANK completeness, and Williams `ACC ∘ THR` barriers. |
| [`g3ReadMinRankEncode`](../Theoretical/Games/GameComplexityG3Compile.lean) | I.3 | Semantic probe wrapper preserving optimal certified rank and q = 3 counterexample. |
| [`g3MinRankAtLeastIffOptimal`](../Theoretical/Games/GameComplexityG3Compile.lean) | I.3 | Semantic probe wrapper preserving optimal certified rank and q = 3 counterexample. |
| [`g3CompileProbeActualSizes`](../Theoretical/Games/GameComplexityG3Compile.lean) | I.3 | Semantic probe wrapper preserving optimal certified rank and q = 3 counterexample. |
| [`g3CompileProbeMinRankIsLastBit`](../Theoretical/Games/GameComplexityG3Compile.lean) | I.3 | Semantic probe wrapper preserving optimal certified rank and q = 3 counterexample. |
| [`g3CompileProbeMinRankMuEqGame`](../Theoretical/Games/GameComplexityG3Compile.lean) | I.3 | Semantic probe wrapper preserving optimal certified rank and q = 3 counterexample. |
| [`g3CompileProbeMinRankPolytime`](../Theoretical/Games/GameComplexityG3Compile.lean) | I.3 | Semantic probe wrapper preserving optimal certified rank and q = 3 counterexample. |
| [`g3CompileProbeNoLastMinRankPolytime`](../Theoretical/Games/GameComplexityG3Compile.lean) | I.3 | Semantic probe wrapper preserving optimal certified rank and q = 3 counterexample. |
| [`g3CompileProbeActualPolytime`](../Theoretical/Games/GameComplexityG3Compile.lean) | I.3 | Semantic probe wrapper preserving optimal certified rank and q = 3 counterexample. |
| [`g3CompileProbeNoLastActualPolytime`](../Theoretical/Games/GameComplexityG3Compile.lean) | I.3 | G1–G5, succinct games, probe wrappers, MIN-RANK completeness, and Williams `ACC ∘ THR` barriers. |
| [`g4MinRankHighInNexp`](../Theoretical/Games/GameComplexityG4.lean) | I.4 | MIN-RANK-HIGH/LOW completeness and gap barriers. |
| [`g4MinRankHighLastBitInNexp`](../Theoretical/Games/GameComplexityG4.lean) | I.4 | MIN-RANK-HIGH/LOW completeness and gap barriers. |
| [`g4MinRankLowInConexp`](../Theoretical/Games/GameComplexityG4.lean) | I.4 | MIN-RANK-HIGH/LOW completeness and gap barriers. |
| [`g4ExpGap`](../Theoretical/Games/GameComplexityG4.lean) | I.4 | MIN-RANK-HIGH/LOW completeness and gap barriers. |
| [`g4MinRankHighLastBitNexpHard`](../Theoretical/Games/GameComplexityG4.lean) | I.4 | MIN-RANK-HIGH/LOW completeness and gap barriers. |
| [`g4MinRankHighLastBitNexpComplete`](../Theoretical/Games/GameComplexityG4.lean) | I.4 | MIN-RANK-HIGH/LOW completeness and gap barriers. |
| [`g4MinRankHighNexpHard`](../Theoretical/Games/GameComplexityG4.lean) | I.4 | MIN-RANK-HIGH/LOW completeness and gap barriers. |
| [`g4MinRankHighNexpComplete`](../Theoretical/Games/GameComplexityG4.lean) | I.4 | G1–G5, succinct games, probe wrappers, MIN-RANK completeness, and Williams `ACC ∘ THR` barriers. |
| [`g4MinRankLowConexpHard`](../Theoretical/Games/GameComplexityG4.lean) | I.4 | MIN-RANK-HIGH/LOW completeness and gap barriers. |
| [`g4MinRankLowConexpComplete`](../Theoretical/Games/GameComplexityG4.lean) | I.4 | G1–G5, succinct games, probe wrappers, MIN-RANK completeness, and Williams `ACC ∘ THR` barriers. |
| [`g4PolyFactorGapLastBit`](../Theoretical/Games/GameComplexityG4.lean) | I.4 | MIN-RANK-HIGH/LOW completeness and gap barriers. |
| [`g4PolyFactorGap`](../Theoretical/Games/GameComplexityG4.lean) | I.4 | MIN-RANK-HIGH/LOW completeness and gap barriers. |
| [`g4NoPolyApproxLastBit`](../Theoretical/Games/GameComplexityG4.lean) | I.4 | MIN-RANK-HIGH/LOW completeness and gap barriers. |
| [`g4NoPolyApprox`](../Theoretical/Games/GameComplexityG4.lean) | I.4 | MIN-RANK-HIGH/LOW completeness and gap barriers. |
| [`g4NoShortNpCertificatesLastBit`](../Theoretical/Games/GameComplexityG4.lean) | I.4 | MIN-RANK-HIGH/LOW completeness and gap barriers. |
| [`g4NoShortNpCertificates`](../Theoretical/Games/GameComplexityG4.lean) | I.4 | MIN-RANK-HIGH/LOW completeness and gap barriers. |
| [`g4NoNsubexpSeparatorLastBit`](../Theoretical/Games/GameComplexityG4.lean) | I.4 | MIN-RANK-HIGH/LOW completeness and gap barriers. |
| [`g4NoNsubexpSeparator`](../Theoretical/Games/GameComplexityG4.lean) | I.4 | MIN-RANK-HIGH/LOW completeness and gap barriers. |
| [`g5ThresholdGateCompProjection`](../Theoretical/Games/GameComplexityG5.lean) | I.5 | Fixed-topology projection reduction and Williams ACC ∘ THR circuit barrier. |
| [`g5AccThrCompProjection`](../Theoretical/Games/GameComplexityG5.lean) | I.5 | Fixed-topology projection reduction and Williams ACC ∘ THR circuit barrier. |
| [`g5QuasipolyAccThrClosedUnderProjection`](../Theoretical/Games/GameComplexityG5.lean) | I.5 | Fixed-topology projection reduction and Williams ACC ∘ THR circuit barrier. |
| [`g5ProjectionToGlobalGap`](../Theoretical/Games/GameComplexityG5.lean) | I.5 | Fixed-topology projection reduction and Williams ACC ∘ THR circuit barrier. |
| [`g5ProjectionToMinRankLastBitGap`](../Theoretical/Games/GameComplexityG5.lean) | I.5 | Fixed-topology projection reduction and Williams ACC ∘ THR circuit barrier. |
| [`g5ProjectionToMinRankGap`](../Theoretical/Games/GameComplexityG5.lean) | I.5 | Fixed-topology projection reduction and Williams ACC ∘ THR circuit barrier. |
| [`g5NoQpAccthrGlobalGap`](../Theoretical/Games/GameComplexityG5.lean) | I.5 | G1–G5, succinct games, probe wrappers, MIN-RANK completeness, and Williams `ACC ∘ THR` barriers. |
| [`g5NoQpAccthrMinRankLastBitGap`](../Theoretical/Games/GameComplexityG5.lean) | I.5 | Fixed-topology projection reduction and Williams ACC ∘ THR circuit barrier. |
| [`g5NoQpAccthrMinRankGap`](../Theoretical/Games/GameComplexityG5.lean) | I.5 | Fixed-topology projection reduction and Williams ACC ∘ THR circuit barrier. |
| [`g5NoQpAccthrGlobalEstimator`](../Theoretical/Games/GameComplexityG5.lean) | I.5 | Fixed-topology projection reduction and Williams ACC ∘ THR circuit barrier. |
| [`g5NoQpAccthrMinRankEstimator`](../Theoretical/Games/GameComplexityG5.lean) | I.5 | G1–G5, succinct games, probe wrappers, MIN-RANK completeness, and Williams `ACC ∘ THR` barriers. |
| [`r1TotalizeExact`](../Theoretical/Reverse/ReverseGameR1.lean) | J.1 | R1–R5, reverse game compilation, strategy repair, affine/metric reductions, MIP mixture, and bit decisions. |
| [`r1BlockGraphCompilation`](../Theoretical/Reverse/ReverseGameR1Emit.lean) | J.1 | R1–R5, reverse game compilation, strategy repair, affine/metric reductions, MIP mixture, and bit decisions. |
| [`r2ConflictGameAndRepair`](../Theoretical/Reverse/ReverseGameR2Emit.lean) | J.2 | R1–R5, reverse game compilation, strategy repair, affine/metric reductions, MIP mixture, and bit decisions. |
| [`r3BidirectionalAffineAndMetric`](../Theoretical/Reverse/ReverseGameR3Metric.lean) | J.3 | R1–R5, reverse game compilation, strategy repair, affine/metric reductions, MIP mixture, and bit decisions. |
| [`r4UniformMIPMixture`](../Theoretical/Reverse/ReverseGameR4Mix.lean) | J.4 | R1–R5, reverse game compilation, strategy repair, affine/metric reductions, MIP mixture, and bit decisions. |
| [`r4MetricCompleteness`](../Theoretical/Reverse/ReverseGameR4.lean) | J.4 | R1–R5, reverse game compilation, strategy repair, affine/metric reductions, MIP mixture, and bit decisions. |
| [`r4ThresholdLanguagesInNEXP`](../Theoretical/Reverse/ReverseGameR4.lean) | J.1–J.5 | R1–R5, reverse game compilation, strategy repair, affine/metric reductions, MIP mixture, and bit decisions. |
| [`r5BitDecisionCompleteness`](../Theoretical/Reverse/ReverseGameR5.lean) | J.5 | R1–R5, reverse game compilation, strategy repair, affine/metric reductions, MIP mixture, and bit decisions. |
| [`fixedModBridgeUniformCheckableToH2`](../Theoretical/Hierarchy/FixedMod/FixedModH2Bridge.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModBridgeAkLownessOfH2`](../Theoretical/Hierarchy/FixedMod/FixedModH2Bridge.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModBridgeH2CollapseOfEqualities`](../Theoretical/Hierarchy/FixedMod/FixedModH2Bridge.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`fixedModBridgeFixedModH2Collapse`](../Theoretical/Hierarchy/FixedMod/FixedModH2Bridge.lean) | F.2 | Fixed-modulus uniform Toda–Ogiwara, `𝔽_{p^h}` checker, and H2 collapse. |
| [`fixedModBridgeFixedModH2CollapseOfClass`](../Theoretical/Hierarchy/FixedMod/FixedModH2Bridge.lean) | F.1–F.2 | Fixed-modulus Toda–Ogiwara reduction, field checker, or H2 collapse. |
| [`rgBridgeProbePreservingCompilerExists`](../Theoretical/Reverse/ReverseGameBridge.lean) | J.4–J.5 | Bridge discharging ProbePreservingCompiler via G3's probe wrapper. |
| [`rgBridgeR4MetricCompleteMinRankDefault`](../Theoretical/Reverse/ReverseGameBridge.lean) | J.4 | R1–R5, reverse game compilation, strategy repair, affine/metric reductions, MIP mixture, and bit decisions. |
| [`rgBridgeR5PnexpCompleteMinRankDefault`](../Theoretical/Reverse/ReverseGameBridge.lean) | J.5 | R1–R5, reverse game compilation, strategy repair, affine/metric reductions, MIP mixture, and bit decisions. |
| [`lcTvNonneg`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcTvBernoulli`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcTvEventDiff`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcExecExpectDiffLe`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcTvTranscriptLe`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcTvTranscriptLeOccupancy`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1 | Local certification, maximal coupling, GS86/BM88/BHZ, and Corollaries 1–2. |
| [`lcAvgTvTranscriptLe`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcDecisionExpectDiffLe`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcDecisionHitProbLeCounting`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcDiscProbApprox`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcDiscEvalEqExecExpect`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcFuzzySingleCount`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcFuzzyTreeBound`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1 | Local certification, maximal coupling, GS86/BM88/BHZ, and Corollaries 1–2. |
| [`lcThresholdGapIneq`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcFirstErrorSoundness`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcFirstErrorSoundnessNat`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcHonestCompletenessNat`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcLocalCertBudgetCombine`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcDiscCouplingTv`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcDiscBadEventBound`](../Theoretical/LocalCert/LocalCertCoupling.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcAmMajorityAmplifyPowTwo`](../Theoretical/LocalCert/LocalCertAMAM.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcAmConstantGapToThird`](../Theoretical/LocalCert/LocalCertAMAM.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcAmOfConstantGap`](../Theoretical/LocalCert/LocalCertAMAM.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcAmamGapToAm`](../Theoretical/LocalCert/LocalCertAMAM.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcAmamSubsetAm`](../Theoretical/LocalCert/LocalCertAMAM.lean) | L.2 | Local certification, maximal coupling, GS86/BM88/BHZ, and Corollaries 1–2. |
| [`lcAmamValueToGap`](../Theoretical/LocalCert/LocalCertAMAM.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcAmOfEventually`](../Theoretical/LocalCert/LocalCertAMAM.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcAffineHashUniform`](../Theoretical/LocalCert/LocalCertHash.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcAffineHashPairwise`](../Theoretical/LocalCert/LocalCertHash.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcAffineHashHitComplete`](../Theoretical/LocalCert/LocalCertHash.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcAffineHashHitSound`](../Theoretical/LocalCert/LocalCertHash.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcGs86TrialCorrect`](../Theoretical/LocalCert/LocalCertHash.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcGs86CheckCorrect`](../Theoretical/LocalCert/LocalCertHash.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcGs86Counts`](../Theoretical/LocalCert/LocalCertHash.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcGs86TrialWriter`](../Theoretical/LocalCert/LocalCertHash.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcGs86CheckWriter`](../Theoretical/LocalCert/LocalCertHash.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcApproxUpperBoundAmplify`](../Theoretical/LocalCert/LocalCertHash.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcApproxUpperBoundAmpCounts`](../Theoretical/LocalCert/LocalCertHash.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcApproxUpperBoundAmpWriter`](../Theoretical/LocalCert/LocalCertHash.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcGs86ComplementUpper`](../Theoretical/LocalCert/LocalCertHash.lean) | L.2 | Local certification, maximal coupling, GS86/BM88/BHZ, and Corollaries 1–2. |
| [`lcLocalCertCorollary1Budget`](../Theoretical/LocalCert/LocalCertProtocol.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcLocalCertCorollary1AmCoam`](../Theoretical/LocalCert/LocalCertProtocol.lean) | L.2 | Local certification, maximal coupling, GS86/BM88/BHZ, and Corollaries 1–2. |
| [`lcNpSubsetAm`](../Theoretical/LocalCert/LocalCertBHZ.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcAmClosedManyOne`](../Theoretical/LocalCert/LocalCertBHZ.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcCoamSatImpliesAmInterCoamSat`](../Theoretical/LocalCert/LocalCertBHZ.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcLowSatImpliesPhCollapse`](../Theoretical/LocalCert/LocalCertBHZ.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcBhzOfNpHard`](../Theoretical/LocalCert/LocalCertBHZ.lean) | L.2 | Local certification, maximal coupling, GS86/BM88/BHZ, and Corollaries 1–2. |
| [`lcLocalCertNpHardCollapse`](../Theoretical/LocalCert/LocalCertBHZ.lean) | L.1–L.2 | Local certification, maximal coupling, GS86/BM88/BHZ, and Corollaries 1–2. |
| [`lcBppOracleSubsetSigmaTwoOracle`](../Theoretical/LocalCert/LocalCertBHZ.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcOccupancyHitBound`](../Theoretical/LocalCert/LocalCertOccupancy.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcContextOccupancyHitBound`](../Theoretical/LocalCert/LocalCertOccupancy.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcVariableQueryHitBound`](../Theoretical/LocalCert/LocalCertOccupancy.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcSecondOrderHitBound`](../Theoretical/LocalCert/LocalCertOccupancy.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcSecondOrderSharpDensity`](../Theoretical/LocalCert/LocalCertOccupancy.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcSecondMomentConvex`](../Theoretical/LocalCert/LocalCertOccupancy.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcRenyiHitBound`](../Theoretical/LocalCert/LocalCertOccupancy.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcRenyiOccupancyBinaryDivergence`](../Theoretical/LocalCert/LocalCertOccupancy.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcSecondOrderEscapeLb`](../Theoretical/LocalCert/LocalCertOccupancy.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcRenyiEscapeLb`](../Theoretical/LocalCert/LocalCertOccupancy.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcLocalCertContrapositiveHit`](../Theoretical/LocalCert/LocalCertOccupancy.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcLocalCertEscapeConcentration`](../Theoretical/LocalCert/LocalCertOccupancy.lean) | L.2 | Local certification, maximal coupling, GS86/BM88/BHZ, and Corollaries 1–2. |
| [`lcSoftErrorTvBound`](../Theoretical/LocalCert/LocalCertOccupancy.lean) | L.1 | Local certification, maximal coupling, GS86/BM88/BHZ, and Corollaries 1–2. |
| [`lcRsrBatchTwoSidedAdvice`](../Theoretical/LocalCert/LocalCertComplexity.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcRelativizedBppSatTrans`](../Theoretical/LocalCert/LocalCertComplexity.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcZppNpOfPhEqSigmaTwoBpp`](../Theoretical/LocalCert/LocalCertComplexity.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcCollapseOfLowAndBpp`](../Theoretical/LocalCert/LocalCertComplexity.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcLocalCertCorollary2`](../Theoretical/LocalCert/LocalCertComplexity.lean) | L.2 | Local certification, maximal coupling, GS86/BM88/BHZ, and Corollaries 1–2. |
| [`lcLocalCertCorollary2WithBp`](../Theoretical/LocalCert/LocalCertComplexity.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`lcLocalCertCorollary2Npsv`](../Theoretical/LocalCert/LocalCertComplexity.lean) | L.2 | Local certification, maximal coupling, GS86/BM88/BHZ, and Corollaries 1–2. |
| [`lcLocalCertCorollary2NpsvWithBp`](../Theoretical/LocalCert/LocalCertComplexity.lean) | L.1–L.2 | Local certification coupling, GS86/BM88/BHZ, occupancy bounds, or Corollaries 1–2. |
| [`wlGaussKernelSpec`](../Theoretical/WeakList/WeakListGauss.lean) | K.1 | L1–L3, weak-list decoding, pinned curves, trajectory uniqueness, de-advised parity, and Goldreich–Levin. |
| [`wlWeightedMonomialListCardGe`](../Theoretical/WeakList/WeakListGauss.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlPolyModSpec`](../Theoretical/WeakList/WeakListRoots.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlPolyGcdDvdIff`](../Theoretical/WeakList/WeakListRoots.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlPolyTraceSpec`](../Theoretical/WeakList/WeakListRoots.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlTraceZeroCountEq`](../Theoretical/WeakList/WeakListRoots.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlCzRootsSpec`](../Theoretical/WeakList/WeakListRoots.lean) | K.1 | L1–L3, weak-list decoding, pinned curves, trajectory uniqueness, de-advised parity, and Goldreich–Levin. |
| [`wlSudanVanishing`](../Theoretical/WeakList/WeakListAlgebra.lean) | K.1 | L1–L3, weak-list decoding, pinned curves, trajectory uniqueness, de-advised parity, and Goldreich–Levin. |
| [`wlSudanRootCardLe`](../Theoretical/WeakList/WeakListAlgebra.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlSudanMultiplicityStep`](../Theoretical/WeakList/WeakListAlgebra.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlFilterUniqueRootSpecSome`](../Theoretical/WeakList/WeakListAlgebra.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlPinnedCurveFormula`](../Theoretical/WeakList/WeakListCurve.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlPinnedCurveEvalAtT₀`](../Theoretical/WeakList/WeakListCurve.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlPinnedCurveMarginal`](../Theoretical/WeakList/WeakListCurve.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlPinnedCurveMarginalReal`](../Theoretical/WeakList/WeakListCurve.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlPinnedCurveWithZeroMarginalIndep`](../Theoretical/WeakList/WeakListCurve.lean) | K.1 | L1–L3, weak-list decoding, pinned curves, trajectory uniqueness, de-advised parity, and Goldreich–Levin. |
| [`wlPairwiseBoolChebyshev`](../Theoretical/WeakList/WeakListCurve.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlQuadCurveHitBound`](../Theoretical/WeakList/WeakListCurve.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlFilterUniqueRootCollisionBound`](../Theoretical/WeakList/WeakListCurve.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlCurveDecodeErrorBound`](../Theoretical/WeakList/WeakListCurve.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlLocalDecoderErrorBound`](../Theoretical/WeakList/WeakListCurve.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlSharedCheckpointErrorBound`](../Theoretical/WeakList/WeakListCurve.lean) | K.1–K.3 | L1–L3, weak-list decoding, pinned curves, trajectory uniqueness, de-advised parity, and Goldreich–Levin. |
| [`wlSudanParamsValid`](../Theoretical/WeakList/WeakListCurve.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlSudanL1ErrorLt`](../Theoretical/WeakList/WeakListCurve.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlSudanL3ErrorLt`](../Theoretical/WeakList/WeakListCurve.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlRejectionSamplingError`](../Theoretical/WeakList/WeakListCurve.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlQuotientFastInv`](../Theoretical/WeakList/WeakListAlgo.lean) | K.1 | L1–L3, weak-list decoding, pinned curves, trajectory uniqueness, de-advised parity, and Goldreich–Levin. |
| [`wlHomOfBinary`](../Theoretical/WeakList/WeakListAlgo.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlBinAbscissasInjNonzero`](../Theoretical/WeakList/WeakListAlgo.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlCheckpointFixing`](../Theoretical/WeakList/WeakListL1Helper.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlMajorityOptAmplify`](../Theoretical/WeakList/WeakListL1Helper.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlFeigenbaumFortnowTwoSidedAdvice`](../Theoretical/WeakList/WeakListL1Helper.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL1TwoSidedAdvice`](../Theoretical/WeakList/WeakListL1.lean) | K.2 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlRandomizedWithInSigmaTwoOracle`](../Theoretical/WeakList/WeakListL1.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL1CollapsePh`](../Theoretical/WeakList/WeakListL1.lean) | K.2 | L1–L3, weak-list decoding, pinned curves, trajectory uniqueness, de-advised parity, and Goldreich–Levin. |
| [`wlL1CollapsePhBpp`](../Theoretical/WeakList/WeakListL1.lean) | K.2 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL1CollapsePhParity`](../Theoretical/WeakList/WeakListL1.lean) | K.2 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL1CollapseZpp`](../Theoretical/WeakList/WeakListL1.lean) | K.2 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL1CollapsePp`](../Theoretical/WeakList/WeakListL1.lean) | K.2 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL2TrajectoryUniqueness`](../Theoretical/WeakList/WeakListL2.lean) | K.2 | L1–L3, weak-list decoding, pinned curves, trajectory uniqueness, de-advised parity, and Goldreich–Levin. |
| [`wlCertExistsInNp`](../Theoretical/WeakList/WeakListL2.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlCertBitInNp`](../Theoretical/WeakList/WeakListL2.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL2TwoSidedAdvice`](../Theoretical/WeakList/WeakListL2.lean) | K.2 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL2CollapsePh`](../Theoretical/WeakList/WeakListL2.lean) | K.2 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL2CollapseZpp`](../Theoretical/WeakList/WeakListL2.lean) | K.2 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL2CollapsePp`](../Theoretical/WeakList/WeakListL2.lean) | K.2 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL2FrequentUnpredictable`](../Theoretical/WeakList/WeakListL2.lean) | K.2 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL2MinEntropySuperlog`](../Theoretical/WeakList/WeakListL2.lean) | K.2 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL2CondMinEntropySuperlog`](../Theoretical/WeakList/WeakListL2.lean) | K.2 | L1–L3, weak-list decoding, pinned curves, trajectory uniqueness, de-advised parity, and Goldreich–Levin. |
| [`wlL3BranchSoundness`](../Theoretical/WeakList/WeakListL3.lean) | K.2 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL3ParallelSoundness`](../Theoretical/WeakList/WeakListL3.lean) | K.2 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL3CopiesBound`](../Theoretical/WeakList/WeakListL3.lean) | K.2 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL3ParityBatch`](../Theoretical/WeakList/WeakListL3.lean) | K.2 | L1–L3, weak-list decoding, pinned curves, trajectory uniqueness, de-advised parity, and Goldreich–Levin. |
| [`wlL3CollapseUnconditional`](../Theoretical/WeakList/WeakListL3.lean) | K.2 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL3Collapse`](../Theoretical/WeakList/WeakListL3.lean) | K.2 | L1–L3, weak-list decoding, pinned curves, trajectory uniqueness, de-advised parity, and Goldreich–Levin. |
| [`wlExpFieldAdequate`](../Theoretical/WeakList/WeakListL3.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL3CollapseExpField`](../Theoretical/WeakList/WeakListL3.lean) | K.2 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL2L3UniformParityBatch`](../Theoretical/WeakList/WeakListL3.lean) | K.2 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlL2L3UniformParityCollapse`](../Theoretical/WeakList/WeakListL3.lean) | K.2 | L1–L3, weak-list decoding, pinned curves, trajectory uniqueness, de-advised parity, and Goldreich–Levin. |
| [`wlNonnegDensityShift`](../Theoretical/WeakList/WeakListShift.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlSignedDensityClipTransfer`](../Theoretical/WeakList/WeakListShift.lean) | K.3 | L1–L3, weak-list decoding, pinned curves, trajectory uniqueness, de-advised parity, and Goldreich–Levin. |
| [`wlRelativeErrorRatioBound`](../Theoretical/WeakList/WeakListShift.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlSignedDensityApproxRounding`](../Theoretical/WeakList/WeakListShift.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlGoldreichLevinPairwiseIndep`](../Theoretical/WeakList/WeakListShift.lean) | K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlGoldreichLevinBitError`](../Theoretical/WeakList/WeakListShift.lean) | K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |
| [`wlGoldreichLevinListHit`](../Theoretical/WeakList/WeakListShift.lean) | K.3 | L1–L3, weak-list decoding, pinned curves, trajectory uniqueness, de-advised parity, and Goldreich–Levin. |
| [`wlCorrelationAveraging`](../Theoretical/WeakList/WeakListShift.lean) | K.1–K.3 | Weak-list algebraic decoding, pinned curves, trajectory prediction, or Goldreich–Levin. |

## Reproduction

Follow [README.md](../README.md) to run the default build, the five finite-machine check scripts, the separate `Challenge` comparison (`Audit/CompareStatements.lean`), and the nanoda replay (`Audit/CheckNanoda.lean`). [Challenge.lean](../Challenge.lean) contains 1,649 statement-only `sorry` placeholders and is excluded from the default build targets in [lakefile.toml](../lakefile.toml).
