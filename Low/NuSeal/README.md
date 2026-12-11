# NuSeal public-key encryption

NuSeal reduces gap exact cover to worst-case legal short-key recovery. The scalar scheme has finite correctness, CPA and CCA2 bounds. The theoretical construction uses indistinguishability obfuscation (iO) and two-message oblivious transfer (OT) to turn a distinguisher on honest ciphertexts into a checked solver for the worst-case source problem.

## Paper

[paper.pdf](paper.pdf) by NuShen ([nushen1337@gmail.com](mailto:nushen1337@gmail.com)).

## Lean proof

All 33 numbered mathematical results in the paper have Lean counterparts. The [proof crosswalk](Audit/ProofCoverage.md) lists the 163 audited declarations and specifies the machine models covered by K.1.

**1. Read the statements.** [Statement.lean](Statement.lean) and [Statement/NumericalGoals.lean](Statement/NumericalGoals.lean) specify the scalar targets. [Solution.lean](Solution.lean) imports their proofs. [Theoretical.lean](Theoretical.lean) imports the theoretical proofs. Use separate Lean files to study the two developments, since both define `NuSeal.BinaryMatrix`.

<details>
<summary>Numbered results in the paper</summary>

| Result | Lean counterparts |
| --- | --- |
| A.1 · Scalar support and signed-key gap | [Solution.scalar_family_gap](Paper/Calibration.lean), [Solution.finite_key_support](Paper/KeySupport.lean), [Paper.zero_padded_batch_support_iff](Paper/KeySupport.lean) |
| B.1 · Per-key batch correctness | [Solution.scalar_correctness_273](Paper/NativeProfile.lean) |
| B.2 · One-batch CPA | [Solution.scalar_chosen_cpa_774](Paper/KeyDistance.lean) |
| C.1 · Adaptive scalar CCA2 | [Solution.adaptive_cca2](Paper/CCAEndToEnd.lean), [Solution.scalar_cca2_774](Paper/KeyDistance.lean) |
| D.2 · Exact-cover to normalized source | [positive_atMost_to_original_checks](Theoretical/Transfer/PositiveExactCoverAdapter.lean) |
| E.1 · No wrap and quotient-ring correspondence | [generated_source_verifier_core_equivalence](Theoretical/Transfer/ExecutableVerifier.lean) |
| E.2 · Bounded module preimages | [source_family_matrix_core_equivalence](Theoretical/Transfer/RingEncoding.lean), [constant_coefficient_core](Theoretical/Transfer/RingEncoding.lean) |
| F.1 · Closed support interface | [exists_base_source_interface](Theoretical/Source/SupportConstructedMap.lean) |
| F.2 · Clause count and satisfiability | [supportClauses_length](Theoretical/Source/SupportCNFBridge.lean), [supportCNF_satisfiable_iff](Theoretical/Source/SupportCNFBridge.lean) |
| F.3 · Small cover and universe size | [small_cover_contains_pair](Theoretical/Transfer/SmallPartitionSystem.lean), [points_card_le](Theoretical/Transfer/SmallPartitionSystem.lean) |
| F.4 · Covering support and squared norm | [integer_solution_support_covers](Theoretical/Source/SourcePromiseExactCover.lean), [support_card_le_norm](Theoretical/Source/SourcePromiseExactCover.lean) |
| G.1 · Every short answer is an execution | [every_answer_canonical](Theoretical/Compiler/CompilerCanonical.lean) |
| G.2 · Decryption-law preservation | [honestDecrypt_tape_law](Theoretical/Transfer/OriginalOuterCorrectnessHonest.lean) |
| G.3 · Honest reliability | [honestKey_error_lt](Theoretical/Transfer/Encoded/EncodedOriginalNativeReliability.lean) |
| G.4 · Parsimonious compiler | [matrix_answer_reconstruction](Theoretical/Transfer/NativeInterfaceRoots.lean), [acceptedEquiv](Theoretical/Compiler/EveryAnswerInterface.lean) |
| G.5 · Reference-game security | [classical_ind_from_reference_primitives](Theoretical/Primitives/NativePrimitiveCorrespondence.lean), [quantum_ind_from_reference_primitives](Theoretical/Primitives/NativePrimitiveCorrespondence.lean) |
| H.1 · Canonical raw answers | [every_answer_canonical](Theoretical/Compiler/CompilerCanonical.lean) |
| H.2 · Composition and distribution preservation | [compose, uniform_transport, tv_transport](Theoretical/Compiler/EveryAnswerInterface.lean), [checked_success_probability](Theoretical/Compiler/EveryAnswerProbability.lean) |
| H.3 · Two-endpoint refinement | [gap_refinement](Theoretical/Primitives/PrimitiveLawRefinement.lean) |
| H.4 · Executable prime selection | [executablePrimeAbove_eq](Theoretical/Transfer/ExecutablePrimeSelection.lean) |
| I.1 · Worst-case transfer on productive indices | [actual_program_eventually_returns_checked_answer](Theoretical/Transfer/Encoded/EncodedOriginalSearchClassicalEventual.lean), [quantum variant](Theoretical/Transfer/Encoded/EncodedOriginalSearchEventual.lean) |
| I.2 · Ciphertext indistinguishability | [classical and quantum IND](Theoretical/Transfer/CompletedSourceInterfaceRoots.lean) |
| I.3 · Public-witness and planted-point recovery | [classical and quantum recovery](Theoretical/Transfer/CompletedSourceInterfaceRoots.lean) |
| I.4 · Mean to useful mass | [good_key_mass_from_expectation](Theoretical/Probability/FiniteProbability.lean) |
| I.5 · Finite affine isolation | [affine_isolation_probability](Theoretical/Probability/IsolationMenu.lean) |
| I.6 · Disjoint OT first-message images | [first_supports_disjoint](Theoretical/Primitives/OTSupport.lean) |
| I.7 · Finite useful-decoder reduction | [finite_original_trial_bound, finite_conditional_reduction](Theoretical/Transfer/ReductionComposition.lean), [prescribed_trial_budget](Theoretical/Transfer/ReductionComposition.lean) |
| I.8 · Constructed all-coordinate menu | [native_all_menu_interfaces](Theoretical/Transfer/ConstructedSourceMenu.lean) |
| I.10 · Classical ROM CCA2 and checked source solver | [end_to_end](Theoretical/CCA2/Source/NativeCCASourceMain.lean), [negligible_on_legal_indices](Theoretical/CCA2/Source/NativeCCASourceCCA2.lean) |
| J.1 · Adaptive discrepancy | [native_finite_cca_bound](Theoretical/CCA2/Games/NativeCCANativeStatisticalBound.lean) |
| K.1 · Quantitative lower bound | [cca2_lower_bound](Theoretical/Bounds/NativeWorkLowerBound.lean), [degree_formula](Theoretical/Bounds/NativeWorkLowerBound.lean), [bit_ind_lower_bound](Theoretical/Bounds/NativeBitINDLowerBound.lean), [sequential_clock_lower_bound](Theoretical/Bounds/NativeClockedTime.lean), [plain_cca2_time_lower_bound](Theoretical/Bounds/NativeOracleK1.lean) |
| K.2 · Stretched-exponential advantage | [cca2_stretched](Theoretical/Bounds/NativeGapLowerBound.lean) |
| K.3 · Finite upper bound and endpoint | [cca2_upper, cca2_upper_stretched, cca2_upper_endpoint](Theoretical/Bounds/NativeCCAWorkUpper.lean) |

</details>

The paper cites Micciancio's gap exact-cover theorem for the hardness of the source promise.

| Result | Verified in Lean | Proved in the paper |
| --- | --- | --- |
| A.1 | The scalar reduction preserves YES and NO instances. A legal signed key yields a cover below the gap threshold. Lean also checks the sampler's support and the extension to a zero-padded batch. | The public-key support language is in NP. The prime search and binary encoding run in polynomial time. |
| D.2 | The normalization gives legal binary matrices with the stated rank bound. Lean checks witness construction for YES instances and rejection by the original verifier on NO instances. | The normalization and encoding give a deterministic polynomial-time reduction. |
| E.2 | The module equations lift to integer equations without wraparound. The constant-coefficient projection preserves the radius bound. | The module instance can be computed and encoded in polynomial time. Composing with D.2 gives NP-hardness. |

Both CCA2 bounds use a classical random oracle. The scalar bound uses decisional LWE. The theoretical bound uses iO and two-message OT. The stretched-exponential bounds use quantitative security assumptions for iO and OT.

[Audit/SizeTables.lean](Audit/SizeTables.lean) verifies the checkpoint at $N=16$ and the symbolic widths and lower bounds in Tables 1–3 and Appendix G. The operational secret size counts storage slots. Total byte counts depend on the compiler graph and primitive widths.

**2. Check the proofs.** With [elan](https://github.com/leanprover/elan) installed, run the following from this directory. The update command generates the local Lake manifest. The pinned complexitylib revision supplies the Mathlib pin.

```sh
lake --keep-toolchain update
lake exe cache get
lake --wfail build
lake env lean --run Audit/CheckScalarLaws.lean
lake env lean --run Audit/SizeTables.lean
```

To compare the archived statements with the scalar proofs, build the statement-only template separately.

```sh
lake build Challenge
lake env lean --run Audit/CompareStatements.lean
```

[Challenge.lean](Challenge.lean) produces 17 intentional `sorry` warnings in this separate build. The [scalar audit](Audit/PrintAxioms.lean), [CCA2 audit](Audit/TheoreticalSource.lean), and [circuit-bound audit](Audit/CircuitBounds.lean) accept only `propext`, `Classical.choice`, and `Quot.sound` for the proof roots they check.

**3. Recheck in nanoda.** Install the upstream nanoda revision used for this replay, then run the audit after the default build. This revision includes the fix for excessive memory use on Lean 4.35 exports.

```sh
cargo install --locked --git https://github.com/ammkrn/nanoda_lib --rev 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929 --bin nanoda_bin --root .lake/nanoda
lake env lean --run Audit/CheckNanoda.lean
```

The runner uses the pinned Lean toolchain's `leanexport` and selects the checker installed in `.lake/nanoda/bin` when present. Otherwise it uses the bundled `nanoda_bin`. It exports the audited scalar and theoretical theorem roots with their transitive dependencies in separate groups. The scalar roots come from [Audit/ScalarRoots.lean](Audit/ScalarRoots.lean). The [theoretical root list](Audit/TheoreticalRoots.lean) includes the circuit and time bounds and the size-table checks. Each group must pass with only `propext`, `Classical.choice`, and `Quot.sound` permitted. Pass `scalar` or `theoretical` after the filename to run one group. Each group uses a single worker to limit peak memory. The theoretical replay uses a larger worker stack for deep reductions. The exports and nanoda configuration are temporary files.

## License

See [LICENSE](LICENSE) and [OAI/LICENSE](OAI/LICENSE).
