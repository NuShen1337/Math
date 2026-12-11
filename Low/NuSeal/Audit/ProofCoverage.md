# Paper proof coverage

This audit follows the 39-page submission PDF. The nanoda root lists contain 163 declarations across two separate Lean environments. The scalar environment contains 69 theorems. The theoretical environment contains 92 theorems and two type-checked constructions, `ExactCompiler.acceptedEquiv` and `ExactCompiler.compose`. Both constructions carry the proof fields required by their types. Each root below was inspected in its imported Lean environment. The axiom allowlist is `propext`, `Classical.choice`, and `Quot.sound`.

## Paper statements

| Paper result | Scope of the formal result |
| --- | --- |
| A.1, p. 4 | Lean checks the scalar family’s YES and NO gap, signed-key soundness, the finite sampler’s support equivalence, and extension to a zero-padded batch. The paper cites Micciancio for the hardness of the source promise and gives the NP membership, prime-search, binary encoding and polynomial-time arguments in prose. |
| B.1–B.2, pp. 5–6 | The actual fixed-profile samplers are used. B.1 quantifies over every fixed legal key and every fixed seed, and bounds batch failure by $2^{-273}$. B.2 proves the concrete remainder $774\cdot2^{-1044}$ against a single batch CPA challenge in terms of the explicit decisional LWE game gap. |
| C.1, p. 7 | The adaptive coupling, full-packet exclusion, independent seed-list bound, one-batch CPA reduction and final numeric bound are checked in the classical random-oracle game. The stated inequality leaves the LWE game gap as a term. |
| D.1–D.2, p. 9 | D.1 is a hand-computed illustration. Lean checks the gap-preserving normalization and original verification checks used in D.2. The external NP-hardness input and the deterministic polynomial-encoding argument are in the text. |
| E.1–E.2, p. 10 | Lean checks the no-wrap correspondence, the module equations and the projection to a bounded integer witness. The paper obtains NP-hardness by composing with D.2 and gives the encoding-time argument. |
| F.1–F.4, pp. 11–12 | The formal support map is an actual nonuniform NAND circuit family with uniform polynomial bounds on sizes, plus the CNF and signed-cover lemmas. Uniform generation of these circuit descriptions is outside F.1. The PCP and repetition steps use imported checked library proofs. |
| G.1–G.5, pp. 17–21 | Every-answer reconstruction, exact law transport, honest reliability, the compiler equivalence and the reference-game implication are checked. G.2–G.3 use functionality premises. G.5 assumes the reference security and law-refinement premises for the supplied implementations. |
| H.1–H.4, pp. 23–25 | Canonical answers, exact compiler composition and transport, the finite two-endpoint inequality and executable prime selection are checked. |
| I.1–I.8, pp. 25–30 | The classical and finite-gate quantum reductions use the stated iO, OT and functionality interfaces. On sufficiently large successful indices the solver uses the same advice for every YES matrix and checks every returned answer. The finite reduction, isolation, disjoint supports and constructed menu are covered. The source-map completeness, soundness and polynomial envelopes are supplied inside the development. |
| I.9, p. 31 | Explanatory remark. The formal security closure uses the checked solver and an OT receiver test on the constructed support map. |
| I.10 and J.1, pp. 32 and 34 | The formal roots cover the finite adaptive classical-ROM bound, transport from the real tapes to the bit experiment, a same-index checked solver, and eventual negligibility on legal dyadic indices. The theorem uses polynomial widths and query resources, perfect evaluation, and the specified iO and strong OT security. A concrete hash implementation and quantum-oracle CCA2 are outside this result. |
| K.1, pp. 36–38 | The CCA2 circuit lower bound, the base bit-IND lower bound and the symbolic padding-degree formula are checked, conditional on the primitive size-security hypotheses. The clocked-machine corollary uses a polynomial bound on the full stage charge. The plain two-stage TM result covers fixed transition tables with empty query traces and charges context, state and both clocks. The separate Boolean-oracle compiler preserves decoded query traces. |
| K.2, p. 38 | Lean checks the bound at half-gap $2^{-N^\xi}$, with both test-size and gap-decay hypotheses. The exponent-region equivalence and common-exponent specialization also have named Lean proofs in `NativeGapLowerBound.lean`. The degree $d=\max(1,4utp(g+1))$ is symbolic. |
| K.3, p. 38 | Lean checks the finite resource upper bound, its stretched-exponential specialization and the $36N+63$ endpoint. The statement uses the defined primitive interfaces and the classical ideal-oracle game. The bound holds regardless of the primitive privacy gaps. The logarithmic asymptotic form in the paper follows by elementary estimation of the ceiling and the linear row cost. |
| Tables 1–4, pp. 13, 20 and 25 | Table 1 is recomputed by the exact arithmetic checker. Tables 2–3 use checked symbolic widths and lower floors, with concrete totals depending on the selected graph and primitive widths. Table 4 lists assumptions on supplied implementations. |

## References and assumptions

- [Micciancio, Definition 2.5 and Theorem 2.6](https://theoryofcomputing.org/articles/v008a022/) supplies exact-cover gap hardness. Lean checks NuSeal’s own reductions from the resulting YES and NO promises.
- The support-to-source proof uses the library formalizations of the PCP route and parallel repetition. Dinur and Holenstein are the mathematical references. The numerical padding degree depends on their selected construction witnesses and on the OT first-circuit size envelope.
- [Ilango and Lombardi](https://eprint.iacr.org/2025/1087) supplies the methodological precedent. NuSeal’s concrete distribution transport, checked solver and closing OT test are part of the formal development.
- The scalar results leave decisional LWE computational hardness as a premise for security. The theoretical results assume iO and two-message OT with the stated role security and perfect functionality. The stronger primitive size and gap-decay conditions in K.1 and K.2 are explicit hypotheses.
- The CCA2 results use independent ideal random functions and classical oracle access. K.3 gives a circuit resource upper bound in that game.
- The finite query inequality in K.1 also has the Lean statement `SourceTransport.query_lower_bound` in [NativeCCAQueryLowerBound.lean](../Theoretical/Bounds/NativeCCAQueryLowerBound.lean). The example numerical substitution and conversion to raw input length are displayed arithmetic consequences.

## Declaration-by-declaration crosswalk

References to an appendix letter alone indicate a supporting result used in that appendix. Links point to the imported Lean module defining each root.

### Scalar environment

| Lean declaration | Paper | Checked content |
| --- | --- | --- |
| [`Solution.block_equivalence`](../Paper/Reduction.lean) | A.1 | Equivalence between the blocked modular equations and the integer core under no-wrap bounds. |
| [`Solution.radius_interval`](../Paper/Reduction.lean) | A.1 | Radius and scale inequalities for completeness and the covering gap. |
| [`Solution.support_gap`](../Paper/Reduction.lean) | A.1 | The incidence-matrix map preserves the YES and NO promises with signed witnesses. |
| [`Solution.scalar_cancellation`](../Paper/Cipher.lean) | B.1 | Modular cancellation leaves the advertised residual. |
| [`Solution.authenticated_roundtrip`](../Paper/Cipher.lean) | C.1 | A correctly decoded honest seed gives authenticated round-trip correctness. |
| [`Solution.fresh_challenge_query`](../Paper/Cipher.lean) | C.1 | An accepted distinct packet decoding to the challenge seed must use a fresh masked value and its matching tag. |
| [`Solution.cached_seed_unique`](../Paper/Cipher.lean) | C.1 | Correctly decoded cached rows with a common core have the same seed. |
| [`Solution.cca_loss`](../Paper/Games.lean) | C.1 | Auxiliary loss arithmetic accompanying the concrete game. |
| [`Solution.independent_list_count`](../Paper/Games.lean) | C.1 | An independent hidden seed hits a bounded list with the stated probability. |
| [`Solution.profile_comparison`](../Paper/Games.lean) | B.1–C.1 | Archived fixed-profile numerical comparisons. |
| [`Solution.profile_tail`](../Paper/Games.lean) | B.1 | Archived numerical tail certificate. |
| [`Solution.scalar_family_gap`](../Paper/Calibration.lean) | A.1 | Growing scalar-family dimension, modulus, scale and radius instantiate the signed gap. |
| [`Solution.finite_key_support`](../Paper/KeySupport.lean) | A.1 | Finite KeyGen support equals the legal-key relation under the word-width bounds. |
| [`Solution.adaptive_coupling`](../Paper/CCAEndToEnd.lean) | C.1 | Adaptive real-to-simulation coupling with a fixed-key correctness input. |
| [`Solution.single_batch_reduction`](../Paper/CCABatch.lean) | C.1 | The simulated seed-hit event reduces to one independent batch CPA challenge. |
| [`Solution.adaptive_cca2`](../Paper/CCAEndToEnd.lean) | C.1 | Adaptive CCA2 loss bound, given the per-seed correctness bound. |
| [`Solution.original_cca2_profile`](../Paper/CCAProfile.lean) | C.1 | Archived conditional profile specialization. |
| [`NuSeal.OriginalScalar.keygen_legal`](../Paper/ScalarCorrectness.lean) | B.1 | Honest scalar KeyGen produces a legal key. |
| [`NuSeal.OriginalScalar.decode_of_small`](../Paper/ScalarCorrectness.lean) | B.1 | The decoder is correct whenever the residual stays inside the decision margin. |
| [`NuSeal.OriginalScalar.batch_residual_bound`](../Paper/ScalarCorrectness.lean) | B.1 | Batch error bounded by the residual error event. |
| [`NuSeal.OriginalScalar.small_l1_exact`](../Paper/ScalarTail.lean) | B.1 | Zero batch error when each legal secret column has l1 norm at most 2334. |
| [`NuSeal.OriginalScalar.residual_moment`](../Paper/ScalarTail.lean) | B.1 | Exponential moment calculation for scalar residuals. |
| [`NuSeal.OriginalScalar.batch_tail`](../Paper/ScalarTail.lean) | B.1 | Scalar batch tail estimate. |
| [`NuSeal.OriginalScalar.gaussian_normalized`](../Paper/ScalarHybrid.lean) | B.1–B.2 | Normalization of the ideal discrete Gaussian law. |
| [`NuSeal.OriginalScalar.gaussian_central`](../Paper/ScalarHybrid.lean) | B.2 | Lower bound on the central Gaussian mass. |
| [`NuSeal.OriginalScalar.test_range`](../Paper/ScalarHybrid.lean) | B.2 | The explicit scalar LWE test is a bounded acceptance function. |
| [`NuSeal.OriginalScalar.uniform_fair`](../Paper/ScalarHybrid.lean) | B.2 | The uniform-response trial is fair. |
| [`NuSeal.OriginalScalar.native_branch`](../Paper/ScalarCPA.lean) | B.2–C.1 | The concrete batch-challenge branch equals the native trial. |
| [`NuSeal.OriginalScalar.sampling_gap`](../Paper/ScalarCPA.lean) | B.2 | Additive statistical losses when changing from actual to reference samplers. |
| [`NuSeal.OriginalScalar.cpa_lwe_bound`](../Paper/ScalarCPA.lean) | B.2 | The reference CPA comparison is bounded by the decisional LWE game gap. |
| [`NuSeal.OriginalScalar.chosen_cpa`](../Paper/ScalarCPA.lean) | B.2 | Chosen-message CPA game specialization. |
| [`NuSeal.OriginalScalar.chosen_profile`](../Paper/OriginalSecurity.lean) | B.2 | Chosen-message CPA with the symbolic finite sampling loss. |
| [`NuSeal.OriginalScalar.matrix_bias`](../Paper/ScalarResidues.lean) | B.2 | Statistical distance for the sampled public matrix. |
| [`NuSeal.OriginalScalar.mask_bias`](../Paper/ScalarResidues.lean) | B.2 | Statistical distance for the sampled mask. |
| [`NuSeal.OriginalScalar.grid_bias`](../Paper/ScalarResidues.lean) | B.2 | Statistical distance for the quantizer’s residue words. |
| [`NuSeal.OriginalScalar.error_tensor`](../Paper/OriginalSecurity.lean) | B.2 | Tensorization of error-sampling distance over the batch. |
| [`NuSeal.OriginalScalar.failure_coupling`](../Paper/OriginalSecurity.lean) | B.1 | Transfers ideal correctness to the finite sampler via coupling. |
| [`NuSeal.OriginalScalar.fixed_key_bound`](../Paper/OriginalSecurity.lean) | B.1–C.1 | Specializes the per-key bound to honestly generated keys. |
| [`NuSeal.OriginalScalar.scalar_cpa`](../Paper/OriginalSecurity.lean) | B.2–C.1 | Concrete scalar batch CPA bound used in the CCA2 theorem. |
| [`Solution.scalar_cca2_lwe`](../Paper/OriginalSecurity.lean) | C.1 | Scalar CCA2 composition with the LWE gap and symbolic sampler losses. |
| [`NuSeal.OriginalScalar.rounded_mgf`](../Paper/RoundedNormal.lean) | B.1 | Moment bound for the rounded Gaussian. |
| [`NuSeal.OriginalScalar.ideal_failure_274`](../Paper/IdealCorrectness.lean) | B.1 | Ideal-sampler batch error below the tighter intermediate target. |
| [`NuSeal.OriginalScalar.native_failure_bound`](../Paper/IdealCorrectness.lean) | B.1 | Actual sampler failure bound for every fixed legal key and seed. |
| [`NuSeal.OriginalScalar.error_search_cdf`](../Paper/ErrorSampler.lean) | B.1–B.2 | The executable bisection implements the CDF-cell selection. |
| [`NuSeal.OriginalScalar.error_word_distance`](../Paper/ErrorDistance.lean) | B.1–B.2 | One finite error word is close to the rounded Gaussian law. |
| [`NuSeal.OriginalScalar.error_batch_distance`](../Paper/ErrorDistance.lean) | B.1–B.2 | Error distance for the complete vector of finite words. |
| [`NuSeal.OriginalScalar.CDF.atan_encloses`](../Paper/CDFArithmetic.lean) | B.1–B.2 | Rational arctangent enclosure for the Machin-formula certificate. |
| [`NuSeal.OriginalScalar.CDF.normalizer_accuracy`](../Paper/CDFNormalizer.lean) | B.1–B.2 | Rational normalizer enclosure. |
| [`NuSeal.OriginalScalar.CDF.errorCDF_eq`](../Paper/CDFIntegral.lean) | B.1–B.2 | The implemented error CDF equals its stated expression. |
| [`NuSeal.OriginalScalar.CDF.taylor_error`](../Paper/CDFTaylor.lean) | B.1–B.2 | Certified integrated Taylor remainder. |
| [`NuSeal.OriginalScalar.CDF.state_accuracy`](../Paper/CDFRounding.lean) | B.1–B.2 | Certified approximation bound for the CDF evaluation state. |
| [`NuSeal.OriginalScalar.CDF.positive_mid`](../Paper/CDFPrecision.lean) | B.1–B.2 | Positivity facts for the CDF midpoint calculation. |
| [`NuSeal.OriginalScalar.cdf_discrepancy_bound`](../Paper/NativeProfile.lean) | B.1–B.2 | Numerical CDF discrepancy bound for the finite error sampler. |
| [`NuSeal.OriginalScalar.full_error_sampler_bias`](../Paper/NativeProfile.lean) | B.2 | Full-vector finite error sampler distance. |
| [`NuSeal.OriginalScalar.native_chosen_cpa`](../Paper/NativeProfile.lean) | B.2 | Chosen-message CPA bound using the actual finite error sampler. |
| [`Solution.scalar_correctness_273`](../Paper/NativeProfile.lean) | B.1 | Final per-key, per-fixed-seed batch error below 2^-273. |
| [`Solution.native_scalar_cca2`](../Paper/NativeProfile.lean) | C.1 | Actual scalar ROM CCA2 bound with symbolic public-key distance. |
| [`NuSeal.OriginalScalar.secret_cdf_cells`](../Paper/SecretTable.lean) | B.2 | Checked enclosures for the scalar secret-sampler cells. |
| [`NuSeal.OriginalScalar.bucket_bounds`](../Paper/SecretWeights.lean) | B.2 | Slot-weight bounds used by the secret sampler. |
| [`NuSeal.OriginalScalar.secret_peak`](../Paper/SecretSampler.lean) | B.2 | Bound on the largest atom of a sampled secret coordinate. |
| [`NuSeal.OriginalScalar.secret_tail`](../Paper/SecretSampler.lean) | B.2 | Secret-coordinate tail probability used in clipping. |
| [`NuSeal.OriginalScalar.clipping_bias`](../Paper/ColumnClipping.lean) | B.2 | Statistical error introduced by clipping. |
| [`NuSeal.OriginalScalar.syndrome_universal`](../Paper/ScalarSyndrome.lean) | B.2 | Universality of the random syndrome map. |
| [`NuSeal.OriginalScalar.hash_one_column`](../Paper/ScalarSyndrome.lean) | B.2 | One public column is close to uniform by universal hashing. |
| [`NuSeal.OriginalScalar.full_public_key_bias`](../Paper/KeyDistance.lean) | B.2 | Full public-key distance, with the shared matrix accounted for. |
| [`NuSeal.FiniteLaw.universal_hash_sq`](../Paper/ScalarHash.lean) | B.2 | Collision-to-statistical-distance hashing inequality. |
| [`Solution.scalar_chosen_cpa_774`](../Paper/KeyDistance.lean) | B.2 | Final scalar chosen-message CPA remainder 774·2^-1044. |
| [`Solution.scalar_cca2_774`](../Paper/KeyDistance.lean) | C.1 | Final scalar ROM CCA2 advantage bound with the numerical CPA remainder. |
| [`Paper.zero_padded_batch_support_iff`](../Paper/KeySupport.lean) | A.1 | Zero-padding a batch preserves support equivalence with the first column. |

### Theoretical environment

| Lean declaration | Paper | Checked content |
| --- | --- | --- |
| [`NuSeal.NativeCCA.SourceFamily.solver_no`](../Theoretical/CCA2/Source/NativeCCASourceFamily.lean) | I.10 | The constructed source solver never returns an accepted answer on a NO instance. |
| [`NuSeal.NativeCCA.SourceFamily.threshold_goodMass`](../Theoretical/CCA2/Source/NativeCCASourceFamily.lean) | I.4, I.10 | The CCA2 threshold yields the useful-context mass needed by the solver. |
| [`NuSeal.NativeCCA.SourceFamily.response_polynomial`](../Theoretical/CCA2/Source/NativeCCASourceFamily.lean) | I.10, J | Complete polynomial bound for the response wrapper. |
| [`NuSeal.NativeCCA.SourceFamily.attack_polynomial`](../Theoretical/CCA2/Source/NativeCCASourceFamily.lean) | I.10, J | Polynomial bound for the concrete compiled bit-IND tester. |
| [`NuSeal.NativeCCA.SourceFamily.fresh_polynomial`](../Theoretical/CCA2/Source/NativeCCASourceFamily.lean) | I.10, J | Polynomial bound for the fresh-tape tester. |
| [`NuSeal.NativeCCA.SourceFamily.solver_resources`](../Theoretical/CCA2/Source/NativeCCASourceResources.lean) | I.10, J | Full polynomial resource envelope for the source solver. |
| [`NuSeal.NativeCCA.SourceMean.encodePublic_zero`](../Theoretical/CCA2/Source/NativeCCASourceMean.lean) | I.10, J | Public-encoding identity at the zero slot. |
| [`NuSeal.NativeCCA.SourceMean.ciphertextLaw_eq`](../Theoretical/CCA2/Source/NativeCCASourceMean.lean) | I.10, J | The encoded ciphertext experiment has the original ciphertext law. |
| [`NuSeal.NativeCCA.SourceMean.mean_eq`](../Theoretical/CCA2/Source/NativeCCASourceMean.lean) | I.10, J | Mean of the transported response experiment equals the original mean. |
| [`NuSeal.NativeCCA.SourceTransport.ccaAdvantage_nonneg`](../Theoretical/CCA2/Source/NativeCCASourceTransport.lean) | I.10, J | Nonnegativity of the CCA2 half-gap. |
| [`NuSeal.NativeCCA.SourceTransport.cca_to_mean`](../Theoretical/CCA2/Source/NativeCCASourceTransport.lean) | I.10, J | Transport from the actual CCA2 game to the finite mean bound. |
| [`NuSeal.NativeCCA.SourceCCA.mean_eq`](../Theoretical/CCA2/Source/NativeCCASourceCCA.lean) | I.10, J | The compiled experiment has the stated mean. |
| [`NuSeal.NativeCCA.SourceCCA.cca_to_cpa`](../Theoretical/CCA2/Source/NativeCCASourceCCA.lean) | I.10 | Actual CCA2 to bit-IND finite reduction. |
| [`NuSeal.NativeCCA.SourceCCA.cpa_threshold`](../Theoretical/CCA2/Source/NativeCCASourceCCA.lean) | I.10 | Threshold conversion at the same legal index. |
| [`NuSeal.NativeCCA.SourceCCA.source_goodMass`](../Theoretical/CCA2/Source/NativeCCASourceCCA.lean) | I.4, I.10 | Useful key-context mass for source recovery. |
| [`NuSeal.NativeCCA.SourceFamily.solver_eventual`](../Theoretical/CCA2/Source/NativeCCASourceRecovery.lean) | I.10 | Eventual checked recovery on successful indices with wrapper costs. |
| [`NuSeal.NativeCCA.SourceFamily.primitive_security`](../Theoretical/CCA2/Source/NativeCCASourceSecurity.lean) | I.10 | Imports the quantities supplied by the explicit iO and OT hypotheses. |
| [`NuSeal.NativeCCA.SourceFamily.solver_checked`](../Theoretical/CCA2/Source/NativeCCASourceChecked.lean) | I.10 | Each returned source answer passes the original check. |
| [`NuSeal.NativeCCA.SourceMain.end_to_end`](../Theoretical/CCA2/Source/NativeCCASourceMain.lean) | I.10 | End-to-end polynomial checked solver from the actual CCA2 threshold. |
| [`NuSeal.NativeCCA.SourceAsymptotic.negligible_inverse_two`](../Theoretical/CCA2/Source/NativeCCASourceAsymptotic.lean) | I.10, J | Exponential statistical terms are negligible. |
| [`NuSeal.NativeCCA.SourceAsymptotic.advantage_nonneg`](../Theoretical/CCA2/Source/NativeCCASourceAsymptotic.lean) | I.10, J | Nonnegativity of the native advantage. |
| [`NuSeal.NativeCCA.SourceAsymptotic.loss_nonneg`](../Theoretical/CCA2/Source/NativeCCASourceAsymptotic.lean) | I.10, J | Nonnegativity of the finite statistical loss. |
| [`NuSeal.NativeCCA.SourceAsymptotic.loss_negligible`](../Theoretical/CCA2/Source/NativeCCASourceAsymptotic.lean) | I.10, J | Negligibility of the summed loss at polynomial query counts. |
| [`NuSeal.NativeCCA.SourceCCA2.negligible_on_legal_indices`](../Theoretical/CCA2/Source/NativeCCASourceCCA2.lean) | I.10 | Final asymptotic classical-ROM CCA2 result under the primitive hypotheses. |
| [`NuSeal.SourcePromise.positive_atMost_to_original_checks`](../Theoretical/Transfer/PositiveExactCoverAdapter.lean) | D.2 | Positive gap exact-cover instances map to the normalized original checks. |
| [`NuSeal.RingEncoding.generated_source_verifier_core_equivalence`](../Theoretical/Transfer/ExecutableVerifier.lean) | E.1 | The generated quotient-ring verifier is equivalent to the integer core. |
| [`NuSeal.RingEncoding.source_family_matrix_core_equivalence`](../Theoretical/Transfer/RingEncoding.lean) | E.2 | The source-family matrix and the module core satisfy the same bounded relation. |
| [`NuSeal.RingEncoding.constant_coefficient_core`](../Theoretical/Transfer/RingEncoding.lean) | E.2 | The constant-coefficient projection recovers a valid integer-core witness. |
| [`NuSeal.Exploration.SupportConstructedMap.exists_base_source_interface`](../Theoretical/Source/SupportConstructedMap.lean) | F.1 | Existence of the actual polynomial-size NAND support-to-source family with YES and NO semantics. |
| [`NuSeal.Exploration.SupportCNFBridge.supportClauses_length`](../Theoretical/Source/SupportCNFBridge.lean) | F.2 | Exact clause count for the support CNF. |
| [`NuSeal.Exploration.SupportCNFBridge.supportCNF_satisfiable_iff`](../Theoretical/Source/SupportCNFBridge.lean) | F.2 | Satisfiability of the CNF is equivalent to circuit support. |
| [`NuSeal.Exploration.SmallPartitionSystem.small_cover_contains_pair`](../Theoretical/Transfer/SmallPartitionSystem.lean) | F.3 | Small covers of the partition system contain a complementary pair. |
| [`NuSeal.Exploration.SmallPartitionSystem.points_card_le`](../Theoretical/Transfer/SmallPartitionSystem.lean) | F.3 | Cardinality bound for the partition universe. |
| [`NuSeal.SourcePromise.integer_solution_support_covers`](../Theoretical/Source/SourcePromiseExactCover.lean) | F.4 | A signed solution induces an ordinary cover. |
| [`NuSeal.SourcePromise.support_card_le_norm`](../Theoretical/Source/SourcePromiseExactCover.lean) | F.4 | Its covering support is bounded by its squared norm. |
| [`NuSeal.Compiler.every_answer_canonical`](../Theoretical/Compiler/CompilerCanonical.lean) | G.1, H.1 | Every bounded raw answer is canonical under the stated modulus and norm bounds. |
| [`NuSeal.OriginalOuterCorrectness.honestDecrypt_tape_law`](../Theoretical/Transfer/OriginalOuterCorrectnessHonest.lean) | G.2 | Exact equality of the supported honest decryption law and the inner law. |
| [`NuSeal.EncodedOriginalNativeReliability.honestKey_error_lt`](../Theoretical/Transfer/Encoded/EncodedOriginalNativeReliability.lean) | G.3 | Honest base-bit failure below 2^-N under the functionality premise. |
| [`NuSeal.NativeInterfaceRoots.matrix_answer_reconstruction`](../Theoretical/Transfer/NativeInterfaceRoots.lean) | G.4 | Constrained matrix answers reconstruct the canonical execution. |
| [`NuSeal.EveryAnswer.ExactCompiler.acceptedEquiv`](../Theoretical/Compiler/EveryAnswerInterface.lean) | G.4 | Typed construction of the equivalence on accepted answers. |
| [`NuSeal.NativePrimitiveCorrespondence.classical_ind_from_reference_primitives`](../Theoretical/Primitives/NativePrimitiveCorrespondence.lean) | G.5 | Classical IND from the stated reference-primitive hypotheses and refinement. |
| [`NuSeal.NativePrimitiveCorrespondence.quantum_ind_from_reference_primitives`](../Theoretical/Primitives/NativePrimitiveCorrespondence.lean) | G.5 | Finite-gate quantum IND from the corresponding reference hypotheses. |
| [`NuSeal.EveryAnswer.ExactCompiler.compose`](../Theoretical/Compiler/EveryAnswerInterface.lean) | H.2 | Typed construction of composition of exact compilers. |
| [`NuSeal.EveryAnswer.ExactCompiler.uniform_transport`](../Theoretical/Compiler/EveryAnswerInterface.lean) | H.2 | Uniform-law transport along the accepted-answer equivalence. |
| [`NuSeal.EveryAnswer.ExactCompiler.tv_transport`](../Theoretical/Compiler/EveryAnswerInterface.lean) | H.2 | Total-variation transport. |
| [`NuSeal.EveryAnswer.ExactCompiler.checked_success_probability`](../Theoretical/Compiler/EveryAnswerProbability.lean) | H.2 | Preservation of checked-success probability. |
| [`NuSeal.PrimitiveLawRefinement.gap_refinement`](../Theoretical/Primitives/PrimitiveLawRefinement.lean) | H.3 | Two-endpoint comparison bound under total-variation refinement. |
| [`NuSeal.executablePrimeAbove_eq`](../Theoretical/Transfer/ExecutablePrimeSelection.lean) | H.4 | Exactness of the executable prime selector. |
| [`NuSeal.EncodedOriginalSearchClassicalEventual.actual_program_eventually_returns_checked_answer`](../Theoretical/Transfer/Encoded/EncodedOriginalSearchClassicalEventual.lean) | I.1 | The classical encoded program eventually produces a checked answer on productive indices. |
| [`NuSeal.EncodedOriginalSearchEventual.actual_program_eventually_returns_checked_answer`](../Theoretical/Transfer/Encoded/EncodedOriginalSearchEventual.lean) | I.1 | The finite-gate quantum encoded program satisfies the checked recovery guarantee. |
| [`NuSeal.CompletedSourceInterfaceRoots.classical_ind_negligible_on_legal_indices`](../Theoretical/Transfer/CompletedSourceInterfaceRoots.lean) | I.2 | Classical honest-key cryptographic IND under the primitive hypotheses. |
| [`NuSeal.CompletedSourceInterfaceRoots.quantum_ind_negligible_on_legal_indices`](../Theoretical/Transfer/CompletedSourceInterfaceRoots.lean) | I.2 | Finite-gate quantum honest-key IND under the quantum primitive hypotheses. |
| [`NuSeal.CompletedSourceInterfaceRoots.classical_public_witness_search_indices_finite`](../Theoretical/Transfer/CompletedSourceInterfaceRoots.lean) | I.3 | Finiteness of classical public-witness success indices at inverse-polynomial thresholds. |
| [`NuSeal.CompletedSourceInterfaceRoots.quantum_public_witness_search_indices_finite`](../Theoretical/Transfer/CompletedSourceInterfaceRoots.lean) | I.3 | Finiteness of the corresponding quantum public-witness success indices. |
| [`NuSeal.CompletedSourceInterfaceRoots.classical_planted_point_indices_finite`](../Theoretical/Transfer/CompletedSourceInterfaceRoots.lean) | I.3 | Finiteness of classical planted-point success indices. |
| [`NuSeal.CompletedSourceInterfaceRoots.quantum_planted_point_indices_finite`](../Theoretical/Transfer/CompletedSourceInterfaceRoots.lean) | I.3 | Finiteness of quantum planted-point success indices. |
| [`NuSeal.FiniteRealLaw.good_key_mass_from_expectation`](../Theoretical/Probability/FiniteProbability.lean) | I.4 | Mean advantage implies a lower bound on the useful key mass. |
| [`NuSeal.affine_isolation_probability`](../Theoretical/Probability/IsolationMenu.lean) | I.5 | Finite affine hashing isolates a witness with the stated probability. |
| [`NuSeal.TwoMessageOT.first_supports_disjoint`](../Theoretical/Primitives/OTSupport.lean) | I.6 | Perfect correctness and a strong sender bound below one for admitted honest decoders imply disjoint OT first-message supports. |
| [`NuSeal.finite_original_trial_bound`](../Theoretical/Transfer/ReductionComposition.lean) | I.7 | A complete source trial has the stated checked-success lower bound. |
| [`NuSeal.finite_conditional_reduction`](../Theoretical/Transfer/ReductionComposition.lean) | I.7 | Repeated independent trials give the conditional finite reduction. |
| [`NuSeal.prescribed_trial_budget`](../Theoretical/Transfer/ReductionComposition.lean) | I.7 | The prescribed ceiling number of trials gives the target completeness. |
| [`NuSeal.ConstructedSourceMenu.native_all_menu_interfaces`](../Theoretical/Transfer/ConstructedSourceMenu.lean) | I.8 | The source reducer is constructed at every coordinate of the OT support menu. |
| [`NuSeal.NativeCCA.NativeStatisticalBound.native_finite_cca_bound`](../Theoretical/CCA2/Games/NativeCCANativeStatisticalBound.lean) | J.1, I.10 | Finite discrepancy in the adaptive CCA2 game on supported honest keys. |
| [`NuSeal.NativeWork.cca2_lower_bound`](../Theoretical/Bounds/NativeWorkLowerBound.lean) | K.1 | CCA2 circuit lower bound for inverse-polynomial half-gap under quantitative primitive security. |
| [`NuSeal.NativeWork.degree_formula`](../Theoretical/Bounds/NativeWorkLowerBound.lean) | K.1 | Symbolic source-padding degree formula. |
| [`NuSeal.NativeWork.cca2_stretched`](../Theoretical/Bounds/NativeGapLowerBound.lean) | K.2 | CCA2 lower bound at stretched-exponential half-gap under size and decay premises. |
| [`NuSeal.NativeWork.cca2_upper`](../Theoretical/Bounds/NativeCCAWorkUpper.lean) | K.3 | Finite upper bound on the admitted circuit resource in the ideal-oracle game. |
| [`NuSeal.NativeWork.cca2_upper_stretched`](../Theoretical/Bounds/NativeCCAWorkUpper.lean) | K.3 | Stretched-exponential half-gap specialization of the upper bound. |
| [`NuSeal.NativeWork.cca2_upper_endpoint`](../Theoretical/Bounds/NativeCCAWorkUpper.lean) | K.3 | Exact linear-resource endpoint bound at half-gap 2^-N. |
| [`NuSeal.NativeWork.bit_ind_lower_bound`](../Theoretical/Bounds/NativeBitINDLowerBound.lean) | K.1 | Base bit-IND lower bound under quantitative primitive security. |
| [`NuSeal.NativeWork.ClockedOracleStage.compile_eval`](../Theoretical/Bounds/NativeClockedTime.lean) | K.1 | Fixed-width clocked stage compilation preserves evaluation. |
| [`NuSeal.NativeWork.ClockedOracleStage.compile_observe`](../Theoretical/Bounds/NativeClockedTime.lean) | K.1 | Fixed-width stage compilation preserves oracle observations. |
| [`NuSeal.NativeWork.ClockedCCA.compile_work_le`](../Theoretical/Bounds/NativeClockedTime.lean) | K.1 | Polynomial charge bounds the compiled CCA2 circuit resource. |
| [`NuSeal.NativeWork.clocked_cca2_time_lower_bound`](../Theoretical/Bounds/NativeClockedTime.lean) | K.1 | Time lower bound for the full charged clocked representation. |
| [`NuSeal.NativeWork.sequential_clock_lower_bound`](../Theoretical/Bounds/NativeClockedTime.lean) | K.1 | Clock lower bound given a polynomial charge envelope. |
| [`NuSeal.SequentialOracleTM.localNand_eval`](../Theoretical/Bounds/NativeOracleTM.lean) | K.1 | Local transition-table NAND evaluator is exact. |
| [`NuSeal.SequentialOracleTM.localNand_gates`](../Theoretical/Bounds/NativeOracleTM.lean) | K.1 | Gate bound for the local transition-table evaluator. |
| [`NuSeal.SequentialOracleTM.decodeQuery_encode`](../Theoretical/Bounds/NativeOracleStep.lean) | K.1 | Correct encoding and decoding of a Boolean-oracle query. |
| [`NuSeal.SequentialOracleTM.observe_transition_decoded`](../Theoretical/Bounds/NativeOracleStep.lean) | K.1 | One Boolean-oracle transition preserves its decoded observation. |
| [`NuSeal.SequentialOracleTM.transition_sites`](../Theoretical/Bounds/NativeOracleStep.lean) | K.1 | Polynomial query-site bound for the transition circuit. |
| [`NuSeal.SequentialOracleTM.run_of_reachesIn`](../Theoretical/Bounds/NativeOracleRun.lean) | K.1 | The bounded run agrees with the sequential reachability relation. |
| [`NuSeal.SequentialOracleTM.compile_observe`](../Theoretical/Bounds/NativeOracleRun.lean) | K.1 | Boolean-oracle compilation preserves the output and ordered decoded queries. |
| [`NuSeal.SequentialOracleTM.compile_eval`](../Theoretical/Bounds/NativeOracleRun.lean) | K.1 | Boolean-oracle compilation preserves the computed output. |
| [`NuSeal.SequentialOracleTM.stage_charge`](../Theoretical/Bounds/NativeOracleRun.lean) | K.1 | Polynomial stage charge for the Boolean-oracle machine. |
| [`NuSeal.SequentialOracleTM.compile_sites`](../Theoretical/Bounds/NativeOracleRun.lean) | K.1 | Polynomial bound on query sites in the compiled Boolean-oracle stage. |
| [`NuSeal.SequentialOracleTM.plain_compile_observe`](../Theoretical/Bounds/NativeOraclePlain.lean) | K.1 | Ordinary transition-table compilation preserves execution with an empty query trace. |
| [`NuSeal.SequentialOracleTM.plainPair_charge_le`](../Theoretical/Bounds/NativeOracleK1.lean) | K.1 | Polynomial charge envelope for two fixed ordinary transition tables. |
| [`NuSeal.SequentialOracleTM.plain_cca2_time_lower_bound`](../Theoretical/Bounds/NativeOracleK1.lean) | K.1 | CCA2 lower bound for two ordinary non-oracle stages, counting context, state and clocks. |
| [`Audit.SizeTables.field_counts`](../Audit/SizeTables.lean) | Table 2 | Exact symbolic public, retained-secret and base ciphertext widths. |
| [`Audit.SizeTables.compiler_tape`](../Audit/SizeTables.lean) | Appendix G | Exact counted compiler random-tape width. |
| [`Audit.SizeTables.witness_and_statement`](../Audit/SizeTables.lean) | Appendix G | Witness, payload and padded statement widths. |
| [`Audit.SizeTables.operational_fields`](../Audit/SizeTables.lean) | Table 2 | The operational secret’s slot count. |
| [`Audit.SizeTables.floors`](../Audit/SizeTables.lean) | Table 3 | Arithmetic lower floors for the compiler-dependent widths at legal indices. |

## Reproduction

Follow the [README](../README.md) to run the two nanoda groups. The default Lean build treats warnings as errors with `lake --wfail build`. The separately built [Challenge](../Challenge.lean) contains 17 statement-only placeholders. The comparison command checks their types in separate environments. A direct export of one Challenge placeholder was rejected by nanoda as a dependency on `sorryAx`.
