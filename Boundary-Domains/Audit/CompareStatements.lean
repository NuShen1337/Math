import Audit.PaperRoots
import Audit.TheoreticalRoots

/-! Compare all exported theorem types (and transitive auxiliary constants) in two
separately imported environments: Challenge and Solution. -/
open Lean

private partial def eqExprStrict (a b : Expr) : Bool :=
  match a, b with
  | .bvar i, .bvar j => i == j
  | .fvar i, .fvar j => i == j
  | .mvar i, .mvar j => i == j
  | .sort u, .sort v => u == v
  | .const n1 ls1, .const n2 ls2 => n1 == n2 && ls1 == ls2
  | .app f1 x1, .app f2 x2 => eqExprStrict f1 f2 && eqExprStrict x1 x2
  | .lam _ t1 b1 bi1, .lam _ t2 b2 bi2 => bi1 == bi2 && eqExprStrict t1 t2 && eqExprStrict b1 b2
  | .forallE _ t1 b1 bi1, .forallE _ t2 b2 bi2 => bi1 == bi2 && eqExprStrict t1 t2 && eqExprStrict b1 b2
  | .letE _ t1 v1 b1 nd1, .letE _ t2 v2 b2 nd2 =>
    nd1 == nd2 && eqExprStrict t1 t2 && eqExprStrict v1 v2 && eqExprStrict b1 b2
  | .lit l1, .lit l2 => l1 == l2
  | .mdata _ x1, x2 => eqExprStrict x1 x2
  | x1, .mdata _ x2 => eqExprStrict x1 x2
  | .proj t1 i1 s1, .proj t2 i2 s2 => t1 == t2 && i1 == i2 && eqExprStrict s1 s2
  | _, _ => false

private def isProofModule (owner : Name) : Bool :=
  Name.isPrefixOf `Paper owner || Name.isPrefixOf `Theoretical owner

/-- Many targets use the same long subproofs. Read each proof value once.
Edges come from proof terms only. A mention in a theorem type is insufficient. -/
private structure ProofIndex where
  roots : NameSet
  edges : Std.HashMap Name (List Name)

private def proofIndex (env : Environment) (roots : NameSet) : ProofIndex := Id.run do
  let mut pending := roots.toList
  let mut seen : NameSet := {}
  let mut edges : Std.HashMap Name (List Name) := {}
  while let n :: rest := pending do
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless owner == `Solution || isProofModule owner || Name.isPrefixOf `BoundaryDomains owner ||
        Name.isPrefixOf `Statement owner do continue
    let some info := env.find? n | continue
    let deps := match info.value? (allowOpaque := true) with
      | some v => v.getUsedConstants.toList
      | none => []
    edges := edges.insert n deps
    for d in deps do
      if !seen.contains d then pending := d :: pending
  return ⟨roots, edges⟩

private def requireSteps (index : ProofIndex) (root : Name) (steps : List Name) : IO Unit := do
  unless index.roots.contains root && index.edges.contains root do
    throw <| IO.userError s!"Unlisted proof root: {root}"
  let mut wanted := steps.foldl (fun (s : NameSet) n => s.insert n) {}
  if wanted.isEmpty || wanted.size != steps.length || wanted.contains root then
    throw <| IO.userError s!"Empty, repeated, or circular check for {root}"
  let mut pending := [root]
  let mut seen : NameSet := {}
  while let n :: rest := pending do
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some deps := index.edges.get? n | continue
    wanted := wanted.erase n
    if wanted.isEmpty then return
    pending := deps ++ pending
  throw <| IO.userError s!"Proof of {root} does not reach {wanted.toList}"

private def verifyFoundations (index : ProofIndex) : IO Unit := do
  requireSteps index `BoundaryDomains.Effective.MIPHalting.retained_with_gap
    [`BoundaryDomains.Effective.MIPHalting.listed_gap_inputs,
      `BoundaryDomains.Effective.Games.retained_interval,
      `BoundaryDomains.Effective.worst_dimensions,
      `BoundaryDomains.Effective.Universal.scales]
  requireSteps index `BoundaryDomains.Effective.MIPHalting.listed_gap_inputs
    [`BoundaryDomains.Effective.MIPHalting.games,
      `BoundaryDomains.Effective.separate.dimensions,
      `BoundaryDomains.Effective.Games.kept_numbering,
      `BoundaryDomains.Effective.label_soft,
      `BoundaryDomains.Saturation.Arena.trimmed_limited,
      `BoundaryDomains.Saturation.Constant.soft_yes]
  requireSteps index `BoundaryDomains.RootTable.full_table_expansion
    [`BoundaryDomains.RootTable.forty_generators,
      `BoundaryDomains.RootTable.root_count,
      `BoundaryDomains.RootTable.table_count,
      `BoundaryDomains.RootTable.mark_count,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion]
  requireSteps index `BoundaryDomains.RootTable.full_table_kernel
    [`BoundaryDomains.RootTable.full_table_expansion,
      `BoundaryDomains.RootTable.table_floor_le,
      `BoundaryDomains.RootTable.multiplicity_min]
  requireSteps index `BoundaryDomains.RootTable.full_table_charges
    [`BoundaryDomains.RootTable.full_table_expansion,
      `BoundaryDomains.RankCost.rank_charge,
      `BoundaryDomains.Forms.Alphabet.inverse,
      `BoundaryDomains.Forms.word_inverse,
      `BoundaryDomains.RootTable.table_floor_le,
      `BoundaryDomains.RootTable.drop_floor]
  -- The cited results have to pass through the local changes of model.
  requireSteps index `BoundaryDomains.HomInput.odd_input
    [`BoundaryDomains.Effective.specialize_blank,
      `BoundaryDomains.HomInput.named_odd]
  requireSteps index `BoundaryDomains.HomInput.odd_equivalent
    [`BoundaryDomains.Effective.programHalts_enumerable,
      `BoundaryDomains.HomInput.odd_input]
  requireSteps index `BoundaryDomains.EtrInput.source_step
    [`BoundaryDomains.EtrInput.finiteRoot_iff,
      `BoundaryDomains.EtrInput.finiteInversion_iff,
      `BoundaryDomains.EtrInput.Arithmetic.eval_congr,
      `BoundaryDomains.EtrInput.row_congr]
  requireSteps index `BoundaryDomains.EtrInput.single_hard_family
    [`BoundaryDomains.EtrInput.finiteRoot_iff,
      `BoundaryDomains.EtrInput.finiteInversion_iff,
      `BoundaryDomains.FiniteTape.compose_machine]
  requireSteps index `BoundaryDomains.RealInput.cleared_test
    [`BoundaryDomains.RealInput.parts_prim,
      `BoundaryDomains.RealInput.parts_row_exact,
      `BoundaryDomains.RealInput.partsRow_prim,
      `BoundaryDomains.RealInput.parts_ops,
      `BoundaryDomains.RealInput.ones_prim,
      `BoundaryDomains.RealInput.cleared_equation,
      `BoundaryDomains.RealInput.parts_correct,
      `BoundaryDomains.RealInput.represents.add,
      `BoundaryDomains.RealInput.represents.mul,
      `BoundaryDomains.RealInput.represents_constant,
      `BoundaryDomains.RealInput.ones_eval,
      `BoundaryDomains.RealInput.ones_elementary,
      `BoundaryDomains.EtrInput.finiteEquality_iff,
      `BoundaryDomains.EtrInput.equation_iff]
  requireSteps index `BoundaryDomains.Effective.MIPHalting.games
    [`BoundaryDomains.Effective.MIPHalting.vector_games,
      `BoundaryDomains.Effective.specialize_blank,
      `BoundaryDomains.Effective.GameAlgorithm.reindex,
      `BoundaryDomains.Effective.sampled_algorithm,
      `BoundaryDomains.Effective.drawCount_computable,
      `BoundaryDomains.Effective.perfect_vector,
      `BoundaryDomains.Effective.selfConsistent.matrix,
      `BoundaryDomains.Effective.sound_vector,
      `BoundaryDomains.Effective.tensor_scale,
      `BoundaryDomains.Effective.tensor_budget,
      `BoundaryDomains.Effective.tensor_total,
      `BoundaryDomains.Effective.tensor_energy,
      `BoundaryDomains.Effective.tensorAction_eq,
      `BoundaryDomains.Effective.energy_scale_real]
  requireSteps index `BoundaryDomains.Effective.MNYCompression.games
    [`BoundaryDomains.Effective.MNYCompression.stages,
      `BoundaryDomains.Effective.specialize_level,
      `BoundaryDomains.Effective.haltingSentence_iff,
      `BoundaryDomains.Effective.GameAlgorithm.reindex,
      `BoundaryDomains.Effective.uniform_algorithm,
      `BoundaryDomains.Effective.PrefixTest.tagged,
      `BoundaryDomains.Effective.prefix_count,
      `BoundaryDomains.Effective.prefix_mass,
      `BoundaryDomains.Effective.compressed_table,
      `BoundaryDomains.Effective.not_fullSync_iff,
      `BoundaryDomains.Effective.fullSync_iff,
      `BoundaryDomains.Effective.finiteScore_iff,
      `BoundaryDomains.Effective.FiniteTrace.total,
      `BoundaryDomains.Effective.acceptance_add_rejection,
      `BoundaryDomains.Effective.finitePlay.mixture,
      `BoundaryDomains.Effective.finitePlay_of_measurement,
      `BoundaryDomains.Effective.finitePlay.extract,
      `BoundaryDomains.Effective.FiniteTrace.choose_projection,
      `BoundaryDomains.Effective.FiniteTrace.density,
      `BoundaryDomains.Effective.tracePairing_surjective,
      `BoundaryDomains.Effective.tracePairing_injective,
      `BoundaryDomains.Effective.finite_spectral_resolution,
      `BoundaryDomains.Effective.rejection_restrict,
      `BoundaryDomains.Effective.rejection_trace]
  requireSteps index `BoundaryDomains.Factor.local_squares
    [`BoundaryDomains.Factor.SiegelFourSquares.including_zero,
      `BoundaryDomains.Factor.ratio_all]
  requireSteps index `BoundaryDomains.Bounds.Bag.represent_four
    [`BoundaryDomains.Bounds.Bag.MeyerDiagonal.rational,
      `BoundaryDomains.Bounds.Bag.scaled_coefficient]
  requireSteps index `BoundaryDomains.Along.axis_error
    [`BoundaryDomains.Along.axis_trace,
      `BoundaryDomains.Along.axis_star,
      `BoundaryDomains.Along.axis_multiply]
  requireSteps index `BoundaryDomains.Along.calibrated_reference
    [`BoundaryDomains.Along.insert_class,
      `BoundaryDomains.Along.reference_corner]
  requireSteps index `BoundaryDomains.Along.compressed_polynomial
    [`BoundaryDomains.Along.insert_multiply,
      `BoundaryDomains.Along.insert_add,
      `BoundaryDomains.Along.insert_smul,
      `BoundaryDomains.Along.insert_star]
  requireSteps index `BoundaryDomains.Along.entry_equivalence
    [`BoundaryDomains.Along.entry_negligible,
      `BoundaryDomains.Along.axis_error,
      `BoundaryDomains.Along.quotient_eq]
  requireSteps index `BoundaryDomains.Along.ideal_iff
    [`BoundaryDomains.Along.negligible_zero,
      `BoundaryDomains.Along.negligible.add,
      `BoundaryDomains.Along.negligible.left,
      `BoundaryDomains.Along.negligible.right,
      `BoundaryDomains.Along.negligible.adjoint,
      `BoundaryDomains.Program.hs_left,
      `BoundaryDomains.Program.hs_sum_le,
      `BoundaryDomains.Program.hs_adj]
  requireSteps index `BoundaryDomains.Along.in_corner
    [`BoundaryDomains.Along.insert_class,
      `BoundaryDomains.Along.insert_multiply,
      `BoundaryDomains.frame_squeeze]
  requireSteps index `BoundaryDomains.Along.insert_class
    [`BoundaryDomains.Along.entry_equivalence,
      `BoundaryDomains.Along.quotient_out]
  requireSteps index `BoundaryDomains.Along.model_corner
    [`BoundaryDomains.Along.compressed_polynomial,
      `BoundaryDomains.Along.trace_corner,
      `BoundaryDomains.Along.tau_one]
  requireSteps index `BoundaryDomains.Along.original_model
    [`BoundaryDomains.Along.unitary_image,
      `BoundaryDomains.Along.polynomial_zero,
      `BoundaryDomains.Along.trace_polynomial,
      `BoundaryDomains.frame_contraction]
  requireSteps index `BoundaryDomains.Along.polynomial_zero
    [`BoundaryDomains.Along.quotient_zero,
      `BoundaryDomains.Along.polynomial_image,
      `BoundaryDomains.Along.polynomial_at,
      `BoundaryDomains.Along.ideal_iff]
  requireSteps index `BoundaryDomains.Along.quotient_eq
    [`BoundaryDomains.Along.ideal_iff]
  requireSteps index `BoundaryDomains.Along.reference_corner
    [`BoundaryDomains.Along.insert_star,
      `BoundaryDomains.Along.insert_multiply]
  requireSteps index `BoundaryDomains.Along.square_limit
    [`BoundaryDomains.Along.tau_limit,
      `BoundaryDomains.Along.quotient_star]
  requireSteps index `BoundaryDomains.Along.tau_limit
    [`BoundaryDomains.Along.mean_converges,
      `BoundaryDomains.Along.negligible.mean_limit,
      `BoundaryDomains.Along.quotient_eq]
  requireSteps index `BoundaryDomains.Along.trace_corner
    [`BoundaryDomains.Along.insert_class,
      `BoundaryDomains.Along.axis_trace,
      `BoundaryDomains.Along.tau_limit]
  requireSteps index `BoundaryDomains.Along.trace_properties
    [`BoundaryDomains.Along.nonzero,
      `BoundaryDomains.Along.tau_one,
      `BoundaryDomains.Along.tau_limit,
      `BoundaryDomains.Along.tau_add,
      `BoundaryDomains.Along.tau_linear,
      `BoundaryDomains.Along.tau_adjoint,
      `BoundaryDomains.Along.tau_cyclic,
      `BoundaryDomains.Along.positive,
      `BoundaryDomains.Along.faithful,
      `BoundaryDomains.Along.square_limit]
  requireSteps index `BoundaryDomains.Attained.integer_enumeration
    [`BoundaryDomains.Attained.integer_test]
  requireSteps index `BoundaryDomains.Attained.integer_hardness
    [`BoundaryDomains.HomInput.odd_input,
      `BoundaryDomains.Attained.short_hom,
      `BoundaryDomains.Effective.Run.comp]
  requireSteps index `BoundaryDomains.Attained.integer_test
    [`BoundaryDomains.Effective.Run.pair,
      `BoundaryDomains.Effective.Run.comp,
      `BoundaryDomains.Attained.truncate_run,
      `BoundaryDomains.Effective.Run.fst,
      `BoundaryDomains.Effective.Run.snd,
      `BoundaryDomains.Effective.Computes.ext,
      `BoundaryDomains.Effective.Computes.comp,
      `BoundaryDomains.Attained.test_reaches,
      `BoundaryDomains.Attained.truncate_at_order]
  requireSteps index `BoundaryDomains.Attained.integer_undecidable
    [`BoundaryDomains.Attained.integer_cycle_family,
      `BoundaryDomains.HomInput.cycle_input,
      `BoundaryDomains.Effective.Computes.comp]
  requireSteps index `BoundaryDomains.Attained.order_obstruction
    [`BoundaryDomains.Attained.integer_undecidable,
      `BoundaryDomains.Effective.Computes.ext,
      `BoundaryDomains.Effective.Computes.ex_le,
      `BoundaryDomains.Attained.integer_test]
  requireSteps index `BoundaryDomains.Compiler.Row.kernel_image
    [`BoundaryDomains.Compiler.Row.trail_iso,
      `BoundaryDomains.Compiler.Row.sign_iso,
      `BoundaryDomains.Compiler.Row.inner]
  requireSteps index `BoundaryDomains.Compiler.full_representatives
    [`BoundaryDomains.Compiler.all_control_full,
      `BoundaryDomains.Compiler.missing_payment,
      `BoundaryDomains.Compiler.missing_trial,
      `BoundaryDomains.Compiler.data_bound_raw,
      `BoundaryDomains.Compiler.positive_remainder]
  requireSteps index `BoundaryDomains.Compiler.near_saturation
    [`BoundaryDomains.Compiler.rank_window,
      `BoundaryDomains.Compiler.missing_trial,
      `BoundaryDomains.Compiler.missing_payment,
      `BoundaryDomains.Compiler.data_bound_raw]
  requireSteps index `BoundaryDomains.Compiler.positive_remainder
    [`BoundaryDomains.Compiler.trial_charges,
      `BoundaryDomains.Compiler.global_balance,
      `BoundaryDomains.Compiler.global_rank]
  requireSteps index `BoundaryDomains.Corners.join_rank_window
    [`BoundaryDomains.envelope_le,
      `BoundaryDomains.fits_join_iff,
      `BoundaryDomains.separate_join,
      `BoundaryDomains.join_split_bound,
      `BoundaryDomains.envelope_mono,
      `BoundaryDomains.Residual.complement,
      `BoundaryDomains.corner_compression,
      `BoundaryDomains.IsProjection.trace_eq_rank]
  requireSteps index `BoundaryDomains.Cycle.five_parameters
    [`BoundaryDomains.Cycle.pentagon_set,
      `BoundaryDomains.Flips.parameter_chain,
      `BoundaryDomains.Cycle.pentagon]
  requireSteps index `BoundaryDomains.Cycle.order_drop
    [`BoundaryDomains.Cycle.first_increase,
      `BoundaryDomains.Cycle.odd_cycle]
  requireSteps index `BoundaryDomains.Diagonal.classical_value
    [`BoundaryDomains.Diagonal.optimal_slots,
      `BoundaryDomains.Diagonal.score_formula,
      `BoundaryDomains.Diagonal.active_bound]
  requireSteps index `BoundaryDomains.Diagonal.entangled_lower
    [`BoundaryDomains.rewardedScores_nonempty,
      `BoundaryDomains.Diagonal.bounded_game,
      `BoundaryDomains.Diagonal.selector_mem,
      `BoundaryDomains.Dedicated.uniform_success]
  requireSteps index `BoundaryDomains.Diagonal.packing_lower
    [`BoundaryDomains.strict_le_soft,
      `BoundaryDomains.soft_le_beta,
      `BoundaryDomains.Diagonal.entangled_lower]
  requireSteps index `BoundaryDomains.Diagonal.pentagon_margin
    [`BoundaryDomains.Diagonal.bounded_game,
      `BoundaryDomains.Diagonal.selector_mem,
      `BoundaryDomains.Cycle.plane_proj,
      `BoundaryDomains.Dedicated.winning_pentagon,
      `BoundaryDomains.Cycle.pentagon]
  requireSteps index `BoundaryDomains.Diagonal.select_projection
    [`BoundaryDomains.Residual.complement,
      `BoundaryDomains.projection_one]
  requireSteps index `BoundaryDomains.Diagonal.selector_complete
    [`BoundaryDomains.Diagonal.select_projection,
      `BoundaryDomains.Saturation.transpose_projection,
      `BoundaryDomains.Diagonal.select_total]
  requireSteps index `BoundaryDomains.Diagonal.selector_mem
    [`BoundaryDomains.Diagonal.selector_complete,
      `BoundaryDomains.Diagonal.selector_average]
  requireSteps index `BoundaryDomains.Diagonal.shared_randomness
    [`BoundaryDomains.Diagonal.classical_value]
  requireSteps index `BoundaryDomains.Effective.attained_cut
    [`BoundaryDomains.RealInput.finite_order,
      `BoundaryDomains.optimum_le_envelope,
      `BoundaryDomains.envelope_gt_iff]
  requireSteps index `BoundaryDomains.Effective.margin_order
    [`BoundaryDomains.Effective.Computes.partial_select,
      `BoundaryDomains.Effective.Run.finite_value,
      `BoundaryDomains.FiniteTest.value_eq,
      `BoundaryDomains.RealInput.finite_order,
      `BoundaryDomains.envelope_gt_iff]
  requireSteps index `BoundaryDomains.Effective.margin_output
    [`BoundaryDomains.Effective.Computes.partial_select,
      `BoundaryDomains.Effective.margin_test_run,
      `BoundaryDomains.Effective.margin_certificate,
      `BoundaryDomains.FiniteTest.input_verifier,
      `BoundaryDomains.FiniteTest.unbounded_search,
      `BoundaryDomains.Reaches.realify,
      `BoundaryDomains.Reaches.rational_of_real]
  requireSteps index `BoundaryDomains.FiniteTest.lift_read
    [`BoundaryDomains.Fits.amplified,
      `BoundaryDomains.amplify_score,
      `BoundaryDomains.Compiler.representatives,
      `BoundaryDomains.Compiler.global_remainder,
      `BoundaryDomains.FiniteTest.source_count,
      `BoundaryDomains.Compiler.tuple_feasible]
  requireSteps index `BoundaryDomains.FiniteTest.order_value
    [`BoundaryDomains.FiniteTest.finite_search,
      `BoundaryDomains.RealInput.real_decision]
  requireSteps index `BoundaryDomains.FiniteTest.parallel_ranks
    [`BoundaryDomains.FiniteTest.rank_queries,
      `BoundaryDomains.FiniteTest.integer_formula,
      `BoundaryDomains.FiniteTest.peak_top]
  requireSteps index `BoundaryDomains.FiniteTest.rank_queries
    [`BoundaryDomains.FiniteTest.integer_formula,
      `BoundaryDomains.FiniteTest.formula_iff,
      `BoundaryDomains.FiniteTest.parallel_rank,
      `BoundaryDomains.FiniteTest.adaptive_rank,
      `BoundaryDomains.FiniteTest.probes_interval,
      `BoundaryDomains.FiniteTest.sample_order]
  requireSteps index `BoundaryDomains.FiniteTest.read_quotient
    [`BoundaryDomains.FiniteTest.written_rows,
      `BoundaryDomains.FiniteTest.row_identity_of_lists,
      `BoundaryDomains.FiniteTest.read_sequence,
      `BoundaryDomains.FiniteTest.lift_read,
      `BoundaryDomains.FiniteTest.source_count,
      `BoundaryDomains.Compiler.global_remainder,
      `BoundaryDomains.Along.original_model,
      `BoundaryDomains.Along.trace_properties,
      `BoundaryDomains.Along.ideal_iff,
      `BoundaryDomains.Along.polynomial_zero,
      `BoundaryDomains.Along.trace_polynomial,
      `BoundaryDomains.Along.insert_class,
      `BoundaryDomains.Along.model_corner,
      `BoundaryDomains.Along.trace_corner]
  requireSteps index `BoundaryDomains.FiniteTest.read_sequence
    [`BoundaryDomains.FiniteTest.lift_read,
      `BoundaryDomains.Compiler.tuple_feasible,
      `BoundaryDomains.Program.hs_nonneg,
      `BoundaryDomains.Program.eval_hs_upper]
  requireSteps index `BoundaryDomains.FiniteTest.source_count
    [`BoundaryDomains.Short.split_input,
      `BoundaryDomains.Short.split_feasible,
      `BoundaryDomains.Short.short_total,
      `BoundaryDomains.Short.short_readout]
  requireSteps index `BoundaryDomains.FiniteTest.trace_determinant
    [`BoundaryDomains.FiniteTest.shifted_product,
      `BoundaryDomains.FiniteTest.trace_coeff,
      `BoundaryDomains.FiniteTest.diagonal_trace,
      `BoundaryDomains.FiniteTest.count_one]
  requireSteps index `BoundaryDomains.Flips.bounded_realizable_iff
    [`BoundaryDomains.Flips.realizable_iff]
  requireSteps index `BoundaryDomains.Flips.parameter_chain
    [`BoundaryDomains.Flips.Measurements.columns,
      `BoundaryDomains.Flips.quantum_maximum,
      `BoundaryDomains.Flips.deterministic_rows]
  requireSteps index `BoundaryDomains.Flips.two_questions
    [`BoundaryDomains.Flips.bounded_realizable_iff]
  requireSteps index `BoundaryDomains.Forms.cutoff_energy
    [`BoundaryDomains.Forms.square_norm,
      `BoundaryDomains.Forms.cutoff_square,
      `BoundaryDomains.Forms.outside_mass,
      `BoundaryDomains.Forms.cutoff_count]
  requireSteps index `BoundaryDomains.Forms.cutoff_pair
    [`BoundaryDomains.Forms.scale_basis,
      `BoundaryDomains.Forms.relative_positive,
      `BoundaryDomains.Forms.cutoff_energy,
      `BoundaryDomains.Forms.square_conjugate,
      `BoundaryDomains.Forms.scaled_sum]
  requireSteps index `BoundaryDomains.Forms.cutoff_projection
    [`BoundaryDomains.Forms.resolve_rank,
      `BoundaryDomains.Forms.resolve_norm,
      `BoundaryDomains.Forms.resolve_mul,
      `BoundaryDomains.Forms.resolve_star]
  requireSteps index `BoundaryDomains.Forms.metric_pullback
    [`BoundaryDomains.Forms.congruence_normalizer,
      `BoundaryDomains.Forms.metric_letter,
      `BoundaryDomains.Forms.word_on_subspace,
      `BoundaryDomains.Forms.similar_word,
      `BoundaryDomains.Forms.exponential_budget]
  requireSteps index `BoundaryDomains.Forms.outside_mass
    [`BoundaryDomains.Forms.contractive_row,
      `BoundaryDomains.Forms.norm_symmetric]
  requireSteps index `BoundaryDomains.Forms.swap_tangent_sign
    [`BoundaryDomains.Forms.midpoint_coordinates,
      `BoundaryDomains.Forms.tangent_coordinates,
      `BoundaryDomains.Forms.sqrt_frame,
      `BoundaryDomains.Forms.unitary_offset,
      `BoundaryDomains.Forms.tangent_offset]
  requireSteps index `BoundaryDomains.Oracular.endpoint_marginal
    [`BoundaryDomains.Oracular.contexts_full,
      `BoundaryDomains.Oracular.singleton_action]
  requireSteps index `BoundaryDomains.Oracular.full_score
    [`BoundaryDomains.optimum_attained,
      `BoundaryDomains.Oracular.product_measurement,
      `BoundaryDomains.Oracular.upper_count,
      `BoundaryDomains.Fits.le_optimum,
      `BoundaryDomains.Oracular.unique_marginals]
  requireSteps index `BoundaryDomains.Oracular.link_test
    [`BoundaryDomains.Oracular.product_marginal,
      `BoundaryDomains.Oracular.vertex_clique]
  requireSteps index `BoundaryDomains.Oracular.product_marginal
    [`BoundaryDomains.Oracular.endpoint_marginal,
      `BoundaryDomains.Oracular.singleton_action]
  requireSteps index `BoundaryDomains.Oracular.product_measurement
    [`BoundaryDomains.Oracular.product_fits,
      `BoundaryDomains.Oracular.contexts_full,
      `BoundaryDomains.Oracular.product_complete]
  requireSteps index `BoundaryDomains.Oracular.read_measurement
    [`BoundaryDomains.Oracular.link_test,
      `BoundaryDomains.Oracular.contexts_full,
      `BoundaryDomains.Oracular.vertex_clique]
  requireSteps index `BoundaryDomains.Oracular.singleton_action
    [`BoundaryDomains.Fits.strictEdge,
      `BoundaryDomains.Oracular.contexts_full]
  requireSteps index `BoundaryDomains.Oracular.unique_marginals
    [`BoundaryDomains.Oracular.read_measurement,
      `BoundaryDomains.Oracular.product_marginal]
  requireSteps index `BoundaryDomains.OrderAudit.common_lcm
    [`BoundaryDomains.OrderAudit.cleared_multiple,
      `BoundaryDomains.OrderAudit.least_clearing_dvd,
      `BoundaryDomains.OrderAudit.cleared_residue,
      `BoundaryDomains.Fits.clearing_denominator]
  requireSteps index `BoundaryDomains.OrderAudit.join_envelope_at
    [`BoundaryDomains.OrderAudit.split_at_window,
      `BoundaryDomains.OrderAudit.score_times_order,
      `BoundaryDomains.OrderAudit.concrete_radius,
      `BoundaryDomains.separate_join,
      `BoundaryDomains.corner_compression]
  requireSteps index `BoundaryDomains.OrderAudit.join_equality
    [`BoundaryDomains.join_tradeoff,
      `BoundaryDomains.positive_rank_of_ne_zero]
  requireSteps index `BoundaryDomains.OrderAudit.projection_distance
    [`BoundaryDomains.GridCost.plane_square]
  requireSteps index `BoundaryDomains.OrderAudit.projection_intersection
    [`BoundaryDomains.OrderAudit.projection_rank_loss,
      `BoundaryDomains.OrderAudit.kernel_split,
      `BoundaryDomains.OrderAudit.joined_ranges,
      `BoundaryDomains.OrderAudit.stacked_kernel]
  requireSteps index `BoundaryDomains.OrderAudit.realify_norm
    [`BoundaryDomains.OrderAudit.intertwines_realify,
      `BoundaryDomains.OrderAudit.column_frame,
      `BoundaryDomains.OrderAudit.frame_norm,
      `BoundaryDomains.contractive]
  requireSteps index `BoundaryDomains.OrderAudit.round_in_support
    [`BoundaryDomains.OrderAudit.compression_trace,
      `BoundaryDomains.OrderAudit.half_projection,
      `BoundaryDomains.OrderAudit.half_error_scalar,
      `BoundaryDomains.OrderAudit.supported_trace,
      `BoundaryDomains.OrderAudit.trace_change,
      `BoundaryDomains.Forms.trace_cauchy]
  requireSteps index `BoundaryDomains.OrderAudit.scalar_rank
    [`BoundaryDomains.OrderAudit.idempotent_trace]
  requireSteps index `BoundaryDomains.RankCost.gaussian_irreducible
    [`BoundaryDomains.RankCost.gaussian_minpoly,
      `BoundaryDomains.RankCost.both_degrees,
      `BoundaryDomains.RankCost.test_irreducible,
      `BoundaryDomains.RankCost.fixed_simple,
      `BoundaryDomains.RankCost.imaginary_degree]
  requireSteps index `BoundaryDomains.RootTable.arbitrary_prime_program
    [`BoundaryDomains.RootTable.prime_exact_price,
      `BoundaryDomains.RootTable.prime_loss,
      `BoundaryDomains.RootTable.prime_constant_cost,
      `BoundaryDomains.RootTable.prime_clock,
      `BoundaryDomains.RootTable.unit_program_join,
      `BoundaryDomains.RootTable.unit_program_packing,
      `BoundaryDomains.RootTable.short_residuals,
      `BoundaryDomains.Short.short_extension,
      `BoundaryDomains.Short.strict_price,
      `BoundaryDomains.Compiler.short_rows,
      `BoundaryDomains.Compiler.short_equations_on,
      `BoundaryDomains.RootTable.complete_unit_join]
  requireSteps index `BoundaryDomains.RootTable.characteristic_values
    [`BoundaryDomains.Forms.characteristic_prime]
  requireSteps index `BoundaryDomains.RootTable.prime_clock
    [`BoundaryDomains.RootTable.generated_clock,
      `BoundaryDomains.RootTable.sector_multiplicity,
      `BoundaryDomains.RootTable.word_of_hom,
      `BoundaryDomains.RootTable.small_scalar,
      `BoundaryDomains.RootTable.prime_read_write,
      `BoundaryDomains.RootTable.scalar_residual]
  requireSteps index `BoundaryDomains.RootTable.prime_loss
    [`BoundaryDomains.RootTable.prime_numerator,
      `BoundaryDomains.RootTable.prime_read_link,
      `BoundaryDomains.RootTable.prime_letters,
      `BoundaryDomains.Forms.CentralPair.weighted_loss,
      `BoundaryDomains.RootTable.central_pair,
      `BoundaryDomains.RootTable.main_length]
  requireSteps index `BoundaryDomains.RootTable.prime_numerator
    [`BoundaryDomains.RootTable.prime_multiplication,
      `BoundaryDomains.RootTable.prime_word_test,
      `BoundaryDomains.RootTable.prime_quartic_test]
  requireSteps index `BoundaryDomains.unbounded_alternatives
    [`BoundaryDomains.escape_iff_positive_cost,
      `BoundaryDomains.cost_anti]
  requireSteps index `BoundaryDomains.EtrInput.single_complete
    [`BoundaryDomains.EtrInput.named_complete,
      `BoundaryDomains.FiniteTape.single_iff,
      `BoundaryDomains.FiniteTape.collapse_step,
      `BoundaryDomains.FiniteTape.compose_timed,
      `BoundaryDomains.FiniteTape.splice_steps,
      `BoundaryDomains.FiniteTape.output_length]
  requireSteps index `BoundaryDomains.EtrInput.single_formula
    [`BoundaryDomains.FiniteTest.formula_machine,
      `BoundaryDomains.EtrInput.name_machine,
      `BoundaryDomains.FiniteTape.compose_binary,
      `BoundaryDomains.FiniteTape.compose_machine,
      `BoundaryDomains.FiniteTest.fixed_real_query,
      `BoundaryDomains.EtrInput.equation_iff]
  requireSteps index `BoundaryDomains.EtrInput.single_hard_family
    [`BoundaryDomains.EtrInput.single_rows,
      `BoundaryDomains.FiniteTape.collapse,
      `BoundaryDomains.FiniteTape.compose_binary,
      `BoundaryDomains.FiniteTape.compose_machine,
      `BoundaryDomains.FiniteTape.splice_steps,
      `BoundaryDomains.FiniteTape.output_length]
  requireSteps index `BoundaryDomains.EtrInput.single_reduction
    [`BoundaryDomains.EtrInput.single_complete,
      `BoundaryDomains.FiniteTape.collapse,
      `BoundaryDomains.FiniteTape.compose_timed]
  requireSteps index `BoundaryDomains.EtrInput.single_rows
    [`BoundaryDomains.EtrInput.named_tables,
      `BoundaryDomains.FiniteTape.compose_binary,
      `BoundaryDomains.FiniteTape.splice_steps,
      `BoundaryDomains.FiniteTape.output_length]
  requireSteps index `BoundaryDomains.FiniteTape.Relocation.instruction
    [`BoundaryDomains.FiniteTape.Relocation.stacks_at,
      `BoundaryDomains.FiniteTape.Relocation.stacks_top,
      `BoundaryDomains.FiniteTape.Relocation.stacks_update]
  requireSteps index `BoundaryDomains.FiniteTape.collapse
    [`BoundaryDomains.FiniteTape.compose_machine,
      `BoundaryDomains.FiniteTape.compose_timed,
      `BoundaryDomains.FiniteTape.splice_steps]
  requireSteps index `BoundaryDomains.FiniteTape.collapse_certificate
    [`BoundaryDomains.FiniteTape.collapse,
      `BoundaryDomains.FiniteTape.finite_domains,
      `BoundaryDomains.FiniteTape.output_length]
  requireSteps index `BoundaryDomains.FiniteTape.compose_timed
    [`BoundaryDomains.FiniteTape.splice_steps,
      `BoundaryDomains.FiniteTape.finite_splice,
      `BoundaryDomains.FiniteTape.joint_time,
      `BoundaryDomains.FiniteTape.monotone_cost,
      `BoundaryDomains.FiniteTape.output_length]
  requireSteps index `BoundaryDomains.FiniteTape.output_length
    [`BoundaryDomains.FiniteTape.final_length,
      `BoundaryDomains.FiniteTape.stack_growth,
      `BoundaryDomains.FiniteTape.one_transition,
      `BoundaryDomains.FiniteTape.instruction_growth]
  requireSteps index `BoundaryDomains.FiniteTape.single_iff
    [`BoundaryDomains.FiniteTape.pipeline_iff,
      `BoundaryDomains.FiniteTape.collapse_step,
      `BoundaryDomains.FiniteTape.collapse]
  requireSteps index `BoundaryDomains.FiniteTape.splice_steps
    [`BoundaryDomains.FiniteTape.Relocation.execution,
      `BoundaryDomains.FiniteTape.Relocation.instruction,
      `BoundaryDomains.FiniteTape.first_inj,
      `BoundaryDomains.FiniteTape.second_inj,
      `BoundaryDomains.FiniteTape.start_port,
      `BoundaryDomains.FiniteTape.handoff,
      `BoundaryDomains.FiniteTape.end_port]
  requireSteps index `BoundaryDomains.Magic.edge_zero
    [`BoundaryDomains.Magic.conflicting_cells,
      `BoundaryDomains.Magic.distinct_answers,
      `BoundaryDomains.Magic.conflicting,
      `BoundaryDomains.Magic.cell_sign,
      `BoundaryDomains.Magic.third_sign,
      `BoundaryDomains.Magic.initial_pair]
  requireSteps index `BoundaryDomains.Magic.independence
    [`BoundaryDomains.Magic.bound_five,
      `BoundaryDomains.Magic.missed_line,
      `BoundaryDomains.Magic.no_consistent_six,
      `BoundaryDomains.Magic.spin_product,
      `BoundaryDomains.Magic.five_positive]
  requireSteps index `BoundaryDomains.Magic.line_commute
    [`BoundaryDomains.Magic.first_commute,
      `BoundaryDomains.Magic.initial_pair,
      `BoundaryDomains.Magic.third_equals,
      `BoundaryDomains.Magic.two_crossings,
      `BoundaryDomains.Magic.last_crossing,
      `BoundaryDomains.Magic.xz,
      `BoundaryDomains.Magic.zx]
  requireSteps index `BoundaryDomains.Magic.line_parity
    [`BoundaryDomains.Magic.initial_pair,
      `BoundaryDomains.Magic.board_square,
      `BoundaryDomains.Magic.pauli_squares]
  requireSteps index `BoundaryDomains.Magic.magic_square
    [`BoundaryDomains.Magic.independence,
      `BoundaryDomains.Magic.quantum,
      `BoundaryDomains.Magic.six_measurements,
      `BoundaryDomains.Magic.context_rank,
      `BoundaryDomains.Magic.packing_rank,
      `BoundaryDomains.Magic.table_fits,
      `BoundaryDomains.Magic.order_four,
      `BoundaryDomains.Magic.all_orders,
      `BoundaryDomains.Magic.rank_bound,
      `BoundaryDomains.Magic.order_bound,
      `BoundaryDomains.Flips.push_rank,
      `BoundaryDomains.Flips.family_rank]
  requireSteps index `BoundaryDomains.Magic.quantum
    [`BoundaryDomains.Magic.six_measurements,
      `BoundaryDomains.Flips.push_measurements,
      `BoundaryDomains.Flips.quantum_maximum,
      `BoundaryDomains.Flips.size_bound]
  requireSteps index `BoundaryDomains.Magic.signs_exact
    [`BoundaryDomains.Magic.spin_product]
  requireSteps index `BoundaryDomains.Magic.six_measurements
    [`BoundaryDomains.Magic.full_row,
      `BoundaryDomains.Magic.joint_complete,
      `BoundaryDomains.Magic.select_sum,
      `BoundaryDomains.Magic.table_entries,
      `BoundaryDomains.Magic.edge_zero,
      `BoundaryDomains.Magic.joint_projection]
  requireSteps index `BoundaryDomains.Magic.spectral_admissible
    [`BoundaryDomains.Magic.third_sign,
      `BoundaryDomains.Magic.first_sign,
      `BoundaryDomains.Magic.second_sign,
      `BoundaryDomains.Magic.right_accept]
  requireSteps index `BoundaryDomains.Magic.spectral_excluded
    [`BoundaryDomains.Magic.spin_product,
      `BoundaryDomains.Magic.third_sign,
      `BoundaryDomains.Magic.rejects,
      `BoundaryDomains.Magic.joint_projection]
  requireSteps index `BoundaryDomains.Magic.square_clock
    [`BoundaryDomains.Magic.square_bits,
      `BoundaryDomains.Magic.independence,
      `BoundaryDomains.Magic.quantum,
      `BoundaryDomains.Magic.four_dimensions,
      `BoundaryDomains.Magic.order_four,
      `BoundaryDomains.Magic.all_orders,
      `BoundaryDomains.Flips.exact_embedding,
      `BoundaryDomains.Flips.classical_clock,
      `BoundaryDomains.Flips.signed_endpoints]
  requireSteps index `BoundaryDomains.Magic.table_entries
    [`BoundaryDomains.Magic.select_entries,
      `BoundaryDomains.Magic.board_entries,
      `BoundaryDomains.Magic.tensor_entries,
      `BoundaryDomains.Magic.two_crossings]
  requireSteps index `BoundaryDomains.ThreeCNF.adjacency
    [`BoundaryDomains.ThreeCNF.clause_val]
  requireSteps index `BoundaryDomains.ThreeCNF.choose_occurrences
    [`BoundaryDomains.ThreeCNF.clause_place,
      `BoundaryDomains.ThreeCNF.adjacency]
  requireSteps index `BoundaryDomains.ThreeCNF.independence
    [`BoundaryDomains.ThreeCNF.clauses_iff,
      `BoundaryDomains.ThreeCNF.read_assignment,
      `BoundaryDomains.ThreeCNF.choose_occurrences,
      `BoundaryDomains.ThreeCNF.meets_every_clause,
      `BoundaryDomains.ThreeCNF.at_most_one]
  requireSteps index `BoundaryDomains.ThreeCNF.one_cap
    [`BoundaryDomains.ThreeCNF.one_score,
      `BoundaryDomains.capped_le,
      `BoundaryDomains.optimum_le_capped]
  requireSteps index `BoundaryDomains.ThreeCNF.one_score
    [`BoundaryDomains.ThreeCNF.scalar_support,
      `BoundaryDomains.scalar_independent,
      `BoundaryDomains.optimum_attained]
  requireSteps index `BoundaryDomains.ThreeCNF.order_one_reduction
    [`BoundaryDomains.ThreeCNF.query_machine,
      `BoundaryDomains.ThreeCNF.reductions,
      `BoundaryDomains.ThreeCNF.request_bound,
      `BoundaryDomains.ThreeCNF.thresholds,
      `BoundaryDomains.Bounded.Transduces.finite_alphabet,
      `BoundaryDomains.ThreeCNF.choose_occurrences,
      `BoundaryDomains.ThreeCNF.read_assignment]
  requireSteps index `BoundaryDomains.ThreeCNF.pad_iff
    [`BoundaryDomains.ThreeCNF.triple_iff,
      `BoundaryDomains.ThreeCNF.expands_iff,
      `BoundaryDomains.ThreeCNF.triple_entry]
  requireSteps index `BoundaryDomains.ThreeCNF.pad_word
    [`BoundaryDomains.ThreeCNF.pad_header,
      `BoundaryDomains.ThreeCNF.triple_list,
      `BoundaryDomains.ThreeCNF.expand_at,
      `BoundaryDomains.ThreeCNF.copy_literal,
      `BoundaryDomains.ThreeCNF.emit_expanded,
      `BoundaryDomains.ThreeCNF.short_position,
      `BoundaryDomains.ThreeCNF.short_end]
  requireSteps index `BoundaryDomains.ThreeCNF.padding_machine
    [`BoundaryDomains.ThreeCNF.short_injective,
      `BoundaryDomains.ThreeCNF.pad_iff,
      `BoundaryDomains.ThreeCNF.formula_injective,
      `BoundaryDomains.ThreeCNF.pad_word,
      `BoundaryDomains.Bounded.Transduces.finite_alphabet]
  requireSteps index `BoundaryDomains.ThreeCNF.print_graph
    [`BoundaryDomains.Bounded.emit_adjacency,
      `BoundaryDomains.ThreeCNF.read_edge,
      `BoundaryDomains.ThreeCNF.read_sign,
      `BoundaryDomains.ThreeCNF.read_name,
      `BoundaryDomains.ThreeCNF.bit_correct,
      `BoundaryDomains.ThreeCNF.probe_entry]
  requireSteps index `BoundaryDomains.ThreeCNF.print_query
    [`BoundaryDomains.ThreeCNF.print_target,
      `BoundaryDomains.ThreeCNF.print_graph]
  requireSteps index `BoundaryDomains.ThreeCNF.query_machine
    [`BoundaryDomains.Bounded.Transduces.finite_alphabet,
      `BoundaryDomains.Bounded.emitted,
      `BoundaryDomains.ThreeCNF.print_query]
  requireSteps index `BoundaryDomains.ThreeCNF.read_assignment
    [`BoundaryDomains.ThreeCNF.adjacency]
  requireSteps index `BoundaryDomains.ThreeCNF.reductions
    [`BoundaryDomains.ThreeCNF.formula_injective,
      `BoundaryDomains.ThreeCNF.query_injective,
      `BoundaryDomains.ThreeCNF.thresholds,
      `BoundaryDomains.ThreeCNF.query_machine]
  requireSteps index `BoundaryDomains.ThreeCNF.scalar_support
    [`BoundaryDomains.ThreeCNF.binary_projection,
      `BoundaryDomains.Fits.edge_rank]
  requireSteps index `BoundaryDomains.ThreeCNF.short_machine
    [`BoundaryDomains.ThreeCNF.padding_machine,
      `BoundaryDomains.ThreeCNF.query_machine,
      `BoundaryDomains.FiniteTape.compose_binary,
      `BoundaryDomains.FiniteTape.splice_steps]
  requireSteps index `BoundaryDomains.ThreeCNF.short_reduction
    [`BoundaryDomains.ThreeCNF.short_injective,
      `BoundaryDomains.ThreeCNF.query_injective,
      `BoundaryDomains.ThreeCNF.short_machine,
      `BoundaryDomains.ThreeCNF.short_threshold,
      `BoundaryDomains.ThreeCNF.one_cap,
      `BoundaryDomains.ThreeCNF.one_score]
  requireSteps index `BoundaryDomains.ThreeCNF.short_threshold
    [`BoundaryDomains.ThreeCNF.padded_count,
      `BoundaryDomains.ThreeCNF.pad_iff,
      `BoundaryDomains.ThreeCNF.thresholds,
      `BoundaryDomains.ThreeCNF.independence]
  requireSteps index `BoundaryDomains.ThreeCNF.single_transfer
    [`BoundaryDomains.FiniteTape.compose_binary,
      `BoundaryDomains.FiniteTape.collapse,
      `BoundaryDomains.FiniteTape.pipeline_iff,
      `BoundaryDomains.FiniteTape.splice_steps,
      `BoundaryDomains.ThreeCNF.order_one_reduction,
      `BoundaryDomains.ThreeCNF.query_machine,
      `BoundaryDomains.ThreeCNF.thresholds]
  requireSteps index `BoundaryDomains.ThreeCNF.thresholds
    [`BoundaryDomains.ThreeCNF.independence,
      `BoundaryDomains.ThreeCNF.one_score,
      `BoundaryDomains.ThreeCNF.one_cap]
  requireSteps index `BoundaryDomains.RootTable.vanishing_assignment
    [`BoundaryDomains.RootTable.image_assignment,
      `BoundaryDomains.RootTable.small_scalar,
      `BoundaryDomains.RootTable.exact_phase,
      `BoundaryDomains.RootTable.central_sector,
      `BoundaryDomains.RootTable.finite_image,
      `BoundaryDomains.RootTable.unit_loss,
      `BoundaryDomains.RootTable.first_loss]
  requireSteps index `BoundaryDomains.RootTable.half_minimum
    [`BoundaryDomains.RootTable.negative_phase,
      `BoundaryDomains.RootTable.central_sector,
      `BoundaryDomains.RootTable.optimal_rotation,
      `BoundaryDomains.RootTable.difference_of_reflection,
      `BoundaryDomains.RootTable.phase_withTrivial,
      `BoundaryDomains.RootTable.first_loss]
  requireSteps index `BoundaryDomains.Cycle.odd_cycle
    [`BoundaryDomains.Cycle.kernel_path,
      `BoundaryDomains.Cycle.angle_along_path,
      `BoundaryDomains.Cycle.plane_fits,
      `BoundaryDomains.Cycle.cycle_upper,
      `BoundaryDomains.peakRank_superadditive]
  requireSteps index `BoundaryDomains.Family.uniform_comparison
    [`BoundaryDomains.Family.gain_limit,
      `BoundaryDomains.Family.finite_cap_control]
  requireSteps index `BoundaryDomains.two_readings
    [`BoundaryDomains.mixed_supremum,
      `BoundaryDomains.mixed_limit,
      `BoundaryDomains.recover_endpoints]
  requireSteps index `BoundaryDomains.Residual.unitary_cost
    [`BoundaryDomains.Residual.inverse_cut,
      `BoundaryDomains.Residual.reflected_loss,
      `BoundaryDomains.best_correction,
      `BoundaryDomains.spectral_repair]
  requireSteps index `BoundaryDomains.Residual.normalization_gap
    [`BoundaryDomains.Residual.normalized_example, `BoundaryDomains.Residual.unitary_cost,
      `BoundaryDomains.single_edge, `BoundaryDomains.badCount_zero]
  requireSteps index `BoundaryDomains.Residual.same_threshold
    [`BoundaryDomains.Residual.inverse_cut,
      `BoundaryDomains.badCount_contract,
      `BoundaryDomains.spectral_repair]
  requireSteps index `BoundaryDomains.Residual.strict_program
    [`BoundaryDomains.Residual.field_kernel,
      `BoundaryDomains.field_repair,
      `BoundaryDomains.field_trim,
      `BoundaryDomains.Coeff.projected]
  requireSteps index `BoundaryDomains.denominator_cost
    [`BoundaryDomains.strict_rank_penalty,
      `BoundaryDomains.cleared_edge]
  requireSteps index `BoundaryDomains.commuting_beta
    [`BoundaryDomains.contribution_atom,
      `BoundaryDomains.contribution_split,
      `BoundaryDomains.scalar_independent]
  requireSteps index `BoundaryDomains.commuting_exact
    [`BoundaryDomains.contribution_split,
      `BoundaryDomains.scalar_independent]
  requireSteps index `BoundaryDomains.strict_join
    [`BoundaryDomains.exact_split,
      `BoundaryDomains.join_split_bound,
      `BoundaryDomains.corner_compression]
  requireSteps index `BoundaryDomains.soft_join
    [`BoundaryDomains.separate_join,
      `BoundaryDomains.small_complement,
      `BoundaryDomains.corner_cross]
  requireSteps index `BoundaryDomains.unit_join
    [`BoundaryDomains.join_tradeoff,
      `BoundaryDomains.corner_bound,
      `BoundaryDomains.Reaches.rational_of_real,
      `BoundaryDomains.Reaches.realify]
  requireSteps index `BoundaryDomains.Alignment.align
    [`BoundaryDomains.Alignment.match_on,
      `BoundaryDomains.Alignment.reflection_unitary,
      `BoundaryDomains.Alignment.reflection_move]
  requireSteps index `BoundaryDomains.Compiler.QuadraticInput.fixed_graph
    [`BoundaryDomains.Compiler.graph_of_rows,
      `BoundaryDomains.Compiler.QuadraticInput.rank_restriction,
      `BoundaryDomains.Compiler.QuadraticInput.extended_charge,
      `BoundaryDomains.Compiler.QuadraticInput.extend_feasible]
  requireSteps index `BoundaryDomains.Compiler.graph_of_rows
    [`BoundaryDomains.Compiler.Row.expression,
      `BoundaryDomains.Compiler.short_equations_on,
      `BoundaryDomains.Program.price_attained,
      `BoundaryDomains.Program.price_le]
  requireSteps index `BoundaryDomains.Reader.cliques_alone
    [`BoundaryDomains.Reader.reader_read]
  requireSteps index `BoundaryDomains.Reader.reader_read
    [`BoundaryDomains.Reader.Clique.full_iff,
      `BoundaryDomains.Reader.Complete.middle_A,
      `BoundaryDomains.Reader.Links.events_zero,
      `BoundaryDomains.Reader.Complete.outputs]
  requireSteps index `BoundaryDomains.Reader.reader_extend
    [`BoundaryDomains.Reader.chosen_bases,
      `BoundaryDomains.Reader.from_symmetries,
      `BoundaryDomains.Reader.Bases.shift_symmetry,
      `BoundaryDomains.Reader.Complete.outputs,
      `BoundaryDomains.Reader.extends_fits]
  requireSteps index `BoundaryDomains.RootTable.unit_example
    [`BoundaryDomains.RootTable.unit_graph,
      `BoundaryDomains.RootTable.weighted_graph,
      `BoundaryDomains.RootTable.unit_price,
      `BoundaryDomains.RootTable.unit_loss,
      `BoundaryDomains.RootTable.exact_minimum,
      `BoundaryDomains.RootTable.vanishing_assignment,
      `BoundaryDomains.RootTable.assigned_price,
      `BoundaryDomains.RootTable.recovery_loss,
      `BoundaryDomains.RootTable.read_links,
      `BoundaryDomains.RootTable.recover_word,
      `BoundaryDomains.RootTable.recover_power,
      `BoundaryDomains.RootTable.main_rows,
      `BoundaryDomains.Compiler.short_equations,
      `BoundaryDomains.unit_join,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.half_graph
    [`BoundaryDomains.RootTable.first_price,
      `BoundaryDomains.RootTable.first_loss,
      `BoundaryDomains.RootTable.half_minimum,
      `BoundaryDomains.RootTable.vanishing_assignment,
      `BoundaryDomains.Compiler.short_equations,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RankCost.four_roots
    [`BoundaryDomains.RankCost.test_irreducible,
      `BoundaryDomains.RankCost.orbit_degree,
      `BoundaryDomains.RankCost.nonreal_pair,
      `BoundaryDomains.Conjugates.conjugate_sqrt13]
  requireSteps index `BoundaryDomains.RootTable.rational_price
    [`BoundaryDomains.RankCost.full_quartic,
      `BoundaryDomains.RankCost.fix_imaginary,
      `BoundaryDomains.RootTable.recovery_loss]
  requireSteps index `BoundaryDomains.Factor.scale_order
    [`BoundaryDomains.Factor.scale_cancel,
      `BoundaryDomains.Factor.no_three,
      `BoundaryDomains.Alignment.align,
      `BoundaryDomains.Factor.length_block]
  requireSteps index `BoundaryDomains.RootTable.three_values
    [`BoundaryDomains.RootTable.main_rows,
      `BoundaryDomains.RootTable.rational_orders,
      `BoundaryDomains.RootTable.rational_price,
      `BoundaryDomains.RankCost.full_quartic,
      `BoundaryDomains.Compiler.global_order_law,
      `BoundaryDomains.Compiler.full_order,
      `BoundaryDomains.Compiler.full_similarity,
      `BoundaryDomains.Reader.sum_similarity,
      `BoundaryDomains.Reader.three_axes,
      `BoundaryDomains.Factor.scale_order,
      `BoundaryDomains.RootTable.first_price,
      `BoundaryDomains.RootTable.main_windows,
      `BoundaryDomains.Compiler.global_exact,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.VectorAction.group_angle
    [`BoundaryDomains.VectorAction.mean_norm,
      `BoundaryDomains.VectorAction.projection_bound,
      `BoundaryDomains.VectorAction.split_bound,
      `BoundaryDomains.VectorAction.split_energy,
      `BoundaryDomains.VectorAction.exceptional,
      `BoundaryDomains.Forms.proper_fraction]
  requireSteps index `BoundaryDomains.GridCost.fixed_bounds
    [`BoundaryDomains.GridCost.realize_vector,
      `BoundaryDomains.GridCost.grid_score,
      `BoundaryDomains.GridCost.clear_grid,
      `BoundaryDomains.GridCost.normalized_distance,
      `BoundaryDomains.GridCost.real_basis]
  requireSteps index `BoundaryDomains.GridCost.capped_bounds
    [`BoundaryDomains.GridCost.budget_mono_order,
      `BoundaryDomains.GridCost.simultaneous_grid]
  requireSteps index `BoundaryDomains.GridCost.bit_length
    [`BoundaryDomains.GridCost.threshold_cost,
      `BoundaryDomains.GridCost.log_bits,
      `BoundaryDomains.GridCost.mesh_bound,
      `BoundaryDomains.Clears.lower,
      `BoundaryDomains.GridCost.simultaneous_grid]
  requireSteps index `BoundaryDomains.GridCost.rank_equivalence
    [`BoundaryDomains.GridCost.limit_ranks,
      `BoundaryDomains.GridCost.simultaneous_grid]
  requireSteps index `BoundaryDomains.Flips.exact_embedding
    [`BoundaryDomains.Flips.circuit_correct,
      `BoundaryDomains.Flips.circuit_size,
      `BoundaryDomains.Flips.opening_map,
      `BoundaryDomains.Flips.start_comparison,
      `BoundaryDomains.Flips.quantum_le,
      `BoundaryDomains.Flips.independent_le,
      `BoundaryDomains.Flips.packing_le]
  requireSteps index `BoundaryDomains.Flips.table_embedding
    [`BoundaryDomains.Flips.retract,
      `BoundaryDomains.Flips.push_fits,
      `BoundaryDomains.Flips.push_rank,
      `BoundaryDomains.Flips.push_measurements]
  requireSteps index `BoundaryDomains.Flips.pairing
    [`BoundaryDomains.Flips.attained_count,
      `BoundaryDomains.Flips.realizable_iff,
      `BoundaryDomains.Flips.pair_changes,
      `BoundaryDomains.Flips.compress,
      `BoundaryDomains.Flips.order_independent,
      `BoundaryDomains.Flips.unpack_chain,
      `BoundaryDomains.Flips.unpack_count]
  requireSteps index `BoundaryDomains.Flips.game_threshold_reduction
    [`BoundaryDomains.Flips.game_at_order,
      `BoundaryDomains.Flips.game_complete,
      `BoundaryDomains.Flips.game_threshold,
      `BoundaryDomains.Flips.exact_embedding,
      `BoundaryDomains.Flips.label_optimum]
  requireSteps index `BoundaryDomains.Correction.rational_correction
    [`BoundaryDomains.Correction.order_witness,
      `BoundaryDomains.Correction.corrected_soft,
      `BoundaryDomains.Correction.general_cap,
      `BoundaryDomains.Correction.reader_balance,
      `BoundaryDomains.Compiler.weighted_optimum,
      `BoundaryDomains.Reader.reader_extend_field]
  requireSteps index `BoundaryDomains.Clip.clip_unit
    [`BoundaryDomains.Clip.clipping,
      `BoundaryDomains.RootTable.unit_example,
      `BoundaryDomains.Correction.rational_correction,
      `BoundaryDomains.Clip.rational_offset,
      `BoundaryDomains.Clip.choose_sizes,
      `BoundaryDomains.Clip.independent_branch,
      `BoundaryDomains.Clip.soft_repeat,
      `BoundaryDomains.Clip.soft_add,
      `BoundaryDomains.soft_join,
      `BoundaryDomains.join_constant,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Clip.two_promises
    [`BoundaryDomains.Clip.threshold_graph,
      `BoundaryDomains.Clip.reverse_signal,
      `BoundaryDomains.strict_join,
      `BoundaryDomains.soft_join]
  requireSteps index `BoundaryDomains.FiniteTest.fixed_etr_complete
    [`BoundaryDomains.FiniteTest.compiled_reduction,
      `BoundaryDomains.FiniteTest.ratio_member,
      `BoundaryDomains.FiniteTest.formula_machine,
      `BoundaryDomains.FiniteTest.complete_from_inversion,
      `BoundaryDomains.FiniteTest.Reduces.trans,
      `BoundaryDomains.FiniteTest.Reduces.one,
      `BoundaryDomains.FiniteTest.formula_binary,
      `BoundaryDomains.Bounded.formula_algorithm,
      `BoundaryDomains.Bounded.replica_printer,
      `BoundaryDomains.Bounded.replica_scores,
      `BoundaryDomains.Bounded.inversion_printer,
      `BoundaryDomains.Bounded.Transduces.tm2,
      `BoundaryDomains.Bounded.Transduces.finite_alphabet,
      `BoundaryDomains.Bounded.quotient_printer,
      `BoundaryDomains.Bounded.read_fields,
      `BoundaryDomains.Template.template_orders,
      `BoundaryDomains.Template.at_limit,
      `BoundaryDomains.FiniteTest.inv_sound,
      `BoundaryDomains.FiniteTest.even_model,
      `BoundaryDomains.FiniteTest.fixed_real_query,
      `BoundaryDomains.FiniteTest.graph_injective,
      `BoundaryDomains.FiniteTest.expression_injective,
      `BoundaryDomains.FiniteTest.inversion_injective]
  requireSteps index `BoundaryDomains.FiniteTest.printed_growth
    [`BoundaryDomains.FiniteTest.print_exists,
      `BoundaryDomains.FiniteTest.printed_orders,
      `BoundaryDomains.FiniteTest.output_curve,
      `BoundaryDomains.FiniteTest.term_curve,
      `BoundaryDomains.FiniteTest.fixed_real_query,
      `BoundaryDomains.FiniteTest.expression_size,
      `BoundaryDomains.FiniteTest.formula_weight,
      `BoundaryDomains.FiniteTest.formula_iff,
      `BoundaryDomains.FiniteTest.fixed_orders,
      `BoundaryDomains.FiniteTest.layout_unique,
      `BoundaryDomains.FiniteTest.rows_unique,
      `BoundaryDomains.FiniteTest.bounded_print]
  requireSteps index `BoundaryDomains.FiniteTest.inversion_numbering
    [`BoundaryDomains.FiniteTest.tape_onto,
      `BoundaryDomains.FiniteTest.inversion_injective,
      `BoundaryDomains.FiniteTest.position_run,
      `BoundaryDomains.FiniteTest.count_run,
      `BoundaryDomains.FiniteTest.normalized_run,
      `BoundaryDomains.FiniteTest.item_run]
  requireSteps index `BoundaryDomains.Attained.attained_language
    [`BoundaryDomains.Attained.enumerable,
      `BoundaryDomains.Attained.odd_hardness,
      `BoundaryDomains.Attained.cycle_family,
      `BoundaryDomains.Attained.hom_reduction,
      `BoundaryDomains.Attained.build_clocks,
      `BoundaryDomains.Attained.pair_optimum,
      `BoundaryDomains.FiniteTest.query_decidable]
  requireSteps index `BoundaryDomains.FiniteTest.real_reductions
    [`BoundaryDomains.FiniteTest.formula_iff,
      `BoundaryDomains.FiniteTest.caps_iff,
      `BoundaryDomains.FiniteTest.emit_formula,
      `BoundaryDomains.FiniteTest.emit_cap,
      `BoundaryDomains.FiniteTest.formula_weight,
      `BoundaryDomains.FiniteTest.cap_weight]
  requireSteps index `BoundaryDomains.FiniteVerify.polynomial_verifier
    [`BoundaryDomains.FiniteVerify.program_iff,
      `BoundaryDomains.FiniteVerify.bit_budget,
      `BoundaryDomains.FiniteVerify.count_eq,
      `BoundaryDomains.FiniteVerify.stage_bound,
      `BoundaryDomains.FiniteTest.verified_iff,
      `BoundaryDomains.FiniteTest.integer_criterion,
      `BoundaryDomains.FiniteTest.faddeev]
  requireSteps index `BoundaryDomains.FiniteTest.eleven_axes
    [`BoundaryDomains.FiniteTest.written_rows,
      `BoundaryDomains.FiniteTest.read_model,
      `BoundaryDomains.FiniteTest.write_model,
      `BoundaryDomains.FiniteTest.limit_model,
      `BoundaryDomains.FiniteTest.eleven_dvd]
  requireSteps index `BoundaryDomains.FiniteTest.fixed_orders
    [`BoundaryDomains.FiniteTest.eleven_axes,
      `BoundaryDomains.FiniteTest.lift_real_solution,
      `BoundaryDomains.FiniteTest.inv_sound,
      `BoundaryDomains.FiniteTest.even_model,
      `BoundaryDomains.FiniteTest.presentation_budget]
  requireSteps index `BoundaryDomains.Bounded.arbitrary_lists
    [`BoundaryDomains.Bounded.bounded_compiler, `BoundaryDomains.Bounded.EquationList.pad_injective,
      `BoundaryDomains.Bounded.EquationList.model_iff, `BoundaryDomains.Bounded.EquationList.quotient_iff,
      `BoundaryDomains.Bounded.nonzero_tracial, `BoundaryDomains.Bounded.Transduces.finite_alphabet]
  requireSteps index `BoundaryDomains.Bounded.bounded_compiler
    [`BoundaryDomains.Bounded.list_injective,
      `BoundaryDomains.Bounded.list_legible,
      `BoundaryDomains.Bounded.list_chooser,
      `BoundaryDomains.Bounded.pattern_printer,
      `BoundaryDomains.Bounded.assembly_printer,
      `BoundaryDomains.Bounded.block_printer,
      `BoundaryDomains.Bounded.quotient_printer,
      `BoundaryDomains.Template.assembled_certificate,
      `BoundaryDomains.Template.gate_solution,
      `BoundaryDomains.Template.selected_model,
      `BoundaryDomains.Template.selected_trace,
      `BoundaryDomains.Template.assembled_trace,
      `BoundaryDomains.Template.assembled_model,
      `BoundaryDomains.Template.model_from_assembly,
      `BoundaryDomains.Template.summed_defects,
      `BoundaryDomains.Template.every_vertex,
      `BoundaryDomains.Template.local_edge,
      `BoundaryDomains.FiniteTest.eleven_dvd,
      `BoundaryDomains.Bounded.Printer.runtime]
  requireSteps index `BoundaryDomains.Bounded.timed_reductions
    [`BoundaryDomains.Bounded.graph_algorithm,
      `BoundaryDomains.Bounded.replica_printer,
      `BoundaryDomains.Bounded.replica_scores,
      `BoundaryDomains.Bounded.formula_algorithm,
      `BoundaryDomains.Bounded.emit_threshold,
      `BoundaryDomains.Bounded.inversion_printer,
      `BoundaryDomains.Bounded.read_fields,
      `BoundaryDomains.Bounded.signal_at,
      `BoundaryDomains.Bounded.ordinal_system,
      `BoundaryDomains.Bounded.labelled_tests,
      `BoundaryDomains.Template.template_orders,
      `BoundaryDomains.Template.at_limit,
      `BoundaryDomains.Template.template_scalar,
      `BoundaryDomains.Template.model_from_layout,
      `BoundaryDomains.FiniteTest.inv_sound,
      `BoundaryDomains.FiniteTest.even_model,
      `BoundaryDomains.FiniteTest.fixed_real_query,
      `BoundaryDomains.Bounded.Printer.runtime]
  requireSteps index `BoundaryDomains.Bounded.replica_printer
    [`BoundaryDomains.Bounded.inversion_printer,
      `BoundaryDomains.Bounded.wire_access,
      `BoundaryDomains.Bounded.block_printer,
      `BoundaryDomains.Bounded.quotient_printer,
      `BoundaryDomains.Bounded.Legible.vertex_edge,
      `BoundaryDomains.Bounded.Legible.same_vertex,
      `BoundaryDomains.Template.local_edge,
      `BoundaryDomains.FiniteTest.written_rows]
  requireSteps index `BoundaryDomains.Bounded.bounded_machine
    [`BoundaryDomains.Bounded.bounded_compiler,
      `BoundaryDomains.Bounded.Transduces.finite_alphabet,
      `BoundaryDomains.Bounded.pattern_printer,
      `BoundaryDomains.Bounded.assembly_printer,
      `BoundaryDomains.Bounded.block_printer,
      `BoundaryDomains.Bounded.quotient_printer,
      `BoundaryDomains.Template.assembled_certificate]
  requireSteps index `BoundaryDomains.Effective.MNYCompression.labelled
    [`BoundaryDomains.Effective.PrintedGames.saturation,
      `BoundaryDomains.Effective.PrintedGames.graph,
      `BoundaryDomains.Effective.Games.numbering,
      `BoundaryDomains.Effective.PrintedGames.cliques,
      `BoundaryDomains.Effective.tailStep.dyadic,
      `BoundaryDomains.Saturation.Arena.saturation,
      `BoundaryDomains.Saturation.directed_charge,
      `BoundaryDomains.spectral_repair,
      `BoundaryDomains.Saturation.Controlled.recover,
      `BoundaryDomains.Saturation.fill_partial,
      `BoundaryDomains.Saturation.cross_total,
      `BoundaryDomains.Saturation.anchor_loss,
      `BoundaryDomains.Saturation.Arena.limiting,
      `BoundaryDomains.Effective.MNYCompression.games,
      `BoundaryDomains.Effective.CodedStages.true_prefix,
      `BoundaryDomains.Effective.CodedStages.false_prefix]
  requireSteps index `BoundaryDomains.Effective.MIPHalting.constant_intervals
    [`BoundaryDomains.Effective.MIPHalting.separated,
      `BoundaryDomains.Effective.PrintedGames.halting,
      `BoundaryDomains.Effective.PrintedGames.graph,
      `BoundaryDomains.Saturation.Arena.constant,
      `BoundaryDomains.Saturation.Arena.perfect_rows,
      `BoundaryDomains.Saturation.compress_reject,
      `BoundaryDomains.Saturation.Arena.uniform_half,
      `BoundaryDomains.Saturation.table_strategy,
      `BoundaryDomains.Saturation.Constant.window,
      `BoundaryDomains.Saturation.strip_ranks,
      `BoundaryDomains.Saturation.remove_one,
      `BoundaryDomains.corner_compression,
      `BoundaryDomains.Saturation.Constant.octuple,
      `BoundaryDomains.join_cap,
      `BoundaryDomains.Saturation.Constant.base_hit,
      `BoundaryDomains.Saturation.Constant.extend_hit]
  requireSteps index `BoundaryDomains.Effective.halting_from_vector_games
    [`BoundaryDomains.Saturation.Arena.sound_of_vectors,
      `BoundaryDomains.Saturation.maximal_loss,
      `BoundaryDomains.Saturation.Measurement.transposed,
      `BoundaryDomains.Saturation.Arena.zero_event]
  requireSteps index `BoundaryDomains.Saturation.Arena.attains_iff
    [`BoundaryDomains.Saturation.table_strategy,
      `BoundaryDomains.Saturation.Arena.tracial_vanish,
      `BoundaryDomains.Saturation.Arena.zero_event,
      `BoundaryDomains.Saturation.perfect_table]
  requireSteps index `BoundaryDomains.Saturation.Arena.partial_loss
    [`BoundaryDomains.Saturation.fill_partial,
      `BoundaryDomains.Saturation.Filled.pair_le,
      `BoundaryDomains.Saturation.Filled.partial_bound,
      `BoundaryDomains.Saturation.Arena.partial_deficit]
  requireSteps index `BoundaryDomains.Saturation.Constant.remove_near
    [`BoundaryDomains.Saturation.remove_padding]
  requireSteps index `BoundaryDomains.Effective.computes_partition
    [`BoundaryDomains.Effective.checks_assignment,
      `BoundaryDomains.Effective.colour_search,
      `BoundaryDomains.Effective.assignment_fin,
      `BoundaryDomains.Effective.Run.colour]
  requireSteps index `BoundaryDomains.Effective.dyadic_comparisons
    [`BoundaryDomains.FiniteTest.query_decidable,
      `BoundaryDomains.Effective.gap_level,
      `BoundaryDomains.Effective.high_level,
      `BoundaryDomains.Effective.strict_level,
      `BoundaryDomains.Effective.compare_all_orders,
      `BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.RealInput.parts_prim]
  requireSteps index `BoundaryDomains.Effective.fixed_positive_rational
    [`BoundaryDomains.Effective.fixed_gap_complete,
      `BoundaryDomains.Effective.fixed_gap_hardness,
      `BoundaryDomains.Effective.UnitGraph.fixed_program,
      `BoundaryDomains.Effective.UnitGraph.shift,
      `BoundaryDomains.Effective.UnitGraph.formula,
      `BoundaryDomains.Effective.MNYCompression.scores,
      `BoundaryDomains.Effective.MNYCompression.saturation,
      `BoundaryDomains.Effective.MNYCompression.labelled,
      `BoundaryDomains.Clip.rational_shift,
      `BoundaryDomains.Clip.clipped_plateau,
      `BoundaryDomains.Effective.Run.raise,
      `BoundaryDomains.FiniteTest.query_decidable,
      `BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.RealInput.parts_prim,
      `BoundaryDomains.Effective.PrintedGames.uniform,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.upper_cut_consequences
    [`BoundaryDomains.Effective.low_perfect,
      `BoundaryDomains.Effective.low_equality,
      `BoundaryDomains.Effective.high_level,
      `BoundaryDomains.Effective.perfect_hardness]
  requireSteps index `BoundaryDomains.Effective.other_cuts
    [`BoundaryDomains.Effective.strict_equal_level,
      `BoundaryDomains.Effective.partition_level,
      `BoundaryDomains.Effective.partition_hardness,
      `BoundaryDomains.Effective.supply_colouring,
      `BoundaryDomains.Effective.Colouring.partition,
      `BoundaryDomains.Effective.strict_equal_hardness,
      `BoundaryDomains.Effective.equality_hardness,
      `BoundaryDomains.Effective.UnitGraph.reverse_program,
      `BoundaryDomains.Effective.UnitGraph.reversed,
      `BoundaryDomains.Clip.reverse_signal,
      `BoundaryDomains.Effective.positive_gap_hardness,
      `BoundaryDomains.Effective.low_level,
      `BoundaryDomains.Effective.perfect_level,
      `BoundaryDomains.Effective.equality_level,
      `BoundaryDomains.FiniteTest.query_decidable,
      `BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.RealInput.parts_prim,
      `BoundaryDomains.Effective.PrintedGames.uniform,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.no_half
    [`BoundaryDomains.Effective.MIPHalting.numeric,
      `BoundaryDomains.Effective.MIPHalting.doubled,
      `BoundaryDomains.Effective.UnitGraph.opposites,
      `BoundaryDomains.Effective.UnitGraph.forward,
      `BoundaryDomains.Effective.UnitGraph.reversed,
      `BoundaryDomains.Effective.HalfAccuracy.separates,
      `BoundaryDomains.Effective.Separates.inseparable,
      `BoundaryDomains.Effective.no_complement,
      `BoundaryDomains.Saturation.Arena.halting_signal,
      `BoundaryDomains.Effective.PrintedGames.uniform,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.supplied_window_degree
    [`BoundaryDomains.Effective.supplied_window,
      `BoundaryDomains.Effective.MIPHalting.separated,
      `BoundaryDomains.Effective.cap_selection,
      `BoundaryDomains.Effective.Separated.soft_solver,
      `BoundaryDomains.Effective.Separated.four_test,
      `BoundaryDomains.Saturation.Constant.four,
      `BoundaryDomains.FiniteTest.query_decidable,
      `BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.RealInput.parts_prim,
      `BoundaryDomains.Effective.PrintedGames.halting,
      `BoundaryDomains.Effective.PrintedGames.uniform,
      `BoundaryDomains.Saturation.Arena.constant]
  requireSteps index `BoundaryDomains.Effective.safe_window
    [`BoundaryDomains.Effective.safe_equivalence,
      `BoundaryDomains.Effective.uniform_window,
      `BoundaryDomains.Effective.Measures.safe,
      `BoundaryDomains.Effective.Graph.numbered,
      `BoundaryDomains.Effective.Safe.measure,
      `BoundaryDomains.Effective.UnitGraph.amplified,
      `BoundaryDomains.Effective.unit_read,
      `BoundaryDomains.Effective.cap_selection,
      `BoundaryDomains.Effective.measure_dyadic,
      `BoundaryDomains.Effective.measure_strict,
      `BoundaryDomains.Effective.low_equality,
      `BoundaryDomains.Effective.low_perfect,
      `BoundaryDomains.Effective.UnitGraph.cut,
      `BoundaryDomains.Effective.measure_cuts,
      `BoundaryDomains.FiniteTest.query_decidable,
      `BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.RealInput.parts_prim,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.busy_family
    [`BoundaryDomains.Effective.MIPHalting.separated,
      `BoundaryDomains.FiniteTest.query_decidable,
      `BoundaryDomains.Effective.worst_dimensions,
      `BoundaryDomains.Effective.Uniform.members,
      `BoundaryDomains.Effective.family_maximum,
      `BoundaryDomains.Effective.Uniform.reflect_program,
      `BoundaryDomains.Effective.search_program,
      `BoundaryDomains.Effective.Separated.reflection,
      `BoundaryDomains.Effective.Separated.lower_change,
      `BoundaryDomains.Effective.Separated.upper_change,
      `BoundaryDomains.Effective.busy_comparison,
      `BoundaryDomains.Effective.busy_degree,
      `BoundaryDomains.Effective.Separated.eventual_solver,
      `BoundaryDomains.Effective.busy_growth,
      `BoundaryDomains.Effective.BB_dominates,
      `BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.RealInput.parts_prim,
      `BoundaryDomains.Effective.PrintedGames.halting,
      `BoundaryDomains.Saturation.Arena.constant,
      `BoundaryDomains.Effective.PrintedGames.uniform,
      `BoundaryDomains.Effective.transfer_constant,
      `BoundaryDomains.Saturation.Constant.remove_near,
      `BoundaryDomains.Saturation.Constant.base_signal,
      `BoundaryDomains.Saturation.Constant.extend_hit]
  requireSteps index `BoundaryDomains.Effective.UnitGraph.zone_decision
    [`BoundaryDomains.Effective.UnitGraph.zone_bounded,
      `BoundaryDomains.Effective.UnitGraph.branch_check,
      `BoundaryDomains.Effective.Run.isomorphic,
      `BoundaryDomains.Effective.Graph.numbered]
  requireSteps index `BoundaryDomains.Effective.positive_equivalences_direct
    [`BoundaryDomains.Effective.UnitGraph.shifted_tests,
      `BoundaryDomains.Effective.UnitGraph.cut,
      `BoundaryDomains.Effective.clip_upper,
      `BoundaryDomains.Effective.clip_lower,
      `BoundaryDomains.Effective.UnitGraph.upper_class,
      `BoundaryDomains.Effective.UnitGraph.lower_class,
      `BoundaryDomains.Effective.UnitGraph.equal_class,
      `BoundaryDomains.Effective.UnitGraph.class_reduction,
      `BoundaryDomains.Effective.UnitGraph.valid_input,
      `BoundaryDomains.Effective.UnitGraph.index_run,
      `BoundaryDomains.Effective.UnitGraph.zone_order_one,
      `BoundaryDomains.Effective.UnitGraph.zone_decision]
  requireSteps index `BoundaryDomains.Effective.zero_equivalences_direct
    [`BoundaryDomains.Effective.UnitGraph.low_graph,
      `BoundaryDomains.Effective.UnitGraph.upper_class,
      `BoundaryDomains.Effective.UnitGraph.valid_input,
      `BoundaryDomains.Effective.UnitGraph.index_run]
  requireSteps index `BoundaryDomains.Effective.soft_jump_levels
    [`BoundaryDomains.Effective.low_equality,
      `BoundaryDomains.Effective.low_perfect,
      `BoundaryDomains.Effective.UnitGraph.upper_cut_tests,
      `BoundaryDomains.Effective.UnitGraph.low_graph,
      `BoundaryDomains.Effective.ManyOne.piTwo]
  requireSteps index `BoundaryDomains.Bounded.EquationList.input_length
    [`BoundaryDomains.Bounded.BoundedList.size]
  requireSteps index `BoundaryDomains.Effective.complete_jump
    [`BoundaryDomains.Effective.no_decision,
      `BoundaryDomains.Effective.halting_list,
      `BoundaryDomains.Effective.list_code]
  requireSteps index `BoundaryDomains.Effective.promise_evaluation
    [`BoundaryDomains.Effective.GapSolver.measure,
      `BoundaryDomains.Effective.upper_promise,
      `BoundaryDomains.Effective.lower_promise,
      `BoundaryDomains.Effective.large_multiplier,
      `BoundaryDomains.Effective.UnitGraph.cut,
      `BoundaryDomains.Effective.Run.multiple,
      `BoundaryDomains.Effective.measure_cuts,
      `BoundaryDomains.Effective.Measures.gap_solver,
      `BoundaryDomains.Effective.UnitGraph.zone_order_one,
      `BoundaryDomains.FiniteTest.query_decidable]
  requireSteps index `BoundaryDomains.Effective.SuppliesCaps.by_size
    [`BoundaryDomains.Effective.Graph.numbered,
      `BoundaryDomains.Effective.Run.sup,
      `BoundaryDomains.capped_le,
      `BoundaryDomains.optimum_le_capped]
  requireSteps index `BoundaryDomains.Bounded.quotient_printer
    [`BoundaryDomains.Bounded.first_occurrence,
      `BoundaryDomains.Bounded.covered_numbering,
      `BoundaryDomains.Bounded.labelAt_spec,
      `BoundaryDomains.Bounded.firstVisit.exists_index,
      `BoundaryDomains.Bounded.scan_index,
      `BoundaryDomains.Bounded.scan_edge,
      `BoundaryDomains.Bounded.scan_width,
      `BoundaryDomains.Bounded.emit_adjacency,
      `BoundaryDomains.Bounded.emitted,
      `BoundaryDomains.Bounded.Printer.runtime,
      `BoundaryDomains.Bounded.Emit.blocks]
  requireSteps index `BoundaryDomains.Effective.MNYCompression.labelled_unattained
    [`BoundaryDomains.Effective.PrintedGames.saturation,
      `BoundaryDomains.Effective.PrintedGames.cliques,
      `BoundaryDomains.Effective.oracularPlay.restrict,
      `BoundaryDomains.Effective.tailStep.oracular,
      `BoundaryDomains.Effective.oracularPlay.one,
      `BoundaryDomains.Saturation.Arena.no_attainment,
      `BoundaryDomains.Saturation.Arena.attains_iff,
      `BoundaryDomains.Effective.label_optimum]
  requireSteps index `BoundaryDomains.Saturation.Arena.vacancy_formula
    [`BoundaryDomains.Saturation.Arena.pad_fits,
      `BoundaryDomains.Saturation.Arena.pad_count,
      `BoundaryDomains.Saturation.repair_rows,
      `BoundaryDomains.Saturation.Patched.row_bound,
      `BoundaryDomains.Saturation.Patched.sum_ranks]
  requireSteps index `BoundaryDomains.Saturation.Arena.trimmed_strategy
    [`BoundaryDomains.Saturation.Arena.pad_fits,
      `BoundaryDomains.Saturation.Arena.pad_score,
      `BoundaryDomains.Saturation.retained_strategy,
      `BoundaryDomains.Saturation.repair_rows,
      `BoundaryDomains.Saturation.Controlled.wide_recover,
      `BoundaryDomains.Saturation.quadratic_step,
      `BoundaryDomains.Saturation.two_sided_distance,
      `BoundaryDomains.Saturation.lift_norm,
      `BoundaryDomains.Saturation.fill_survivors,
      `BoundaryDomains.Saturation.wide_cross,
      `BoundaryDomains.Saturation.corrected_product,
      `BoundaryDomains.Saturation.wide_diagonal,
      `BoundaryDomains.Saturation.Filled.pair_le,
      `BoundaryDomains.Saturation.Arena.average_le]
  requireSteps index `BoundaryDomains.Saturation.Arena.trimmed_window
    [`BoundaryDomains.Saturation.Arena.trimmed_strategy,
      `BoundaryDomains.Saturation.Arena.sync_sound,
      `BoundaryDomains.envelope_le]
  requireSteps index `BoundaryDomains.Saturation.Arena.trimmed_soft
    [`BoundaryDomains.Saturation.Arena.pad_score,
      `BoundaryDomains.Saturation.Arena.pad_fits,
      `BoundaryDomains.Saturation.Arena.reverse_game,
      `BoundaryDomains.le_soft]
  requireSteps index `BoundaryDomains.Saturation.Arena.reverse_full_window
    [`BoundaryDomains.Saturation.Arena.full_window,
      `BoundaryDomains.Saturation.table_strategy_full,
      `BoundaryDomains.Saturation.retained_strategy,
      `BoundaryDomains.Saturation.Arena.sync_sound]
  requireSteps index `BoundaryDomains.Effective.Graph.arithmetic_ge
    [`BoundaryDomains.arithmetic_gap_dyadic,
      `BoundaryDomains.optimum_attained,
      `BoundaryDomains.Fits.le_optimum]
  requireSteps index `BoundaryDomains.Effective.Graph.arithmetic_le
    [`BoundaryDomains.arithmetic_gap_dyadic,
      `BoundaryDomains.optimum_attained,
      `BoundaryDomains.Fits.le_optimum]
  requireSteps index `BoundaryDomains.Effective.arithmetic_levels
    [`BoundaryDomains.Effective.arithmetic_jump,
      `BoundaryDomains.Effective.jump_from_lower,
      `BoundaryDomains.Effective.post_two,
      `BoundaryDomains.Effective.PiTwo.and,
      `BoundaryDomains.Effective.rational_lower,
      `BoundaryDomains.FiniteTest.enumerates_optimum,
      `BoundaryDomains.Effective.measure_strict,
      `BoundaryDomains.FiniteTest.query_decidable,
      `BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.RealInput.parts_prim]
  requireSteps index `BoundaryDomains.Effective.sentence_code
    [`BoundaryDomains.Effective.checker_code]
  requireSteps index `BoundaryDomains.Effective.MNYCompression.checkers
    [`BoundaryDomains.Effective.MNYCompression.labelled_unattained,
      `BoundaryDomains.Effective.sentence_level,
      `BoundaryDomains.Effective.test_output,
      `BoundaryDomains.Effective.PiTwo.of_all,
      `BoundaryDomains.Effective.PrintedGames.saturation]
  requireSteps index `BoundaryDomains.Effective.MNYCompression.programs
    [`BoundaryDomains.Effective.MNYCompression.labelled_unattained,
      `BoundaryDomains.Effective.totality_level,
      `BoundaryDomains.Effective.halting_list]
  requireSteps index `BoundaryDomains.Effective.uniform_correction
    [`BoundaryDomains.Effective.reader_endpoints,
      `BoundaryDomains.Effective.Run.reader,
      `BoundaryDomains.Effective.Run.reader_cap,
      `BoundaryDomains.Effective.Run.joins_sites,
      `BoundaryDomains.Effective.numbered_reader_adj,
      `BoundaryDomains.Effective.records_iff,
      `BoundaryDomains.Correction.corrected_values,
      `BoundaryDomains.Effective.label_scores]
  requireSteps index `BoundaryDomains.Effective.UnitGraph.prescribed_clip
    [`BoundaryDomains.Effective.uniform_offsets,
      `BoundaryDomains.Effective.uniform_correction,
      `BoundaryDomains.Effective.Run.denominators,
      `BoundaryDomains.Effective.Run.integer_parts,
      `BoundaryDomains.Effective.UnitGraph.formula,
      `BoundaryDomains.Effective.UnitGraph.in_zone]
  requireSteps index `BoundaryDomains.Effective.clipping_class
    [`BoundaryDomains.Effective.unit_graph_exists,
      `BoundaryDomains.Effective.UnitGraph.prescribed_clip,
      `BoundaryDomains.Effective.UnitGraph.index_run,
      `BoundaryDomains.Effective.UnitGraph.branch_check,
      `BoundaryDomains.Effective.UnitGraph.zone_decision,
      `BoundaryDomains.Effective.positive_equivalences_direct,
      `BoundaryDomains.Effective.zero_equivalences_direct,
      `BoundaryDomains.Effective.UnitGraph.class_reduction,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.Universal.rescale
    [`BoundaryDomains.Effective.Universal.simulates,
      `BoundaryDomains.Effective.Universal.compile_search,
      `BoundaryDomains.Effective.search_program,
      `BoundaryDomains.Effective.Universal.stop_test,
      `BoundaryDomains.Effective.padding_bounds]
  requireSteps index `BoundaryDomains.Effective.busy_family_interpreters
    [`BoundaryDomains.Effective.standard_universal,
      `BoundaryDomains.Effective.Universal.rescale,
      `BoundaryDomains.Effective.Universal.scales,
      `BoundaryDomains.Effective.inverse_growth,
      `BoundaryDomains.Effective.padding_growth,
      `BoundaryDomains.Effective.worst_dimensions,
      `BoundaryDomains.Effective.MIPHalting.separated,
      `BoundaryDomains.FiniteTest.query_decidable,
      `BoundaryDomains.Effective.PrintedGames.uniform,
      `BoundaryDomains.Effective.transfer_constant,
      `BoundaryDomains.Saturation.Arena.constant,
      `BoundaryDomains.Saturation.Constant.base_signal,
      `BoundaryDomains.Saturation.Constant.remove_near]
  requireSteps index `BoundaryDomains.Bounded.Stack.Can.tm2
    [`BoundaryDomains.Bounded.Stack.Can.binary_tm2,
      `BoundaryDomains.Bounded.Stack.Layout.distinct_io,
      `BoundaryDomains.Bounded.Stack.Runs.output,
      `BoundaryDomains.Bounded.Stack.Runs.simulate,
      `BoundaryDomains.Bounded.Stack.Command.machine,
      `BoundaryDomains.Bounded.Stack.Layout.machine]
  requireSteps index `BoundaryDomains.Bounded.Stack.Runs.output
    [`BoundaryDomains.Bounded.Stack.Command.input_eq,
      `BoundaryDomains.Bounded.Stack.Command.output_eq,
      `BoundaryDomains.Bounded.Stack.Runs.finish,
      `BoundaryDomains.Bounded.Stack.Layout.last_step,
      `BoundaryDomains.Bounded.Stack.Runs.simulate]
  requireSteps index `BoundaryDomains.Bounded.Stack.Runs.simulate
    [`BoundaryDomains.Bounded.Stack.Layout.pass_step,
      `BoundaryDomains.Bounded.Stack.Layout.push_step,
      `BoundaryDomains.Bounded.Stack.Layout.pop_step,
      `BoundaryDomains.Bounded.Stack.Layout.copy_step,
      `BoundaryDomains.Bounded.Stack.Layout.seq_step,
      `BoundaryDomains.Bounded.Stack.Layout.branch_step,
      `BoundaryDomains.Bounded.Stack.Layout.done_step,
      `BoundaryDomains.Bounded.Stack.Layout.repeat_step,
      `BoundaryDomains.Bounded.Stack.Layout.cells_put,
      `BoundaryDomains.Bounded.Stack.Layout.step_at,
      `BoundaryDomains.Bounded.Stack.Layout.after_add]
  requireSteps index `BoundaryDomains.Bounded.Stack.division_tally
    [`BoundaryDomains.Bounded.Stack.initial_tally]
  requireSteps index `BoundaryDomains.Bounded.Stack.width_tally
    [`BoundaryDomains.Bounded.Stack.initial_tally]
  requireSteps index `BoundaryDomains.Bounded.Transduces.tm2
    [`BoundaryDomains.Bounded.Stack.Can.tm2,
      `BoundaryDomains.Bounded.Stack.Runs.output,
      `BoundaryDomains.Bounded.Printer.stack,
      `BoundaryDomains.Bounded.Stack.evaluate,
      `BoundaryDomains.Bounded.Stack.Available.total,
      `BoundaryDomains.Bounded.Stack.Available.carry,
      `BoundaryDomains.Bounded.Stack.NumberProgram.gate,
      `BoundaryDomains.Bounded.Stack.print_words,
      `BoundaryDomains.Bounded.Stack.WordProgram.counted,
      `BoundaryDomains.Bounded.Stack.run_suffix,
      `BoundaryDomains.Bounded.Stack.Can.copy,
      `BoundaryDomains.Bounded.Stack.Runs.openAt,
      `BoundaryDomains.Bounded.Code.runtime]
  requireSteps index `BoundaryDomains.Bounded.Stack.NumberProgram.gate
    [`BoundaryDomains.Bounded.Stack.division_tally,
      `BoundaryDomains.Bounded.Stack.width_tally,
      `BoundaryDomains.Bounded.Stack.shift_tally,
      `BoundaryDomains.Bounded.Stack.bit_tally,
      `BoundaryDomains.Bounded.Stack.NumberProgram.total]
  requireSteps index `BoundaryDomains.Bounded.Stack.WordProgram.counted
    [`BoundaryDomains.Bounded.Stack.loop_start,
      `BoundaryDomains.Bounded.Stack.loop_end,
      `BoundaryDomains.Bounded.Stack.compile_step,
      `BoundaryDomains.Bounded.Stack.step_body,
      `BoundaryDomains.Bounded.Stack.WordProgram.write,
      `BoundaryDomains.Bounded.Stack.Can.refill,
      `BoundaryDomains.Bounded.Stack.Can.repeat_until]
  requireSteps index `BoundaryDomains.Bounded.Transduces.finite_alphabet
    [`BoundaryDomains.Bounded.Stack.Can.binary_tm2,
      `BoundaryDomains.Bounded.Stack.Layout.distinct_io,
      `BoundaryDomains.Bounded.Printer.stack,
      `BoundaryDomains.Bounded.Stack.print_words]
  requireSteps index `BoundaryDomains.RootTable.three_values_on
    [`BoundaryDomains.RootTable.rational_orders,
      `BoundaryDomains.RootTable.main_windows,
      `BoundaryDomains.RootTable.common_orders,
      `BoundaryDomains.Compiler.global_exact,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.unit_graph_on
    [`BoundaryDomains.RootTable.complete_unit_join,
      `BoundaryDomains.RootTable.unit_price,
      `BoundaryDomains.RootTable.main_windows,
      `BoundaryDomains.Compiler.short_equations_on,
      `BoundaryDomains.RootTable.connected_join,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Flips.image_entries
    [`BoundaryDomains.field_support,
      `BoundaryDomains.IsProjection.mul_eq_of_range,
      `BoundaryDomains.IsProjection.reverse]
  requireSteps index `BoundaryDomains.Flips.image_test
    [`BoundaryDomains.Flips.removed_test]
  requireSteps index `BoundaryDomains.Flips.clique_span
    [`BoundaryDomains.Saturation.Controlled.reduce,
      `BoundaryDomains.Saturation.wide_step,
      `BoundaryDomains.Flips.image_entries,
      `BoundaryDomains.Flips.span_add,
      `BoundaryDomains.Flips.bound_extension,
      `BoundaryDomains.Flips.span_bound_step,
      `BoundaryDomains.Flips.image_test,
      `BoundaryDomains.Flips.span_test_sum]
  requireSteps index `BoundaryDomains.Flips.fold_at_window
    [`BoundaryDomains.Flips.bounded_span,
      `BoundaryDomains.Flips.clique_span,
      `BoundaryDomains.Flips.fiber_pair,
      `BoundaryDomains.Flips.fiber_edge]
  requireSteps index `BoundaryDomains.Flips.packing_window_le
    [`BoundaryDomains.Flips.fold_at_window,
      `BoundaryDomains.optimum_attained]
  requireSteps index `BoundaryDomains.Flips.soft_fold_le
    [`BoundaryDomains.Flips.small_fiber_window,
      `BoundaryDomains.Flips.fold_at_window,
      `BoundaryDomains.Flips.fiber_max,
      `BoundaryDomains.le_soft,
      `BoundaryDomains.soft_le_envelope]
  requireSteps index `BoundaryDomains.Flips.window_embedding
    [`BoundaryDomains.Flips.retract,
      `BoundaryDomains.Flips.section_window_le,
      `BoundaryDomains.Flips.packing_window_le,
      `BoundaryDomains.Flips.fold_at_window,
      `BoundaryDomains.Flips.fiber_max,
      `BoundaryDomains.Flips.image_entries,
      `BoundaryDomains.Flips.image_test]
  requireSteps index `BoundaryDomains.Flips.signed_endpoints
    [`BoundaryDomains.Flips.retract,
      `BoundaryDomains.Flips.endpoint_bits,
      `BoundaryDomains.Flips.soft_fold_le,
      `BoundaryDomains.Flips.strict_fold_le,
      `BoundaryDomains.Flips.fold_at_window]
  requireSteps index `BoundaryDomains.Flips.projected_supremum
    [`BoundaryDomains.optimum_attained,
      `BoundaryDomains.Fits.le_optimum,
      `BoundaryDomains.Fits.le_envelope]
  requireSteps index `BoundaryDomains.Flips.conjectures_iff
    [`BoundaryDomains.Flips.signed_endpoints,
      `BoundaryDomains.Flips.label_values,
      `BoundaryDomains.Flips.acyclic]
  requireSteps index `BoundaryDomains.Flips.join_alternation
    [`BoundaryDomains.Flips.independent_upper,
      `BoundaryDomains.Flips.independent_side,
      `BoundaryDomains.Flips.label_values,
      `BoundaryDomains.Flips.classical_clock,
      `BoundaryDomains.Flips.labelled_projective,
      `BoundaryDomains.Flips.signed_endpoints]
  requireSteps index `BoundaryDomains.Flips.signed_gap
    [`BoundaryDomains.RootTable.unit_graph,
      `BoundaryDomains.Flips.join_alternation,
      `BoundaryDomains.Flips.independent_side,
      `BoundaryDomains.commuting_exact,
      `BoundaryDomains.Flips.slot_count,
      `BoundaryDomains.Flips.acyclic,
      `BoundaryDomains.Flips.classical_clock,
      `BoundaryDomains.Flips.labelled_projective,
      `BoundaryDomains.Flips.signed_endpoints,
      `BoundaryDomains.Flips.soft_fold_le,
      `BoundaryDomains.Flips.fold_at_window,
      `BoundaryDomains.Flips.clique_span,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.two_intervals
    [`BoundaryDomains.uniform_below_middle,
      `BoundaryDomains.bounded_below_middle,
      `BoundaryDomains.Reaches.enlarge_rational,
      `BoundaryDomains.arithmetic_interval,
      `BoundaryDomains.finite_below_soft,
      `BoundaryDomains.below_soft,
      `BoundaryDomains.soft_invariant,
      `BoundaryDomains.cost_tendsto_top,
      `BoundaryDomains.uniform_escape,
      `BoundaryDomains.escape_budget,
      `BoundaryDomains.uniform_above_soft,
      `BoundaryDomains.above_soft,
      `BoundaryDomains.cost_complex_le]
  requireSteps index `BoundaryDomains.point_costs
    [`BoundaryDomains.complex_positive_cost,
      `BoundaryDomains.real_positive_cost,
      `BoundaryDomains.rational_positive_cost,
      `BoundaryDomains.gaussian_positive_cost,
      `BoundaryDomains.cost_at_closure,
      `BoundaryDomains.strict_cost_of_window_budget,
      `BoundaryDomains.order_of_window_budget,
      `BoundaryDomains.close_fixed_order_in,
      `BoundaryDomains.rational_closure,
      `BoundaryDomains.Reaches.rational_of_real,
      `BoundaryDomains.Reaches.gaussian_of_complex,
      `BoundaryDomains.gaussian_table,
      `BoundaryDomains.gaussian_projection,
      `BoundaryDomains.gaussian_columns,
      `BoundaryDomains.column_projection_tendsto,
      `BoundaryDomains.Coeff.projected]
  requireSteps index `BoundaryDomains.escape_endpoints
    [`BoundaryDomains.escape_iff_positive_cost,
      `BoundaryDomains.tendsto_positive_cost,
      `BoundaryDomains.point_costs]
  requireSteps index `BoundaryDomains.escape_scores
    [`BoundaryDomains.two_intervals,
      `BoundaryDomains.Escapes.unbounded,
      `BoundaryDomains.uniform_below_middle,
      `BoundaryDomains.uniform_above_soft]
  requireSteps index `BoundaryDomains.distinct_escape_scores
    [`BoundaryDomains.escape_scores]
  requireSteps index `BoundaryDomains.Forms.CentralPair.chosen_forms
    [`BoundaryDomains.Forms.near_totalLoss_of_metricLoss,
      `BoundaryDomains.Forms.metricLoss_bounded,
      `BoundaryDomains.Forms.metricLoss_nonneg,
      `BoundaryDomains.Forms.midpointLoss_nonneg,
      `BoundaryDomains.Forms.pairLoss_identity_lower,
      `BoundaryDomains.Forms.log_arithmetic_mean,
      `BoundaryDomains.Forms.metricLoss_eq,
      `BoundaryDomains.Forms.midpointLoss_eq,
      `BoundaryDomains.Forms.CentralPair.energy_of_near_minimum,
      `BoundaryDomains.Forms.nearAt_of_totalLoss,
      `BoundaryDomains.Forms.CentralPair.near_energy,
      `BoundaryDomains.Forms.nearAt_stationary,
      `BoundaryDomains.Forms.CentralPair.stationary_energy,
      `BoundaryDomains.Forms.CentralPair.cross_bound,
      `BoundaryDomains.Forms.trace_to_metric]
  requireSteps index `BoundaryDomains.Forms.CentralPair.near_energy
    [`BoundaryDomains.Forms.nearAt_stationary,
      `BoundaryDomains.Forms.CentralPair.stationary_energy,
      `BoundaryDomains.Forms.CentralPair.cross_bound,
      `BoundaryDomains.Forms.trace_to_metric]
  requireSteps index `BoundaryDomains.RootTable.unit_loss
    [`BoundaryDomains.RootTable.main_length,
      `BoundaryDomains.RootTable.central_pair,
      `BoundaryDomains.RootTable.main_alphabet,
      `BoundaryDomains.Forms.characteristic_prime,
      `BoundaryDomains.Forms.CentralPair.weighted_loss,
      `BoundaryDomains.Forms.CentralPair.common_forms,
      `BoundaryDomains.Forms.CentralPair.angle,
      `BoundaryDomains.Forms.stationary_triple,
      `BoundaryDomains.Forms.triangle,
      `BoundaryDomains.Forms.word_expansion,
      `BoundaryDomains.RankCost.weighted_charge,
      `BoundaryDomains.Forms.CentralPair.direct_expansion]
  requireSteps index `BoundaryDomains.RootTable.first_loss
    [`BoundaryDomains.RootTable.forty_generators,
      `BoundaryDomains.Forms.word_size_bound,
      `BoundaryDomains.Forms.CentralPair.original_loss,
      `BoundaryDomains.LocalRepair.repair_242,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RankCost.unweighted_charge,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Forms.triangle
    [`BoundaryDomains.Forms.scalar_certificate,
      `BoundaryDomains.Forms.overlap_mean,
      `BoundaryDomains.Forms.crossing_trace,
      `BoundaryDomains.Forms.weighted_energy,
      `BoundaryDomains.Forms.pair_energy,
      `BoundaryDomains.Forms.congruence_normalizer]
  requireSteps index `BoundaryDomains.RankCost.weighted_charge
    [`BoundaryDomains.Conjugates.extend_coefficients,
      `BoundaryDomains.RankCost.sylvester,
      `BoundaryDomains.RankCost.real_shifts_unit,
      `BoundaryDomains.RankCost.coeff_rank]
  requireSteps index `BoundaryDomains.LocalRepair.repair_242
    [`BoundaryDomains.LocalRepair.trivial_extension,
      `BoundaryDomains.LocalRepair.orbit_extension,
      `BoundaryDomains.LocalRepair.select_translates,
      `BoundaryDomains.LocalRepair.translated_defect]
  requireSteps index `BoundaryDomains.rational_middle
    [`BoundaryDomains.close_fixed_order,
      `BoundaryDomains.real_to_rational,
      `BoundaryDomains.realify_rank]
  requireSteps index `BoundaryDomains.six_limits
    [`BoundaryDomains.budget_exact,
      `BoundaryDomains.integral_product,
      `BoundaryDomains.rational_fixed_limit,
      `BoundaryDomains.Fits.clearing_denominator,
      `BoundaryDomains.soft_invariant]
  requireSteps index `BoundaryDomains.uniform_stability
    [`BoundaryDomains.optimum_tendsto,
      `BoundaryDomains.fixed_order_limit,
      `BoundaryDomains.peakRank_superadditive]
  requireSteps index `BoundaryDomains.traceValue_tendsto
    [`BoundaryDomains.beta_tendsto,
      `BoundaryDomains.beta_le_window,
      `BoundaryDomains.traceValue_le_beta_add,
      `BoundaryDomains.trace_to_window,
      `BoundaryDomains.norm_trace_bound,
      `BoundaryDomains.spectral_repair]
  requireSteps index `BoundaryDomains.price_nonattainment
    [`BoundaryDomains.price_plateau,
      `BoundaryDomains.strict_of_zero_traceError,
      `BoundaryDomains.fixed_order_limit,
      `BoundaryDomains.beta_antitone]
  requireSteps index `BoundaryDomains.spectral_penalty
    [`BoundaryDomains.spectral_cut,
      `BoundaryDomains.repair,
      `BoundaryDomains.badCount_zero]
  requireSteps index `BoundaryDomains.Saturation.Arena.vertex_comparison
    [`BoundaryDomains.Saturation.Arena.vertex_window,
      `BoundaryDomains.Saturation.retained_loss,
      `BoundaryDomains.Saturation.repair_kept,
      `BoundaryDomains.Saturation.surviving_total]
  requireSteps index `BoundaryDomains.Saturation.Arena.trimmed_constant
    [`BoundaryDomains.Saturation.Arena.trimmed_small,
      `BoundaryDomains.Saturation.Arena.trimmed_perfect,
      `BoundaryDomains.Saturation.Arena.vertex_window]
  requireSteps index `BoundaryDomains.Saturation.Arena.trimmed_saturation
    [`BoundaryDomains.Saturation.Arena.trimmed_charge,
      `BoundaryDomains.Saturation.Arena.trimmed_strict,
      `BoundaryDomains.Saturation.Arena.trimmed_limited]
  requireSteps index `BoundaryDomains.Effective.MNYCompression.retained_checkers
    [`BoundaryDomains.Effective.PrintedGames.retained,
      `BoundaryDomains.Effective.Games.listed_numbering,
      `BoundaryDomains.Effective.Games.kept_numbering,
      `BoundaryDomains.Effective.PrintedGames.listed_uniform,
      `BoundaryDomains.Effective.Graph.fallback_scores,
      `BoundaryDomains.Saturation.Arena.trimmed_saturation,
      `BoundaryDomains.Saturation.Arena.trimmed_unattained,
      `BoundaryDomains.Effective.MNYCompression.games,
      `BoundaryDomains.Effective.CodedStages.true_prefix,
      `BoundaryDomains.Effective.CodedStages.false_prefix]
  requireSteps index `BoundaryDomains.Effective.MIPHalting.listed_inputs
    [`BoundaryDomains.Effective.PrintedGames.separated_listed,
      `BoundaryDomains.Saturation.Arena.trimmed_constant,
      `BoundaryDomains.Effective.PrintedGames.listed_label,
      `BoundaryDomains.Effective.Games.listed_numbering,
      `BoundaryDomains.Effective.MIPHalting.games]
  requireSteps index `BoundaryDomains.Effective.Games.retained_interval
    [`BoundaryDomains.Effective.separate.dimensions]
  requireSteps index `BoundaryDomains.Effective.MIPHalting.retained_family
    [`BoundaryDomains.Effective.MIPHalting.retained_with_gap,
      `BoundaryDomains.Effective.Games.retained_interval,
      `BoundaryDomains.Effective.worst_dimensions,
      `BoundaryDomains.Effective.Universal.scales,
      `BoundaryDomains.FiniteTest.query_decidable,
      `BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.RealInput.parts_prim,
      `BoundaryDomains.Effective.MIPHalting.games,
      `BoundaryDomains.Effective.halting_from_vector_games]
  requireSteps index `BoundaryDomains.Effective.UnitGraph.upper_problem
    [`BoundaryDomains.Effective.UnitGraph.branch_formula]
  requireSteps index `BoundaryDomains.Pricing.graph_price
    [`BoundaryDomains.Pricing.choose_orientation,
      `BoundaryDomains.Pricing.same_envelope,
      `BoundaryDomains.Pricing.double_edges]
  requireSteps index `BoundaryDomains.Attained.integer_language
    [`BoundaryDomains.Attained.natural_language,
      `BoundaryDomains.Attained.truncate_language,
      `BoundaryDomains.Attained.truncate_at_order,
      `BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.RealInput.parts_prim]
  requireSteps index `BoundaryDomains.Attained.short_hom
    [`BoundaryDomains.Attained.short_patterns,
      `BoundaryDomains.Attained.Mask.shrink,
      `BoundaryDomains.Attained.natural_order]
  requireSteps index `BoundaryDomains.Attained.integer_cycle_family
    [`BoundaryDomains.Attained.short_hom]
  requireSteps index `BoundaryDomains.OrderAudit.integer_grid
    [`BoundaryDomains.grid_lock,
      `BoundaryDomains.score_nonneg]
  requireSteps index `BoundaryDomains.OrderAudit.both_orders
    [`BoundaryDomains.OrderAudit.rational_fixed_tendsto,
      `BoundaryDomains.rational_iterated_limit,
      `BoundaryDomains.rational_fixed_limit,
      `BoundaryDomains.soft_invariant,
      `BoundaryDomains.envelope_tendsto]
  requireSteps index `BoundaryDomains.OrderAudit.least_integral_product
    [`BoundaryDomains.cleared_edge,
      `BoundaryDomains.OrderAudit.least_denominator]
  requireSteps index `BoundaryDomains.OrderAudit.least_vertex_cost
    [`BoundaryDomains.OrderAudit.exact_denominator,
      `BoundaryDomains.OrderAudit.least_denominator]
  requireSteps index `BoundaryDomains.OrderAudit.correct_edges
    [`BoundaryDomains.Pricing.same_fits]
  requireSteps index `BoundaryDomains.Bounded.compiled_quotient
    [`BoundaryDomains.Bounded.bounded_machine,
      `BoundaryDomains.Bounded.nonzero_tracial,
      `BoundaryDomains.Bounded.Transduces.finite_alphabet,
      `BoundaryDomains.Bounded.bounded_compiler,
      `BoundaryDomains.Tracial.scalar_limit]
  requireSteps index `BoundaryDomains.FiniteTape.fixed_complete
    [`BoundaryDomains.FiniteTest.fixed_etr_complete,
      `BoundaryDomains.FiniteTape.pipeline_iff,
      `BoundaryDomains.FiniteTape.step_iff,
      `BoundaryDomains.FiniteTape.finite_machine,
      `BoundaryDomains.FiniteTape.many_steps,
      `BoundaryDomains.FiniteTape.one_step]
  requireSteps index `BoundaryDomains.Forms.hermitian_triangle
    [`BoundaryDomains.Forms.triangle,
      `BoundaryDomains.Forms.tangent_cross,
      `BoundaryDomains.Forms.tangent_trace,
      `BoundaryDomains.Forms.tangent_offset,
      `BoundaryDomains.Forms.sqrt_frame]
  requireSteps index `BoundaryDomains.Forms.chosen_centers
    [`BoundaryDomains.Forms.projected_bound,
      `BoundaryDomains.Forms.nearAt_of_totalLoss,
      `BoundaryDomains.Forms.near_totalLoss_of_metricLoss,
      `BoundaryDomains.Forms.nearAt_stationary,
      `BoundaryDomains.Forms.tangent_offset]
  requireSteps index `BoundaryDomains.Forms.CentralPair.tangent_energy
    [`BoundaryDomains.Forms.CentralPair.chosen_forms,
      `BoundaryDomains.Forms.CentralPair.cross_bound,
      `BoundaryDomains.Forms.tangent_trace,
      `BoundaryDomains.Forms.triangle]
  requireSteps index `BoundaryDomains.RootTable.characteristic_angle
    [`BoundaryDomains.RootTable.central_pair,
      `BoundaryDomains.Forms.characteristic_prime,
      `BoundaryDomains.RootTable.root_count,
      `BoundaryDomains.VectorAction.group_angle,
      `BoundaryDomains.VectorAction.projection_bound,
      `BoundaryDomains.RootTable.both_roots_generate]
  requireSteps index `BoundaryDomains.RootTable.geometric_multiplicity
    [`BoundaryDomains.RootTable.central_pair,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.forty_generators,
      `BoundaryDomains.RootTable.multiplicity_min,
      `BoundaryDomains.RootTable.multiplicity_bound,
      `BoundaryDomains.Forms.word_expansion]
  requireSteps index `BoundaryDomains.LocalRepair.generator_bound
    [`BoundaryDomains.LocalRepair.finite_generators,
      `BoundaryDomains.LocalRepair.uniform_matrix]
  requireSteps index `BoundaryDomains.RootTable.original_prices
    [`BoundaryDomains.RootTable.original_comparison,
      `BoundaryDomains.RootTable.original_recovery,
      `BoundaryDomains.RootTable.original_restored,
      `BoundaryDomains.RootTable.restored_assignment,
      `BoundaryDomains.RootTable.assigned_price,
      `BoundaryDomains.RootTable.recovery_loss,
      `BoundaryDomains.RootTable.original_numerator]
  requireSteps index `BoundaryDomains.RootTable.original_floor
    [`BoundaryDomains.RootTable.original_numerator,
      `BoundaryDomains.RootTable.coarse_floor,
      `BoundaryDomains.RootTable.two_charges,
      `BoundaryDomains.RootTable.first_cost,
      `BoundaryDomains.Program.price_attained,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.original_small
    [`BoundaryDomains.RootTable.vanishing_assignment,
      `BoundaryDomains.RootTable.original_recovery,
      `BoundaryDomains.RootTable.assigned_price,
      `BoundaryDomains.RootTable.uniform_test_bound,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.both_original_limits
    [`BoundaryDomains.RootTable.original_limits,
      `BoundaryDomains.RootTable.original_best_zero,
      `BoundaryDomains.RootTable.original_small,
      `BoundaryDomains.Program.fixed_limit,
      `BoundaryDomains.RootTable.first_best,
      `BoundaryDomains.RootTable.unit_price,
      `BoundaryDomains.RootTable.original_prices,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.PrintedCorrection.edge_bit
    [`BoundaryDomains.PrintedCorrection.tests,
      `BoundaryDomains.PrintedCorrection.label]
  requireSteps index `BoundaryDomains.PrintedCorrection.arm_bound
    [`BoundaryDomains.PrintedCorrection.related_rows,
      `BoundaryDomains.PrintedCorrection.resolved_panel,
      `BoundaryDomains.PrintedCorrection.panel_recovery,
      `BoundaryDomains.Saturation.Controlled.wide_repair,
      `BoundaryDomains.Saturation.repaired_distance,
      `BoundaryDomains.PrintedCorrection.close_spares,
      `BoundaryDomains.Compiler.Related.one_rank]
  requireSteps index `BoundaryDomains.PrintedCorrection.positive_bound
    [`BoundaryDomains.PrintedCorrection.arm_bound,
      `BoundaryDomains.PrintedCorrection.score_bound,
      `BoundaryDomains.PrintedCorrection.losses,
      `BoundaryDomains.PrintedCorrection.clone_count,
      `BoundaryDomains.PrintedCorrection.corrected_zero]
  requireSteps index `BoundaryDomains.PrintedCorrection.order_witness
    [`BoundaryDomains.PrintedCorrection.coordinate_rows,
      `BoundaryDomains.Reader.reader_extend_field,
      `BoundaryDomains.PrintedCorrection.put_fits,
      `BoundaryDomains.PrintedCorrection.put_full,
      `BoundaryDomains.PrintedCorrection.clone_count]
  requireSteps index `BoundaryDomains.PrintedCorrection.rational_correction
    [`BoundaryDomains.PrintedCorrection.endpoints,
      `BoundaryDomains.PrintedCorrection.size,
      `BoundaryDomains.PrintedCorrection.edge_bit,
      `BoundaryDomains.PrintedCorrection.order_witness,
      `BoundaryDomains.PrintedCorrection.soft_bound,
      `BoundaryDomains.PrintedCorrection.positive_bound,
      `BoundaryDomains.PrintedCorrection.arm_bound]
  requireSteps index `BoundaryDomains.HomInput.assignment_iff
    [`BoundaryDomains.HomInput.diagonal_obstruction,
      `BoundaryDomains.HomInput.clique_obstruction,
      `BoundaryDomains.HomInput.forget_direction,
      `BoundaryDomains.HomInput.projection_rows,
      `BoundaryDomains.HomInput.row_orth,
      `BoundaryDomains.Bounds.overlap,
      `BoundaryDomains.Flips.game_complete]
  requireSteps index `BoundaryDomains.HomInput.graph_languages
    [`BoundaryDomains.HomInput.named_odd,
      `BoundaryDomains.HomInput.named_cycle,
      `BoundaryDomains.HomInput.canonical,
      `BoundaryDomains.HomInput.ordinary_bits,
      `BoundaryDomains.HomInput.represent,
      `BoundaryDomains.HomInput.read_code,
      `BoundaryDomains.HomInput.read_diagonal,
      `BoundaryDomains.HomInput.read_symmetric]
  requireSteps index `BoundaryDomains.HomInput.odd_input
    [`BoundaryDomains.HomInput.domain_of_list,
      `BoundaryDomains.Effective.list_code,
      `BoundaryDomains.HomInput.named_odd,
      `BoundaryDomains.HomInput.target_names,
      `BoundaryDomains.HomInput.assignment_iff,
      `BoundaryDomains.HomInput.read_code]
  requireSteps index `BoundaryDomains.HomInput.cycle_input
    [`BoundaryDomains.HomInput.zero_decider,
      `BoundaryDomains.HomInput.named_cycle,
      `BoundaryDomains.HomInput.target_names,
      `BoundaryDomains.HomInput.assignment_iff,
      `BoundaryDomains.HomInput.read_code]
  requireSteps index `BoundaryDomains.HomInput.standard_attained
    [`BoundaryDomains.HomInput.odd_input,
      `BoundaryDomains.HomInput.cycle_input,
      `BoundaryDomains.Attained.integer_language,
      `BoundaryDomains.Attained.integer_cycle_family,
      `BoundaryDomains.Attained.short_hom,
      `BoundaryDomains.Attained.hom_reduction,
      `BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.RealInput.parts_prim]
  requireSteps index `BoundaryDomains.EtrInput.compaction
    [`BoundaryDomains.EtrInput.pull_row,
      `BoundaryDomains.EtrInput.push_row,
      `BoundaryDomains.EtrInput.restore_field,
      `BoundaryDomains.EtrInput.known_slot]
  requireSteps index `BoundaryDomains.EtrInput.binary_encoders
    [`BoundaryDomains.EtrInput.name_machine,
      `BoundaryDomains.EtrInput.index_machine,
      `BoundaryDomains.EtrInput.equation_iff,
      `BoundaryDomains.EtrInput.formula_length,
      `BoundaryDomains.EtrInput.compaction,
      `BoundaryDomains.EtrInput.compact_length,
      `BoundaryDomains.EtrInput.rewrite_emit,
      `BoundaryDomains.EtrInput.compact_emit,
      `BoundaryDomains.EtrInput.address_count,
      `BoundaryDomains.EtrInput.equal_bits,
      `BoundaryDomains.EtrInput.quick_address,
      `BoundaryDomains.EtrInput.locate,
      `BoundaryDomains.Bounded.Transduces.finite_alphabet]
  requireSteps index `BoundaryDomains.EtrInput.inversion_input
    [`BoundaryDomains.EtrInput.name_reduction,
      `BoundaryDomains.EtrInput.index_reduction,
      `BoundaryDomains.EtrInput.source_step,
      `BoundaryDomains.EtrInput.text_injective,
      `BoundaryDomains.EtrInput.write_injective,
      `BoundaryDomains.EtrInput.equation_iff,
      `BoundaryDomains.EtrInput.compaction,
      `BoundaryDomains.EtrInput.name_machine,
      `BoundaryDomains.EtrInput.index_machine,
      `BoundaryDomains.FiniteTest.Reduces.trans,
      `BoundaryDomains.FiniteTest.Reduces.one]
  requireSteps index `BoundaryDomains.EtrInput.named_complete
    [`BoundaryDomains.EtrInput.inversion_input,
      `BoundaryDomains.EtrInput.source_step,
      `BoundaryDomains.EtrInput.name_reduction,
      `BoundaryDomains.EtrInput.index_reduction,
      `BoundaryDomains.FiniteTest.fixed_etr_complete,
      `BoundaryDomains.FiniteTape.pipeline_iff,
      `BoundaryDomains.FiniteTest.compiled_reduction]
  requireSteps index `BoundaryDomains.EtrInput.named_tables
    [`BoundaryDomains.EtrInput.index_machine,
      `BoundaryDomains.EtrInput.compaction,
      `BoundaryDomains.FiniteTest.compiled_reduction,
      `BoundaryDomains.Bounded.replica_scores]
  requireSteps index `BoundaryDomains.HomInput.odd_equivalent
    [`BoundaryDomains.HomInput.odd_input,
      `BoundaryDomains.HomInput.list_of_domain,
      `BoundaryDomains.HomInput.graph_languages]
  requireSteps index `BoundaryDomains.HomInput.cycle_equivalent
    [`BoundaryDomains.HomInput.cycle_input,
      `BoundaryDomains.HomInput.graph_languages]
  requireSteps index `BoundaryDomains.RealInput.rational_digits
    [`BoundaryDomains.RealInput.fraction_digits,
      `BoundaryDomains.RealInput.positive_digits,
      `BoundaryDomains.RealInput.binary_number,
      `BoundaryDomains.RealInput.gcd_succ,
      `BoundaryDomains.RealInput.single_bit,
      `BoundaryDomains.RealInput.binary_length]
  requireSteps index `BoundaryDomains.RealInput.primitive_translation
    [`BoundaryDomains.RealInput.builder,
      `BoundaryDomains.RealInput.build_exact,
      `BoundaryDomains.RealInput.prior,
      `BoundaryDomains.RealInput.key_digits,
      `BoundaryDomains.RealInput.rational_digits,
      `BoundaryDomains.RealInput.tuple_digits,
      `BoundaryDomains.RealInput.pair_digits,
      `BoundaryDomains.RealInput.unary_field]
  requireSteps index `BoundaryDomains.RealInput.test_equivalence
    [`BoundaryDomains.EtrInput.equation_iff,
      `BoundaryDomains.EtrInput.evaluate,
      `BoundaryDomains.EtrInput.name_unique]
  requireSteps index `BoundaryDomains.RealInput.effective_test
    [`BoundaryDomains.RealInput.ordinary_machine,
      `BoundaryDomains.RealInput.test_equivalence,
      `BoundaryDomains.RealInput.primitive_translation,
      `BoundaryDomains.Effective.Run.of_computable]
  requireSteps index `BoundaryDomains.RealInput.real_decision
    [`BoundaryDomains.RealInput.cleared_test,
      `BoundaryDomains.Effective.Computes.codes,
      `BoundaryDomains.RealInput.parts_prim,
      `BoundaryDomains.EtrInput.equation_iff]
  requireSteps index `BoundaryDomains.RealInput.finite_order
    [`BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.FiniteTest.query_decidable,
      `BoundaryDomains.FiniteTest.threshold_iff]
  requireSteps index `BoundaryDomains.Dedicated.winning_pentagon
    [`BoundaryDomains.Dedicated.uniform_success,
      `BoundaryDomains.Dedicated.plane_reward,
      `BoundaryDomains.Dedicated.pair_complete,
      `BoundaryDomains.Cycle.pentagon]
  requireSteps index `BoundaryDomains.Dedicated.cycle_price
    [`BoundaryDomains.Dedicated.price_shift,
      `BoundaryDomains.Cycle.plateau,
      `BoundaryDomains.price_bounds]
  requireSteps index `BoundaryDomains.Dedicated.cycle_price_lipschitz
    [`BoundaryDomains.Dedicated.price_shift,
      `BoundaryDomains.Dedicated.cycle_charge]
  requireSteps index `BoundaryDomains.Family.replace_under_cap
    [`BoundaryDomains.Family.common_window]
  requireSteps index `BoundaryDomains.Pricing.common_bounds
    [`BoundaryDomains.Pricing.deficit_identity,
      `BoundaryDomains.Pricing.deficit_nonnegative]
  requireSteps index `BoundaryDomains.Pricing.total_trace
    [`BoundaryDomains.Pricing.oriented_card]
  requireSteps index `BoundaryDomains.Pricing.signed_exchange
    [`BoundaryDomains.Pricing.fixed_price,
      `BoundaryDomains.Pricing.least_price]
  requireSteps index `BoundaryDomains.CyclicCost.minimum_reading
    [`BoundaryDomains.CyclicCost.cover_count,
      `BoundaryDomains.CyclicCost.residual_zero]
  requireSteps index `BoundaryDomains.SpectralExample.rational_obstruction
    [`BoundaryDomains.SpectralExample.removed_line,
      `BoundaryDomains.SpectralExample.selected,
      `BoundaryDomains.SpectralExample.slope_irrational]
  requireSteps index `BoundaryDomains.RootTable.measured_phase
    [`BoundaryDomains.RootTable.generated_clock,
      `BoundaryDomains.RootTable.sector_multiplicity]
  requireSteps index `BoundaryDomains.RootTable.measured_graph
    [`BoundaryDomains.RootTable.first_extension,
      `BoundaryDomains.RootTable.logarithmic_cost,
      `BoundaryDomains.RootTable.measured_rows,
      `BoundaryDomains.RootTable.regular_residuals,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.joined_targets
    [`BoundaryDomains.Pricing.one_charge_level,
      `BoundaryDomains.Pricing.plateau_targets,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.half_intervals
    [`BoundaryDomains.Pricing.plateau_targets,
      `BoundaryDomains.GridCost.bit_length,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Attained.test_reaches
    [`BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.RealInput.parts_prim]
  requireSteps index `BoundaryDomains.FiniteTest.cap_search
    [`BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.RealInput.parts_prim]
  requireSteps index `BoundaryDomains.Effective.reduction_chain
    [`BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.RealInput.parts_prim,
      `BoundaryDomains.Effective.PrintedGames.uniform,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.exact_criteria
    [`BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.RealInput.parts_prim,
      `BoundaryDomains.Effective.PrintedGames.uniform,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.Separates.inseparable
    [`BoundaryDomains.Effective.PrintedGames.uniform,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.UnitGraph.fixed_program
    [`BoundaryDomains.Effective.PrintedGames.uniform]
  requireSteps index `BoundaryDomains.Effective.UnitGraph.opposites
    [`BoundaryDomains.Effective.PrintedGames.uniform]
  requireSteps index `BoundaryDomains.Effective.UnitGraph.reverse_program
    [`BoundaryDomains.Effective.PrintedGames.uniform]
  requireSteps index `BoundaryDomains.Effective.measures_jump
    [`BoundaryDomains.Effective.PrintedGames.uniform]
  requireSteps index `BoundaryDomains.Effective.partition_hardness
    [`BoundaryDomains.Effective.PrintedGames.uniform]
  requireSteps index `BoundaryDomains.Effective.soft_jump_levels
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.unit_graph_exists
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Forms.CentralPair.original_loss
    [`BoundaryDomains.Forms.CentralPair.uniform_expansion]
  requireSteps index `BoundaryDomains.Forms.CentralPair.weighted_loss
    [`BoundaryDomains.Forms.CentralPair.direct_expansion]
  requireSteps index `BoundaryDomains.RootTable.coarse_floor
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.exact_minimum
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.first_best
    [`BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.sharp_charge
    [`BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.small_residuals
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.two_charges
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair,
      `BoundaryDomains.RootTable.forty_generators,
      `BoundaryDomains.RootTable.unit_loss,
      `BoundaryDomains.RootTable.sharp_charge,
      `BoundaryDomains.Forms.Alphabet.inverse,
      `BoundaryDomains.Forms.word_inverse,
      `BoundaryDomains.RankCost.rank_charge,
      `BoundaryDomains.RankCost.weighted_charge,
      `BoundaryDomains.RootTable.drop_floor]
  requireSteps index `BoundaryDomains.RootTable.unit_graph
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.unit_lower
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.unit_price
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.weighted_graph
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.chosen_repair_energy
    [`BoundaryDomains.RootTable.central_pair,
      `BoundaryDomains.RootTable.repair_options,
      `BoundaryDomains.RootTable.forty_generators,
      `BoundaryDomains.Forms.characteristic_prime,
      `BoundaryDomains.Forms.characteristic_bound,
      `BoundaryDomains.Forms.repairAt.direct,
      `BoundaryDomains.Forms.repairAt.uniform,
      `BoundaryDomains.Forms.repairAt.overlap,
      `BoundaryDomains.Forms.metricLoss_near,
      `BoundaryDomains.Forms.CentralPair.chosen_forms,
      `BoundaryDomains.Forms.CentralPair.near_energy]
  requireSteps index `BoundaryDomains.Effective.MIPHalting.separated
    [`BoundaryDomains.Effective.PrintedGames.halting,
      `BoundaryDomains.Effective.PrintedGames.uniform,
      `BoundaryDomains.Effective.PrintedGames.graph,
      `BoundaryDomains.Effective.transfer_constant,
      `BoundaryDomains.Saturation.Arena.constant,
      `BoundaryDomains.Effective.MIPHalting.games,
      `BoundaryDomains.Effective.halting_from_vector_games]
  requireSteps index `BoundaryDomains.Effective.MNYCompression.saturation
    [`BoundaryDomains.Effective.PrintedGames.saturation,
      `BoundaryDomains.Effective.PrintedGames.uniform,
      `BoundaryDomains.Effective.transfer_saturation,
      `BoundaryDomains.Saturation.Arena.saturation]
  requireSteps index `BoundaryDomains.RootTable.central_pair
    [`BoundaryDomains.RootTable.both_roots_generate,
      `BoundaryDomains.RootTable.forty_generators,
      `BoundaryDomains.RootTable.central_comm,
      `BoundaryDomains.RootTable.switch_pair,
      `BoundaryDomains.RootTable.bracket_add]
  requireSteps index `BoundaryDomains.Forms.CentralPair.direct_expansion
    [`BoundaryDomains.Forms.CentralPair.three_table_word,
      `BoundaryDomains.Forms.repairAt.direct,
      `BoundaryDomains.Forms.CentralPair.common_forms,
      `BoundaryDomains.Forms.word_expansion]
  requireSteps index `BoundaryDomains.Forms.CentralPair.uniform_expansion
    [`BoundaryDomains.Forms.CentralPair.three_table_word,
      `BoundaryDomains.Forms.repairAt.uniform,
      `BoundaryDomains.LocalRepair.repair_242,
      `BoundaryDomains.Forms.CentralPair.common_forms,
      `BoundaryDomains.Forms.word_expansion]
  requireSteps index `BoundaryDomains.Effective.GameAlgorithm.printed
    [`BoundaryDomains.Effective.triple_computation,
      `BoundaryDomains.Effective.five_computation]
  requireSteps index `BoundaryDomains.Effective.MNYCompression.games
    [`BoundaryDomains.Effective.GameAlgorithm.printed,
      `BoundaryDomains.Effective.ordinary_test,
      `BoundaryDomains.Effective.checkThrough_partrec,
      `BoundaryDomains.Effective.checkThrough_dom,
      `BoundaryDomains.Effective.firstWitness_partrec,
      `BoundaryDomains.Effective.firstWitness_dom,
      `BoundaryDomains.Effective.CodedStages.true_prefix,
      `BoundaryDomains.Effective.CodedStages.false_prefix,
      `BoundaryDomains.Effective.TaggedTest.play,
      `BoundaryDomains.Effective.TaggedTest.loss,
      `BoundaryDomains.Effective.TaggedTest.oracular,
      `BoundaryDomains.Effective.mixedPlay.block,
      `BoundaryDomains.Effective.manyCopies_loss,
      `BoundaryDomains.Effective.pad_loss,
      `BoundaryDomains.Effective.branch_average]
  requireSteps index `BoundaryDomains.Effective.MIPHalting.games
    [`BoundaryDomains.Effective.GameAlgorithm.printed,
      `BoundaryDomains.Effective.execute_partrec,
      `BoundaryDomains.Effective.halting_from_vector_games,
      `BoundaryDomains.Effective.PrintedGames.separate_players,
      `BoundaryDomains.Effective.joined_vector_loss,
      `BoundaryDomains.Effective.joined_consistent,
      `BoundaryDomains.Effective.joined_soundness,
      `BoundaryDomains.Saturation.Arena.perfect_of_consistent,
      `BoundaryDomains.Saturation.Arena.sound_of_vectors]
  requireSteps index `BoundaryDomains.FiniteTest.realSampling
    [`BoundaryDomains.FiniteTest.algebraic_sample,
      `BoundaryDomains.FiniteTest.maximal_samples,
      `BoundaryDomains.FiniteTest.maximal_samples_units,
      `BoundaryDomains.FiniteTest.extend_samples,
      `BoundaryDomains.FiniteTest.lift_regular_root,
      `BoundaryDomains.FiniteTest.bracket_sample,
      `BoundaryDomains.FiniteTest.Term.sample_value]
  requireSteps index `BoundaryDomains.FiniteTest.sample_cap
    [`BoundaryDomains.FiniteTest.sample_order,
      `BoundaryDomains.FiniteTest.realSampling]

private def verifyInverse (index : ProofIndex) : IO Unit := do
  requireSteps index `BoundaryDomains.WindowTransfer.readings
    [`BoundaryDomains.WindowTransfer.strict_eq,
      `BoundaryDomains.WindowTransfer.soft_eq]
  requireSteps index `BoundaryDomains.three_parameter_maximum
    [`BoundaryDomains.three_parameter_cost,
      `BoundaryDomains.Minimum.maximizing_order,
      `BoundaryDomains.combine_lcm,
      `BoundaryDomains.Reaches.rational_of_real,
      `BoundaryDomains.Reaches.realify,
      `BoundaryDomains.assemble_full_iff,
      `BoundaryDomains.WindowTransfer.sandwich]
  requireSteps index `BoundaryDomains.Minimum.maximizing_order
    [`BoundaryDomains.optimum_attained,
      `BoundaryDomains.reaches_iff,
      `BoundaryDomains.Fits.le_envelope]
  requireSteps index `BoundaryDomains.windowTransfer_iff_optima
    [`BoundaryDomains.reaches_iff]
  requireSteps index `BoundaryDomains.Controller.Supplies.prefix
    [`BoundaryDomains.Controller.Supplies.prefix_multiples]
  requireSteps index `BoundaryDomains.Controller.printed_upper
    [`BoundaryDomains.Controller.Supplies.prefix_multiples]
  requireSteps index `BoundaryDomains.Controller.graph_conditions
    [`BoundaryDomains.Counter.graph_printer,
      `BoundaryDomains.Free.matrix_model,
      `BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Controller.GraphPrint.finite,
      `BoundaryDomains.Controller.GraphPrint.strict_supply,
      `BoundaryDomains.Free.factor_model,
      `BoundaryDomains.Tracial.fixed_factor,
      `BoundaryDomains.Controller.repairs_top,
      `BoundaryDomains.Controller.GraphPrint.product,
      `BoundaryDomains.Controller.GraphPrint.soft_supply]
  requireSteps index `BoundaryDomains.Controller.contest_conditions
    [`BoundaryDomains.Controller.halting_contests,
      `BoundaryDomains.Counter.contest_printer,
      `BoundaryDomains.Free.matrix_model,
      `BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Controller.GamePrint.finite,
      `BoundaryDomains.Controller.GamePrint.supply]
  requireSteps index `BoundaryDomains.Binary.answer_gram
    [`BoundaryDomains.Binary.maximal_piece,
      `BoundaryDomains.Binary.eigenvalue_bound,
      `BoundaryDomains.Binary.block_bound]
  requireSteps index `BoundaryDomains.Binary.context_iff
    [`BoundaryDomains.Binary.context_invert,
      `BoundaryDomains.Binary.model_at_cap,
      `BoundaryDomains.Binary.atom_orthogonal,
      `BoundaryDomains.Binary.model_total,
      `BoundaryDomains.Binary.accepted_sum]
  requireSteps index `BoundaryDomains.Binary.context_invert
    [`BoundaryDomains.Binary.context_full,
      `BoundaryDomains.Binary.choose_signs,
      `BoundaryDomains.Binary.same_sign,
      `BoundaryDomains.Binary.row_commutes,
      `BoundaryDomains.Binary.read_atoms,
      `BoundaryDomains.Binary.atom_on_answer]
  requireSteps index `BoundaryDomains.Binary.context_optimum
    [`BoundaryDomains.Binary.context_cap,
      `BoundaryDomains.Binary.context_rank,
      `BoundaryDomains.Flips.clique_span]
  requireSteps index `BoundaryDomains.Clock.Curve.first_orbit_sum
    [`BoundaryDomains.Clock.Curve.step_loss,
      `BoundaryDomains.Clock.Curve.c_pos,
      `BoundaryDomains.Clock.Curve.gamma_pos,
      `BoundaryDomains.Clock.Curve.order_mem,
      `BoundaryDomains.Clock.Curve.order_closed]
  requireSteps index `BoundaryDomains.Clock.Curve.orbit_series
    [`BoundaryDomains.Clock.Curve.order_closed,
      `BoundaryDomains.Clock.Curve.first_orbit_sum,
      `BoundaryDomains.Clock.Curve.second_orbit_sum]
  requireSteps index `BoundaryDomains.Clock.Curve.ratio_growth
    [`BoundaryDomains.Clock.Curve.ratio_pos,
      `BoundaryDomains.Clock.Curve.delta_pos,
      `BoundaryDomains.Clock.Curve.delta_lt,
      `BoundaryDomains.Clock.Curve.inverted_slope,
      `BoundaryDomains.Clock.Curve.gamma_pos,
      `BoundaryDomains.Clock.Curve.ratio_one,
      `BoundaryDomains.Clock.Curve.gamma_delta]
  requireSteps index `BoundaryDomains.Clock.Curve.second_orbit_sum
    [`BoundaryDomains.Clock.Curve.potential_drop,
      `BoundaryDomains.Clock.Curve.potential_interval,
      `BoundaryDomains.Clock.Curve.fraction_interval,
      `BoundaryDomains.Clock.Curve.c_pos,
      `BoundaryDomains.Clock.Curve.gamma_pos]
  requireSteps index `BoundaryDomains.Clock.Lift.rational_selection
    [`BoundaryDomains.Clock.Lift.search,
      `BoundaryDomains.Clock.Lift.select_spec,
      `BoundaryDomains.Clock.Lift.strictly_inside]
  requireSteps index `BoundaryDomains.Clock.Trajectory.both_rates
    [`BoundaryDomains.Clock.Trajectory.power_theta,
      `BoundaryDomains.Clock.Trajectory.power_bounds,
      `BoundaryDomains.Clock.Trajectory.increment_bounds]
  requireSteps index `BoundaryDomains.Clock.Trajectory.exact_error
    [`BoundaryDomains.Clock.Trajectory.exceptional,
      `BoundaryDomains.Clock.Trajectory.low_error]
  requireSteps index `BoundaryDomains.Clock.Trajectory.increment_bounds
    [`BoundaryDomains.Clock.power_step,
      `BoundaryDomains.Clock.upper_increment,
      `BoundaryDomains.Clock.Trajectory.decrease]
  requireSteps index `BoundaryDomains.CodeGraph.Diagram.cubic_parameters
    [`BoundaryDomains.Cubic.compose_window,
      `BoundaryDomains.CodeGraph.path_window,
      `BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cycle.jump_positive]
  requireSteps index `BoundaryDomains.CodeGraph.path_window
    [`BoundaryDomains.CodeGraph.iso_window,
      `BoundaryDomains.Cubic.compose_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Compiler.Row.scaled_vertex
    [`BoundaryDomains.Compiler.normalized_edge,
      `BoundaryDomains.Compiler.retain,
      `BoundaryDomains.Compiler.Row.inner]
  requireSteps index `BoundaryDomains.Compiler.full_witness
    [`BoundaryDomains.Compiler.actual_representatives,
      `BoundaryDomains.Compiler.sharp_remainder,
      `BoundaryDomains.Compiler.full_data,
      `BoundaryDomains.spectral_cut]
  requireSteps index `BoundaryDomains.Compiler.light_example
    [`BoundaryDomains.Clock.neutral_program,
      `BoundaryDomains.Compiler.light_joint,
      `BoundaryDomains.optimum_multiple,
      `BoundaryDomains.Program.strict_iff_rank]
  requireSteps index `BoundaryDomains.Compiler.mark_fractions
    [`BoundaryDomains.Compiler.actual_representatives,
      `BoundaryDomains.Compiler.control_sum,
      `BoundaryDomains.Compiler.mark_cap]
  requireSteps index `BoundaryDomains.Compiler.normalized_readback
    [`BoundaryDomains.Compiler.read_tests,
      `BoundaryDomains.Gauge.normalized_error,
      `BoundaryDomains.Compiler.row_charge]
  requireSteps index `BoundaryDomains.Compiler.optimal_panels
    [`BoundaryDomains.Compiler.actual_representatives,
      `BoundaryDomains.Compiler.sharp_remainder,
      `BoundaryDomains.Compiler.sharp_realize,
      `BoundaryDomains.Compiler.saturated_marks]
  requireSteps index `BoundaryDomains.Compiler.panel_estimates
    [`BoundaryDomains.Gauge.normalized_error,
      `BoundaryDomains.Compiler.Repairs.related,
      `BoundaryDomains.Compiler.Related.change,
      `BoundaryDomains.Compiler.Related.through_A,
      `BoundaryDomains.Compiler.Related.through_B,
      `BoundaryDomains.Compiler.Related.through_axis,
      `BoundaryDomains.Compiler.Related.swap]
  requireSteps index `BoundaryDomains.Controller.correction_identity
    [`BoundaryDomains.Controller.support_rank_identity,
      `BoundaryDomains.Controller.support_product]
  requireSteps index `BoundaryDomains.Coupled.corner_distance
    [`BoundaryDomains.Coupled.small_tolerance,
      `BoundaryDomains.Coupled.read_consistent,
      `BoundaryDomains.Coupled.extracted,
      `BoundaryDomains.Pauli.exact_signs,
      `BoundaryDomains.Pauli.partner_symmetric,
      `BoundaryDomains.Pauli.partner_self,
      `BoundaryDomains.Coupled.answer_resolution,
      `BoundaryDomains.Coupled.row_fits,
      `BoundaryDomains.Coupled.full_rows]
  requireSteps index `BoundaryDomains.Coupled.four_answer_optimum
    [`BoundaryDomains.Coupled.four_answer_cap,
      `BoundaryDomains.Flips.clique_span]
  requireSteps index `BoundaryDomains.Cubic.recorded_transfer
    [`BoundaryDomains.Cubic.thread_transfer,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.CodeGraph.fullPairs_port,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.compose_window,
      `BoundaryDomains.Cubic.window_value]
  requireSteps index `BoundaryDomains.Digit.countable_pairs
    [`BoundaryDomains.Effective.label_soft,
      `BoundaryDomains.Effective.label_strict]
  requireSteps index `BoundaryDomains.Digit.weighted_reading
    [`BoundaryDomains.Digit.finite_sum,
      `BoundaryDomains.Digit.bits_read,
      `BoundaryDomains.Digit.reads_bits,
      `BoundaryDomains.Digit.bit_distance,
      `BoundaryDomains.Digit.next_iff,
      `BoundaryDomains.Digit.check_prefix,
      `BoundaryDomains.Digit.check_list,
      `BoundaryDomains.Effective.Lists.decide,
      `BoundaryDomains.Effective.measure_cuts]
  requireSteps index `BoundaryDomains.Discount.Tracks.prefix_approximation
    [`BoundaryDomains.Discount.Weights.cut_upper,
      `BoundaryDomains.Discount.shorter_prefix,
      `BoundaryDomains.Discount.Weights.term_divides,
      `BoundaryDomains.Discount.Weights.cut_power,
      `BoundaryDomains.Discount.Tracks.strict_tail]
  requireSteps index `BoundaryDomains.Gauge.normalized_error
    [`BoundaryDomains.Gauge.strict_estimate,
      `BoundaryDomains.Gauge.mean_estimate,
      `BoundaryDomains.Gauge.split_estimate]
  requireSteps index `BoundaryDomains.KernelDecision.decide_kernel
    [`BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.Effective.Computes.and,
      `BoundaryDomains.Effective.Run.nlt,
      `BoundaryDomains.Effective.Run.const,
      `BoundaryDomains.Effective.Run.snd,
      `BoundaryDomains.Effective.Computes.comp,
      `BoundaryDomains.KernelDecision.emit_test,
      `BoundaryDomains.Effective.Run.fst,
      `BoundaryDomains.Effective.Computes.ext,
      `BoundaryDomains.Effective.Computes.ex_le,
      `BoundaryDomains.KernelDecision.bound_run,
      `BoundaryDomains.Effective.Run.id,
      `BoundaryDomains.KernelDecision.kernel_reduction]
  requireSteps index `BoundaryDomains.KernelDecision.kernel_reduction
    [`BoundaryDomains.Orbit.finite_witness,
      `BoundaryDomains.KernelDecision.degree_bound,
      `BoundaryDomains.KernelDecision.vector_test]
  requireSteps index `BoundaryDomains.KernelDecision.matrix_test
    [`BoundaryDomains.FiniteTest.total_zero,
      `BoundaryDomains.KernelDecision.check_row,
      `BoundaryDomains.FiniteTest.plus_zero,
      `BoundaryDomains.KernelDecision.unit_test,
      `BoundaryDomains.FiniteTest.gap_zero,
      `BoundaryDomains.FiniteTest.entries_zero,
      `BoundaryDomains.KernelDecision.mat_zero,
      `BoundaryDomains.KernelDecision.choose_nonzero,
      `BoundaryDomains.KernelDecision.read_variables,
      `BoundaryDomains.KernelDecision.read_witness,
      `BoundaryDomains.KernelDecision.read_wire]
  requireSteps index `BoundaryDomains.KernelDecision.rational_inputs
    [`BoundaryDomains.KernelDecision.encode_system,
      `BoundaryDomains.KernelDecision.padded_get]
  requireSteps index `BoundaryDomains.KernelDecision.sample_kernel
    [`BoundaryDomains.Orbit.finite_witness,
      `BoundaryDomains.KernelDecision.degree_bound,
      `BoundaryDomains.KernelDecision.vector_test]
  requireSteps index `BoundaryDomains.KernelDecision.two_sided_kernel
    [`BoundaryDomains.KernelDecision.image_span,
      `BoundaryDomains.KernelDecision.reducing_kernel]
  requireSteps index `BoundaryDomains.KernelDecision.unit_test
    [`BoundaryDomains.FiniteTest.total_zero,
      `BoundaryDomains.FiniteTest.entries_zero,
      `BoundaryDomains.FiniteTest.times_eval,
      `BoundaryDomains.FiniteTest.adj_value,
      `BoundaryDomains.KernelDecision.mat_one]
  requireSteps index `BoundaryDomains.KernelDecision.vector_test
    [`BoundaryDomains.KernelDecision.matrix_test,
      `BoundaryDomains.KernelDecision.evaluate_system,
      `BoundaryDomains.KernelDecision.realize_operator,
      `BoundaryDomains.KernelDecision.realize_unitary]
  requireSteps index `BoundaryDomains.Phase.common_product
    [`BoundaryDomains.Phase.theta_half,
      `BoundaryDomains.Phase.remaining_positive,
      `BoundaryDomains.Phase.drop_two]
  requireSteps index `BoundaryDomains.Phase.cutoff_product
    [`BoundaryDomains.Phase.count_four,
      `BoundaryDomains.Phase.theta_half,
      `BoundaryDomains.Phase.prime_product,
      `BoundaryDomains.Phase.erase_characteristic,
      `BoundaryDomains.Phase.single_budget]
  requireSteps index `BoundaryDomains.Phase.drop_two
    [`BoundaryDomains.Phase.pool_spec,
      `BoundaryDomains.Phase.omit_log,
      `BoundaryDomains.Phase.prime_log_eq,
      `BoundaryDomains.Phase.omitted_pool]
  requireSteps index `BoundaryDomains.Phase.dyadic_room
    [`BoundaryDomains.Phase.small_log,
      `BoundaryDomains.Phase.common_product,
      `BoundaryDomains.Phase.count_four,
      `BoundaryDomains.Phase.cutoff_tends,
      `BoundaryDomains.Phase.time_tends,
      `BoundaryDomains.Phase.first_power]
  requireSteps index `BoundaryDomains.Phase.dyadic_tail
    [`BoundaryDomains.Forms.characteristic_prime,
      `BoundaryDomains.Phase.coprime_orders,
      `BoundaryDomains.Phase.time_tends,
      `BoundaryDomains.Phase.dyadic_room,
      `BoundaryDomains.Phase.budget_positive,
      `BoundaryDomains.Phase.square_log_bound,
      `BoundaryDomains.Phase.bounded_conductor,
      `BoundaryDomains.Phase.zero_order,
      `BoundaryDomains.Phase.orders_add,
      `BoundaryDomains.Phase.budget_mono]
  requireSteps index `BoundaryDomains.Phase.gaussian_coefficient
    [`BoundaryDomains.Phase.gaussian_top,
      `BoundaryDomains.Phase.gaussian_poly_monic,
      `BoundaryDomains.Phase.gaussian_poly_zero,
      `BoundaryDomains.Phase.gaussian_step]
  requireSteps index `BoundaryDomains.Phase.gaussian_nonvanishing
    [`BoundaryDomains.Phase.period_coefficient,
      `BoundaryDomains.Phase.gaussian_coefficient]
  requireSteps index `BoundaryDomains.Phase.plane_nonvanishing
    [`BoundaryDomains.Phase.short_field,
      `BoundaryDomains.Phase.gaussian_nonvanishing]
  requireSteps index `BoundaryDomains.Program.doubled_count
    [`BoundaryDomains.threshold_inverse,
      `BoundaryDomains.realify_rank,
      `BoundaryDomains.contractive,
      `BoundaryDomains.Program.realify_all_rank]
  requireSteps index `BoundaryDomains.Program.half_scale_charge
    [`BoundaryDomains.cover_identity,
      `BoundaryDomains.badCount_scalar,
      `BoundaryDomains.Program.expression_crossing]
  requireSteps index `BoundaryDomains.Program.limiting_invariant
    [`BoundaryDomains.Program.price_in_field,
      `BoundaryDomains.Program.rational_costs,
      `BoundaryDomains.Program.best_le_limiting,
      `BoundaryDomains.Program.le_best,
      `BoundaryDomains.Program.limiting_le]
  requireSteps index `BoundaryDomains.Program.maximum_scale
    [`BoundaryDomains.Program.divided_price_at,
      `BoundaryDomains.Program.half_scale_charge]
  requireSteps index `BoundaryDomains.Program.padded_spectrum
    [`BoundaryDomains.Program.padded_higher,
      `BoundaryDomains.Program.total_expansion,
      `BoundaryDomains.Program.cut_expansion]
  requireSteps index `BoundaryDomains.Program.path_thirds
    [`BoundaryDomains.Program.five_sites]
  requireSteps index `BoundaryDomains.Program.rational_costs
    [`BoundaryDomains.Program.doubled_eval,
      `BoundaryDomains.Program.eval_continuous,
      `BoundaryDomains.Alignment.rational_orthogonal,
      `BoundaryDomains.Alignment.real_step,
      `BoundaryDomains.rational_projection]
  requireSteps index `BoundaryDomains.Program.rectangular_contract
    [`BoundaryDomains.Program.column_left,
      `BoundaryDomains.Program.column_right]
  requireSteps index `BoundaryDomains.Program.rectangular_minimum
    [`BoundaryDomains.Program.column_cut,
      `BoundaryDomains.Program.column_bound,
      `BoundaryDomains.Program.right_subspace,
      `BoundaryDomains.Program.change_rows,
      `BoundaryDomains.spectral_cut,
      `BoundaryDomains.badCount_le_rank]
  requireSteps index `BoundaryDomains.Program.rectangular_scale
    [`BoundaryDomains.Program.column_scale]
  requireSteps index `BoundaryDomains.Program.slow_spectra
    [`BoundaryDomains.Program.slow_copy,
      `BoundaryDomains.Program.padded_difference,
      `BoundaryDomains.Program.padded_spectrum,
      `BoundaryDomains.Program.total_abs]
  requireSteps index `BoundaryDomains.RankRing.maximum_rk
    [`BoundaryDomains.RankRing.rk_range,
      `BoundaryDomains.RankRing.rk_gram,
      `BoundaryDomains.RankRing.rk_one,
      `BoundaryDomains.RankRing.full_row,
      `BoundaryDomains.RankRing.rectangular_cap]
  requireSteps index `BoundaryDomains.RankRing.scalar_nonextension
    [`BoundaryDomains.RankRing.scalars_preserve_star,
      `BoundaryDomains.RankRing.source_fails]
  requireSteps index `BoundaryDomains.RankRing.separable_obstruction
    [`BoundaryDomains.RankRing.first_hs,
      `BoundaryDomains.RankRing.first_no_rank,
      `BoundaryDomains.RankRing.subsolution,
      `BoundaryDomains.Tracial.equations_iff,
      `BoundaryDomains.Tracial.generated_factor,
      `BoundaryDomains.Tracial.flag_seed,
      `BoundaryDomains.RankRing.source_embedding]
  requireSteps index `BoundaryDomains.Rates.signal_geometric
    [`BoundaryDomains.Rates.signal_zero,
      `BoundaryDomains.Rates.signal_next]
  requireSteps index `BoundaryDomains.Rates.signal_linear
    [`BoundaryDomains.Rates.signal_zero,
      `BoundaryDomains.Rates.signal_next]
  requireSteps index `BoundaryDomains.Rates.signal_power
    [`BoundaryDomains.Rates.signal_geometric]
  requireSteps index `BoundaryDomains.Short.explicit_size
    [`BoundaryDomains.Short.depth_bits,
      `BoundaryDomains.Short.denominator_bits,
      `BoundaryDomains.Short.gate_bits,
      `BoundaryDomains.Short.equation_size]
  requireSteps index `BoundaryDomains.Short.full_rank_limit
    [`BoundaryDomains.badCount_at_zero]
  requireSteps index `BoundaryDomains.Short.repeated_product
    [`BoundaryDomains.badCount_at_zero]
  requireSteps index `BoundaryDomains.Simultaneous.fee_cut
    [`BoundaryDomains.Free.sq,
      `BoundaryDomains.Free.Scale.rank_right,
      `BoundaryDomains.Free.Scale.constrain,
      `BoundaryDomains.Free.nest]
  requireSteps index `BoundaryDomains.Simultaneous.limiting_value
    [`BoundaryDomains.Free.factor_model,
      `BoundaryDomains.Tracial.fixed_factor,
      `BoundaryDomains.Tracial.support_formula,
      `BoundaryDomains.Simultaneous.optimum_tests,
      `BoundaryDomains.Simultaneous.product_costs]
  requireSteps index `BoundaryDomains.Simultaneous.optimum_tests
    [`BoundaryDomains.Simultaneous.write_tests,
      `BoundaryDomains.Simultaneous.read_tests]
  requireSteps index `BoundaryDomains.Simultaneous.product_costs
    [`BoundaryDomains.Free.sa,
      `BoundaryDomains.Free.sq,
      `BoundaryDomains.RankRing.source_value,
      `BoundaryDomains.Tracial.Supports.unique]
  requireSteps index `BoundaryDomains.Simultaneous.read_tests
    [`BoundaryDomains.Simultaneous.trim_tests,
      `BoundaryDomains.Simultaneous.coupled_cost,
      `BoundaryDomains.Simultaneous.sandwich_fee,
      `BoundaryDomains.Simultaneous.fixed_corner]
  requireSteps index `BoundaryDomains.Simultaneous.reflection
    [`BoundaryDomains.Free.sq,
      `BoundaryDomains.Free.sa,
      `BoundaryDomains.Simultaneous.double_rank,
      `BoundaryDomains.Free.Scale.rank_proj]
  requireSteps index `BoundaryDomains.Simultaneous.sandwich_fee
    [`BoundaryDomains.Free.Scale.rank_right,
      `BoundaryDomains.Free.Scale.rank_mul,
      `BoundaryDomains.Simultaneous.double_rank]
  requireSteps index `BoundaryDomains.Simultaneous.simultaneous_graph
    [`BoundaryDomains.Minimum.shifted_writer,
      `BoundaryDomains.Simultaneous.order_value,
      `BoundaryDomains.Simultaneous.limiting_value]
  requireSteps index `BoundaryDomains.Simultaneous.trim_tests
    [`BoundaryDomains.Free.test_on_pieces,
      `BoundaryDomains.Free.sq,
      `BoundaryDomains.Simultaneous.fee_cut]
  requireSteps index `BoundaryDomains.Simultaneous.write_tests
    [`BoundaryDomains.Simultaneous.reflection,
      `BoundaryDomains.Simultaneous.coupled_cost,
      `BoundaryDomains.Free.Scale.rank_zero]
  requireSteps index `BoundaryDomains.Tracial.TracePairing.ball_iff
    [`BoundaryDomains.Tracial.excess_squared,
      `BoundaryDomains.Tracial.aboveCut_residual,
      `BoundaryDomains.Tracial.TracePairing.contracts_positive]
  requireSteps index `BoundaryDomains.Tracial.TracePairing.formula
    [`BoundaryDomains.Tracial.polar_approximation,
      `BoundaryDomains.Tracial.TracePairing.positive_norm,
      `BoundaryDomains.Tracial.TracePairing.compare,
      `BoundaryDomains.Tracial.cutLevel_tendsto]
  requireSteps index `BoundaryDomains.Tracial.normal_trace_criterion
    [`BoundaryDomains.Tracial.trace_coordinates,
      `BoundaryDomains.Tracial.strong_dual_ext,
      `BoundaryDomains.Tracial.predual_separation,
      `BoundaryDomains.Tracial.TracePairing.bounds]
  requireSteps index `BoundaryDomains.Tracial.predual_separation
    [`BoundaryDomains.Tracial.TracePairing.dense,
      `BoundaryDomains.Tracial.annihilator_dense,
      `BoundaryDomains.Tracial.predual_two,
      `BoundaryDomains.Tracial.TracePairing.formula,
      `BoundaryDomains.Tracial.TracePairing.bounds]
  requireSteps index `BoundaryDomains.Tracial.predual_two
    [`BoundaryDomains.Tracial.TracePairing.ball_iff,
      `BoundaryDomains.Tracial.predual_iff,
      `BoundaryDomains.Tracial.TracePairing.dense_operators,
      `BoundaryDomains.Tracial.TracePairing.dense_traces]
  requireSteps index `BoundaryDomains.Tracial.signed_variance
    [`BoundaryDomains.Tracial.commutator_term,
      `BoundaryDomains.Tracial.scalar_cross,
      `BoundaryDomains.Tracial.signed_conjugation,
      `BoundaryDomains.Tracial.perm_entry_sum,
      `BoundaryDomains.Tracial.sign_average]
  requireSteps index `BoundaryDomains.Joint.integer_slack
    [`BoundaryDomains.Joint.rational_tolerance]
  requireSteps index `BoundaryDomains.Joint.integer_period
    [`BoundaryDomains.exact_period, `BoundaryDomains.optimum_eq_peakRank]
  requireSteps index `BoundaryDomains.exact_period
    [`BoundaryDomains.period_gcd,
      `BoundaryDomains.residual_list,
      `BoundaryDomains.tail_density,
      `BoundaryDomains.score_deficit]
  requireSteps index `BoundaryDomains.Program.fixed_limit
    [`BoundaryDomains.Program.moving_threshold,
      `BoundaryDomains.Program.eval_continuous,
      `BoundaryDomains.Program.compact_tuple]
  requireSteps index `BoundaryDomains.Program.limiting_iff_model
    [`BoundaryDomains.Program.eval_hs_upper,
      `BoundaryDomains.Program.eval_hs_lower,
      `BoundaryDomains.Program.hs_threshold]
  requireSteps index `BoundaryDomains.Program.cyclic_division
    [`BoundaryDomains.Program.cycle_cost,
      `BoundaryDomains.Program.expression_crossing,
      `BoundaryDomains.Program.Feasible.cyclic,
      `BoundaryDomains.cover_identity,
      `BoundaryDomains.crossing_power]
  requireSteps index `BoundaryDomains.Program.cycle_cost
    [`BoundaryDomains.Program.cycle_total,
      `BoundaryDomains.Program.embedding_count,
      `BoundaryDomains.Program.cycle_commutes]
  requireSteps index `BoundaryDomains.Clock.ordered_estimates
    [`BoundaryDomains.Ordered.sorted_le,
      `BoundaryDomains.Ordered.common_section,
      `BoundaryDomains.Clock.clock_profiles,
      `BoundaryDomains.Clock.power_ratio]
  requireSteps index `BoundaryDomains.Clock.spectral_crossing
    [`BoundaryDomains.Clock.ordered_estimates,
      `BoundaryDomains.Clock.block_comparison,
      `BoundaryDomains.Clock.dyadic_path,
      `BoundaryDomains.Clock.crossing_power,
      `BoundaryDomains.Clock.count_to_log]
  requireSteps index `BoundaryDomains.Clock.clock_obstruction
    [`BoundaryDomains.Clock.matrix_path,
      `BoundaryDomains.Clock.no_strict_crossing]
  requireSteps index `BoundaryDomains.Factor.completion
    [`BoundaryDomains.Factor.full_form,
      `BoundaryDomains.Factor.repeat_rank,
      `BoundaryDomains.Factor.pullback_error,
      `BoundaryDomains.Alignment.polar_rank,
      `BoundaryDomains.Alignment.align]
  requireSteps index `BoundaryDomains.Factor.common_amplification
    [`BoundaryDomains.Factor.range_matrix,
      `BoundaryDomains.Factor.amplified_basis,
      `BoundaryDomains.Factor.gram_factor,
      `BoundaryDomains.Factor.length_block,
      `BoundaryDomains.Factor.pivot_drop]
  requireSteps index `BoundaryDomains.Rounding.five_effects
    [`BoundaryDomains.Rounding.five_lower,
      `BoundaryDomains.Rounding.matched_pair,
      `BoundaryDomains.Rounding.carry_path,
      `BoundaryDomains.Rounding.fractional_step,
      `BoundaryDomains.Rounding.effect_spectrum,
      `BoundaryDomains.Rounding.last_site]
  requireSteps index `BoundaryDomains.Gauge.polar
    [`BoundaryDomains.Gauge.polar_factors,
      `BoundaryDomains.Alignment.align,
      `BoundaryDomains.Gauge.Estimate.mul_left,
      `BoundaryDomains.Gauge.Estimate.mul_right,
      `BoundaryDomains.Gauge.hs_mul]
  requireSteps index `BoundaryDomains.Gauge.projection
    [`BoundaryDomains.Gauge.rank_gap,
      `BoundaryDomains.badCount_trace,
      `BoundaryDomains.IsProjection.rank_of_close]
  requireSteps index `BoundaryDomains.Plateau.slope_at_plateau
    [`BoundaryDomains.Plateau.rational_fraction,
      `BoundaryDomains.Plateau.secant,
      `BoundaryDomains.Plateau.mix_total,
      `BoundaryDomains.Plateau.mixture_overlap,
      `BoundaryDomains.Plateau.mixture_score,
      `BoundaryDomains.trace_to_window,
      `BoundaryDomains.Plateau.repair_bound,
      `BoundaryDomains.Plateau.full_fee]
  requireSteps index `BoundaryDomains.Program.order_accounting
    [`BoundaryDomains.Program.table_to_cost,
      `BoundaryDomains.Program.cost_to_table,
      `BoundaryDomains.optimum_multiple,
      `BoundaryDomains.Program.cost_endpoints]
  requireSteps index `BoundaryDomains.Program.same_gap
    [`BoundaryDomains.Program.return_numerator,
      `BoundaryDomains.Residual.same_threshold,
      `BoundaryDomains.Program.cost_endpoints]
  requireSteps index `BoundaryDomains.Program.support_minimum
    [`BoundaryDomains.Program.common_optimizer,
      `BoundaryDomains.Program.minimal_of_mass,
      `BoundaryDomains.Program.annihilator_bound,
      `BoundaryDomains.Program.right_high,
      `BoundaryDomains.Program.slow_copy,
      `BoundaryDomains.Program.limiting_sequence,
      `BoundaryDomains.Program.repeated_count,
      `BoundaryDomains.Program.pair_count]
  requireSteps index `BoundaryDomains.Tracial.support_formula
    [`BoundaryDomains.Tracial.projection_lift,
      `BoundaryDomains.Tracial.unitary_lift,
      `BoundaryDomains.Tracial.support_iff,
      `BoundaryDomains.Tracial.rank_limit,
      `BoundaryDomains.Tracial.tau_limit,
      `BoundaryDomains.Tracial.polynomial_image,
      `BoundaryDomains.Program.support_minimum]
  requireSteps index `BoundaryDomains.Tracial.equations_iff
    [`BoundaryDomains.Tracial.support_formula,
      `BoundaryDomains.Tracial.faithful,
      `BoundaryDomains.Program.limiting_iff_model]
  requireSteps index `BoundaryDomains.Tracial.center
    [`BoundaryDomains.Tracial.traceless_witness,
      `BoundaryDomains.Tracial.signs_cancel,
      `BoundaryDomains.Tracial.central_deviation,
      `BoundaryDomains.Tracial.tau_limit]
  requireSteps index `BoundaryDomains.Tracial.projection_trace
    [`BoundaryDomains.Tracial.approaching_rank,
      `BoundaryDomains.Tracial.prescribed_rank]
  requireSteps index `BoundaryDomains.Gauge.whole_column
    [`BoundaryDomains.Gauge.polar,
      `BoundaryDomains.Gauge.column_cost,
      `BoundaryDomains.Gauge.Estimate.change_product,
      `BoundaryDomains.Gauge.block_contraction]
  requireSteps index `BoundaryDomains.Short.shortening
    [`BoundaryDomains.Short.tree_charge,
      `BoundaryDomains.Short.chain_charge,
      `BoundaryDomains.Short.average_value,
      `BoundaryDomains.Short.equation_build,
      `BoundaryDomains.Program.two_phases,
      `BoundaryDomains.Program.strict_iff_rank,
      `BoundaryDomains.Program.limiting_iff_model]
  requireSteps index `BoundaryDomains.Short.short_size
    [`BoundaryDomains.Short.balanced_count,
      `BoundaryDomains.Short.chain_size]
  requireSteps index `BoundaryDomains.Compiler.fill_layout
    [`BoundaryDomains.Compiler.install_fits,
      `BoundaryDomains.Compiler.attach_reader,
      `BoundaryDomains.Reader.reader_extend,
      `BoundaryDomains.Compiler.place_injective,
      `BoundaryDomains.Compiler.Orthogonal.axis_unitary]
  requireSteps index `BoundaryDomains.Compiler.Row.data_vertex
    [`BoundaryDomains.Compiler.Row.inner,
      `BoundaryDomains.Compiler.Row.ends_product,
      `BoundaryDomains.Compiler.sign_product,
      `BoundaryDomains.Compiler.final_vertex,
      `BoundaryDomains.Compiler.retain]
  requireSteps index `BoundaryDomains.Compiler.direct_construction
    [`BoundaryDomains.Compiler.graph_witness,
      `BoundaryDomains.Compiler.fill_control,
      `BoundaryDomains.Compiler.triangle_obey,
      `BoundaryDomains.Compiler.copy_obey,
      `BoundaryDomains.Compiler.transported_step,
      `BoundaryDomains.Compiler.signs_obey,
      `BoundaryDomains.Compiler.Row.data_vertex,
      `BoundaryDomains.Compiler.cut_rank,
      `BoundaryDomains.Compiler.sharp_count,
      `BoundaryDomains.Compiler.cut_unused,
      `BoundaryDomains.Compiler.bill_bound,
      `BoundaryDomains.Program.square_minimum,
      `BoundaryDomains.Program.eval_hs_lower,
      `BoundaryDomains.Short.row_identity]
  requireSteps index `BoundaryDomains.Compiler.sharp_cap
    [`BoundaryDomains.Compiler.sharp_account,
      `BoundaryDomains.Compiler.trial_rank,
      `BoundaryDomains.Compiler.substitute_loss,
      `BoundaryDomains.Compiler.Related.swap,
      `BoundaryDomains.Compiler.Repairs.star_rank,
      `BoundaryDomains.Compiler.repair_clique,
      `BoundaryDomains.Compiler.annihilate,
      `BoundaryDomains.Compiler.weighted_optimum,
      `BoundaryDomains.optimum_multiple]
  requireSteps index `BoundaryDomains.Compiler.full_threshold
    [`BoundaryDomains.Compiler.graph_columns,
      `BoundaryDomains.Compiler.sharp_realize,
      `BoundaryDomains.Compiler.Row.inner,
      `BoundaryDomains.Compiler.sharp_count]
  requireSteps index `BoundaryDomains.Compiler.global_cap
    [`BoundaryDomains.Compiler.data_rank,
      `BoundaryDomains.Compiler.global_balance,
      `BoundaryDomains.Compiler.total_le_global,
      `BoundaryDomains.Compiler.global_optimum]
  requireSteps index `BoundaryDomains.Compiler.global_threshold
    [`BoundaryDomains.Compiler.graph_witness,
      `BoundaryDomains.Compiler.global_full,
      `BoundaryDomains.Compiler.sharp_fits]
  requireSteps index `BoundaryDomains.Compiler.global_exact
    [`BoundaryDomains.Compiler.global_reverse,
      `BoundaryDomains.Compiler.global_price,
      `BoundaryDomains.Compiler.rank_recovery,
      `BoundaryDomains.Compiler.total_le_global]
  requireSteps index `BoundaryDomains.Compiler.sharp_comparison
    [`BoundaryDomains.Compiler.sharp_remainder,
      `BoundaryDomains.Compiler.sharp_price,
      `BoundaryDomains.Compiler.rank_recovery]
  requireSteps index `BoundaryDomains.Compiler.rank_recovery
    [`BoundaryDomains.Compiler.read_tests,
      `BoundaryDomains.Compiler.balanced_axes,
      `BoundaryDomains.Compiler.read_ports,
      `BoundaryDomains.Compiler.overlap_rank,
      `BoundaryDomains.Compiler.Accurate.copy_map,
      `BoundaryDomains.Compiler.Accurate.word_distance,
      `BoundaryDomains.Compiler.Accurate.sign_distance]
  requireSteps index `BoundaryDomains.Compiler.first_graph
    [`BoundaryDomains.Compiler.light_mean,
      `BoundaryDomains.Compiler.light_reverse,
      `BoundaryDomains.Compiler.track_mean,
      `BoundaryDomains.Compiler.track_rank,
      `BoundaryDomains.Compiler.light_soft,
      `BoundaryDomains.Compiler.light_strict,
      `BoundaryDomains.Compiler.short_rows,
      `BoundaryDomains.Short.same_hs,
      `BoundaryDomains.Short.same_rank]
  requireSteps index `BoundaryDomains.Compiler.compiled_endpoints
    [`BoundaryDomains.Compiler.compile_complex,
      `BoundaryDomains.Compiler.sharp_comparison,
      `BoundaryDomains.Compiler.sharp_simple,
      `BoundaryDomains.Compiler.short_rows,
      `BoundaryDomains.Short.read_price,
      `BoundaryDomains.Short.build_price,
      `BoundaryDomains.Program.cost_endpoints]
  requireSteps index `BoundaryDomains.Factor.scalar_minimum
    [`BoundaryDomains.Factor.skew_gram,
      `BoundaryDomains.Factor.no_sixty_three,
      `BoundaryDomains.Factor.scale_cancel]
  requireSteps index `BoundaryDomains.Compiler.global_strict_comparison
    [`BoundaryDomains.Compiler.strict_of_comparisons,
      `BoundaryDomains.Compiler.global_field_read,
      `BoundaryDomains.Compiler.global_field_write,
      `BoundaryDomains.Compiler.global_read_charge,
      `BoundaryDomains.Compiler.field_witness,
      `BoundaryDomains.Compiler.strict_recovery,
      `BoundaryDomains.Compiler.balanced_field,
      `BoundaryDomains.Compiler.polar_zero,
      `BoundaryDomains.Compiler.field_normalized,
      `BoundaryDomains.Compiler.strict_part]
  requireSteps index `BoundaryDomains.Compiler.sharp_short_strict
    [`BoundaryDomains.Compiler.sharp_field_read,
      `BoundaryDomains.Compiler.sharp_field_write,
      `BoundaryDomains.Compiler.field_decode,
      `BoundaryDomains.Compiler.input_at_order,
      `BoundaryDomains.Factor.amplified_basis]
  requireSteps index `BoundaryDomains.Compiler.original_strict_read
    [`BoundaryDomains.Short.read_price,
      `BoundaryDomains.Compiler.sharp_field_read]
  requireSteps index `BoundaryDomains.Compiler.strict_recovery
    [`BoundaryDomains.Compiler.field_decode,
      `BoundaryDomains.Compiler.input_at_order,
      `BoundaryDomains.Compiler.Accurate.recovered_rank,
      `BoundaryDomains.Alignment.polar_rank,
      `BoundaryDomains.Compiler.scaled_missing,
      `BoundaryDomains.Compiler.take_field_rank]
  requireSteps index `BoundaryDomains.Compiler.global_order_law
    [`BoundaryDomains.Compiler.exact_control,
      `BoundaryDomains.Compiler.charge_zero,
      `BoundaryDomains.Compiler.global_read_charge,
      `BoundaryDomains.Compiler.global_field_write,
      `BoundaryDomains.Compiler.full_order,
      `BoundaryDomains.Compiler.triangle_third,
      `BoundaryDomains.Reader.AxisMap.port_field]
  requireSteps index `BoundaryDomains.Orbit.finite_witness
    [`BoundaryDomains.Orbit.space_bound,
      `BoundaryDomains.Orbit.compressed_words,
      `BoundaryDomains.Orbit.transfer_poly,
      `BoundaryDomains.Orbit.carry_words,
      `BoundaryDomains.Orbit.extend_unitary]
  requireSteps index `BoundaryDomains.Column.universal
    [`BoundaryDomains.Column.assemble,
      `BoundaryDomains.Column.split,
      `BoundaryDomains.Column.full_stack,
      `BoundaryDomains.Column.block_norm,
      `BoundaryDomains.Column.parts,
      `BoundaryDomains.Program.two_phases,
      `BoundaryDomains.Alignment.align]
  requireSteps index `BoundaryDomains.Coupled.coupled_squares
    [`BoundaryDomains.Coupled.endpoints,
      `BoundaryDomains.Coupled.orders_iff,
      `BoundaryDomains.Coupled.period,
      `BoundaryDomains.exact_period,
      `BoundaryDomains.Coupled.count_contexts,
      `BoundaryDomains.Coupled.draw_agrees,
      `BoundaryDomains.Pauli.generators_exact]
  requireSteps index `BoundaryDomains.Coupled.allowed_orders
    [`BoundaryDomains.Coupled.full_reading,
      `BoundaryDomains.Coupled.extracted,
      `BoundaryDomains.Coupled.square_anti,
      `BoundaryDomains.Coupled.between,
      `BoundaryDomains.Pauli.squared_divisibility,
      `BoundaryDomains.Pauli.repair_subset,
      `BoundaryDomains.Pauli.round_sign,
      `BoundaryDomains.Pauli.divides_rank,
      `BoundaryDomains.Coupled.sufficient_order,
      `BoundaryDomains.Coupled.fits_draw,
      `BoundaryDomains.Pauli.generators_entries]
  requireSteps index `BoundaryDomains.Pauli.exact_signs
    [`BoundaryDomains.Pauli.repair_subset,
      `BoundaryDomains.Pauli.round_sign]
  requireSteps index `BoundaryDomains.Program.shared_cost
    [`BoundaryDomains.Program.shared_lower,
      `BoundaryDomains.Program.shared_rate,
      `BoundaryDomains.Program.oriented_polynomial,
      `BoundaryDomains.Program.rational_sites,
      `BoundaryDomains.Program.translated_cost,
      `BoundaryDomains.Program.strict_division,
      `BoundaryDomains.Program.price_divided_build]
  requireSteps index `BoundaryDomains.Program.shared_lower
    [`BoundaryDomains.Program.negative_rank,
      `BoundaryDomains.Program.one_sided_trace,
      `BoundaryDomains.Rounding.trace_rank,
      `BoundaryDomains.Program.defect_effect]
  requireSteps index `BoundaryDomains.Program.rational_sites
    [`BoundaryDomains.Program.five_sites,
      `BoundaryDomains.Program.rational_defect,
      `BoundaryDomains.rational_path_blocks,
      `BoundaryDomains.Program.remainder_cycle]
  requireSteps index `BoundaryDomains.Program.arithmetic_switch
    [`BoundaryDomains.Program.arithmetic_price,
      `BoundaryDomains.Program.complex_quartic_zero,
      `BoundaryDomains.RankCost.full_quartic,
      `BoundaryDomains.switch_compensation]
  requireSteps index `BoundaryDomains.Program.limit_switch_values
    [`BoundaryDomains.Program.restrict_unitary,
      `BoundaryDomains.Program.intertwine_expr,
      `BoundaryDomains.Program.limited_on,
      `BoundaryDomains.Program.cut_lower,
      `BoundaryDomains.RootTable.unit_lower,
      `BoundaryDomains.RootTable.small_residuals]
  requireSteps index `BoundaryDomains.Phase.grass_tables
    [`BoundaryDomains.Phase.monomial,
      `BoundaryDomains.Phase.frame_fiber,
      `BoundaryDomains.Phase.period_word,
      `BoundaryDomains.Phase.character_at,
      `BoundaryDomains.Phase.transport_scalar,
      `BoundaryDomains.Phase.planes_bound]
  requireSteps index `BoundaryDomains.Phase.composite_phase
    [`BoundaryDomains.Phase.Realizes.tensor,
      `BoundaryDomains.Phase.split_phase,
      `BoundaryDomains.Phase.planes_positive,
      `BoundaryDomains.RootTable.small_scalar,
      `BoundaryDomains.Phase.lines_to_period]
  requireSteps index `BoundaryDomains.Phase.limiting_switch
    [`BoundaryDomains.Program.limit_switch_values,
      `BoundaryDomains.Phase.unit_rate,
      `BoundaryDomains.Program.limited_on,
      `BoundaryDomains.Program.cut_lower,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Phase.period_rate
    [`BoundaryDomains.Phase.theta_room,
      `BoundaryDomains.Phase.counting_bound,
      `BoundaryDomains.Phase.prime_product,
      `BoundaryDomains.Phase.available_prod,
      `BoundaryDomains.Phase.period_product_le,
      `BoundaryDomains.Phase.log_comparison]
  requireSteps index `BoundaryDomains.Phase.unit_program
    [`BoundaryDomains.RootTable.unit_lower,
      `BoundaryDomains.Phase.unit_rate,
      `BoundaryDomains.Phase.available_assignment,
      `BoundaryDomains.Phase.space_size,
      `BoundaryDomains.Phase.theta_room,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Phase.prime_avoidance
    [`BoundaryDomains.Phase.exceptional_unique,
      `BoundaryDomains.Phase.geometric_unit,
      `BoundaryDomains.Phase.adjusted_test,
      `BoundaryDomains.Phase.choose_step,
      `BoundaryDomains.Phase.short_factors,
      `BoundaryDomains.Phase.absent_residue]
  requireSteps index `BoundaryDomains.Phase.all_unit_orders
    [`BoundaryDomains.Phase.prime_avoidance,
      `BoundaryDomains.Phase.grass_tables,
      `BoundaryDomains.Phase.full_by_translation,
      `BoundaryDomains.Phase.available_assignment,
      `BoundaryDomains.Phase.orders_add,
      `BoundaryDomains.Phase.budget_square_rate]
  requireSteps index `BoundaryDomains.Clock.neutral_program
    [`BoundaryDomains.Clock.rotate_unitary,
      `BoundaryDomains.Clock.trajectory,
      `BoundaryDomains.Clock.Trajectory.seven,
      `BoundaryDomains.Clock.Trajectory.exceptional,
      `BoundaryDomains.Clock.no_charge,
      `BoundaryDomains.Clock.spectral_crossing,
      `BoundaryDomains.Clock.least_order,
      `BoundaryDomains.Clock.clock_obstruction,
      `BoundaryDomains.Clock.upper_rate]
  requireSteps index `BoundaryDomains.Clock.Curve.moving_comparison
    [`BoundaryDomains.Clock.Curve.index_barrier,
      `BoundaryDomains.Clock.Curve.limit_projection,
      `BoundaryDomains.Clock.Curve.spectral_factors,
      `BoundaryDomains.Clock.Curve.tangent_error,
      `BoundaryDomains.Clock.Curve.compression_bound,
      `BoundaryDomains.Clock.Curve.upper_moving,
      `BoundaryDomains.Clock.Curve.fast_diff]
  requireSteps index `BoundaryDomains.Clock.Curve.accumulated_advance
    [`BoundaryDomains.Clock.Curve.uniform_discrepancy,
      `BoundaryDomains.Clock.Curve.lead_bounds,
      `BoundaryDomains.Clock.Curve.chord,
      `BoundaryDomains.Clock.Curve.second_payment,
      `BoundaryDomains.Clock.Curve.first_payment]
  requireSteps index `BoundaryDomains.Clock.Curve.valuation_obstruction
    [`BoundaryDomains.Clock.Curve.binary_meet,
      `BoundaryDomains.Clock.Curve.lower_branch,
      `BoundaryDomains.Clock.Curve.upper_branch,
      `BoundaryDomains.Clock.Curve.lower_moving,
      `BoundaryDomains.Clock.Curve.upper_moving,
      `BoundaryDomains.Clock.Curve.accumulated_advance,
      `BoundaryDomains.Clock.block_comparison]
  requireSteps index `BoundaryDomains.Clock.Curve.clock_interpolation
    [`BoundaryDomains.Clock.Curve.phase_unit,
      `BoundaryDomains.Clock.Curve.site_shuffle,
      `BoundaryDomains.Clock.Curve.parity_exchange,
      `BoundaryDomains.Clock.Curve.round_parent,
      `BoundaryDomains.Clock.Curve.ramp_error,
      `BoundaryDomains.Clock.Curve.unscale,
      `BoundaryDomains.Clock.Curve.step_rates]
  requireSteps index `BoundaryDomains.Factor.minimum_mean
    [`BoundaryDomains.Factor.scalar_minimum,
      `BoundaryDomains.Factor.simultaneous_squares,
      `BoundaryDomains.Factor.rational_charpoly,
      `BoundaryDomains.Factor.ratio_all,
      `BoundaryDomains.Factor.spectral_annihilator,
      `BoundaryDomains.Factor.mean_from_four,
      `BoundaryDomains.Factor.finish_average,
      `BoundaryDomains.Alignment.align,
      `BoundaryDomains.Factor.real_average,
      `BoundaryDomains.Factor.complex_average]
  requireSteps index `BoundaryDomains.Compiler.strict_graph
    [`BoundaryDomains.Compiler.original_strict_read,
      `BoundaryDomains.Compiler.original_strict_write,
      `BoundaryDomains.Short.lift_tree,
      `BoundaryDomains.Short.lifted_price,
      `BoundaryDomains.Compiler.field_witness,
      `BoundaryDomains.Factor.field_mean]
  requireSteps index `BoundaryDomains.Compiler.compiled_program
    [`BoundaryDomains.Compiler.compile_complex,
      `BoundaryDomains.Compiler.strict_long,
      `BoundaryDomains.Compiler.sharp_simple]
  requireSteps index `BoundaryDomains.Cubic.cubic_conversion
    [`BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Cubic.port_completion,
      `BoundaryDomains.Cubic.joined_degree,
      `BoundaryDomains.Cubic.join_wide,
      `BoundaryDomains.Cubic.join_connected,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.compose_window,
      `BoundaryDomains.Cubic.window_value,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Cubic.port_completion
    [`BoundaryDomains.Cubic.large_matching,
      `BoundaryDomains.Cubic.Matching.exchange,
      `BoundaryDomains.Cubic.port_cap,
      `BoundaryDomains.Cubic.fill_degree]
  requireSteps index `BoundaryDomains.Cubic.path_expansion
    [`BoundaryDomains.Cubic.thread_wide,
      `BoundaryDomains.Cubic.thread_degree,
      `BoundaryDomains.Cubic.thread_connected,
      `BoundaryDomains.Cubic.thread_return,
      `BoundaryDomains.Cubic.travel_step,
      `BoundaryDomains.Cubic.fan_transfer]
  requireSteps index `BoundaryDomains.Joint.joint_realization
    [`BoundaryDomains.Joint.realize_three,
      `BoundaryDomains.Joint.strict_orders,
      `BoundaryDomains.Joint.log_orders,
      `BoundaryDomains.Joint.fixed_threshold,
      `BoundaryDomains.Joint.two_adic_law,
      `BoundaryDomains.Joint.common_soft,
      `BoundaryDomains.Joint.attained_interval,
      `BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.compose_window,
      `BoundaryDomains.WindowTransfer.strict_eq,
      `BoundaryDomains.Joint.regularize,
      `BoundaryDomains.strict_neutral_loss]
  requireSteps index `BoundaryDomains.Joint.realize_three
    [`BoundaryDomains.Joint.clock_no_full,
      `BoundaryDomains.Joint.component_sum,
      `BoundaryDomains.Joint.lower_sum,
      `BoundaryDomains.Joint.arithmetic_graph,
      `BoundaryDomains.Joint.limiting_graph,
      `BoundaryDomains.Joint.regularize,
      `BoundaryDomains.Joint.clock_component,
      `BoundaryDomains.strict_neutral_loss,
      `BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Joint.clock_component
    [`BoundaryDomains.Clock.Curve.clock_interpolation,
      `BoundaryDomains.Clock.Curve.valuation_obstruction,
      `BoundaryDomains.Clock.clock_lower]
  requireSteps index `BoundaryDomains.Joint.limiting_graph
    [`BoundaryDomains.Joint.phase_cost,
      `BoundaryDomains.Phase.all_unit_orders,
      `BoundaryDomains.Program.shared_cost,
      `BoundaryDomains.Program.limit_switch_price]
  requireSteps index `BoundaryDomains.Joint.profile_law
    [`BoundaryDomains.Joint.window_halved,
      `BoundaryDomains.Reaches.rational_of_real,
      `BoundaryDomains.Joint.lower_profile,
      `BoundaryDomains.all_one]
  requireSteps index `BoundaryDomains.Joint.two_adic_law
    [`BoundaryDomains.period_gcd,
      `BoundaryDomains.Joint.period_upper,
      `BoundaryDomains.Joint.period_lower]
  requireSteps index `BoundaryDomains.Compiler.program_realization
    [`BoundaryDomains.Compiler.strict_long,
      `BoundaryDomains.Compiler.order_divides,
      `BoundaryDomains.Compiler.compile_complex]
  requireSteps index `BoundaryDomains.Compiler.order_divides
    [`BoundaryDomains.Compiler.full_data,
      `BoundaryDomains.Compiler.sharp_remainder,
      `BoundaryDomains.amplify_rank,
      `BoundaryDomains.Compiler.data_rank]
  requireSteps index `BoundaryDomains.Joint.neutral_slack
    [`BoundaryDomains.Joint.choose_loss,
      `BoundaryDomains.two_tolerance,
      `BoundaryDomains.Joint.regularize,
      `BoundaryDomains.Joint.clock_component,
      `BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.path_expansion]
  requireSteps index `BoundaryDomains.Tracial.fixed_source
    [`BoundaryDomains.Tracial.equations_iff,
      `BoundaryDomains.Tracial.center,
      `BoundaryDomains.Tracial.projection_trace,
      `BoundaryDomains.Tracial.complete_ball,
      `BoundaryDomains.Tracial.unit_lift,
      `BoundaryDomains.Tracial.diagonal_sampling,
      `BoundaryDomains.Tracial.unit_closed]
  requireSteps index `BoundaryDomains.RankRing.support_comparison
    [`BoundaryDomains.RankRing.rank_from_cuts,
      `BoundaryDomains.RankRing.rank_of_witness,
      `BoundaryDomains.RankRing.rk_gram,
      `BoundaryDomains.RankRing.rk_mul_right,
      `BoundaryDomains.RankRing.rk_copies,
      `BoundaryDomains.RankRing.rk_one,
      `BoundaryDomains.RankRing.count_invariant,
      `BoundaryDomains.RankRing.entry_rank,
      `BoundaryDomains.RankRing.multiple_squeeze,
      `BoundaryDomains.RankRing.normalSupportCuts,
      `BoundaryDomains.RankRing.factorComparison,
      `BoundaryDomains.Tracial.FiniteFactor.compare_projections,
      `BoundaryDomains.Tracial.FiniteFactor.gram_cuts]
  requireSteps index `BoundaryDomains.RankRing.star_injective
    [`BoundaryDomains.RankRing.rank_from_cuts,
      `BoundaryDomains.RankRing.matrix_faithful,
      `BoundaryDomains.RankRing.normalSupportCuts,
      `BoundaryDomains.RankRing.factorComparison,
      `BoundaryDomains.Tracial.FiniteFactor.compare_projections,
      `BoundaryDomains.Tracial.FiniteFactor.gram_cuts]
  requireSteps index `BoundaryDomains.RankRing.interval_gate
    [`BoundaryDomains.RankRing.drop_bound,
      `BoundaryDomains.RankRing.one_space,
      `BoundaryDomains.RankRing.witness_cost,
      `BoundaryDomains.RankRing.entry_rank,
      `BoundaryDomains.RankRing.rank_repeated,
      `BoundaryDomains.RankRing.zone_rank]
  requireSteps index `BoundaryDomains.RankRing.oriented_obstruction
    [`BoundaryDomains.Plateau.orientation_count,
      `BoundaryDomains.Plateau.orientation_optimum,
      `BoundaryDomains.RankRing.finite_obstruction,
      `BoundaryDomains.RankRing.compressed_cost]
  requireSteps index `BoundaryDomains.RankRing.finite_obstruction
    [`BoundaryDomains.RankRing.reserved_lift,
      `BoundaryDomains.RankRing.slot_witness,
      `BoundaryDomains.RankRing.gate_model,
      `BoundaryDomains.RankRing.price_bound,
      `BoundaryDomains.RankRing.gate_numerator,
      `BoundaryDomains.RankRing.compressed_cost,
      `BoundaryDomains.RankRing.lower_comparison,
      `BoundaryDomains.Short.realize_midpoint,
      `BoundaryDomains.strict_rank_penalty]
  requireSteps index `BoundaryDomains.RankRing.universal_transfer
    [`BoundaryDomains.RankRing.five_equivalent,
      `BoundaryDomains.RankRing.models_fail,
      `BoundaryDomains.RankRing.graphs_fail,
      `BoundaryDomains.RankRing.source_fails,
      `BoundaryDomains.RankRing.separable_fails,
      `BoundaryDomains.RankRing.all_fail,
      `BoundaryDomains.RootTable.three_values,
      `BoundaryDomains.RootTable.first_best,
      `BoundaryDomains.RootTable.small_residuals,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RankRing.five_equivalent
    [`BoundaryDomains.RankRing.graph_transfer,
      `BoundaryDomains.RankRing.transfer_graphs,
      `BoundaryDomains.RankRing.list_from_gap,
      `BoundaryDomains.RankRing.price_bound,
      `BoundaryDomains.RankRing.separable_transfer,
      `BoundaryDomains.RankRing.source_transfer,
      `BoundaryDomains.RankRing.full_diagram,
      `BoundaryDomains.RankRing.coordinate_model,
      `BoundaryDomains.RankRing.generated_map,
      `BoundaryDomains.RankRing.quotient_model,
      `BoundaryDomains.RankRing.unit_lift,
      `BoundaryDomains.Gauge.polar_factors,
      `BoundaryDomains.Compiler.compiled_endpoints,
      `BoundaryDomains.Tracial.generated_factor,
      `BoundaryDomains.Tracial.flag_seed,
      `BoundaryDomains.Tracial.factor_subset,
      `BoundaryDomains.Tracial.transfer_center,
      `BoundaryDomains.Tracial.transfer_ball]
  requireSteps index `BoundaryDomains.Minimum.minimum_graph
    [`BoundaryDomains.Minimum.same_writer,
      `BoundaryDomains.Minimum.rent_cases,
      `BoundaryDomains.Minimum.shifted_writer,
      `BoundaryDomains.Minimum.meet_order,
      `BoundaryDomains.Minimum.meet_limit,
      `BoundaryDomains.Minimum.reserve_bound,
      `BoundaryDomains.Minimum.matched_slots,
      `BoundaryDomains.Minimum.both_bills,
      `BoundaryDomains.Minimum.hermitian_cut,
      `BoundaryDomains.Minimum.collapse_table,
      `BoundaryDomains.Minimum.allocate_range,
      `BoundaryDomains.Minimum.allocate,
      `BoundaryDomains.Minimum.unitary_pair,
      `BoundaryDomains.Compiler.compile_complex,
      `BoundaryDomains.Compiler.sharp_price]
  requireSteps index `BoundaryDomains.Minimum.truncate_graph
    [`BoundaryDomains.Minimum.minimum_graph,
      `BoundaryDomains.Clip.rational_shift,
      `BoundaryDomains.Correction.rational_correction,
      `BoundaryDomains.Minimum.extra_endpoints]
  requireSteps index `BoundaryDomains.Free.Frame.Valid.read
    [`BoundaryDomains.Free.Frame.Valid.average,
      `BoundaryDomains.Free.Panel.repair,
      `BoundaryDomains.Free.Panel.anti,
      `BoundaryDomains.Free.Panel.comm,
      `BoundaryDomains.Free.Scale.polar,
      `BoundaryDomains.Free.Scale.equalize]
  requireSteps index `BoundaryDomains.Free.Frame.write
    [`BoundaryDomains.Free.build_panel,
      `BoundaryDomains.Reader.realize,
      `BoundaryDomains.Free.Four.product]
  requireSteps index `BoundaryDomains.Free.factor_model
    [`BoundaryDomains.Free.single_cuts,
      `BoundaryDomains.Free.single_compare,
      `BoundaryDomains.Free.CutAt.same_trace,
      `BoundaryDomains.Free.slice_le,
      `BoundaryDomains.Tracial.FiniteFactor.traces,
      `BoundaryDomains.RankRing.normalSupportCuts,
      `BoundaryDomains.RankRing.factorComparison,
      `BoundaryDomains.Tracial.FiniteFactor.compare_projections,
      `BoundaryDomains.Tracial.FiniteFactor.gram_cuts]
  requireSteps index `BoundaryDomains.Free.matrix_repair
    [`BoundaryDomains.Free.matrix_model,
      `BoundaryDomains.Free.matrix_axis,
      `BoundaryDomains.Free.Layout.Valid.repair,
      `BoundaryDomains.Free.Layout.Valid.iterate,
      `BoundaryDomains.Free.Layout.Near.sign,
      `BoundaryDomains.Free.Layout.Near.restrict,
      `BoundaryDomains.Free.Tree.charge,
      `BoundaryDomains.Free.Tree.full_rank,
      `BoundaryDomains.Free.Frame.Valid.read,
      `BoundaryDomains.Free.Frame.write,
      `BoundaryDomains.Free.Frame.private_at]
  requireSteps index `BoundaryDomains.Free.factor_repair
    [`BoundaryDomains.Free.factor_model,
      `BoundaryDomains.Free.factor_axis,
      `BoundaryDomains.Free.Layout.Valid.repair,
      `BoundaryDomains.Free.Layout.materialize,
      `BoundaryDomains.Free.Layout.Near.next,
      `BoundaryDomains.Free.Scale.image_distance,
      `BoundaryDomains.Free.Scale.extend,
      `BoundaryDomains.Free.Scale.polar,
      `BoundaryDomains.RankRing.normalSupportCuts,
      `BoundaryDomains.RankRing.factorComparison,
      `BoundaryDomains.Tracial.FiniteFactor.compare_projections,
      `BoundaryDomains.Tracial.FiniteFactor.gram_cuts]
  requireSteps index `BoundaryDomains.Free.terminal_formula
    [`BoundaryDomains.Free.Terminals.unweighted,
      `BoundaryDomains.Free.terminal_order,
      `BoundaryDomains.Free.terminal_limit,
      `BoundaryDomains.Free.product_maximum,
      `BoundaryDomains.Free.Terminals.ideal_value,
      `BoundaryDomains.Free.Terminals.from_copies,
      `BoundaryDomains.Free.Terminals.to_copies,
      `BoundaryDomains.Free.Layout.Valid.repair,
      `BoundaryDomains.Free.Terminals.trim,
      `BoundaryDomains.Free.Terminals.payment,
      `BoundaryDomains.Free.Scale.select,
      `BoundaryDomains.Free.matrix_maximum,
      `BoundaryDomains.Tracial.fixed_factor,
      `BoundaryDomains.Free.factor_model,
      `BoundaryDomains.RankRing.normalSupportCuts,
      `BoundaryDomains.RankRing.factorComparison,
      `BoundaryDomains.Tracial.FiniteFactor.compare_projections,
      `BoundaryDomains.Tracial.FiniteFactor.gram_cuts]
  requireSteps index `BoundaryDomains.Free.product_maximum
    [`BoundaryDomains.Free.packed_upper,
      `BoundaryDomains.Free.packed_witness,
      `BoundaryDomains.Free.lifted_error,
      `BoundaryDomains.Free.slowly_maximizing,
      `BoundaryDomains.optimum_tendsto,
      `BoundaryDomains.Tracial.projection_lift,
      `BoundaryDomains.beta_le_window]
  requireSteps index `BoundaryDomains.Rates.two_rates
    [`BoundaryDomains.Rates.power_graph,
      `BoundaryDomains.Rates.joint_law,
      `BoundaryDomains.Rates.strict_levels,
      `BoundaryDomains.Rates.strict_cost,
      `BoundaryDomains.Rates.graph_endpoints,
      `BoundaryDomains.Rates.graph_missing,
      `BoundaryDomains.Rates.graph_orders,
      `BoundaryDomains.Rates.clock_floor,
      `BoundaryDomains.Rates.clock_ceiling,
      `BoundaryDomains.Rates.ladder_price,
      `BoundaryDomains.Rates.ladder_descent,
      `BoundaryDomains.Rates.Steps.fast,
      `BoundaryDomains.Rates.Steps.linear,
      `BoundaryDomains.Rates.signal_enough,
      `BoundaryDomains.Rates.depth_power,
      `BoundaryDomains.Rates.fraction,
      `BoundaryDomains.Rates.gauge_limit,
      `BoundaryDomains.Rates.emit_rows,
      `BoundaryDomains.Rates.close_bounds,
      `BoundaryDomains.Rates.level_parent,
      `BoundaryDomains.Rates.realize_row,
      `BoundaryDomains.Compiler.program_realization,
      `BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.two_tolerance,
      `BoundaryDomains.WindowTransfer.minimum,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.compose_window,
      `BoundaryDomains.WindowTransfer.soft_eq]
  requireSteps index `BoundaryDomains.Payment.reward
    [`BoundaryDomains.Payment.hard_bound,
      `BoundaryDomains.Payment.hard_payment,
      `BoundaryDomains.Payment.Game.rejected,
      `BoundaryDomains.Payment.Closed.trim_one,
      `BoundaryDomains.Payment.Closed.at_one,
      `BoundaryDomains.Payment.shift_cap,
      `BoundaryDomains.Payment.carry_family,
      `BoundaryDomains.Payment.perfect_orders,
      `BoundaryDomains.Payment.Perfect.multiple,
      `BoundaryDomains.Payment.perfect_slot,
      `BoundaryDomains.Payment.canonical,
      `BoundaryDomains.Payment.no_reward,
      `BoundaryDomains.Payment.no_shift,
      `BoundaryDomains.Payment.read_cell]
  requireSteps index `BoundaryDomains.Payment.rational_reward
    [`BoundaryDomains.Payment.soft_register_bound,
      `BoundaryDomains.Payment.soft_bound,
      `BoundaryDomains.Payment.Game.soft_rejected,
      `BoundaryDomains.Payment.pair_losses,
      `BoundaryDomains.Payment.overlap_charge,
      `BoundaryDomains.Payment.Game.size_error,
      `BoundaryDomains.Payment.rational_payment,
      `BoundaryDomains.Payment.rational_answers,
      `BoundaryDomains.Payment.family_limit,
      `BoundaryDomains.Payment.avoid_proj,
      `BoundaryDomains.Payment.measurement_limit,
      `BoundaryDomains.Payment.Perfect.doubled,
      `BoundaryDomains.Payment.certified,
      `BoundaryDomains.Payment.checked_slots,
      `BoundaryDomains.Payment.combine_slots,
      `BoundaryDomains.Payment.gram_pair,
      `BoundaryDomains.Factor.full_form,
      `BoundaryDomains.Alignment.align,
      `BoundaryDomains.Payment.no_soft_reward]
  requireSteps index `BoundaryDomains.Payment.raw_payment
    [`BoundaryDomains.Payment.finite_corner,
      `BoundaryDomains.Payment.strict_payment,
      `BoundaryDomains.Payment.matrix_corner,
      `BoundaryDomains.Payment.corner_table,
      `BoundaryDomains.Factor.common_amplification,
      `BoundaryDomains.Payment.corner_payment,
      `BoundaryDomains.Payment.trim_table,
      `BoundaryDomains.Payment.entry_subring,
      `BoundaryDomains.Payment.support_entries,
      `BoundaryDomains.Payment.shift_cap]
  requireSteps index `BoundaryDomains.Payment.support_payment
    [`BoundaryDomains.Payment.product_corner,
      `BoundaryDomains.Payment.soft_corner,
      `BoundaryDomains.Payment.soft_many,
      `BoundaryDomains.Payment.squeeze_join,
      `BoundaryDomains.Payment.corner_join,
      `BoundaryDomains.soft_join,
      `BoundaryDomains.Free.product_maximum,
      `BoundaryDomains.Free.packed_upper,
      `BoundaryDomains.Free.factor_model,
      `BoundaryDomains.Tracial.fixed_factor,
      `BoundaryDomains.Payment.corner_payment,
      `BoundaryDomains.Payment.extend_account,
      `BoundaryDomains.Payment.extend_post,
      `BoundaryDomains.RankRing.normalSupportCuts,
      `BoundaryDomains.RankRing.factorComparison,
      `BoundaryDomains.Tracial.FiniteFactor.compare_projections,
      `BoundaryDomains.Tracial.FiniteFactor.gram_cuts]
  requireSteps index `BoundaryDomains.Controller.Law.clock_bound
    [`BoundaryDomains.Controller.limit_charge,
      `BoundaryDomains.Controller.telescope,
      `BoundaryDomains.Controller.Law.clock_step,
      `BoundaryDomains.Controller.Law.energy_step,
      `BoundaryDomains.Controller.Law.no_fixed,
      `BoundaryDomains.Controller.Law.tail_commute,
      `BoundaryDomains.Controller.Law.left_mix,
      `BoundaryDomains.Controller.Metric.middle,
      `BoundaryDomains.Controller.Metric.compare,
      `BoundaryDomains.Controller.Metric.missing]
  requireSteps index `BoundaryDomains.Controller.program_lower
    [`BoundaryDomains.Controller.Metric.paired,
      `BoundaryDomains.Controller.Tested.law,
      `BoundaryDomains.Controller.Tested.snapshot,
      `BoundaryDomains.Controller.Law.read_tree,
      `BoundaryDomains.Controller.Law.clock_bound,
      `BoundaryDomains.Controller.Metric.ledger_bound,
      `BoundaryDomains.Controller.cost_sum]
  requireSteps index `BoundaryDomains.Controller.strict_lower
    [`BoundaryDomains.Controller.program_lower,
      `BoundaryDomains.Controller.strict_charges,
      `BoundaryDomains.Controller.matrix_metric,
      `BoundaryDomains.Controller.trajectory_field]
  requireSteps index `BoundaryDomains.Controller.soft_lower
    [`BoundaryDomains.Controller.program_lower,
      `BoundaryDomains.Controller.limit_charges,
      `BoundaryDomains.Controller.factor_metric,
      `BoundaryDomains.Tracial.support_formula,
      `BoundaryDomains.Tracial.fixed_factor,
      `BoundaryDomains.Free.factor_model]
  requireSteps index `BoundaryDomains.Controller.program_upper
    [`BoundaryDomains.Controller.upper_with_mean,
      `BoundaryDomains.Factor.field_mean,
      `BoundaryDomains.Controller.Window.price,
      `BoundaryDomains.Controller.Window.total_cost,
      `BoundaryDomains.Controller.Window.each_cost,
      `BoundaryDomains.Controller.failed_clock,
      `BoundaryDomains.Controller.tail_levels,
      `BoundaryDomains.Controller.stack_pay,
      `BoundaryDomains.Controller.clear_prefix,
      `BoundaryDomains.Controller.carry_step,
      `BoundaryDomains.Controller.carry_shift,
      `BoundaryDomains.Controller.drop_proj,
      `BoundaryDomains.Controller.Receipt.cost,
      `BoundaryDomains.Controller.prefix_trace,
      `BoundaryDomains.Controller.execute_boxes,
      `BoundaryDomains.Controller.realize_boxes]
  requireSteps index `BoundaryDomains.Controller.halting_contests
    [`BoundaryDomains.Controller.contestData,
      `BoundaryDomains.Controller.owner_run,
      `BoundaryDomains.Controller.cross_run,
      `BoundaryDomains.Controller.listed_cross,
      `BoundaryDomains.Effective.PrintedGames.rejection,
      `BoundaryDomains.Controller.contest_decides,
      `BoundaryDomains.Controller.expanded_sound,
      `BoundaryDomains.Controller.expanded_perfect,
      `BoundaryDomains.Saturation.Arena.perfect_rows,
      `BoundaryDomains.Saturation.Arena.partial_loss]
  requireSteps index `BoundaryDomains.Controller.expanded_sound
    [`BoundaryDomains.Controller.query_sums,
      `BoundaryDomains.Controller.cross_sum,
      `BoundaryDomains.Controller.cross_rejection,
      `BoundaryDomains.Controller.partial_corner_bound,
      `BoundaryDomains.Controller.support_traces,
      `BoundaryDomains.Controller.support_ranks,
      `BoundaryDomains.Controller.support_rows,
      `BoundaryDomains.Controller.partial_entry_orthogonal,
      `BoundaryDomains.corner_projection,
      `BoundaryDomains.corner_identity,
      `BoundaryDomains.Saturation.Arena.partial_loss,
      `BoundaryDomains.Effective.separate.zero]
  requireSteps index `BoundaryDomains.Controller.expanded_perfect
    [`BoundaryDomains.Controller.perfect_row_entries,
      `BoundaryDomains.Controller.question_sum,
      `BoundaryDomains.Controller.inside_question,
      `BoundaryDomains.Controller.cross_test,
      `BoundaryDomains.Saturation.Arena.perfect_rows,
      `BoundaryDomains.Saturation.compress_reject]
  requireSteps index `BoundaryDomains.Controller.ContestData.owner_test
    [`BoundaryDomains.Controller.owner_membership]
  requireSteps index `BoundaryDomains.Joint.complementary_program
    [`BoundaryDomains.Joint.limiting_layer,
      `BoundaryDomains.Program.limit_switch_best,
      `BoundaryDomains.Joint.quartic_layer,
      `BoundaryDomains.Joint.four_rational_order,
      `BoundaryDomains.RankCost.full_quartic,
      `BoundaryDomains.Joint.four_complex_order,
      `BoundaryDomains.Program.complex_quartic_zero,
      `BoundaryDomains.Compiler.program_realization,
      `BoundaryDomains.Joint.CostLayer.hit,
      `BoundaryDomains.Joint.complementary_branch,
      `BoundaryDomains.Joint.independent_branch,
      `BoundaryDomains.Joint.field_join_score,
      `BoundaryDomains.Joint.field_support_bound,
      `BoundaryDomains.Joint.field_restriction,
      `BoundaryDomains.Compiler.basis_at_rank,
      `BoundaryDomains.corner_projection,
      `BoundaryDomains.strict_join,
      `BoundaryDomains.soft_join,
      `BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Joint.independent_programs
    [`BoundaryDomains.Joint.two_cost_layers,
      `BoundaryDomains.Joint.arithmetic_layer,
      `BoundaryDomains.Program.arithmetic_switch,
      `BoundaryDomains.Joint.limiting_layer,
      `BoundaryDomains.Program.limit_switch_best,
      `BoundaryDomains.Joint.arithmetic_orders,
      `BoundaryDomains.Joint.limiting_orders,
      `BoundaryDomains.Compiler.program_realization,
      `BoundaryDomains.Joint.CostLayer.add,
      `BoundaryDomains.Joint.CostLayer.lower,
      `BoundaryDomains.Joint.CostLayer.cubic,
      `BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Joint.clock_no_full,
      `BoundaryDomains.strict_neutral_loss,
      `BoundaryDomains.Joint.CostLayer.interval,
      `BoundaryDomains.Joint.profile_law,
      `BoundaryDomains.Joint.log_orders,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Joint.field_join_score
    [`BoundaryDomains.Joint.field_restriction,
      `BoundaryDomains.Compiler.basis_at_rank,
      `BoundaryDomains.Factor.amplified_basis,
      `BoundaryDomains.corner_identity,
      `BoundaryDomains.amplify_rank]
  requireSteps index `BoundaryDomains.Joint.CostLayer.interval
    [`BoundaryDomains.Joint.attainable,
      `BoundaryDomains.envelope_to_complex]
  requireSteps index `BoundaryDomains.Effective.series_evaluation
    [`BoundaryDomains.Effective.series_strict,
      `BoundaryDomains.Effective.series_soft,
      `BoundaryDomains.Effective.from_left,
      `BoundaryDomains.Effective.from_right,
      `BoundaryDomains.Effective.read_weighted,
      `BoundaryDomains.Effective.read_one,
      `BoundaryDomains.Effective.omitted_list,
      `BoundaryDomains.Effective.list_tsum,
      `BoundaryDomains.Effective.prefix_certificates,
      `BoundaryDomains.Effective.word_exists,
      `BoundaryDomains.Effective.uniform_graphs,
      `BoundaryDomains.Effective.locate_graph,
      `BoundaryDomains.Effective.total_mass,
      `BoundaryDomains.Effective.series_unused,
      `BoundaryDomains.Effective.MIPHalting.numeric,
      `BoundaryDomains.Effective.measures_jump,
      `BoundaryDomains.Effective.strict_lower,
      `BoundaryDomains.Effective.soft_upper,
      `BoundaryDomains.FiniteTest.query_decidable,
      `BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.RealInput.parts_prim,
      `BoundaryDomains.Effective.PrintedGames.uniform]
  requireSteps index `BoundaryDomains.Effective.series_collapse
    [`BoundaryDomains.Effective.series_soft,
      `BoundaryDomains.Effective.from_right,
      `BoundaryDomains.Effective.series_unused,
      `BoundaryDomains.Effective.total_mass,
      `BoundaryDomains.Effective.exact_criteria,
      `BoundaryDomains.Effective.soft_jump_levels,
      `BoundaryDomains.Effective.post_two,
      `BoundaryDomains.Effective.piTwo_of_complement,
      `BoundaryDomains.Effective.Run.stages,
      `BoundaryDomains.Effective.recursive_stages,
      `BoundaryDomains.Effective.equality_hardness,
      `BoundaryDomains.Effective.perfect_hardness,
      `BoundaryDomains.Effective.MNYCompression.saturation,
      `BoundaryDomains.FiniteTest.query_decidable,
      `BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.RealInput.parts_prim,
      `BoundaryDomains.Effective.PrintedGames.uniform,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.read_one
    [`BoundaryDomains.Effective.measure_cuts,
      `BoundaryDomains.Effective.omitted_list,
      `BoundaryDomains.Effective.list_tsum,
      `BoundaryDomains.Effective.finite_certificate_search,
      `BoundaryDomains.Effective.prefix_certificates,
      `BoundaryDomains.Effective.lower_array,
      `BoundaryDomains.Effective.word_exists]
  requireSteps index `BoundaryDomains.Effective.from_right
    [`BoundaryDomains.Effective.series_unused,
      `BoundaryDomains.Effective.lower_unused,
      `BoundaryDomains.Effective.from_left,
      `BoundaryDomains.Effective.total_mass,
      `BoundaryDomains.Effective.read_one,
      `BoundaryDomains.Effective.uniform_graphs]
  requireSteps index `BoundaryDomains.Counter.of_computable
    [`BoundaryDomains.Counter.full_code,
      `BoundaryDomains.Counter.first_time,
      `BoundaryDomains.Counter.of_primrec,
      `BoundaryDomains.Counter.search_time,
      `BoundaryDomains.Counter.returning]
  requireSteps index `BoundaryDomains.Counter.word_printer
    [`BoundaryDomains.Counter.stream,
      `BoundaryDomains.Counter.of_computable,
      `BoundaryDomains.Counter.measure_steps,
      `BoundaryDomains.Counter.Stream.typed,
      `BoundaryDomains.Counter.date_separation,
      `BoundaryDomains.Counter.Stream.tape,
      `BoundaryDomains.Counter.Journey.simulate,
      `BoundaryDomains.Counter.Exec.through]
  requireSteps index `BoundaryDomains.Counter.contest_printer
    [`BoundaryDomains.Counter.word_printer,
      `BoundaryDomains.Counter.contest_computable,
      `BoundaryDomains.Counter.slot_check,
      `BoundaryDomains.Counter.encodes_contest,
      `BoundaryDomains.Counter.Typed.computable,
      `BoundaryDomains.Counter.Typed.spelling]
  requireSteps index `BoundaryDomains.Counter.graph_printer
    [`BoundaryDomains.Counter.word_printer,
      `BoundaryDomains.Counter.graph_computable,
      `BoundaryDomains.Counter.graph_spelling,
      `BoundaryDomains.Counter.Typed.computable]
  requireSteps index `BoundaryDomains.Controller.common_cost
    [`BoundaryDomains.Controller.GamePrint.finite,
      `BoundaryDomains.Controller.GamePrint.supply,
      `BoundaryDomains.Controller.printed_exact,
      `BoundaryDomains.Controller.matrix_run,
      `BoundaryDomains.Controller.printed_upper,
      `BoundaryDomains.Controller.strict_lower,
      `BoundaryDomains.Controller.program_upper,
      `BoundaryDomains.Controller.repair_subring]
  requireSteps index `BoundaryDomains.Controller.one_graph
    [`BoundaryDomains.Controller.graph_exact,
      `BoundaryDomains.Controller.graph_limit,
      `BoundaryDomains.Controller.GraphPrint.finite,
      `BoundaryDomains.Controller.GraphPrint.product,
      `BoundaryDomains.Controller.GraphPrint.strict_supply,
      `BoundaryDomains.Controller.GraphPrint.soft_supply,
      `BoundaryDomains.Controller.matrix_run,
      `BoundaryDomains.Controller.factor_run,
      `BoundaryDomains.Controller.printed_upper,
      `BoundaryDomains.Controller.weight_tail,
      `BoundaryDomains.Controller.series_eq,
      `BoundaryDomains.Controller.cubic_prices,
      `BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Controller.repairs_top,
      `BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.path_expansion]
  requireSteps index `BoundaryDomains.Controller.universal_series
    [`BoundaryDomains.Counter.graph_printer,
      `BoundaryDomains.Controller.one_graph,
      `BoundaryDomains.Controller.relabel_cubic,
      `BoundaryDomains.Controller.GraphPrint.finite,
      `BoundaryDomains.Controller.GraphPrint.product,
      `BoundaryDomains.Controller.GraphPrint.soft_supply,
      `BoundaryDomains.Controller.GraphPrint.strict_supply,
      `BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Controller.repairs_top,
      `BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Controller.graph_exact,
      `BoundaryDomains.Controller.graph_limit,
      `BoundaryDomains.RankRing.normalSupportCuts,
      `BoundaryDomains.RankRing.factorComparison,
      `BoundaryDomains.Tracial.FiniteFactor.compare_projections,
      `BoundaryDomains.Tracial.FiniteFactor.gram_cuts]
  requireSteps index `BoundaryDomains.Discount.Tracks.liouville
    [`BoundaryDomains.Discount.translated_prefix,
      `BoundaryDomains.Discount.Tracks.strict_tail,
      `BoundaryDomains.Discount.Weights.limit_lt,
      `BoundaryDomains.Discount.Weights.combined_le]
  requireSteps index `BoundaryDomains.Discount.price_selection
    [`BoundaryDomains.Discount.paid_list,
      `BoundaryDomains.Discount.prescribed,
      `BoundaryDomains.Controller.halting_contests,
      `BoundaryDomains.Counter.contest_printer,
      `BoundaryDomains.Discount.payment_tracks,
      `BoundaryDomains.Discount.Tracks.liouville,
      `BoundaryDomains.Discount.Tracks.upper,
      `BoundaryDomains.Discount.Tracks.interlaced,
      `BoundaryDomains.Controller.common_cost,
      `BoundaryDomains.Controller.GamePrint.finite,
      `BoundaryDomains.Controller.GamePrint.supply,
      `BoundaryDomains.Controller.repair_subring]
  requireSteps index `BoundaryDomains.Discount.complementary_gaps
    [`BoundaryDomains.Discount.price_selection,
      `BoundaryDomains.Joint.complementary_program,
      `BoundaryDomains.Discount.reflected_liouville,
      `BoundaryDomains.Controller.GamePrint.finite,
      `BoundaryDomains.Controller.GamePrint.supply,
      `BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair,
      `BoundaryDomains.Controller.printed_exact]
  requireSteps index `BoundaryDomains.Discount.halting_degree
    [`BoundaryDomains.Discount.complementary_gaps,
      `BoundaryDomains.Effective.halting_list,
      `BoundaryDomains.Controller.GamePrint.finite,
      `BoundaryDomains.Controller.GamePrint.supply,
      `BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Discount.independent_degrees
    [`BoundaryDomains.Discount.price_selection,
      `BoundaryDomains.Joint.independent_programs,
      `BoundaryDomains.Discount.Tracks.liouville,
      `BoundaryDomains.Controller.GamePrint.finite,
      `BoundaryDomains.Controller.GamePrint.supply,
      `BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Discount.universal_reading
    [`BoundaryDomains.Controller.universal_series,
      `BoundaryDomains.Effective.positiveList_run,
      `BoundaryDomains.Effective.positiveList_complete,
      `BoundaryDomains.Effective.series_evaluation,
      `BoundaryDomains.Effective.series_collapse,
      `BoundaryDomains.Controller.GraphPrint.finite,
      `BoundaryDomains.Controller.GraphPrint.product,
      `BoundaryDomains.Controller.GraphPrint.soft_supply,
      `BoundaryDomains.Controller.GraphPrint.strict_supply,
      `BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Controller.repairs_top,
      `BoundaryDomains.RankRing.normalSupportCuts,
      `BoundaryDomains.RankRing.factorComparison,
      `BoundaryDomains.Tracial.FiniteFactor.compare_projections,
      `BoundaryDomains.Tracial.FiniteFactor.gram_cuts]
  requireSteps index `BoundaryDomains.Compiler.SharpCode.output_iso
    [`BoundaryDomains.Compiler.SharpCode.output_adj,
      `BoundaryDomains.Compiler.SharpCode.ordered_iff,
      `BoundaryDomains.Compiler.SharpCode.directed_iff,
      `BoundaryDomains.Compiler.SharpCode.named_iff,
      `BoundaryDomains.Compiler.SharpCode.tests_eq,
      `BoundaryDomains.Compiler.SharpCode.inside_eq,
      `BoundaryDomains.Compiler.SharpCode.rail_edge,
      `BoundaryDomains.Compiler.SharpCode.blocked_eq,
      `BoundaryDomains.Compiler.sharp_no_loop]
  requireSteps index `BoundaryDomains.Compiler.SharpCode.output_optimum
    [`BoundaryDomains.Compiler.SharpCode.output_scores,
      `BoundaryDomains.Compiler.SharpCode.output_adj,
      `BoundaryDomains.Effective.iso_equal,
      `BoundaryDomains.Compiler.undirected_fits]
  requireSteps index `BoundaryDomains.Compiler.SharpCode.budget_eq
    [`BoundaryDomains.Compiler.SharpCode.stamps_eq,
      `BoundaryDomains.Compiler.SharpCode.stampIndex,
      `BoundaryDomains.Compiler.orderedIndex]
  requireSteps index `BoundaryDomains.CodeGraph.Diagram.cubic_spec
    [`BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.path_bounds,
      `BoundaryDomains.CodeGraph.seal_spec,
      `BoundaryDomains.CodeGraph.fullPairs_port,
      `BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.CodeGraph.socket_count,
      `BoundaryDomains.CodeGraph.iso_window,
      `BoundaryDomains.CodeGraph.iso_reaches,
      `BoundaryDomains.Effective.iso_scores,
      `BoundaryDomains.Cubic.window_value,
      `BoundaryDomains.Cubic.compose_window,
      `BoundaryDomains.Cubic.join_connected,
      `BoundaryDomains.Cubic.joined_degree,
      `BoundaryDomains.Cubic.join_wide,
      `BoundaryDomains.Cubic.cubic_girth]
  requireSteps index `BoundaryDomains.CodeGraph.fullPairs_spec
    [`BoundaryDomains.CodeGraph.pairsAfter_spec,
      `BoundaryDomains.CodeGraph.nextPairs_spec,
      `BoundaryDomains.CodeGraph.first_far,
      `BoundaryDomains.CodeGraph.first_unused,
      `BoundaryDomains.CodeGraph.firstFin_spec,
      `BoundaryDomains.CodeGraph.mem_shortWalks,
      `BoundaryDomains.CodeGraph.mem_contacts,
      `BoundaryDomains.CodeGraph.mem_ringNeighbors,
      `BoundaryDomains.CodeGraph.extendAt_spec,
      `BoundaryDomains.CodeGraph.exchange_at,
      `BoundaryDomains.Cubic.switch_distance,
      `BoundaryDomains.Cubic.Matching.insert,
      `BoundaryDomains.Cubic.far_point]
  requireSteps index `BoundaryDomains.CodeGraph.paths_spec
    [`BoundaryDomains.CodeGraph.path_bounds,
      `BoundaryDomains.Cubic.thread_degree,
      `BoundaryDomains.Cubic.thread_wide,
      `BoundaryDomains.Cubic.thread_connected,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.CodeGraph.Diagram.layers_spec
    [`BoundaryDomains.CodeGraph.Diagram.layer_bounds,
      `BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.CodeGraph.triple_transfer,
      `BoundaryDomains.CodeGraph.iso_reaches,
      `BoundaryDomains.Joint.clock_component,
      `BoundaryDomains.Joint.CostLayer.add,
      `BoundaryDomains.Joint.CostLayer.lower,
      `BoundaryDomains.Joint.CostLayer.shift,
      `BoundaryDomains.Joint.lower_shift,
      `BoundaryDomains.Joint.clock_no_full,
      `BoundaryDomains.strict_neutral_loss,
      `BoundaryDomains.Joint.CostLayer.all_soft,
      `BoundaryDomains.Joint.CostLayer.interval,
      `BoundaryDomains.Joint.profile_law,
      `BoundaryDomains.Joint.log_orders,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec]
  requireSteps index `BoundaryDomains.Counter.timestamp_eq
    [`BoundaryDomains.Counter.nextDate_start,
      `BoundaryDomains.Controller.start_le]
  requireSteps index `BoundaryDomains.Counter.timestamp_run
    [`BoundaryDomains.Counter.nextDate_run,
      `BoundaryDomains.Counter.end_computable,
      `BoundaryDomains.Effective.Computes.first,
      `BoundaryDomains.Effective.Run.loop]
  requireSteps index `BoundaryDomains.Effective.weighted_gaps
    [`BoundaryDomains.Effective.weighted_u,
      `BoundaryDomains.Effective.weighted_v,
      `BoundaryDomains.Effective.weighted_v_zero,
      `BoundaryDomains.Effective.payment_difference,
      `BoundaryDomains.Effective.rational_range,
      `BoundaryDomains.Effective.strict_range,
      `BoundaryDomains.Effective.soft_range,
      `BoundaryDomains.Effective.summable_payments,
      `BoundaryDomains.Effective.zero_payments,
      `BoundaryDomains.Effective.weighted_pos]
  requireSteps index `BoundaryDomains.CodeGraph.Input.arithmetic_layer
    [`BoundaryDomains.Program.arithmetic_switch,
      `BoundaryDomains.Joint.compiled_cap,
      `BoundaryDomains.Joint.compiled_upper,
      `BoundaryDomains.Joint.arithmetic_orders]
  requireSteps index `BoundaryDomains.CodeGraph.Input.limiting_layer
    [`BoundaryDomains.CodeGraph.Input.limiting_compiled,
      `BoundaryDomains.CodeGraph.retag_cut,
      `BoundaryDomains.CodeGraph.fixedRows_eq,
      `BoundaryDomains.CodeGraph.literal_eq,
      `BoundaryDomains.CodeGraph.symbol_eq,
      `BoundaryDomains.CodeGraph.suffix_eq,
      `BoundaryDomains.Program.limit_switch_best,
      `BoundaryDomains.Joint.compiled_cap,
      `BoundaryDomains.Joint.compiled_upper,
      `BoundaryDomains.Joint.limiting_orders,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.CodeGraph.degree_algorithm
    [`BoundaryDomains.CodeGraph.all_inputs,
      `BoundaryDomains.CodeGraph.assemble_spec,
      `BoundaryDomains.CodeGraph.Diagram.layers_spec,
      `BoundaryDomains.CodeGraph.Input.arithmetic_layer,
      `BoundaryDomains.CodeGraph.Input.limiting_layer,
      `BoundaryDomains.CodeGraph.fixedRows_eq,
      `BoundaryDomains.Clock.clock_parameters,
      `BoundaryDomains.Discount.Tracks.liouville,
      `BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec,
      `BoundaryDomains.Controller.GamePrint.finite,
      `BoundaryDomains.Controller.GamePrint.supply,
      `BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair,
      `BoundaryDomains.Controller.printed_exact,
      `BoundaryDomains.CodeGraph.triple_transfer]
  requireSteps index `BoundaryDomains.CodeGraph.all_inputs
    [`BoundaryDomains.Discount.contest_indices,
      `BoundaryDomains.CodeGraph.common_input,
      `BoundaryDomains.Counter.contest_template,
      `BoundaryDomains.Counter.word_template,
      `BoundaryDomains.Counter.specialized_body,
      `BoundaryDomains.Counter.measure_body,
      `BoundaryDomains.Counter.stream_of_run,
      `BoundaryDomains.Discount.price_pattern,
      `BoundaryDomains.Controller.common_cost,
      `BoundaryDomains.Controller.GamePrint.finite,
      `BoundaryDomains.Controller.GamePrint.supply,
      `BoundaryDomains.Controller.repair_subring]
  requireSteps index `BoundaryDomains.CodeGraph.series_algorithm
    [`BoundaryDomains.Counter.graph_interpreter,
      `BoundaryDomains.CodeGraph.printer_readings,
      `BoundaryDomains.CodeGraph.series_spec,
      `BoundaryDomains.Counter.timestamp_run,
      `BoundaryDomains.Counter.timestamp_eq,
      `BoundaryDomains.Counter.graph_template,
      `BoundaryDomains.Counter.graph_execution,
      `BoundaryDomains.Counter.first_stop,
      `BoundaryDomains.Counter.search_time,
      `BoundaryDomains.CodeGraph.Input.cubic_values,
      `BoundaryDomains.CodeGraph.Input.build_spec,
      `BoundaryDomains.Controller.graph_exact,
      `BoundaryDomains.Controller.graph_limit,
      `BoundaryDomains.Controller.weight_tail,
      `BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec,
      `BoundaryDomains.Controller.GraphPrint.finite,
      `BoundaryDomains.Controller.GraphPrint.product,
      `BoundaryDomains.Controller.GraphPrint.soft_supply,
      `BoundaryDomains.Controller.GraphPrint.strict_supply,
      `BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Controller.repairs_top]
  requireSteps index `BoundaryDomains.CodeGraph.Input.build_spec
    [`BoundaryDomains.CodeGraph.Input.shorten_correct,
      `BoundaryDomains.CodeGraph.describe_correct,
      `BoundaryDomains.Compiler.numbered_row,
      `BoundaryDomains.Compiler.numbered_compiled,
      `BoundaryDomains.Compiler.numbered_values,
      `BoundaryDomains.Compiler.SharpCode.output_optimum,
      `BoundaryDomains.Compiler.SharpCode.budget_eq,
      `BoundaryDomains.Short.circuits_eq,
      `BoundaryDomains.Short.runTree_eq]
  requireSteps index `BoundaryDomains.Phase.rate_equivalent
    [`BoundaryDomains.Phase.rate_quotient,
      `BoundaryDomains.Phase.normalized_rate,
      `BoundaryDomains.Phase.log_of_radius,
      `BoundaryDomains.Phase.radius_identity,
      `BoundaryDomains.Phase.cubic_root]
  requireSteps index `BoundaryDomains.Phase.witness_interval
    [`BoundaryDomains.Phase.budget_tends,
      `BoundaryDomains.Phase.inverse_window,
      `BoundaryDomains.Phase.rate_quotient,
      `BoundaryDomains.Phase.window_cap,
      `BoundaryDomains.capped_le,
      `BoundaryDomains.optimum_le_capped,
      `BoundaryDomains.Reaches.relax]
  requireSteps index `BoundaryDomains.Phase.phase_window
    [`BoundaryDomains.Phase.least_order_spec,
      `BoundaryDomains.Phase.least_order_escape,
      `BoundaryDomains.Phase.minimum_rate,
      `BoundaryDomains.Phase.witness_interval,
      `BoundaryDomains.Phase.common_order_bound,
      `BoundaryDomains.Phase.physical_log,
      `BoundaryDomains.Phase.rate_half,
      `BoundaryDomains.Phase.inverse_coefficient,
      `BoundaryDomains.escape_budget,
      `BoundaryDomains.Reaches.realify,
      `BoundaryDomains.Reaches.rational_of_real,
      `BoundaryDomains.Reaches.enlarge_rational]
  requireSteps index `BoundaryDomains.Phase.three_phase_budgets
    [`BoundaryDomains.Phase.first_phase_budget,
      `BoundaryDomains.Phase.unit_phase_budget,
      `BoundaryDomains.Phase.join_phase_budget,
      `BoundaryDomains.Phase.phase_window,
      `BoundaryDomains.Phase.rate_equivalent,
      `BoundaryDomains.Phase.main_programme_rate,
      `BoundaryDomains.Phase.physical_witness,
      `BoundaryDomains.Phase.join_witness,
      `BoundaryDomains.Phase.first_floor_upper,
      `BoundaryDomains.Phase.unit_floor_upper,
      `BoundaryDomains.Phase.period_rate,
      `BoundaryDomains.Phase.unit_rate,
      `BoundaryDomains.Compiler.global_threshold,
      `BoundaryDomains.RootTable.main_windows,
      `BoundaryDomains.RootTable.first_floor,
      `BoundaryDomains.RootTable.unit_lower,
      `BoundaryDomains.RootTable.complete_unit_join,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Phase.phase_budget_examples
    [`BoundaryDomains.Phase.three_phase_budgets,
      `BoundaryDomains.RootTable.main_rows,
      `BoundaryDomains.Compiler.global_simple,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Phase.calibrated_edge
    [`BoundaryDomains.Phase.edge_overlap,
      `BoundaryDomains.Compiler.Row.columns]
  requireSteps index `BoundaryDomains.Phase.calibrated_score
    [`BoundaryDomains.Phase.calibrated_edge,
      `BoundaryDomains.Compiler.sharp_fits,
      `BoundaryDomains.Compiler.graph_columns,
      `BoundaryDomains.Compiler.global_full]
  requireSteps index `BoundaryDomains.Phase.exact_word_edge
    [`BoundaryDomains.RootTable.small_scalar,
      `BoundaryDomains.Phase.shifted_tests,
      `BoundaryDomains.Phase.shifted_group,
      `BoundaryDomains.Phase.shifted_word_bound,
      `BoundaryDomains.Phase.shifted_feasible]
  requireSteps index `BoundaryDomains.Phase.split_word_edge
    [`BoundaryDomains.Phase.aligned_scalar,
      `BoundaryDomains.RootTable.circular_point,
      `BoundaryDomains.RootTable.angle_round,
      `BoundaryDomains.Phase.shifted_tests,
      `BoundaryDomains.Phase.shifted_word_bound,
      `BoundaryDomains.Phase.bump_increment,
      `BoundaryDomains.Phase.shifted_feasible]
  requireSteps index `BoundaryDomains.Phase.calibrated_optimum
    [`BoundaryDomains.Phase.exact_word_edge,
      `BoundaryDomains.Phase.split_word_edge,
      `BoundaryDomains.Phase.calibrated_score,
      `BoundaryDomains.Compiler.global_cap]
  requireSteps index `BoundaryDomains.Phase.calibrated_join
    [`BoundaryDomains.Phase.calibrated_optimum,
      `BoundaryDomains.RootTable.complete_unit_join,
      `BoundaryDomains.join_zero_right,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Phase.calibrated_graphs
    [`BoundaryDomains.Phase.calibrated_rows,
      `BoundaryDomains.Phase.quartic_width,
      `BoundaryDomains.Phase.record_width,
      `BoundaryDomains.Phase.calibrated_optimum,
      `BoundaryDomains.Phase.calibrated_join,
      `BoundaryDomains.Phase.product_periods,
      `BoundaryDomains.Phase.three_phase_budgets,
      `BoundaryDomains.Phase.rate_equivalent,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Compiler.short_equations_on
    [`BoundaryDomains.Compiler.global_exact,
      `BoundaryDomains.Compiler.global_threshold,
      `BoundaryDomains.Compiler.global_cap]
  requireSteps index `BoundaryDomains.Compiler.global_strict_comparison_on
    [`BoundaryDomains.Compiler.global_read_charge,
      `BoundaryDomains.Compiler.global_field_read,
      `BoundaryDomains.Compiler.global_field_write,
      `BoundaryDomains.Compiler.strict_recovery]
  requireSteps index `BoundaryDomains.Common.project_from_terminal_range
    [`BoundaryDomains.Factor.range_matrix,
      `BoundaryDomains.Common.terminal_range,
      `BoundaryDomains.Common.embedded_rank]
  requireSteps index `BoundaryDomains.Common.terminal_from_project_range
    [`BoundaryDomains.Factor.range_matrix,
      `BoundaryDomains.Common.terminal_range,
      `BoundaryDomains.Common.embedded_rank]
  requireSteps index `BoundaryDomains.CodeGraph.Input.window_bounds
    [`BoundaryDomains.CodeGraph.describe_bounds,
      `BoundaryDomains.Compiler.SharpCode.order_eq,
      `BoundaryDomains.Compiler.SharpCode.output_optimum,
      `BoundaryDomains.Compiler.compile_complex,
      `BoundaryDomains.Compiler.compiler_factor]
  requireSteps index `BoundaryDomains.CodeGraph.Input.compilation_estimates
    [`BoundaryDomains.CodeGraph.Input.window_bounds,
      `BoundaryDomains.CodeGraph.Input.build_spec,
      `BoundaryDomains.Compiler.SharpCode.budget_eq,
      `BoundaryDomains.Compiler.SharpCode.output_optimum,
      `BoundaryDomains.Compiler.compile_complex]
  requireSteps index `BoundaryDomains.Program.same_gap_graph
    [`BoundaryDomains.Compiler.compiled_endpoints,
      `BoundaryDomains.Program.return_endpoints,
      `BoundaryDomains.Program.return_strict]
  requireSteps index `BoundaryDomains.Moment.source_witness
    [`BoundaryDomains.Tracial.hermitian_lift,
      `BoundaryDomains.Tracial.tau_limit,
      `BoundaryDomains.Tracial.unitary_image,
      `BoundaryDomains.Moment.uniform_length,
      `BoundaryDomains.Moment.finite_writer,
      `BoundaryDomains.Moment.uniform_orbit,
      `BoundaryDomains.Moment.centered_rotation,
      `BoundaryDomains.Moment.bounded_cycle,
      `BoundaryDomains.Moment.real_unitary,
      `BoundaryDomains.Moment.quotient_residual]
  requireSteps index `BoundaryDomains.Moment.mixed_test
    [`BoundaryDomains.Moment.source_witness,
      `BoundaryDomains.Moment.poly_test,
      `BoundaryDomains.Moment.finite_trace_test,
      `BoundaryDomains.Moment.eval_test,
      `BoundaryDomains.Moment.trace_diagnostic,
      `BoundaryDomains.Moment.rank_trace,
      `BoundaryDomains.Moment.orbit_mean,
      `BoundaryDomains.Program.eval_bound]
  requireSteps index `BoundaryDomains.Moment.source_test
    [`BoundaryDomains.Moment.rational_center,
      `BoundaryDomains.Moment.mixed_test]
  requireSteps index `BoundaryDomains.Moment.imaginary_test
    [`BoundaryDomains.Moment.imaginary_read,
      `BoundaryDomains.Moment.source_test,
      `BoundaryDomains.Tracial.tau_adjoint]
  requireSteps index `BoundaryDomains.Moment.sign_corner
    [`BoundaryDomains.Moment.sign_projection,
      `BoundaryDomains.Moment.block_subadd,
      `BoundaryDomains.RankRing.rk_one,
      `BoundaryDomains.RankRing.rk_limit]
  requireSteps index `BoundaryDomains.Common.Wiring.joint_subspaces
    [`BoundaryDomains.Common.Wiring.terminal_ranges,
      `BoundaryDomains.Common.recover_readers,
      `BoundaryDomains.Common.Columns.contacts,
      `BoundaryDomains.Common.Columns.prefix_read,
      `BoundaryDomains.Common.Columns.prefix_write,
      `BoundaryDomains.Common.read_sum,
      `BoundaryDomains.Common.Columns.lift_length,
      `BoundaryDomains.Common.project_from_terminal_range,
      `BoundaryDomains.Common.terminal_from_project_range,
      `BoundaryDomains.projection_onto]
  requireSteps index `BoundaryDomains.Common.Wiring.write
    [`BoundaryDomains.Free.Layout.materialize,
      `BoundaryDomains.Common.Columns.reader_pins,
      `BoundaryDomains.Common.Columns.path_read,
      `BoundaryDomains.Common.Columns.rear_read,
      `BoundaryDomains.Common.Columns.contacts]
  requireSteps index `BoundaryDomains.Common.kernel_graph
    [`BoundaryDomains.Common.common_kernel_graph,
      `BoundaryDomains.Common.wiring_exists,
      `BoundaryDomains.Common.slots_injective,
      `BoundaryDomains.Common.Wiring.ideal_scores,
      `BoundaryDomains.Common.root_payment,
      `BoundaryDomains.Common.Wiring.write,
      `BoundaryDomains.Common.Wiring.terminal_ranges,
      `BoundaryDomains.Free.terminal_formula,
      `BoundaryDomains.Free.terminal_order,
      `BoundaryDomains.Common.greatest_dimension,
      `BoundaryDomains.projection_onto]
  requireSteps index `BoundaryDomains.rational_scalar_block
    [`BoundaryDomains.quaternion_block,
      `BoundaryDomains.rational_four_squares]
  requireSteps index `BoundaryDomains.cover_rank
    [`BoundaryDomains.cover_identity,
      `BoundaryDomains.commutator_power]
  requireSteps index `BoundaryDomains.three_parameter_cost
    [`BoundaryDomains.combine_lcm,
      `BoundaryDomains.assemble_full_iff,
      `BoundaryDomains.real_to_rational,
      `BoundaryDomains.WindowTransfer.sandwich,
      `BoundaryDomains.Reaches.realify,
      `BoundaryDomains.Reaches.rational_of_real,
      `BoundaryDomains.Reaches.exists_minimum]
  requireSteps index `BoundaryDomains.period_gcd
    [`BoundaryDomains.period_of_subadditive,
      `BoundaryDomains.peakRank_superadditive]
  requireSteps index `BoundaryDomains.assemble_maximum
    [`BoundaryDomains.assemble_readings,
      `BoundaryDomains.assemble_cost,
      `BoundaryDomains.assemble_log,
      `BoundaryDomains.Minimum.unique,
      `BoundaryDomains.Fits.le_envelope]
  requireSteps index `BoundaryDomains.slack_order
    [`BoundaryDomains.Reaches.exists_minimum,
      `BoundaryDomains.Reaches.relax,
      `BoundaryDomains.two_tolerance_lower,
      `BoundaryDomains.no_saving,
      `BoundaryDomains.Minimum.unique]
  requireSteps index `BoundaryDomains.Clock.Curve.sorted_pairs
    [`BoundaryDomains.Clock.ordered_estimates,
      `BoundaryDomains.Clock.Curve.moving_comparison,
      `BoundaryDomains.Clock.Curve.fast_increasing,
      `BoundaryDomains.Clock.Curve.fast_increment]
  requireSteps index `BoundaryDomains.Compiler.light_joint
    [`BoundaryDomains.Compiler.direct_construction,
      `BoundaryDomains.Compiler.light_simple,
      `BoundaryDomains.Compiler.light_strict,
      `BoundaryDomains.Compiler.light_soft,
      `BoundaryDomains.Compiler.light_minimum,
      `BoundaryDomains.Compiler.light_reverse,
      `BoundaryDomains.Short.strict_price]
  requireSteps index `BoundaryDomains.CodeGraph.Input.every_order
    [`BoundaryDomains.CodeGraph.Input.window_bounds,
      `BoundaryDomains.Program.table_to_cost,
      `BoundaryDomains.Program.cost_to_table,
      `BoundaryDomains.Fits.extend,
      `BoundaryDomains.optimum_attained]
  requireSteps index `BoundaryDomains.CodeGraph.Input.physical_accounting
    [`BoundaryDomains.CodeGraph.Input.compilation_estimates,
      `BoundaryDomains.Program.order_accounting,
      `BoundaryDomains.CodeGraph.Input.every_order]
  requireSteps index `BoundaryDomains.Compiler.signed_row_graphs
    [`BoundaryDomains.Compiler.Row.expression,
      `BoundaryDomains.Compiler.light_reverse,
      `BoundaryDomains.Compiler.light_square,
      `BoundaryDomains.Compiler.sharp_comparison,
      `BoundaryDomains.Compiler.sharp_field_comparison]
  requireSteps index `BoundaryDomains.Compiler.sharp_joint_short
    [`BoundaryDomains.Compiler.sharp_simple,
      `BoundaryDomains.Compiler.sharp_comparison,
      `BoundaryDomains.Compiler.sharp_field_comparison,
      `BoundaryDomains.Compiler.strict_of_comparisons]
  requireSteps index `BoundaryDomains.Compiler.sharp_joint_long
    [`BoundaryDomains.Compiler.sharp_joint_short,
      `BoundaryDomains.Compiler.compile_complex,
      `BoundaryDomains.Compiler.strict_long,
      `BoundaryDomains.Program.cost_endpoints]
  requireSteps index `BoundaryDomains.Factor.supported_squares
    [`BoundaryDomains.Factor.gram_spectrum,
      `BoundaryDomains.Factor.local_squares,
      `BoundaryDomains.Factor.ratio_all,
      `BoundaryDomains.Factor.simultaneous_squares,
      `BoundaryDomains.Factor.onRange_zero,
      `BoundaryDomains.Factor.onRange_kernel,
      `BoundaryDomains.Factor.onRange_value,
      `BoundaryDomains.Factor.ratio_identity]
  requireSteps index `BoundaryDomains.Program.single_return
    [`BoundaryDomains.Plateau.orientation_count,
      `BoundaryDomains.Plateau.orientation_optimum,
      `BoundaryDomains.Program.oriented_tests,
      `BoundaryDomains.Program.same_gap,
      `BoundaryDomains.Compiler.sharp_simple,
      `BoundaryDomains.Compiler.compile_complex]
  requireSteps index `BoundaryDomains.Plateau.finite_right_slope_iff
    [`BoundaryDomains.Plateau.zero_expense_value,
      `BoundaryDomains.Plateau.right_limit,
      `BoundaryDomains.Plateau.value_from_secant,
      `BoundaryDomains.strict_of_zero_traceError]
  requireSteps index `BoundaryDomains.Plateau.graph_slope
    [`BoundaryDomains.Plateau.orientation_count,
      `BoundaryDomains.Plateau.orientation_spectrum,
      `BoundaryDomains.Plateau.slope_at_plateau]
  requireSteps index `BoundaryDomains.Plateau.first_orders_slope
    [`BoundaryDomains.Plateau.orientation_count,
      `BoundaryDomains.Plateau.orientation_spectrum,
      `BoundaryDomains.Plateau.block_count,
      `BoundaryDomains.Plateau.block_log,
      `BoundaryDomains.Plateau.mix_expense,
      `BoundaryDomains.Plateau.mixture_score,
      `BoundaryDomains.Plateau.value_bound]
  requireSteps index `BoundaryDomains.Plateau.phase_graph_slopes
    [`BoundaryDomains.RootTable.main_windows,
      `BoundaryDomains.RootTable.complete_unit_join,
      `BoundaryDomains.Plateau.first_orders_slope,
      `BoundaryDomains.Phase.first_phase_budget,
      `BoundaryDomains.Phase.unit_phase_budget,
      `BoundaryDomains.Phase.join_phase_budget,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Isolator.search_terminates
    [`BoundaryDomains.Isolator.bracket_interior,
      `BoundaryDomains.Isolator.zero_iff,
      `BoundaryDomains.Program.algebraic_shift,
      `BoundaryDomains.Isolator.represented_algebraic,
      `BoundaryDomains.Isolator.certificate_exists,
      `BoundaryDomains.Isolator.candidate_surjective]
  requireSteps index `BoundaryDomains.Isolator.effective_shared
    [`BoundaryDomains.Isolator.search_terminates,
      `BoundaryDomains.Isolator.search_spec,
      `BoundaryDomains.Isolator.accepts_iff,
      `BoundaryDomains.Isolator.divide_iff,
      `BoundaryDomains.Isolator.row_price,
      `BoundaryDomains.Isolator.printed_cost,
      `BoundaryDomains.Isolator.printed_rate,
      `BoundaryDomains.Isolator.price_spec,
      `BoundaryDomains.Program.price_attained]
  requireSteps index `BoundaryDomains.Isolator.effective_joint
    [`BoundaryDomains.Isolator.search_terminates,
      `BoundaryDomains.Isolator.diagram_components,
      `BoundaryDomains.Isolator.layer_near,
      `BoundaryDomains.Isolator.finite_maximum,
      `BoundaryDomains.Joint.profile_law,
      `BoundaryDomains.Joint.strict_orders,
      `BoundaryDomains.Joint.log_orders,
      `BoundaryDomains.Joint.attained_interval,
      `BoundaryDomains.Joint.fixed_threshold,
      `BoundaryDomains.Joint.two_adic_law,
      `BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.CodeGraph.Diagram.lower_spec
    [`BoundaryDomains.CodeGraph.Input.reserve_ledger,
      `BoundaryDomains.CodeGraph.pairedRows_eq,
      `BoundaryDomains.CodeGraph.Input.unchanged_window,
      `BoundaryDomains.CodeGraph.ordered_write,
      `BoundaryDomains.Minimum.meet_order,
      `BoundaryDomains.Minimum.meet_best,
      `BoundaryDomains.Minimum.meet_limit,
      `BoundaryDomains.Minimum.meet_write]
  requireSteps index `BoundaryDomains.CodeGraph.Diagram.truncated_spec
    [`BoundaryDomains.CodeGraph.Diagram.extra_endpoints,
      `BoundaryDomains.CodeGraph.constant_spec,
      `BoundaryDomains.CodeGraph.Diagram.lower_spec,
      `BoundaryDomains.CodeGraph.ones_value]
  requireSteps index `BoundaryDomains.CodeGraph.pair_algorithm
    [`BoundaryDomains.CodeGraph.all_inputs,
      `BoundaryDomains.Discount.reflected_degree,
      `BoundaryDomains.CodeGraph.Input.pair_values,
      `BoundaryDomains.CodeGraph.Input.arithmetic_layer,
      `BoundaryDomains.CodeGraph.Input.limiting_layer,
      `BoundaryDomains.Joint.complementary_branch,
      `BoundaryDomains.CodeGraph.branch_value,
      `BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec,
      `BoundaryDomains.Controller.GamePrint.finite,
      `BoundaryDomains.Controller.GamePrint.supply,
      `BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Controller.machine_rewards
    [`BoundaryDomains.Controller.contest_decides,
      `BoundaryDomains.Controller.expanded_sound,
      `BoundaryDomains.Controller.expanded_perfect,
      `BoundaryDomains.Payment.reward,
      `BoundaryDomains.Payment.rational_reward,
      `BoundaryDomains.Payment.zero_registers]
  requireSteps index `BoundaryDomains.Payment.amplified_payment
    [`BoundaryDomains.Tracial.FiniteFactor.amplify,
      `BoundaryDomains.Free.factor_model,
      `BoundaryDomains.RankRing.factorComparison,
      `BoundaryDomains.RankRing.normalSupportCuts,
      `BoundaryDomains.Payment.amplified_soft,
      `BoundaryDomains.Tracial.Blocks.image_map,
      `BoundaryDomains.Payment.soft_corner,
      `BoundaryDomains.Payment.corner_payment]
  requireSteps index `BoundaryDomains.Tracial.Blocks.image_map
    [`BoundaryDomains.Tracial.Blocks.lift_blocks,
      `BoundaryDomains.Tracial.Blocks.atSize_bounded,
      `BoundaryDomains.Tracial.Blocks.same_blocks,
      `BoundaryDomains.Tracial.Blocks.trace_blocks,
      `BoundaryDomains.Tracial.Blocks.atSize_star]
  requireSteps index `BoundaryDomains.CodeGraph.rateGraph_law
    [`BoundaryDomains.CodeGraph.Input.build_spec,
      `BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.Rates.joint_law,
      `BoundaryDomains.Rates.clock_floor,
      `BoundaryDomains.Rates.clock_ceiling,
      `BoundaryDomains.Rates.ladder_price,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec]
  requireSteps index `BoundaryDomains.CodeGraph.rate_outputs
    [`BoundaryDomains.CodeGraph.rateGraph_law,
      `BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec]
  requireSteps index `BoundaryDomains.CodeGraph.clock_quota
    [`BoundaryDomains.Clock.clock_parameters,
      `BoundaryDomains.CodeGraph.Input.build_spec,
      `BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.Joint.clock_component,
      `BoundaryDomains.Joint.profile_law,
      `BoundaryDomains.Joint.log_orders,
      `BoundaryDomains.Joint.choose_loss,
      `BoundaryDomains.two_tolerance,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec]
  requireSteps index `BoundaryDomains.Tracial.FiniteFactor.amplify
    [`BoundaryDomains.Tracial.FiniteFactor.matrix_center,
      `BoundaryDomains.Tracial.FiniteFactor.matrix_traces,
      `BoundaryDomains.Tracial.FiniteFactor.matrix_faithful,
      `BoundaryDomains.Tracial.FiniteFactor.matrix_complete,
      `BoundaryDomains.Tracial.FiniteFactor.matrix_bounded,
      `BoundaryDomains.Tracial.FiniteFactor.matrix_cyclic,
      `BoundaryDomains.Tracial.matrixTrace_re,
      `BoundaryDomains.Tracial.small_from_range,
      `BoundaryDomains.Tracial.FiniteFactor.traces]
  requireSteps index `BoundaryDomains.Tracial.FiniteFactor.matrix_complete
    [`BoundaryDomains.Tracial.FiniteFactor.matrix_entry_cauchy,
      `BoundaryDomains.Tracial.FiniteFactor.matrix_entry_ball,
      `BoundaryDomains.Tracial.FiniteFactor.matrix_limit_ball,
      `BoundaryDomains.Tracial.FiniteFactor.matrix_limit,
      `BoundaryDomains.Tracial.FiniteFactor.ball_limit,
      `BoundaryDomains.Tracial.LimitTwo.mul_right]
  requireSteps index `BoundaryDomains.Tracial.FiniteFactor.matrix_bounded
    [`BoundaryDomains.Tracial.FiniteFactor.matrix_energy,
      `BoundaryDomains.Tracial.FiniteFactor.product_entry,
      `BoundaryDomains.Tracial.FiniteFactor.length_sum,
      `BoundaryDomains.Tracial.FiniteFactor.leftNorm_bound]
  requireSteps index `BoundaryDomains.Tracial.FiniteFactor.matrix_entry_ball
    [`BoundaryDomains.Tracial.FiniteFactor.matrix_entry,
      `BoundaryDomains.Tracial.FiniteFactor.single_energy]
  requireSteps index `BoundaryDomains.Tracial.FiniteFactor.matrix_faithful
    [`BoundaryDomains.Tracial.FiniteFactor.matrix_entry]
  requireSteps index `BoundaryDomains.Tracial.FiniteFactor.matrix_center
    [`BoundaryDomains.Tracial.matrixTrace_scalar]
  requireSteps index `BoundaryDomains.Tracial.FiniteFactor.matrix_traces
    [`BoundaryDomains.Tracial.matrixTrace_scalar,
      `BoundaryDomains.Tracial.star_matrix_scalar]
  requireSteps index `BoundaryDomains.RankRing.normalSupportCuts
    [`BoundaryDomains.RankRing.rectangular_support,
      `BoundaryDomains.RankRing.corner_supports,
      `BoundaryDomains.RankRing.corner_cut,
      `BoundaryDomains.RankRing.lower_trace,
      `BoundaryDomains.Tracial.FiniteFactor.amplify,
      `BoundaryDomains.Tracial.FiniteFactor.gram_cuts,
      `BoundaryDomains.Tracial.FiniteFactor.gram_fixes,
      `BoundaryDomains.Tracial.matrixTrace_re]
  requireSteps index `BoundaryDomains.RankRing.factorComparison
    [`BoundaryDomains.RankRing.rectangular_compare,
      `BoundaryDomains.RankRing.corner_isometry,
      `BoundaryDomains.RankRing.upper_trace,
      `BoundaryDomains.RankRing.lower_trace,
      `BoundaryDomains.Tracial.FiniteFactor.amplify,
      `BoundaryDomains.Tracial.FiniteFactor.compare_projections,
      `BoundaryDomains.Tracial.matrixTrace_re]
  requireSteps index `BoundaryDomains.RankRing.corner_supports
    [`BoundaryDomains.RankRing.lower_corner]
  requireSteps index `BoundaryDomains.RankRing.corner_cut
    [`BoundaryDomains.RankRing.lower_corner]
  requireSteps index `BoundaryDomains.Tracial.FiniteFactor.square_supports
    [`BoundaryDomains.Tracial.FiniteFactor.gram_cuts,
      `BoundaryDomains.Tracial.FiniteFactor.gram_fixes]
  requireSteps index `BoundaryDomains.RankRing.algebraic_fixed
    [`BoundaryDomains.RankRing.algebraic_parts,
      `BoundaryDomains.RankRing.real_algebraic_fixed,
      `BoundaryDomains.RankRing.annihilated_by_roots,
      `BoundaryDomains.RankRing.scalar_eigenvalue,
      `BoundaryDomains.RankRing.distinct_kernel,
      `BoundaryDomains.RankRing.separated_kernel,
      `BoundaryDomains.RankRing.gram_cancel,
      `BoundaryDomains.RankRing.nonreal_kernel]
  requireSteps index `BoundaryDomains.RankRing.normalized_corner
    [`BoundaryDomains.RankRing.orient_imaginary,
      `BoundaryDomains.RankRing.algebraic_fixed,
      `BoundaryDomains.RankRing.conjugation_map,
      `BoundaryDomains.RankRing.choose_orientation,
      `BoundaryDomains.RankRing.larger_frame,
      `BoundaryDomains.RankRing.projection_rows,
      `BoundaryDomains.RankRing.FrameChoice.compress_map,
      `BoundaryDomains.RankRing.FrameChoice.read_mul,
      `BoundaryDomains.RankRing.FrameChoice.read_null,
      `BoundaryDomains.Moment.sign_projection]
  requireSteps index `BoundaryDomains.RankRing.bounded_representative
    [`BoundaryDomains.RankRing.unit_lift,
      `BoundaryDomains.RankRing.rational_value,
      `BoundaryDomains.RankRing.rational_unitaries]
  requireSteps index `BoundaryDomains.RankRing.controlled_negligible
    [`BoundaryDomains.RankRing.controlled_null_mean,
      `BoundaryDomains.Moment.rank_mean]
  requireSteps index `BoundaryDomains.RankRing.oriented_trace
    [`BoundaryDomains.RankRing.source_mean_functional,
      `BoundaryDomains.RankRing.source_mean_properties,
      `BoundaryDomains.RankRing.bounded_representative,
      `BoundaryDomains.RankRing.projection_means,
      `BoundaryDomains.RankRing.projection_rank,
      `BoundaryDomains.RankRing.support_comparison,
      `BoundaryDomains.RankRing.factorComparison,
      `BoundaryDomains.RankRing.normalSupportCuts,
      `BoundaryDomains.RankRing.additive_trace_agrees,
      `BoundaryDomains.RankRing.rounded_projection_error,
      `BoundaryDomains.RankRing.strip_sandwich,
      `BoundaryDomains.Tracial.FiniteFactor.positive_support]
  requireSteps index `BoundaryDomains.RankRing.normalize_embedding
    [`BoundaryDomains.RankRing.normalized_corner,
      `BoundaryDomains.RankRing.bounded_representative,
      `BoundaryDomains.RankRing.embedding_from_rows,
      `BoundaryDomains.RankRing.injective_metric,
      `BoundaryDomains.RankRing.metric_scale,
      `BoundaryDomains.RankRing.oriented_trace,
      `BoundaryDomains.RankRing.controlled_negligible]
  requireSteps index `BoundaryDomains.RankRing.finite_mixed_sample
    [`BoundaryDomains.RankRing.normalized_corner,
      `BoundaryDomains.RankRing.unit_lift,
      `BoundaryDomains.RankRing.mixed_coordinate,
      `BoundaryDomains.RankRing.polynomial_mean_limit,
      `BoundaryDomains.RankRing.support_rank_limit,
      `BoundaryDomains.RankRing.word_mean_limit,
      `BoundaryDomains.RankRing.oriented_trace,
      `BoundaryDomains.RankRing.rectangular_rank_limit,
      `BoundaryDomains.RankRing.algebraic_word_lift,
      `BoundaryDomains.RankRing.mapped_support,
      `BoundaryDomains.RankRing.rk_limit]
  requireSteps index `BoundaryDomains.Isolator.interior_of_algebraic
    [`BoundaryDomains.Program.oriented_polynomial,
      `BoundaryDomains.Isolator.coefs_cover]
  requireSteps index `BoundaryDomains.Isolator.algebraic_iff_defines
    [`BoundaryDomains.Isolator.interior_of_algebraic,
      `BoundaryDomains.Isolator.bracket_interior,
      `BoundaryDomains.Isolator.represented_algebraic]
  requireSteps index `BoundaryDomains.Moment.factor_joint_test
    [`BoundaryDomains.Moment.prescribed_joint_test,
      `BoundaryDomains.Moment.factor_mixed_test,
      `BoundaryDomains.Moment.factor_center,
      `BoundaryDomains.Moment.factored_components]
  requireSteps index `BoundaryDomains.Moment.approximate_center
    [`BoundaryDomains.Moment.orient_cost,
      `BoundaryDomains.Moment.orient_table,
      `BoundaryDomains.Moment.conjugate_eval,
      `BoundaryDomains.Moment.conjugate_table,
      `BoundaryDomains.Moment.word_intertwine,
      `BoundaryDomains.Moment.sign_isometry,
      `BoundaryDomains.Moment.large_sign,
      `BoundaryDomains.Moment.sign_commutator,
      `BoundaryDomains.Moment.cropped_unitary,
      `BoundaryDomains.Moment.occurrence_control]
  requireSteps index `BoundaryDomains.Moment.factor_component_test
    [`BoundaryDomains.Moment.joint_diagnostic,
      `BoundaryDomains.Moment.joint_finite,
      `BoundaryDomains.Moment.factor_joint_test,
      `BoundaryDomains.Moment.approximate_center,
      `BoundaryDomains.Moment.finite_trace_test]
  requireSteps index `BoundaryDomains.Moment.factor_complex_test
    [`BoundaryDomains.Moment.joint_diagnostic,
      `BoundaryDomains.Moment.reassemble_trace,
      `BoundaryDomains.Moment.factor_joint_test]
  requireSteps index `BoundaryDomains.Moment.quotient_joint_corner
    [`BoundaryDomains.Moment.read_witnesses,
      `BoundaryDomains.RankRing.choose_orientation,
      `BoundaryDomains.RankRing.conjugation_map,
      `BoundaryDomains.Moment.quotient_corner_rank,
      `BoundaryDomains.Moment.central_relations]
  requireSteps index `BoundaryDomains.Moment.joint_rank_sample
    [`BoundaryDomains.Moment.oriented_rank_rows,
      `BoundaryDomains.Moment.joint_finite,
      `BoundaryDomains.Moment.orientation_limit,
      `BoundaryDomains.Moment.orient_table]
  requireSteps index `BoundaryDomains.RankRing.interval_in_factor
    [`BoundaryDomains.RankRing.comparison_iff,
      `BoundaryDomains.RankRing.comparison_bound,
      `BoundaryDomains.RankRing.factorComparison,
      `BoundaryDomains.RankRing.mtrace_zone,
      `BoundaryDomains.RankRing.mtrace_repeat]
  requireSteps index `BoundaryDomains.RankRing.pin_source
    [`BoundaryDomains.RankRing.normalSupportCuts,
      `BoundaryDomains.RankRing.factorComparison,
      `BoundaryDomains.RankRing.slot_rounding,
      `BoundaryDomains.RankRing.mtrace_complement,
      `BoundaryDomains.RankRing.mtrace_bound]
  requireSteps index `BoundaryDomains.RankRing.residual_distance
    [`BoundaryDomains.RankRing.rectangular_cost,
      `BoundaryDomains.RankRing.low_comparison_rank,
      `BoundaryDomains.RankRing.high_comparison_rank,
      `BoundaryDomains.RankRing.entry_rank,
      `BoundaryDomains.RankRing.flat_copies_rank,
      `BoundaryDomains.RankRing.pin_distance]
  requireSteps index `BoundaryDomains.RankRing.rational_support_pin
    [`BoundaryDomains.RankRing.pin_source,
      `BoundaryDomains.RankRing.pin_realization,
      `BoundaryDomains.RankRing.fill_pin,
      `BoundaryDomains.RankRing.four_entries,
      `BoundaryDomains.RankRing.rational_unitaries,
      `BoundaryDomains.RankRing.test_evaluation,
      `BoundaryDomains.RankRing.evaluate_rank_pin,
      `BoundaryDomains.RankRing.sum_pin_cost,
      `BoundaryDomains.RankRing.residual_distance]
  requireSteps index `BoundaryDomains.Joint.rational_tolerance
    [`BoundaryDomains.Joint.denominator_lock,
      `BoundaryDomains.Joint.denominator_reaches,
      `BoundaryDomains.Joint.rational_lower]
  requireSteps index `BoundaryDomains.Joint.endpoint_example
    [`BoundaryDomains.Joint.joint_orders,
      `BoundaryDomains.Joint.joint_realization,
      `BoundaryDomains.Joint.connected_star,
      `BoundaryDomains.Joint.aligned_readings,
      `BoundaryDomains.Joint.aligned_minimum,
      `BoundaryDomains.star_transfer,
      `BoundaryDomains.star_reaches,
      `BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Joint.joint_slack_law
    [`BoundaryDomains.Joint.joint_orders,
      `BoundaryDomains.Joint.joint_realization,
      `BoundaryDomains.Joint.strict_orders,
      `BoundaryDomains.Joint.log_orders,
      `BoundaryDomains.Joint.maximum_of_envelope,
      `BoundaryDomains.Joint.strict_infinite,
      `BoundaryDomains.Joint.zero_gap_slack,
      `BoundaryDomains.Joint.no_gain,
      `BoundaryDomains.Joint.read_exponent,
      `BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Joint.read_exponent
    [`BoundaryDomains.Joint.nested_bounds,
      `BoundaryDomains.Joint.nested_limit,
      `BoundaryDomains.Joint.log_inverse_tends,
      `BoundaryDomains.Minimum.eq_cost]
  requireSteps index `BoundaryDomains.Joint.zero_gap_slack
    [`BoundaryDomains.Joint.minimum_at_positive,
      `BoundaryDomains.Joint.power_cost,
      `BoundaryDomains.Joint.power_below_order,
      `BoundaryDomains.Joint.slack_joint,
      `BoundaryDomains.Joint.slack_shift,
      `BoundaryDomains.two_tolerance,
      `BoundaryDomains.Reaches.realify,
      `BoundaryDomains.Reaches.rational_of_real,
      `BoundaryDomains.Reaches.of_rational]
  requireSteps index `BoundaryDomains.Joint.no_gain
    [`BoundaryDomains.Joint.tiny_below_inverse,
      `BoundaryDomains.no_saving]
  requireSteps index `BoundaryDomains.Joint.diagram_orders
    [`BoundaryDomains.Isolator.diagram_components,
      `BoundaryDomains.Joint.profile_law,
      `BoundaryDomains.Joint.dyadic_orders,
      `BoundaryDomains.Joint.sparse_orders,
      `BoundaryDomains.Joint.odd_orders,
      `BoundaryDomains.Joint.odd_unbounded,
      `BoundaryDomains.Joint.power_height,
      `BoundaryDomains.Joint.sparse_height,
      `BoundaryDomains.Joint.sparse_valuation,
      `BoundaryDomains.Joint.fixed_threshold,
      `BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Rates.root_example
    [`BoundaryDomains.CodeGraph.rate_outputs,
      `BoundaryDomains.Rates.power_at_root,
      `BoundaryDomains.Rates.log_at_root,
      `BoundaryDomains.Rates.root_power_preference,
      `BoundaryDomains.Rates.root_log_preference,
      `BoundaryDomains.no_saving,
      `BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec]
  requireSteps index `BoundaryDomains.Effective.reads_from_order
    [`BoundaryDomains.Effective.cap_accuracy,
      `BoundaryDomains.Effective.Reads.name,
      `BoundaryDomains.RealInput.finite_order,
      `BoundaryDomains.Effective.Run.finite_cap,
      `BoundaryDomains.FiniteTest.cap_eq,
      `BoundaryDomains.optimum_le_capped,
      `BoundaryDomains.capped_le_envelope]
  requireSteps index `BoundaryDomains.Effective.degree_barrier
    [`BoundaryDomains.CodeGraph.degree_algorithm,
      `BoundaryDomains.Effective.strict_orders_frequent,
      `BoundaryDomains.Effective.finite_strict_order,
      `BoundaryDomains.Effective.unbounded_strict_cost,
      `BoundaryDomains.Effective.bound_computes,
      `BoundaryDomains.Effective.reads_from_order,
      `BoundaryDomains.Effective.Reads.difference]
  requireSteps index `BoundaryDomains.Effective.series_strict
    [`BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.RealInput.parts_prim,
      `BoundaryDomains.Effective.PrintedGames.uniform]
  requireSteps index `BoundaryDomains.Effective.series_soft
    [`BoundaryDomains.RealInput.real_decision,
      `BoundaryDomains.RealInput.parts_prim]
  requireSteps index `BoundaryDomains.Discount.criteria_graph
    [`BoundaryDomains.Controller.GraphPrint.finite,
      `BoundaryDomains.Controller.GraphPrint.product,
      `BoundaryDomains.Controller.GraphPrint.soft_supply,
      `BoundaryDomains.Controller.GraphPrint.strict_supply,
      `BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Controller.repairs_top,
      `BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Effective.PrintedGames.uniform,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair,
      `BoundaryDomains.Controller.universal_series,
      `BoundaryDomains.Effective.series_collapse,
      `BoundaryDomains.Effective.exact_criteria]
  requireSteps index `BoundaryDomains.Discount.evaluation_graph
    [`BoundaryDomains.Controller.GraphPrint.finite,
      `BoundaryDomains.Controller.GraphPrint.product,
      `BoundaryDomains.Controller.GraphPrint.soft_supply,
      `BoundaryDomains.Controller.GraphPrint.strict_supply,
      `BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Controller.repairs_top,
      `BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Effective.PrintedGames.uniform,
      `BoundaryDomains.Controller.universal_series,
      `BoundaryDomains.Effective.series_evaluation,
      `BoundaryDomains.Effective.series_strict,
      `BoundaryDomains.Effective.series_soft]
  requireSteps index `BoundaryDomains.CodeGraph.common_input
    [`BoundaryDomains.Controller.GamePrint.finite,
      `BoundaryDomains.Controller.GamePrint.supply,
      `BoundaryDomains.Controller.repair_subring]
  requireSteps index `BoundaryDomains.CodeGraph.printer_readings
    [`BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec,
      `BoundaryDomains.Controller.GraphPrint.finite,
      `BoundaryDomains.Controller.GraphPrint.product,
      `BoundaryDomains.Controller.GraphPrint.soft_supply,
      `BoundaryDomains.Controller.GraphPrint.strict_supply,
      `BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Controller.repairs_top]
  requireSteps index `BoundaryDomains.CodeGraph.series_spec
    [`BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec,
      `BoundaryDomains.Controller.GraphPrint.finite,
      `BoundaryDomains.Controller.GraphPrint.product,
      `BoundaryDomains.Controller.GraphPrint.soft_supply,
      `BoundaryDomains.Controller.GraphPrint.strict_supply,
      `BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Controller.repairs_top]
  requireSteps index `BoundaryDomains.Controller.graph_exact
    [`BoundaryDomains.Controller.GraphPrint.finite,
      `BoundaryDomains.Controller.GraphPrint.strict_supply,
      `BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Controller.printed_exact,
      `BoundaryDomains.Controller.repair_matrix,
      `BoundaryDomains.Controller.matrix_run,
      `BoundaryDomains.Controller.printed_upper,
      `BoundaryDomains.Controller.Supplies.prefix,
      `BoundaryDomains.Controller.multiples_stock]
  requireSteps index `BoundaryDomains.Controller.graph_limit
    [`BoundaryDomains.Controller.GraphPrint.product,
      `BoundaryDomains.Controller.GraphPrint.soft_supply,
      `BoundaryDomains.Controller.repairs_top,
      `BoundaryDomains.Controller.printed_limit,
      `BoundaryDomains.Free.Scale.polar,
      `BoundaryDomains.Controller.factor_run,
      `BoundaryDomains.Controller.printed_upper,
      `BoundaryDomains.Controller.Supplies.prefix,
      `BoundaryDomains.Controller.multiples_stock,
      `BoundaryDomains.Tracial.fixed_factor]
  requireSteps index `BoundaryDomains.Discount.paid_schedule
    [`BoundaryDomains.Discount.prescribed,
      `BoundaryDomains.Discount.game_weights,
      `BoundaryDomains.Discount.payment_tracks,
      `BoundaryDomains.Discount.cost_formula,
      `BoundaryDomains.Controller.common_cost]
  requireSteps index `BoundaryDomains.Discount.paid_list
    [`BoundaryDomains.Controller.GamePrint.finite,
      `BoundaryDomains.Controller.GamePrint.supply,
      `BoundaryDomains.Controller.repair_subring]
  requireSteps index `BoundaryDomains.CodeGraph.Input.pair_values
    [`BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.CodeGraph.assemble_spec
    [`BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Isolator.diagram_components
    [`BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Isolator.limiting_near
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Joint.limiting_layer
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Joint.two_cost_layers
    [`BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Phase.first_phase_budget
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Phase.join_phase_budget
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Phase.unit_phase_budget
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Program.limit_switch_price
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RankRing.first_no_rank
    [`BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.CodeGraph.Diagram.layer_bounds
    [`BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec]
  requireSteps index `BoundaryDomains.CodeGraph.Input.cubic_values
    [`BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec]
  requireSteps index `BoundaryDomains.Isolator.layer_near
    [`BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec]
  requireSteps index `BoundaryDomains.Controller.repair_subring
    [`BoundaryDomains.Controller.repair_matrix,
      `BoundaryDomains.Alignment.align,
      `BoundaryDomains.Payment.support_entries]
  requireSteps index `BoundaryDomains.Controller.GraphPrint.finite
    [`BoundaryDomains.Controller.graph_reader,
      `BoundaryDomains.Payment.strict_payment,
      `BoundaryDomains.Controller.printed_size]
  requireSteps index `BoundaryDomains.Controller.GraphPrint.product
    [`BoundaryDomains.Controller.graph_reader,
      `BoundaryDomains.Payment.product_corner,
      `BoundaryDomains.Tracial.fixed_factor,
      `BoundaryDomains.Tracial.FiniteFactor.star_scale]
  requireSteps index `BoundaryDomains.Controller.GamePrint.finite
    [`BoundaryDomains.Controller.game_charge,
      `BoundaryDomains.Payment.soft_bound,
      `BoundaryDomains.Controller.earned_choice,
      `BoundaryDomains.Controller.Spelling.testing]
  requireSteps index `BoundaryDomains.Controller.GamePrint.supply
    [`BoundaryDomains.Controller.Contest.orders,
      `BoundaryDomains.Controller.change_field,
      `BoundaryDomains.Controller.perfect_segment]
  requireSteps index `BoundaryDomains.Controller.matrix_run
    [`BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Controller.scheduled_bound,
      `BoundaryDomains.Controller.Costs.payment,
      `BoundaryDomains.Controller.restore_core,
      `BoundaryDomains.Controller.matrix_metric]
  requireSteps index `BoundaryDomains.Controller.factor_run
    [`BoundaryDomains.Controller.repairs_top,
      `BoundaryDomains.Controller.scheduled_bound,
      `BoundaryDomains.Controller.Costs.payment,
      `BoundaryDomains.Controller.restore_core,
      `BoundaryDomains.Controller.factor_metric,
      `BoundaryDomains.Free.factor_model,
      `BoundaryDomains.Tracial.fixed_factor]
  requireSteps index `BoundaryDomains.Tracial.FiniteFactor.traces
    [`BoundaryDomains.Tracial.FiniteFactor.small_corner,
      `BoundaryDomains.Tracial.FiniteFactor.compare_projections,
      `BoundaryDomains.Tracial.FiniteFactor.maximal_projection,
      `BoundaryDomains.Tracial.FiniteFactor.maximal_part]
  requireSteps index `BoundaryDomains.Tracial.FiniteFactor.no_minimal
    [`BoundaryDomains.Tracial.FiniteFactor.small_corner]
  requireSteps index `BoundaryDomains.Tracial.FiniteFactor.of_no_minimal
    [`BoundaryDomains.Tracial.small_from_splitting]
  requireSteps index `BoundaryDomains.Tracial.factor_subset
    [`BoundaryDomains.Tracial.small_from_range]
  requireSteps index `BoundaryDomains.Tracial.fixed_factor
    [`BoundaryDomains.Tracial.small_from_range]
  requireSteps index `BoundaryDomains.Tracial.FiniteFactor.mean_witness
    [`BoundaryDomains.Tracial.FiniteFactor.traces,
      `BoundaryDomains.Tracial.FiniteFactor.step_projection,
      `BoundaryDomains.Tracial.FiniteFactor.chain_mean,
      `BoundaryDomains.Tracial.FiniteFactor.orbit_bracket,
      `BoundaryDomains.Tracial.FiniteFactor.mean_error,
      `BoundaryDomains.Tracial.unitary_realizer,
      `BoundaryDomains.Tracial.FiniteFactor.compare_projections,
      `BoundaryDomains.Tracial.FiniteFactor.grid_chain,
      `BoundaryDomains.Tracial.TraceGrid.trap]
  requireSteps index `BoundaryDomains.Tracial.FiniteFactor.compare_projections
    [`BoundaryDomains.Tracial.FiniteFactor.comparison_dichotomy,
      `BoundaryDomains.Tracial.FiniteFactor.maximal_part,
      `BoundaryDomains.Tracial.FiniteFactor.corner_part,
      `BoundaryDomains.Tracial.FiniteFactor.corner_nonzero,
      `BoundaryDomains.Tracial.FiniteFactor.kernel_max,
      `BoundaryDomains.Tracial.FiniteFactor.nonzero_cut]
  requireSteps index `BoundaryDomains.Tracial.FiniteFactor.gram_cuts
    [`BoundaryDomains.Tracial.FiniteFactor.positive_cuts,
      `BoundaryDomains.Tracial.FiniteFactor.cut_converges,
      `BoundaryDomains.Tracial.FiniteFactor.cuts_trace,
      `BoundaryDomains.Tracial.FiniteFactor.actionStarOrdered]
  requireSteps index `BoundaryDomains.RankRing.mapped_support
    [`BoundaryDomains.RankRing.rank_from_cuts,
      `BoundaryDomains.RankRing.normalSupportCuts,
      `BoundaryDomains.RankRing.factorComparison,
      `BoundaryDomains.Tracial.FiniteFactor.compare_projections,
      `BoundaryDomains.Tracial.FiniteFactor.gram_cuts]
  requireSteps index `BoundaryDomains.Moment.factor_mixed_test
    [`BoundaryDomains.Moment.ring_test,
      `BoundaryDomains.Moment.finite_trace_test,
      `BoundaryDomains.Tracial.FiniteFactor.mean_witness]
  requireSteps index `BoundaryDomains.Moment.factor_source_test
    [`BoundaryDomains.Moment.factor_center,
      `BoundaryDomains.Moment.factor_mixed_test]

private def verifyBounds (index : ProofIndex) : IO Unit := do
  requireSteps index `BoundaryDomains.Bounds.Capacity.decode_compression
    [`BoundaryDomains.Bounds.Capacity.decode_at_order,
      `BoundaryDomains.Bounds.Capacity.read_at_order,
      `BoundaryDomains.Bounds.Capacity.axes_from_left,
      `BoundaryDomains.Bounds.Capacity.pivot_basis,
      `BoundaryDomains.Bounds.Capacity.left_contribution,
      `BoundaryDomains.Bounds.Capacity.mask_basis,
      `BoundaryDomains.Bounds.Capacity.scaled_axis_basis,
      `BoundaryDomains.Bounds.Panels.display_tuple,
      `BoundaryDomains.Bounds.Capacity.word_decode,
      `BoundaryDomains.Bounds.Capacity.compression_gram,
      `BoundaryDomains.Bounds.Capacity.pair_cost]
  requireSteps index `BoundaryDomains.Bounds.scalar_from_cuts
    [`BoundaryDomains.Bounds.Expansion.poincare]
  requireSteps index `BoundaryDomains.Bounds.scalar_graph
    [`BoundaryDomains.Bounds.Expanders.on_subset,
      `BoundaryDomains.Bounds.scalar_from_cuts]
  requireSteps index `BoundaryDomains.Bounds.projection_moment
    [`BoundaryDomains.Bounds.ClusterTests.lower]
  requireSteps index `BoundaryDomains.Bounds.moment_graph
    [`BoundaryDomains.Bounds.Expanders.clusters,
      `BoundaryDomains.Bounds.Sparse.port_degree,
      `BoundaryDomains.Bounds.projection_moment]
  requireSteps index `BoundaryDomains.Bounds.Weighted.realized_graph
    [`BoundaryDomains.Bounds.Weighted.oriented_graph,
      `BoundaryDomains.Bounds.Weighted.label_degree,
      `BoundaryDomains.Bounds.Weighted.label_total,
      `BoundaryDomains.Bounds.Weighted.matching_count,
      `BoundaryDomains.Bounds.Weighted.matching_multiplicity,
      `BoundaryDomains.Bounds.Weighted.hard_rows,
      `BoundaryDomains.Bounds.Weighted.weighted_degrees]
  requireSteps index `BoundaryDomains.Bounds.Weighted.label_degree
    [`BoundaryDomains.Bounds.Weighted.label_certificate,
      `BoundaryDomains.Bounds.poincare_of_card_le_one,
      `BoundaryDomains.Bounds.count_of_degree,
      `BoundaryDomains.Bounds.incident_card]
  requireSteps index `BoundaryDomains.Bounds.Weighted.negative_constant
    [`BoundaryDomains.Bounds.Petersen.standard_frames,
      `BoundaryDomains.Bounds.frame_overlap,
      `BoundaryDomains.Bounds.Weighted.one_copy]
  requireSteps index `BoundaryDomains.Bounds.Weighted.internal_oriented
    [`BoundaryDomains.Bounds.Expanders.on_subset,
      `BoundaryDomains.Bounds.Expanders.internal_graph]
  requireSteps index `BoundaryDomains.Bounds.Anchor.Represents.anchor_penalty
    [`BoundaryDomains.Bounds.Anchor.Represents.sum_rank,
      `BoundaryDomains.Bounds.Anchor.Represents.positive_dimension]
  requireSteps index `BoundaryDomains.Bounds.Anchor.constant_norm
    [`BoundaryDomains.Bounds.Anchor.entry_estimate,
      `BoundaryDomains.Bounds.Anchor.real_hilbert_bound,
      `BoundaryDomains.Bounds.Anchor.real_trace_dominates]
  requireSteps index `BoundaryDomains.Bounds.Anchor.contraction_signs
    [`BoundaryDomains.Bounds.Anchor.build_points,
      `BoundaryDomains.Bounds.Anchor.radial_band,
      `BoundaryDomains.Bounds.Anchor.radial_change,
      `BoundaryDomains.Bounds.Anchor.change_target,
      `BoundaryDomains.Bounds.Anchor.radial_length]
  requireSteps index `BoundaryDomains.Bounds.Anchor.marked_change
    [`BoundaryDomains.Bounds.Anchor.change_target,
      `BoundaryDomains.Bounds.Anchor.column_inner]
  requireSteps index `BoundaryDomains.Bounds.Anchor.relative_minima
    [`BoundaryDomains.Bounds.Anchor.large_error,
      `BoundaryDomains.Bounds.Anchor.small_error,
      `BoundaryDomains.Bounds.Anchor.square_to_length,
      `BoundaryDomains.Bounds.Anchor.length_to_square,
      `BoundaryDomains.Bounds.Anchor.exact_subtraction]
  requireSteps index `BoundaryDomains.Bounds.Bag.coordinate_search
    [`BoundaryDomains.Bounds.Bag.first_match,
      `BoundaryDomains.Bounds.Bag.succeeds_of_value,
      `BoundaryDomains.Bounds.Bag.represent_length,
      `BoundaryDomains.Bounds.Bag.diagonal_length,
      `BoundaryDomains.Bounds.Bag.represent_four]
  requireSteps index `BoundaryDomains.Bounds.Bag.induced_completion
    [`BoundaryDomains.Entries.mul,
      `BoundaryDomains.Entries.star]
  requireSteps index `BoundaryDomains.Bounds.Bag.represent_length
    [`BoundaryDomains.Bounds.Bag.diagonal_length,
      `BoundaryDomains.Bounds.Bag.represent_four]
  requireSteps index `BoundaryDomains.Bounds.Bag.tested_continuous
    [`BoundaryDomains.Bounds.Bag.restrict_completion,
      `BoundaryDomains.Bounds.Bag.exact_tree_rank,
      `BoundaryDomains.Bounds.Bag.induced_completion]
  requireSteps index `BoundaryDomains.Bounds.Bag.tested_minimum
    [`BoundaryDomains.Bounds.Bag.finite_tree_gram,
      `BoundaryDomains.Bounds.Bag.restrict_completion,
      `BoundaryDomains.Bounds.Bag.induced_completion]
  requireSteps index `BoundaryDomains.Bounds.Budget.Trial.fee_deviation
    [`BoundaryDomains.Bounds.Budget.fee_mean,
      `BoundaryDomains.Bounds.Flow.ambient_volume]
  requireSteps index `BoundaryDomains.Bounds.Budget.Trial.sharp_decay
    [`BoundaryDomains.Bounds.Budget.Trial.fee_deviation,
      `BoundaryDomains.Bounds.Flow.log_spread,
      `BoundaryDomains.Bounds.Budget.absolute_spread,
      `BoundaryDomains.Bounds.Level.crossing_integral,
      `BoundaryDomains.Bounds.Budget.fee_mean,
      `BoundaryDomains.Bounds.Budget.layer_bounds,
      `BoundaryDomains.Bounds.Budget.source_inertia,
      `BoundaryDomains.Bounds.Budget.target_inertia]
  requireSteps index `BoundaryDomains.Bounds.Budget.actual_inertia
    [`BoundaryDomains.Bounds.Budget.independent_inertia,
      `BoundaryDomains.Bounds.Budget.complementary_zero,
      `BoundaryDomains.Bounds.Inertia.drop_target,
      `BoundaryDomains.Bounds.Inertia.drop_source]
  requireSteps index `BoundaryDomains.Bounds.Budget.attained_difference
    [`BoundaryDomains.Bounds.Budget.finite_time_estimates,
      `BoundaryDomains.Bounds.Spectral.positive_optimizer]
  requireSteps index `BoundaryDomains.Bounds.Budget.complementary_side
    [`BoundaryDomains.Bounds.Budget.outer_iff,
      `BoundaryDomains.Bounds.Budget.corner_inner,
      `BoundaryDomains.Bounds.Budget.compression_sandwich]
  requireSteps index `BoundaryDomains.Bounds.Budget.fee_mean
    [`BoundaryDomains.Bounds.Budget.crossing_bounds,
      `BoundaryDomains.Bounds.Level.crossing_integral,
      `BoundaryDomains.Bounds.Budget.height_bounds]
  requireSteps index `BoundaryDomains.Bounds.Budget.half_chart
    [`BoundaryDomains.Compiler.global_irrefl,
      `BoundaryDomains.RootTable.three_values_on,
      `BoundaryDomains.RootTable.quota_lower,
      `BoundaryDomains.Bounds.Capacity.at_limit,
      `BoundaryDomains.Bounds.Budget.attained_difference]
  requireSteps index `BoundaryDomains.Bounds.Budget.half_gap_times
    [`BoundaryDomains.Bounds.Budget.delta_upper,
      `BoundaryDomains.Bounds.Budget.finite_time_estimates,
      `BoundaryDomains.RootTable.three_values]
  requireSteps index `BoundaryDomains.Bounds.Budget.independent_inertia
    [`BoundaryDomains.Bounds.Budget.paired_inner,
      `BoundaryDomains.Bounds.Budget.pair_entry,
      `BoundaryDomains.Bounds.Inertia.complex_index]
  requireSteps index `BoundaryDomains.Bounds.Budget.independent_run
    [`BoundaryDomains.projection_one,
      `BoundaryDomains.admits_one_matrix,
      `BoundaryDomains.join_zero_left,
      `BoundaryDomains.padded_right,
      `BoundaryDomains.join_rank,
      `BoundaryDomains.Bounds.Budget.balanced_velocity,
      `BoundaryDomains.Bounds.Budget.balanced_value,
      `BoundaryDomains.Bounds.Budget.balanced_rate]
  requireSteps index `BoundaryDomains.Bounds.Budget.inertia_rotation
    [`BoundaryDomains.Bounds.Budget.input_rotation,
      `BoundaryDomains.Bounds.Budget.target_rotation,
      `BoundaryDomains.Bounds.Budget.rotation_corner,
      `BoundaryDomains.Bounds.Budget.test_rotation,
      `BoundaryDomains.Bounds.Inertia.index_transport]
  requireSteps index `BoundaryDomains.Bounds.Budget.layer_bounds
    [`BoundaryDomains.Bounds.Budget.source_inertia,
      `BoundaryDomains.Bounds.Budget.target_inertia]
  requireSteps index `BoundaryDomains.Bounds.Budget.outer_dimension
    [`BoundaryDomains.Bounds.Budget.corner_inverse,
      `BoundaryDomains.Bounds.Budget.herm_dim]
  requireSteps index `BoundaryDomains.Bounds.Budget.price_sum
    [`BoundaryDomains.Bounds.Budget.split_integral,
      `BoundaryDomains.Bounds.Budget.price_thresholds,
      `BoundaryDomains.Bounds.Budget.spectral_interval,
      `BoundaryDomains.Bounds.Budget.price_measurable,
      `BoundaryDomains.Bounds.Budget.at_bounds]
  requireSteps index `BoundaryDomains.Bounds.Budget.retained_charge
    [`BoundaryDomains.Bounds.Budget.natural_rotation,
      `BoundaryDomains.Bounds.Budget.inertia_rotation,
      `BoundaryDomains.Bounds.Budget.frame_change]
  requireSteps index `BoundaryDomains.Bounds.Budget.scalar_difference
    [`BoundaryDomains.Bounds.Budget.finite_time_estimates,
      `BoundaryDomains.Bounds.Spectral.positive_optimizer]
  requireSteps index `BoundaryDomains.Bounds.Budget.single_loss
    [`BoundaryDomains.Bounds.Budget.trial_cap,
      `BoundaryDomains.Bounds.Budget.Trial.le_corrected]
  requireSteps index `BoundaryDomains.Bounds.Budget.source_inertia
    [`BoundaryDomains.Bounds.Budget.corner_inverse,
      `BoundaryDomains.Bounds.Budget.complementary_zero,
      `BoundaryDomains.Bounds.Inertia.index_range]
  requireSteps index `BoundaryDomains.Bounds.Budget.target_inertia
    [`BoundaryDomains.Bounds.Budget.pair_count,
      `BoundaryDomains.Bounds.Budget.pairCode_detects,
      `BoundaryDomains.Bounds.Budget.pair_entry,
      `BoundaryDomains.Bounds.Inertia.index_range]
  requireSteps index `BoundaryDomains.Bounds.Budget.unit_chart
    [`BoundaryDomains.Compiler.global_irrefl,
      `BoundaryDomains.RootTable.unit_graph_on,
      `BoundaryDomains.Bounds.Capacity.at_limit,
      `BoundaryDomains.Bounds.Budget.scalar_difference]
  requireSteps index `BoundaryDomains.Bounds.Budget.unit_gap_times
    [`BoundaryDomains.Bounds.Budget.scalar_balanced,
      `BoundaryDomains.Bounds.Budget.finite_time_estimates,
      `BoundaryDomains.RootTable.unit_example]
  requireSteps index `BoundaryDomains.Bounds.Capacity.count_small_positive
    [`BoundaryDomains.Bounds.Capacity.support_size]
  requireSteps index `BoundaryDomains.Bounds.Capacity.small_trace_large_rank
    [`BoundaryDomains.Bounds.Capacity.soft_trace,
      `BoundaryDomains.Bounds.Capacity.lower_rank,
      `BoundaryDomains.Bounds.Capacity.measured_positive,
      `BoundaryDomains.optimum_attained,
      `BoundaryDomains.Fits.le_envelope,
      `BoundaryDomains.Bounds.Capacity.trace_pos_of_missing,
      `BoundaryDomains.Bounds.Capacity.count_small_positive]
  requireSteps index `BoundaryDomains.Bounds.Experiment.affine_lower
    [`BoundaryDomains.Bounds.Experiment.actual_le_cost]
  requireSteps index `BoundaryDomains.Bounds.Experiment.affine_reverse
    [`BoundaryDomains.Bounds.Experiment.affine_upper,
      `BoundaryDomains.Bounds.Experiment.integer_minimum,
      `BoundaryDomains.Bounds.Experiment.no_solution]
  requireSteps index `BoundaryDomains.Bounds.Experiment.all_order_counterexample
    [`BoundaryDomains.Bounds.Experiment.approaching_scores,
      `BoundaryDomains.Bounds.Experiment.approaching_fails,
      `BoundaryDomains.Bounds.Experiment.one_exact]
  requireSteps index `BoundaryDomains.Bounds.Experiment.conflicting_minima
    [`BoundaryDomains.Bounds.Experiment.two_caps]
  requireSteps index `BoundaryDomains.Bounds.Experiment.integer_inverse
    [`BoundaryDomains.Bounds.Experiment.value_iff,
      `BoundaryDomains.Bounds.Experiment.actual_le_cost]
  requireSteps index `BoundaryDomains.Bounds.Experiment.inverse_counterexample
    [`BoundaryDomains.Bounds.Experiment.unit_sup,
      `BoundaryDomains.Bounds.Experiment.unit_closed,
      `BoundaryDomains.Bounds.Experiment.approaching_fails]
  requireSteps index `BoundaryDomains.Bounds.Experiment.joint_caps
    [`BoundaryDomains.Bounds.Experiment.denominator_le,
      `BoundaryDomains.Bounds.Experiment.orderAt_le,
      `BoundaryDomains.Bounds.Experiment.drop_iff,
      `BoundaryDomains.Bounds.Experiment.efficient_finite,
      `BoundaryDomains.Bounds.Experiment.drops_finite,
      `BoundaryDomains.Bounds.Experiment.cap_antitone]
  requireSteps index `BoundaryDomains.Bounds.Experiment.linear_rates
    [`BoundaryDomains.Bounds.Experiment.linear_scale,
      `BoundaryDomains.Bounds.Experiment.log_exponents]
  requireSteps index `BoundaryDomains.Bounds.Experiment.open_certificate
    [`BoundaryDomains.Bounds.Experiment.certificate,
      `BoundaryDomains.Bounds.Experiment.open_cost_actual]
  requireSteps index `BoundaryDomains.Bounds.Experiment.row_transfer
    [`BoundaryDomains.Bounds.Experiment.residual_recovery,
      `BoundaryDomains.Compiler.global_realize,
      `BoundaryDomains.Compiler.undirected_fits,
      `BoundaryDomains.Compiler.global_remainder,
      `BoundaryDomains.Compiler.representatives]
  requireSteps index `BoundaryDomains.Bounds.Experiment.square_scale
    [`BoundaryDomains.Bounds.Experiment.eleven_lower,
      `BoundaryDomains.Bounds.Experiment.read_bound]
  requireSteps index `BoundaryDomains.Bounds.Experiment.squared_rates
    [`BoundaryDomains.Bounds.Experiment.square_scale,
      `BoundaryDomains.Bounds.Experiment.log_exponents]
  requireSteps index `BoundaryDomains.Bounds.Experiment.transfer_minimum
    [`BoundaryDomains.Bounds.Experiment.integer_minimum,
      `BoundaryDomains.Bounds.Experiment.no_solution,
      `BoundaryDomains.Bounds.Experiment.actual_le_cost]
  requireSteps index `BoundaryDomains.Bounds.Experiment.transfer_obstruction
    [`BoundaryDomains.Bounds.Experiment.transfer_minimum,
      `BoundaryDomains.Bounds.Experiment.integer_minimum]
  requireSteps index `BoundaryDomains.Bounds.Flow.Run.mean_converges
    [`BoundaryDomains.Bounds.Flow.Run.converges,
      `BoundaryDomains.Bounds.Flow.last_le_mean,
      `BoundaryDomains.Bounds.Flow.mean_tail]
  requireSteps index `BoundaryDomains.Bounds.Flow.bounded_observation
    [`BoundaryDomains.Bounds.Flow.neutral_profile_observation]
  requireSteps index `BoundaryDomains.Bounds.Flow.column_layer
    [`BoundaryDomains.Bounds.Flow.shifted_integral,
      `BoundaryDomains.Bounds.Flow.exponential_band]
  requireSteps index `BoundaryDomains.Bounds.Flow.exponential_band
    [`BoundaryDomains.Bounds.Flow.compressed_band,
      `BoundaryDomains.Bounds.Flow.reciprocal_band,
      `BoundaryDomains.Bounds.Flow.above_identity,
      `BoundaryDomains.Bounds.Flow.log_ceiling]
  requireSteps index `BoundaryDomains.Bounds.Flow.joint_motion
    [`BoundaryDomains.Bounds.Flow.flag_endpoint,
      `BoundaryDomains.Bounds.Flow.flag_derivative,
      `BoundaryDomains.Bounds.Flow.flag_speed]
  requireSteps index `BoundaryDomains.Bounds.Flow.log_spread
    [`BoundaryDomains.Bounds.Flow.joint_motion,
      `BoundaryDomains.Bounds.Flow.spread_from_motion,
      `BoundaryDomains.Bounds.Flow.flag_endpoint,
      `BoundaryDomains.Bounds.Flow.flag_speed,
      `BoundaryDomains.Bounds.Flow.flag_energy,
      `BoundaryDomains.Bounds.Flow.slice_pair,
      `BoundaryDomains.Bounds.Flow.prefix_contains,
      `BoundaryDomains.Bounds.Flow.prefix_derivative,
      `BoundaryDomains.Bounds.Flow.center_energy]
  requireSteps index `BoundaryDomains.Bounds.Flow.loss_of_orthogonality
    [`BoundaryDomains.norm_reverse,
      `BoundaryDomains.Bounds.Flow.global_path,
      `BoundaryDomains.Bounds.Flow.moving_edge]
  requireSteps index `BoundaryDomains.Bounds.Flow.metric_layer
    [`BoundaryDomains.Bounds.Flow.shifted_integral,
      `BoundaryDomains.Bounds.Flow.ambient_volume]
  requireSteps index `BoundaryDomains.Bounds.Flow.repeated_line
    [`BoundaryDomains.Bounds.Budget.balanced_velocity,
      `BoundaryDomains.Bounds.Budget.balanced_value]
  requireSteps index `BoundaryDomains.Bounds.FrameCode.algebraic_table
    [`BoundaryDomains.Bounds.FrameCode.has_code,
      `BoundaryDomains.Bounds.FrameCode.computed_frame,
      `BoundaryDomains.Bounds.ApproximateFrame.approximate_table]
  requireSteps index `BoundaryDomains.Bounds.FrameCode.computed_frame
    [`BoundaryDomains.Bounds.FrameCode.from_input,
      `BoundaryDomains.Bounds.FrameCode.reconstructed,
      `BoundaryDomains.Bounds.FrameCode.integer_answer,
      `BoundaryDomains.Bounds.FrameCode.mesh_error]
  requireSteps index `BoundaryDomains.Bounds.FrameCode.frame_distances
    [`BoundaryDomains.Bounds.FrameCode.rectangular_error,
      `BoundaryDomains.Bounds.FrameCode.rectangular_scale,
      `BoundaryDomains.Bounds.FrameCode.stretch,
      `BoundaryDomains.Bounds.FrameCode.normalized_gaps,
      `BoundaryDomains.Bounds.FrameCode.maximum_gap,
      `BoundaryDomains.Bounds.FrameCode.restricted_inverse]
  requireSteps index `BoundaryDomains.Bounds.FrameCode.from_input
    [`BoundaryDomains.Bounds.FrameCode.sweep_sound,
      `BoundaryDomains.Bounds.FrameCode.oracle_records,
      `BoundaryDomains.Bounds.FrameCode.from_trial]
  requireSteps index `BoundaryDomains.Bounds.FrameCode.full_path
    [`BoundaryDomains.Bounds.FrameCode.pivot_available,
      `BoundaryDomains.Bounds.FrameCode.pivot_result,
      `BoundaryDomains.Bounds.FrameCode.sample_elimination]
  requireSteps index `BoundaryDomains.Bounds.FrameCode.input_ready
    [`BoundaryDomains.Bounds.FrameCode.ready,
      `BoundaryDomains.Bounds.FrameCode.rank_read,
      `BoundaryDomains.Bounds.FrameCode.full_path,
      `BoundaryDomains.Bounds.FrameCode.digit_approximation]
  requireSteps index `BoundaryDomains.Bounds.FrameCode.rank_certificate
    [`BoundaryDomains.Bounds.FrameCode.rank_read,
      `BoundaryDomains.Bounds.FrameCode.input_ready,
      `BoundaryDomains.Bounds.FrameCode.encoded_algebraic,
      `BoundaryDomains.Bounds.FrameCode.computed_frame,
      `BoundaryDomains.Bounds.ApproximateFrame.certified_plane]
  requireSteps index `BoundaryDomains.Bounds.FrameCode.reconstructed
    [`BoundaryDomains.Bounds.FrameCode.cofactors_adj,
      `BoundaryDomains.Bounds.FrameCode.expand_det]
  requireSteps index `BoundaryDomains.Bounds.FrameCode.sample_column
    [`BoundaryDomains.Bounds.FrameCode.sample_root,
      `BoundaryDomains.Bounds.FrameCode.sample_reciprocal,
      `BoundaryDomains.Bounds.FrameCode.sample_product]
  requireSteps index `BoundaryDomains.Bounds.FrameCode.sample_elimination
    [`BoundaryDomains.Bounds.FrameCode.sample_product,
      `BoundaryDomains.Bounds.FrameCode.sample_reciprocal,
      `BoundaryDomains.Bounds.FrameCode.sample_difference]
  requireSteps index `BoundaryDomains.Bounds.FrameCode.sweep_sound
    [`BoundaryDomains.Bounds.FrameCode.pivot_result,
      `BoundaryDomains.Bounds.FrameCode.prepend_recovers,
      `BoundaryDomains.Bounds.FrameCode.prepend_records,
      `BoundaryDomains.Bounds.FrameCode.sample_elimination]
  requireSteps index `BoundaryDomains.Bounds.Inertia.complex_dimension
    [`BoundaryDomains.Bounds.Inertia.positive_pair,
      `BoundaryDomains.Bounds.Inertia.positive_real_le,
      `BoundaryDomains.Bounds.Inertia.pair_unique]
  requireSteps index `BoundaryDomains.Bounds.Inertia.complex_index
    [`BoundaryDomains.Bounds.Inertia.extended_on_subspace,
      `BoundaryDomains.Bounds.Inertia.extended_support,
      `BoundaryDomains.Bounds.Inertia.complex_dimension,
      `BoundaryDomains.Bounds.Inertia.map_of_real_coordinate,
      `BoundaryDomains.Bounds.Inertia.extended_adjoint]
  requireSteps index `BoundaryDomains.Bounds.Inertia.drop_source
    [`BoundaryDomains.Bounds.Inertia.restrict_complement]
  requireSteps index `BoundaryDomains.Bounds.Inertia.drop_target
    [`BoundaryDomains.Bounds.Inertia.supported_index,
      `BoundaryDomains.Bounds.Inertia.restricted_adjoint]
  requireSteps index `BoundaryDomains.Bounds.Inertia.index_transport
    [`BoundaryDomains.Bounds.Inertia.square_transport,
      `BoundaryDomains.Bounds.Inertia.positive_transport]
  requireSteps index `BoundaryDomains.Bounds.Local.center_gram
    [`BoundaryDomains.Bounds.Local.center_identity,
      `BoundaryDomains.Bounds.Local.augmentation_pair]
  requireSteps index `BoundaryDomains.Bounds.Local.equilateral
    [`BoundaryDomains.Bounds.group_colors,
      `BoundaryDomains.Bounds.withColor_energy]
  requireSteps index `BoundaryDomains.Bounds.Local.expected_loss
    [`BoundaryDomains.Bounds.Local.moment_le,
      `BoundaryDomains.Bounds.Local.loss_transfer,
      `BoundaryDomains.Bounds.Local.moment_scale,
      `BoundaryDomains.Bounds.Local.moment_add,
      `BoundaryDomains.Bounds.Local.sample_four,
      `BoundaryDomains.Bounds.Local.weights_positive,
      `BoundaryDomains.Bounds.Local.sample_bound,
      `BoundaryDomains.Bounds.Local.mass_sum,
      `BoundaryDomains.Bounds.Local.incident_budget,
      `BoundaryDomains.Bounds.Local.uniform_budget]
  requireSteps index `BoundaryDomains.Bounds.Local.sharp_close_output
    [`BoundaryDomains.Bounds.Local.sharp_lifted_cross,
      `BoundaryDomains.Bounds.Local.lifted_lower,
      `BoundaryDomains.Bounds.Local.sharp_height,
      `BoundaryDomains.Bounds.Local.finish_squared,
      `BoundaryDomains.Bounds.grouped_blocks]
  requireSteps index `BoundaryDomains.Bounds.Local.simultaneous_loss
    [`BoundaryDomains.Bounds.Local.fixed_rule,
      `BoundaryDomains.Bounds.Local.gibbs_positive,
      `BoundaryDomains.Bounds.Local.gibbs_total,
      `BoundaryDomains.Bounds.Local.expected_loss,
      `BoundaryDomains.Bounds.Local.word_count,
      `BoundaryDomains.Bounds.Local.mass_sum,
      `BoundaryDomains.Bounds.Local.gibbs_peak,
      `BoundaryDomains.Bounds.Local.log_factor]
  requireSteps index `BoundaryDomains.Bounds.LocalIndex.coordinate_length
    [`BoundaryDomains.Bounds.LocalIndex.smith_changes]
  requireSteps index `BoundaryDomains.Bounds.LocalIndex.independent_length
    [`BoundaryDomains.Bounds.LocalIndex.independent_inputs,
      `BoundaryDomains.Bounds.LocalIndex.split_input,
      `BoundaryDomains.Bounds.LocalIndex.input_zero]
  requireSteps index `BoundaryDomains.Bounds.LocalIndex.local_smith
    [`BoundaryDomains.Bounds.LocalIndex.factor_count,
      `BoundaryDomains.Bounds.LocalIndex.sorted_changes,
      `BoundaryDomains.Bounds.LocalIndex.smith_changes,
      `BoundaryDomains.Bounds.LocalIndex.depths_unchanged]
  requireSteps index `BoundaryDomains.Bounds.LocalIndex.shared_extremes
    [`BoundaryDomains.Bounds.LocalIndex.repeated_length,
      `BoundaryDomains.Bounds.LocalIndex.coordinate_length,
      `BoundaryDomains.Bounds.LocalIndex.independent_length,
      `BoundaryDomains.Bounds.LocalIndex.coordinate_support]
  requireSteps index `BoundaryDomains.Bounds.LocalIndex.sorted_changes
    [`BoundaryDomains.Bounds.LocalIndex.square_integral,
      `BoundaryDomains.Bounds.LocalIndex.transfer_pivots,
      `BoundaryDomains.Bounds.LocalIndex.normal_pivot,
      `BoundaryDomains.Bounds.LocalIndex.correct_pivots]
  requireSteps index `BoundaryDomains.Bounds.LocalIndex.square_integral
    [`BoundaryDomains.Bounds.LocalIndex.complete_rows,
      `BoundaryDomains.Bounds.LocalIndex.split_surjection]
  requireSteps index `BoundaryDomains.Bounds.LogPotential.absolute_prices
    [`BoundaryDomains.Bounds.LogPotential.absolute_degree,
      `BoundaryDomains.Bounds.LogPotential.normalized_extension,
      `BoundaryDomains.Bounds.LogPotential.descent]
  requireSteps index `BoundaryDomains.Bounds.LogPotential.absolute_product
    [`BoundaryDomains.Bounds.LogPotential.absolute_degree]
  requireSteps index `BoundaryDomains.Bounds.LogPotential.integral_formula
    [`BoundaryDomains.Bounds.LogPotential.positive_primitive,
      `BoundaryDomains.Bounds.LogPotential.primitive_part,
      `BoundaryDomains.Bounds.LogPotential.polynomial_height,
      `BoundaryDomains.Bounds.LogPotential.generator_height,
      `BoundaryDomains.Bounds.LogPotential.generator_factor,
      `BoundaryDomains.Bounds.LogPotential.generator_logs,
      `BoundaryDomains.Bounds.LogPotential.conjugate_height,
      `BoundaryDomains.Bounds.LogPotential.embedding_height_formula,
      `BoundaryDomains.Bounds.LogPotential.denominator_product,
      `BoundaryDomains.Bounds.LogPotential.local_contribution,
      `BoundaryDomains.Bounds.LogPotential.primitive_gauss,
      `BoundaryDomains.Bounds.LogPotential.gauss_product,
      `BoundaryDomains.Bounds.LogPotential.logarithm_extension,
      `BoundaryDomains.Bounds.LogPotential.finite_tower,
      `BoundaryDomains.Bounds.LogPotential.arch_tower]
  requireSteps index `BoundaryDomains.Bounds.LogPotential.local_degree_bound
    [`BoundaryDomains.Bounds.LogPotential.base_height,
      `BoundaryDomains.Bounds.LogPotential.absolute_embedding,
      `BoundaryDomains.Bounds.LogPotential.normalized_extension]
  requireSteps index `BoundaryDomains.Bounds.LogPotential.rational_height
    [`BoundaryDomains.Bounds.LogPotential.absolute_degree]
  requireSteps index `BoundaryDomains.Bounds.Loss.free_alternative
    [`BoundaryDomains.Bounds.Loss.line_zero,
      `BoundaryDomains.Bounds.Loss.line_free]
  requireSteps index `BoundaryDomains.Bounds.Loss.line_losses
    [`BoundaryDomains.Bounds.Loss.line_price,
      `BoundaryDomains.Bounds.Loss.line_rank,
      `BoundaryDomains.Bounds.Loss.line_norm,
      `BoundaryDomains.Bounds.Loss.line_soft,
      `BoundaryDomains.Bounds.Loss.moving_unit,
      `BoundaryDomains.Bounds.Loss.first_unit]
  requireSteps index `BoundaryDomains.Bounds.Loss.no_reverse_constant
    [`BoundaryDomains.Bounds.Loss.line_units,
      `BoundaryDomains.Bounds.Loss.line_score,
      `BoundaryDomains.Bounds.Loss.line_soft,
      `BoundaryDomains.Bounds.Loss.line_price]
  requireSteps index `BoundaryDomains.Bounds.Loss.origin_member
    [`BoundaryDomains.fits_zero,
      `BoundaryDomains.Bounds.Loss.region_iff,
      `BoundaryDomains.Bounds.Loss.zero_price,
      `BoundaryDomains.Plateau.operator_bound,
      `BoundaryDomains.traceError_nonneg,
      `BoundaryDomains.Plateau.total_error]
  requireSteps index `BoundaryDomains.Bounds.Oriented.orientation_gap
    [`BoundaryDomains.Bounds.Oriented.reverse_star,
      `BoundaryDomains.Bounds.Oriented.outward_bound,
      `BoundaryDomains.Bounds.Oriented.outward_witness,
      `BoundaryDomains.Bounds.Oriented.inward_bound,
      `BoundaryDomains.Bounds.Oriented.inward_witness,
      `BoundaryDomains.Bounds.Oriented.scalar_count]
  requireSteps index `BoundaryDomains.Bounds.Petersen.incidence_form
    [`BoundaryDomains.Bounds.Petersen.split_spaces,
      `BoundaryDomains.Bounds.Petersen.incidence_sums]
  requireSteps index `BoundaryDomains.Bounds.Petersen.incidence_positive
    [`BoundaryDomains.Bounds.Petersen.incidence_products,
      `BoundaryDomains.Bounds.Weighted.whole_gram,
      `BoundaryDomains.Bounds.Petersen.incidence_form]
  requireSteps index `BoundaryDomains.Bounds.Petersen.split_spaces
    [`BoundaryDomains.Bounds.Petersen.incidence_sums,
      `BoundaryDomains.Bounds.Petersen.constant_moment,
      `BoundaryDomains.Bounds.Petersen.incidence_products,
      `BoundaryDomains.Bounds.Petersen.three_actions]
  requireSteps index `BoundaryDomains.Bounds.Petersen.three_actions
    [`BoundaryDomains.Bounds.Petersen.incidence_degrees,
      `BoundaryDomains.Bounds.Petersen.constant_moment,
      `BoundaryDomains.Bounds.Petersen.incidence_sums,
      `BoundaryDomains.Bounds.Petersen.incidence_products]
  requireSteps index `BoundaryDomains.Bounds.Port.hard_columns
    [`BoundaryDomains.Bounds.Port.is_hard,
      `BoundaryDomains.Bounds.Port.test_iff]
  requireSteps index `BoundaryDomains.Bounds.Port.port_clique
    [`BoundaryDomains.Bounds.Port.test_iff,
      `BoundaryDomains.Bounds.Port.is_hard]
  requireSteps index `BoundaryDomains.Bounds.Port.width_degree
    [`BoundaryDomains.Bounds.Port.hard_columns,
      `BoundaryDomains.Bounds.Port.metric_count]
  requireSteps index `BoundaryDomains.Bounds.Reduction.chain_length
    [`BoundaryDomains.Bounds.Reduction.step_rank]
  requireSteps index `BoundaryDomains.Bounds.Reduction.complex_descent
    [`BoundaryDomains.Bounds.Reduction.extend_affine,
      `BoundaryDomains.Bounds.Reduction.terminal_chain,
      `BoundaryDomains.Bounds.Reduction.chain_length,
      `BoundaryDomains.Bounds.Reduction.terminal_complex,
      `BoundaryDomains.Bounds.Reduction.terminal_kernel,
      `BoundaryDomains.Bounds.Reduction.singular_shift,
      `BoundaryDomains.Bounds.Reduction.hermitian_count]
  requireSteps index `BoundaryDomains.Bounds.Reduction.complex_shift_exists
    [`BoundaryDomains.Bounds.Reduction.terminal_complex,
      `BoundaryDomains.Bounds.Reduction.kernel_step,
      `BoundaryDomains.Bounds.Reduction.top_of_singular]
  requireSteps index `BoundaryDomains.Bounds.Reduction.complex_support_dimension
    [`BoundaryDomains.Bounds.Reduction.hermitian_count,
      `BoundaryDomains.Bounds.Reduction.support_retraction,
      `BoundaryDomains.Bounds.Reduction.read_complex]
  requireSteps index `BoundaryDomains.Bounds.Reduction.full_gram_minimum
    [`BoundaryDomains.Bounds.Reduction.full_gram,
      `BoundaryDomains.Bounds.Reduction.rank_factor,
      `BoundaryDomains.Bounds.Reduction.block_split,
      `BoundaryDomains.Bounds.Reduction.block_columns]
  requireSteps index `BoundaryDomains.Bounds.Reduction.joint_completion
    [`BoundaryDomains.Bounds.Reduction.full_gram_blocks,
      `BoundaryDomains.Bounds.Reduction.full_gram,
      `BoundaryDomains.Bounds.Reduction.block_columns]
  requireSteps index `BoundaryDomains.Bounds.Reduction.no_infinite_shifts
    [`BoundaryDomains.Bounds.Reduction.chain_length]
  requireSteps index `BoundaryDomains.Bounds.Reduction.no_triangle_completion
    [`BoundaryDomains.Bounds.Reduction.full_gram_blocks,
      `BoundaryDomains.Bounds.Bag.triangle_inconsistent]
  requireSteps index `BoundaryDomains.Bounds.Reduction.real_descent
    [`BoundaryDomains.Bounds.Reduction.extend_affine,
      `BoundaryDomains.Bounds.Reduction.terminal_chain,
      `BoundaryDomains.Bounds.Reduction.chain_length,
      `BoundaryDomains.Bounds.Reduction.terminal_real,
      `BoundaryDomains.Bounds.Reduction.terminal_kernel,
      `BoundaryDomains.Bounds.Reduction.singular_shift,
      `BoundaryDomains.Bounds.Reduction.symmetric_count]
  requireSteps index `BoundaryDomains.Bounds.Reduction.real_shift_exists
    [`BoundaryDomains.Bounds.Reduction.terminal_real,
      `BoundaryDomains.Bounds.Reduction.kernel_step,
      `BoundaryDomains.Bounds.Reduction.top_of_singular]
  requireSteps index `BoundaryDomains.Bounds.Reduction.real_support_dimension
    [`BoundaryDomains.Bounds.Reduction.symmetric_count,
      `BoundaryDomains.Bounds.Reduction.support_retraction,
      `BoundaryDomains.Bounds.Reduction.read_real]
  requireSteps index `BoundaryDomains.Bounds.Schur.rejection_certificate
    [`BoundaryDomains.Bounds.Schur.same_edge_test,
      `BoundaryDomains.Bounds.Schur.edge_certificate,
      `BoundaryDomains.Bounds.Schur.present_image,
      `BoundaryDomains.Bounds.Schur.residual_correct,
      `BoundaryDomains.FiniteTest.residual_iff,
      `BoundaryDomains.FiniteTest.integer_criterion,
      `BoundaryDomains.Bounds.Schur.quad_nonneg]
  requireSteps index `BoundaryDomains.Bounds.Schur.same_edge_test
    [`BoundaryDomains.FiniteVerify.value_edge,
      `BoundaryDomains.Bounds.Schur.residual_correct]
  requireSteps index `BoundaryDomains.Bounds.Sparse.six_count_bound
    [`BoundaryDomains.Bounds.Sparse.six_minimum,
      `BoundaryDomains.Bounds.Sparse.six_strict_slack,
      `BoundaryDomains.Bounds.Sparse.six_floor,
      `BoundaryDomains.Bounds.Reduction.complex_frames,
      `BoundaryDomains.Bounds.Reduction.complex_count,
      `BoundaryDomains.Bounds.Sparse.six_equations,
      `BoundaryDomains.Bounds.Sparse.six_edge_count]
  requireSteps index `BoundaryDomains.Bounds.Sparse.six_minimum
    [`BoundaryDomains.Bounds.Sparse.six_ports,
      `BoundaryDomains.Bounds.Sparse.six_hard,
      `BoundaryDomains.Bounds.Sparse.six_soft,
      `BoundaryDomains.Bounds.Sparse.six_direction]
  requireSteps index `BoundaryDomains.Bounds.Spectral.cut_finite
    [`BoundaryDomains.Bounds.Spectral.cut_size]
  requireSteps index `BoundaryDomains.Bounds.Spectral.edge_pair
    [`BoundaryDomains.Bounds.Spectral.lifted_addition,
      `BoundaryDomains.Bounds.Spectral.addition_norm,
      `BoundaryDomains.Bounds.Spectral.addition_positive,
      `BoundaryDomains.Bounds.Spectral.addition_trace,
      `BoundaryDomains.Bounds.Spectral.singular_trace]
  requireSteps index `BoundaryDomains.Bounds.Spectral.edgewise_graph
    [`BoundaryDomains.Bounds.Spectral.edgewise_reconstruction,
      `BoundaryDomains.Bounds.Spectral.edge_number_eq]
  requireSteps index `BoundaryDomains.Bounds.Spectral.edgewise_reconstruction
    [`BoundaryDomains.Bounds.Spectral.frame_input,
      `BoundaryDomains.Bounds.Spectral.corrected_positive,
      `BoundaryDomains.Bounds.Spectral.corrected_edges,
      `BoundaryDomains.Bounds.Spectral.corrected_diagonal,
      `BoundaryDomains.Bounds.Spectral.high_degree,
      `BoundaryDomains.Bounds.Spectral.high_trace,
      `BoundaryDomains.Bounds.Spectral.normalize_eq_one,
      `BoundaryDomains.Bounds.Spectral.block_positive,
      `BoundaryDomains.Bounds.Spectral.block_norm_bound,
      `BoundaryDomains.Bounds.Spectral.roots_le,
      `BoundaryDomains.Bounds.Spectral.roots_trace,
      `BoundaryDomains.Bounds.Spectral.root_support]
  requireSteps index `BoundaryDomains.Bounds.Spectral.empty_log
    [`BoundaryDomains.Bounds.Spectral.one_row,
      `BoundaryDomains.Bounds.Spectral.single_value,
      `BoundaryDomains.Bounds.Spectral.finite_reading,
      `BoundaryDomains.Bounds.Spectral.above_pos]
  requireSteps index `BoundaryDomains.Bounds.Spectral.finite_diagonal
    [`BoundaryDomains.Bounds.Spectral.gram_cost_le,
      `BoundaryDomains.Bounds.Spectral.gram_diagonal,
      `BoundaryDomains.Bounds.Spectral.diagonal_gram,
      `BoundaryDomains.Bounds.Spectral.above_pos,
      `BoundaryDomains.Bounds.Spectral.cut_width,
      `BoundaryDomains.Bounds.Spectral.cut_size,
      `BoundaryDomains.Bounds.Spectral.count_above,
      `BoundaryDomains.Bounds.Spectral.first_labels]
  requireSteps index `BoundaryDomains.Bounds.Spectral.high_trace
    [`BoundaryDomains.Bounds.Spectral.rank_sum_le,
      `BoundaryDomains.Bounds.Spectral.trace_above,
      `BoundaryDomains.Bounds.Spectral.truncate,
      `BoundaryDomains.Bounds.Spectral.addition_trace_bound,
      `BoundaryDomains.Bounds.Spectral.normalize_contraction]
  requireSteps index `BoundaryDomains.Bounds.Weighted.certified_graph
    [`BoundaryDomains.Bounds.Weighted.realized_graph,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.Weighted.label_certificate,
      `BoundaryDomains.Bounds.Expansion.count]
  requireSteps index `BoundaryDomains.Bounds.Weighted.negative_budget
    [`BoundaryDomains.Bounds.Weighted.whole_gram,
      `BoundaryDomains.Bounds.Weighted.one_copy,
      `BoundaryDomains.Bounds.Petersen.standard_frames,
      `BoundaryDomains.Bounds.frame_projection,
      `BoundaryDomains.Bounds.frame_overlap,
      `BoundaryDomains.Bounds.Weighted.whole_parameters]
  requireSteps index `BoundaryDomains.Bounds.Weighted.one_copy
    [`BoundaryDomains.Bounds.Weighted.complete_copies]
  requireSteps index `BoundaryDomains.Bounds.Weighted.whole_moment
    [`BoundaryDomains.Bounds.Weighted.whole_parameters,
      `BoundaryDomains.Bounds.weighted_certificate,
      `BoundaryDomains.Bounds.Weighted.whole_gram,
      `BoundaryDomains.Bounds.Weighted.complete_copies]
  requireSteps index `BoundaryDomains.Bounds.WindowPadding.deficit_formula
    [`BoundaryDomains.Bounds.optimum_mul_order]
  requireSteps index `BoundaryDomains.Bounds.WindowPadding.exact_block
    [`BoundaryDomains.Bounds.WindowPadding.clear_lcm,
      `BoundaryDomains.Bounds.WindowPadding.clear_repeat,
      `BoundaryDomains.Bounds.WindowPadding.clear_pair]
  requireSteps index `BoundaryDomains.Bounds.WindowPadding.full_cap
    [`BoundaryDomains.deficit_zero_iff,
      `BoundaryDomains.optimum_le_capped,
      `BoundaryDomains.capped_le]
  requireSteps index `BoundaryDomains.Bounds.WindowPadding.rational_loss
    [`BoundaryDomains.Bounds.WindowPadding.grid_below_budget,
      `BoundaryDomains.Bounds.WindowPadding.witness_error,
      `BoundaryDomains.Bounds.WindowPadding.zero_padded,
      `BoundaryDomains.Bounds.WindowPadding.clear_lcm]
  requireSteps index `BoundaryDomains.Bounds.WindowPadding.residue_values
    [`BoundaryDomains.deficit_subadditive,
      `BoundaryDomains.period_of_descent,
      `BoundaryDomains.TailPeriod.iterate]
  requireSteps index `BoundaryDomains.Bounds.Worst.aspect_iff
    [`BoundaryDomains.Bounds.Worst.point_distance]
  requireSteps index `BoundaryDomains.Bounds.Worst.fresh_radius
    [`BoundaryDomains.Bounds.energy_diff,
      `BoundaryDomains.Bounds.withColor_pair]
  requireSteps index `BoundaryDomains.Bounds.Worst.gram_column_bound
    [`BoundaryDomains.Bounds.Reduction.full_gram_blocks,
      `BoundaryDomains.Bounds.Worst.GramFits.cost]
  requireSteps index `BoundaryDomains.Bounds.Worst.gram_maximum
    [`BoundaryDomains.Bounds.Worst.gram_nonempty,
      `BoundaryDomains.Bounds.Worst.empty_edges,
      `BoundaryDomains.Bounds.Worst.gram_value_bound,
      `BoundaryDomains.Bounds.Worst.gram_column_bound]
  requireSteps index `BoundaryDomains.Bounds.Worst.labels_iff
    [`BoundaryDomains.Bounds.Worst.component_test,
      `BoundaryDomains.Bounds.Worst.Test.graph_bound,
      `BoundaryDomains.Bounds.Worst.Test.component_subset,
      `BoundaryDomains.Bounds.Worst.Test.same_group,
      `BoundaryDomains.Bounds.Worst.component_eq]
  requireSteps index `BoundaryDomains.Bounds.Worst.metric_affine_bound
    [`BoundaryDomains.Bounds.Worst.affine_chart,
      `BoundaryDomains.subspace_columns,
      `BoundaryDomains.Bounds.Worst.affine_distances,
      `BoundaryDomains.Bounds.Worst.MetricFits.cost]
  requireSteps index `BoundaryDomains.Bounds.Worst.metric_maximum
    [`BoundaryDomains.Bounds.Worst.metric_nonempty,
      `BoundaryDomains.Bounds.Worst.fresh_table,
      `BoundaryDomains.Bounds.Worst.metric_value_bound,
      `BoundaryDomains.Bounds.Worst.metric_affine_bound]
  requireSteps index `BoundaryDomains.Bounds.Worst.metric_window
    [`BoundaryDomains.Bounds.Worst.point_distance,
      `BoundaryDomains.Bounds.energy_entries,
      `BoundaryDomains.Bounds.Worst.distance_window]
  requireSteps index `BoundaryDomains.Bounds.Worst.same_radius
    [`BoundaryDomains.Bounds.withColor_energy,
      `BoundaryDomains.Bounds.Worst.fresh_radius,
      `BoundaryDomains.Bounds.withColor_pair]
  requireSteps index `BoundaryDomains.Bounds.Worst.universal_costs
    [`BoundaryDomains.Bounds.Worst.gram_maximum,
      `BoundaryDomains.Bounds.Worst.metric_maximum]
  requireSteps index `BoundaryDomains.Bounds.lost_phase
    [`BoundaryDomains.Bounds.phase_flip]
  requireSteps index `BoundaryDomains.Bounds.range_frame_iff
    [`BoundaryDomains.IsProjection.basis,
      `BoundaryDomains.Bounds.frame_projection]
  requireSteps index `BoundaryDomains.Bounds.range_overlap
    [`BoundaryDomains.IsProjection.basis,
      `BoundaryDomains.Bounds.Anchor.frame_change]
  requireSteps index `BoundaryDomains.Bounds.symmetric_local_frames
    [`BoundaryDomains.Bounds.common_frames,
      `BoundaryDomains.Bounds.orientation_choice,
      `BoundaryDomains.Bounds.orientation_unique,
      `BoundaryDomains.Bounds.reverse_cross]
  requireSteps index `BoundaryDomains.Bounds.Schur.certified_check
    [`BoundaryDomains.Bounds.Schur.check_iff,
      `BoundaryDomains.Bounds.Schur.rational_rejection,
      `BoundaryDomains.Bounds.Schur.certified_inspect]
  requireSteps index `BoundaryDomains.Bounds.Schur.certified_inspect
    [`BoundaryDomains.Bounds.Schur.inspect_iff,
      `BoundaryDomains.Bounds.Schur.positive_block,
      `BoundaryDomains.Bounds.Schur.reject_coordinates,
      `BoundaryDomains.Bounds.Schur.state_bound,
      `BoundaryDomains.Bounds.Schur.work_size]
  requireSteps index `BoundaryDomains.Bounds.Schur.edge_certificate
    [`BoundaryDomains.Bounds.Schur.edge_bits,
      `BoundaryDomains.Bounds.Schur.residual_entry,
      `BoundaryDomains.Bounds.Schur.scaled_product,
      `BoundaryDomains.Bounds.Schur.scalar_gram,
      `BoundaryDomains.Bounds.Schur.certified_inspect,
      `BoundaryDomains.Bounds.Schur.edge_correct]
  requireSteps index `BoundaryDomains.Bounds.Schur.grid_edge
    [`BoundaryDomains.Bounds.Schur.digits_boxed,
      `BoundaryDomains.Bounds.Schur.digits_embed,
      `BoundaryDomains.Bounds.Schur.edge_real,
      `BoundaryDomains.Bounds.Schur.real_formula,
      `BoundaryDomains.Bounds.Schur.rational_rejection,
      `BoundaryDomains.Bounds.Schur.edge_certificate,
      `BoundaryDomains.Bounds.Schur.caps_state,
      `BoundaryDomains.Bounds.Schur.caps_work]
  requireSteps index `BoundaryDomains.Bounds.Schur.grid_enumeration
    [`BoundaryDomains.Bounds.Schur.grid_eq,
      `BoundaryDomains.Bounds.Schur.grid_accepted,
      `BoundaryDomains.Bounds.Schur.residual_correct,
      `BoundaryDomains.Bounds.TriangleGrid.enumeration,
      `BoundaryDomains.Bounds.TriangleGrid.search_exact,
      `BoundaryDomains.Bounds.TriangleGrid.trial_size]
  requireSteps index `BoundaryDomains.Bounds.Schur.inspect_iff
    [`BoundaryDomains.Bounds.Schur.accepted_psd,
      `BoundaryDomains.Bounds.Schur.successful_loss,
      `BoundaryDomains.Bounds.Schur.pivot_loss,
      `BoundaryDomains.Bounds.Schur.reject_coordinates,
      `BoundaryDomains.Bounds.Schur.failed_gate,
      `BoundaryDomains.Bounds.Schur.zero_failure,
      `BoundaryDomains.Bounds.Schur.reverse_pivot,
      `BoundaryDomains.Bounds.Schur.reverse_quad]
  requireSteps index `BoundaryDomains.Bounds.Schur.intermediate_size
    [`BoundaryDomains.Bounds.Schur.sweep_ratio,
      `BoundaryDomains.Bounds.Schur.ratio_size,
      `BoundaryDomains.Bounds.Schur.minor_image,
      `BoundaryDomains.Bounds.Schur.minor_norm,
      `BoundaryDomains.Bounds.Schur.minor_bound,
      `BoundaryDomains.Bounds.Schur.factorial_bound,
      `BoundaryDomains.Bounds.Schur.count_permutations,
      `BoundaryDomains.Bounds.Schur.common_bound,
      `BoundaryDomains.Bounds.Schur.clearing_ratio,
      `BoundaryDomains.Bounds.Schur.principal_image,
      `BoundaryDomains.Bounds.Schur.principal_size,
      `BoundaryDomains.Bounds.Schur.padded_width,
      `BoundaryDomains.Bounds.Schur.reduced_bound]
  requireSteps index `BoundaryDomains.Bounds.Schur.minor_factorial
    [`BoundaryDomains.Bounds.Schur.factorial_bound,
      `BoundaryDomains.Bounds.Schur.cleared_estimate,
      `BoundaryDomains.Bounds.Schur.common_bound,
      `BoundaryDomains.Bounds.Schur.integral_bound]
  requireSteps index `BoundaryDomains.Bounds.Schur.pivot_cases
    [`BoundaryDomains.Bounds.Schur.tail_inspected,
      `BoundaryDomains.Bounds.Schur.gate_iff]
  requireSteps index `BoundaryDomains.Bounds.Schur.positive_block
    [`BoundaryDomains.Bounds.Schur.block_psd,
      `BoundaryDomains.Bounds.Schur.removed_psd,
      `BoundaryDomains.Bounds.Schur.inspected_zero,
      `BoundaryDomains.Bounds.Schur.sweep_identity]
  requireSteps index `BoundaryDomains.Bounds.Schur.rational_rejection
    [`BoundaryDomains.Bounds.Schur.rejected,
      `BoundaryDomains.Bounds.Schur.failed_gate,
      `BoundaryDomains.Bounds.Schur.zero_failure,
      `BoundaryDomains.Bounds.Schur.reverse_pivot,
      `BoundaryDomains.Bounds.Schur.rational_quad]
  requireSteps index `BoundaryDomains.Bounds.Schur.residual_correct
    [`BoundaryDomains.Bounds.Schur.inspect_iff,
      `BoundaryDomains.Bounds.Schur.present_hermitian,
      `BoundaryDomains.FiniteTest.residual_iff,
      `BoundaryDomains.FiniteTest.integer_criterion]
  requireSteps index `BoundaryDomains.Bounds.Schur.stage_lengths
    [`BoundaryDomains.Bounds.Schur.state_bound,
      `BoundaryDomains.Bounds.Schur.intermediate_size,
      `BoundaryDomains.Bounds.Schur.work_profile,
      `BoundaryDomains.Bounds.Schur.update_trace,
      `BoundaryDomains.Bounds.Schur.work_values,
      `BoundaryDomains.Bounds.Schur.raw_product,
      `BoundaryDomains.Bounds.Schur.raw_sum,
      `BoundaryDomains.Bounds.Schur.raw_quotient,
      `BoundaryDomains.Bounds.Schur.raw_difference]
  requireSteps index `BoundaryDomains.Bounds.Schur.sweep_ratio
    [`BoundaryDomains.Bounds.Schur.sweep_identity,
      `BoundaryDomains.Bounds.Schur.new_pivot,
      `BoundaryDomains.Bounds.Schur.residual_step,
      `BoundaryDomains.Bounds.Schur.border_one,
      `BoundaryDomains.Bounds.Schur.border_two,
      `BoundaryDomains.Bounds.Schur.border_factor,
      `BoundaryDomains.Bounds.Schur.packed_step]
  requireSteps index `BoundaryDomains.Bounds.Schur.test_real
    [`BoundaryDomains.Bounds.Schur.edge_correct,
      `BoundaryDomains.Bounds.Schur.edge_real,
      `BoundaryDomains.Bounds.Schur.real_formula,
      `BoundaryDomains.FiniteTest.integral_edge]
  requireSteps index `BoundaryDomains.Bounds.Weighted.constant_ports
    [`BoundaryDomains.Bounds.Weighted.copy_row,
      `BoundaryDomains.Bounds.Weighted.label_count,
      `BoundaryDomains.Bounds.Weighted.constant_data]
  requireSteps index `BoundaryDomains.Bounds.Weighted.port_growth
    [`BoundaryDomains.Bounds.Weighted.constant_data,
      `BoundaryDomains.Bounds.Weighted.constant_word,
      `BoundaryDomains.Bounds.Weighted.polynomial_small,
      `BoundaryDomains.Bounds.Weighted.constant_ports,
      `BoundaryDomains.Bounds.Weighted.copy_row,
      `BoundaryDomains.FiniteTest.binary_size]
  requireSteps index `BoundaryDomains.Bounds.Weighted.weight_injective
    [`BoundaryDomains.FiniteTest.binary_prefix]
  requireSteps index `BoundaryDomains.Bounds.budget_remainder
    [`BoundaryDomains.Bounds.padding,
      `BoundaryDomains.peakRank_superadditive]
  requireSteps index `BoundaryDomains.Bounds.hard_group_frames
    [`BoundaryDomains.subspace_columns,
      `BoundaryDomains.Bounds.symmetric_frames,
      `BoundaryDomains.Bounds.common_frames]
  requireSteps index `BoundaryDomains.Bounds.Worst.metric_output
    [`BoundaryDomains.Bounds.no_contraction,
      `BoundaryDomains.Bounds.Worst.metric_window,
      `BoundaryDomains.Bounds.Worst.aspect_iff,
      `BoundaryDomains.Bounds.Worst.point_distance,
      `BoundaryDomains.Bounds.Worst.finite_groups,
      `BoundaryDomains.Bounds.Worst.edge_list]
  requireSteps index `BoundaryDomains.Bounds.Worst.metric_budget
    [`BoundaryDomains.Bounds.Worst.metric_output,
      `BoundaryDomains.Bounds.Worst.MetricFits.cost]
  requireSteps index `BoundaryDomains.Bounds.compress
    [`BoundaryDomains.Bounds.uniform_error,
      `BoundaryDomains.Bounds.common_frames,
      `BoundaryDomains.Bounds.radial_relative]
  requireSteps index `BoundaryDomains.Bounds.Flow.rank_barrier
    [`BoundaryDomains.Bounds.Flow.rank_step,
      `BoundaryDomains.grid_lock,
      `BoundaryDomains.optimum_attained]
  requireSteps index `BoundaryDomains.Payment.amplify_proj
    [`BoundaryDomains.map_projection,
      `BoundaryDomains.amplify_star,
      `BoundaryDomains.amplify_mul]
  requireSteps index `BoundaryDomains.Compiler.basis_at_rank
    [`BoundaryDomains.Factor.amplified_basis]
  requireSteps index `BoundaryDomains.Compiler.amplified_entries
    [`BoundaryDomains.Factor.repeat_field,
      `BoundaryDomains.Factor.repeat_eq]
  requireSteps index `BoundaryDomains.Compiler.amplified_clique
    [`BoundaryDomains.Payment.amplify_proj]
  requireSteps index `BoundaryDomains.Controller.UnitStream.tail_index
    [`BoundaryDomains.Controller.UnitStream.tail_time]
  requireSteps index `BoundaryDomains.Bounds.Panels.amplify_clique
    [`BoundaryDomains.Compiler.amplified_clique]
  requireSteps index `BoundaryDomains.Bounds.Panels.display_repeat
    [`BoundaryDomains.Compiler.amplified_clique,
      `BoundaryDomains.Payment.amplify_proj,
      `BoundaryDomains.Compiler.amplified_entries]
  requireSteps index `BoundaryDomains.Bounds.Panels.write_diagram
    [`BoundaryDomains.Compiler.amplified_clique,
      `BoundaryDomains.Payment.amplify_proj,
      `BoundaryDomains.Compiler.amplified_entries]
  requireSteps index `BoundaryDomains.Bounds.Panels.rank_pair
    [`BoundaryDomains.Compiler.basis_at_rank]
  requireSteps index `BoundaryDomains.Bounds.Panels.repeated_tuple
    [`BoundaryDomains.Compiler.basis_at_rank]
  requireSteps index `BoundaryDomains.Bounds.Panels.lift_residue
    [`BoundaryDomains.Compiler.basis_at_rank]
  requireSteps index `BoundaryDomains.Bounds.Panels.attach_pair
    [`BoundaryDomains.Compiler.basis_at_rank,
      `BoundaryDomains.Compiler.amplified_entries]
  requireSteps index `BoundaryDomains.Bounds.Capacity.six_rotation
    [`BoundaryDomains.Compiler.amplified_entries]
  requireSteps index `BoundaryDomains.Bounds.Capacity.realize_pair
    [`BoundaryDomains.Compiler.amplified_entries]
  requireSteps index `BoundaryDomains.Controller.InBox.rep
    [`BoundaryDomains.Compiler.amplified_entries,
      `BoundaryDomains.Factor.repeat_field]
  requireSteps index `BoundaryDomains.Payment.certified
    [`BoundaryDomains.Compiler.amplified_entries,
      `BoundaryDomains.Factor.repeat_field,
      `BoundaryDomains.Payment.checked_slots]
  requireSteps index `BoundaryDomains.Controller.ContestData.owner_test
    [`BoundaryDomains.Controller.owner_membership]
  requireSteps index `BoundaryDomains.Bounds.Capacity.plain_feasible
    [`BoundaryDomains.Bounds.Panels.Action.feasible]
  requireSteps index `BoundaryDomains.Bounds.Anchor.radial_length
    [`BoundaryDomains.Bounds.one_sided_length]
  requireSteps index `BoundaryDomains.Bounds.energy_continuous
    [`BoundaryDomains.Bounds.pair_continuous]
  requireSteps index `BoundaryDomains.Bounds.Congruence.local_nat
    [`BoundaryDomains.Bounds.Congruence.local_int]
  requireSteps index `BoundaryDomains.Bounds.no_contraction
    [`BoundaryDomains.Bounds.withColor_energy,
      `BoundaryDomains.Bounds.group_colors,
      `BoundaryDomains.Bounds.group_rank_le,
      `BoundaryDomains.Bounds.symmetric_frames]
  requireSteps index `BoundaryDomains.Bounds.uniform_error
    [`BoundaryDomains.Bounds.radial_relative,
      `BoundaryDomains.Bounds.radial_error]
  requireSteps index `BoundaryDomains.Bounds.Reduction.uniform_real
    [`BoundaryDomains.Bounds.Reduction.real_frames,
      `BoundaryDomains.Bounds.Reduction.real_count,
      `BoundaryDomains.Bounds.Reduction.minimal_support,
      `BoundaryDomains.Bounds.Reduction.symmetric_count]
  requireSteps index `BoundaryDomains.Bounds.Reduction.uniform_complex
    [`BoundaryDomains.Bounds.Reduction.complex_frames,
      `BoundaryDomains.Bounds.Reduction.complex_count,
      `BoundaryDomains.Bounds.Reduction.hermitian_count,
      `BoundaryDomains.Bounds.Reduction.singular_shift]
  requireSteps index `BoundaryDomains.Bounds.Reduction.distances
    [`BoundaryDomains.Bounds.Reduction.real_support,
      `BoundaryDomains.Bounds.Reduction.distance_gram,
      `BoundaryDomains.Bounds.Reduction.rank_factor]
  requireSteps index `BoundaryDomains.Bounds.Expanders.clusters
    [`BoundaryDomains.Bounds.Expanders.ten_bound,
      `BoundaryDomains.Bounds.Expanders.equal_fibers,
      `BoundaryDomains.Bounds.Expanders.good_draw,
      `BoundaryDomains.Bounds.Expanders.link_degree,
      `BoundaryDomains.Bounds.Expanders.link_cut,
      `BoundaryDomains.Bounds.cluster_of_expansion,
      `BoundaryDomains.Bounds.Expanders.on_subset,
      `BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.Expansion.poincare]
  requireSteps index `BoundaryDomains.Bounds.Sparse.metric_obstruction
    [`BoundaryDomains.Bounds.Expanders.clusters,
      `BoundaryDomains.Bounds.Simplex.signed_simplex,
      `BoundaryDomains.Bounds.ClusterTests.metric_lower,
      `BoundaryDomains.Bounds.Sparse.metric_degree,
      `BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.cluster_of_expansion,
      `BoundaryDomains.Bounds.Expansion.poincare]
  requireSteps index `BoundaryDomains.Bounds.Sparse.gram_obstruction
    [`BoundaryDomains.Bounds.Expanders.clusters,
      `BoundaryDomains.Bounds.ClusterTests.gram_lower,
      `BoundaryDomains.Bounds.standardFrame_cross,
      `BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.cluster_of_expansion,
      `BoundaryDomains.Bounds.Expansion.poincare]
  requireSteps index `BoundaryDomains.Bounds.Worst.real_gram
    [`BoundaryDomains.Bounds.bounded_frames,
      `BoundaryDomains.Bounds.Reduction.uniform_real,
      `BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.Sparse.gram_obstruction,
      `BoundaryDomains.Bounds.Worst.gram_enlargement,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.cluster_of_expansion,
      `BoundaryDomains.Bounds.Expanders.clusters]
  requireSteps index `BoundaryDomains.Bounds.Worst.complex_gram
    [`BoundaryDomains.Bounds.bounded_frames,
      `BoundaryDomains.Bounds.Reduction.uniform_complex,
      `BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.Worst.gram_enlargement,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.cluster_of_expansion,
      `BoundaryDomains.Bounds.Sparse.gram_obstruction,
      `BoundaryDomains.Bounds.Expanders.clusters]
  requireSteps index `BoundaryDomains.Bounds.Worst.metric
    [`BoundaryDomains.Bounds.no_contraction,
      `BoundaryDomains.Bounds.Reduction.distances,
      `BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.Sparse.metric_obstruction,
      `BoundaryDomains.Bounds.Worst.fresh_table,
      `BoundaryDomains.Bounds.Worst.two_points,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.cluster_of_expansion,
      `BoundaryDomains.Bounds.Expanders.clusters]
  requireSteps index `BoundaryDomains.Bounds.Weighted.fixed_graph
    [`BoundaryDomains.Bounds.weighted_certificate,
      `BoundaryDomains.Bounds.Weighted.test_graph,
      `BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.Weighted.rows_lower,
      `BoundaryDomains.Bounds.bounded_frames,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.Weighted.internal_oriented,
      `BoundaryDomains.Bounds.Expanders.on_subset]
  requireSteps index `BoundaryDomains.Bounds.Loss.region_theorem
    [`BoundaryDomains.Bounds.Loss.mixed_price,
      `BoundaryDomains.Bounds.Loss.mixed_error,
      `BoundaryDomains.Bounds.Loss.region_iff,
      `BoundaryDomains.trace_to_window]
  requireSteps index `BoundaryDomains.Bounds.Loss.region_copies
    [`BoundaryDomains.Bounds.Loss.choices_edges,
      `BoundaryDomains.Bounds.Loss.joint_marginal,
      `BoundaryDomains.Bounds.Loss.average_profile,
      `BoundaryDomains.Bounds.Loss.duplicate_profile]
  requireSteps index `BoundaryDomains.Bounds.Loss.two_losses
    [`BoundaryDomains.Bounds.Loss.region_theorem,
      `BoundaryDomains.Bounds.Loss.strict_member,
      `BoundaryDomains.spectral_penalty]
  requireSteps index `BoundaryDomains.Bounds.Loss.prescribed_orders
    [`BoundaryDomains.Program.slow_repetition,
      `BoundaryDomains.Bounds.Loss.padded_sample]
  requireSteps index `BoundaryDomains.Bounds.LogPotential.priced_limit
    [`BoundaryDomains.Bounds.LogPotential.scalar_bound,
      `BoundaryDomains.Bounds.LogPotential.extended_height,
      `BoundaryDomains.Bounds.LogPotential.pseudo_in_base,
      `BoundaryDomains.Bounds.LogPotential.integral_root]
  requireSteps index `BoundaryDomains.Bounds.LogPotential.moving
    [`BoundaryDomains.Bounds.LogPotential.small_kernel,
      `BoundaryDomains.Bounds.LogPotential.large_kernel,
      `BoundaryDomains.Bounds.LogPotential.sandwich]
  requireSteps index `BoundaryDomains.Bounds.Spectral.spectral_cap
    [`BoundaryDomains.Bounds.Spectral.truncate,
      `BoundaryDomains.Bounds.Spectral.pair_shift,
      `BoundaryDomains.Bounds.Spectral.input_witness,
      `BoundaryDomains.Bounds.Spectral.normalized_pair]
  requireSteps index `BoundaryDomains.Bounds.Spectral.spectral_cost
    [`BoundaryDomains.Bounds.Spectral.cut_table,
      `BoundaryDomains.Bounds.Spectral.mask_shift]
  requireSteps index `BoundaryDomains.Bounds.Spectral.spectral_readings
    [`BoundaryDomains.Bounds.Spectral.strict_table,
      `BoundaryDomains.Bounds.Spectral.rational_window,
      `BoundaryDomains.Bounds.LogPotential.moving,
      `BoundaryDomains.soft_invariant]
  requireSteps index `BoundaryDomains.Bounds.Spectral.algebraic_price_floor
    [`BoundaryDomains.Bounds.Spectral.alg_factor,
      `BoundaryDomains.Bounds.LogPotential.extended_height,
      `BoundaryDomains.Bounds.LogPotential.pseudo_in_base,
      `BoundaryDomains.Bounds.LogPotential.scalar_bound]
  requireSteps index `BoundaryDomains.Bounds.Loss.strict_face_example
    [`BoundaryDomains.RootTable.unit_example,
      `BoundaryDomains.Bounds.Loss.clone_law,
      `BoundaryDomains.Bounds.Loss.top_face_minimum]
  requireSteps index `BoundaryDomains.Bounds.Flow.flow_exists
    [`BoundaryDomains.Bounds.Flow.global_turn,
      `BoundaryDomains.Bounds.Continuation.compact_solution,
      `BoundaryDomains.Bounds.Continuation.uniform_step,
      `BoundaryDomains.Bounds.Continuation.walk_derivative,
      `BoundaryDomains.Bounds.Flow.stays_unitary,
      `BoundaryDomains.Bounds.Flow.orbit_derivative,
      `BoundaryDomains.Bounds.Flow.orbit_rank,
      `BoundaryDomains.Bounds.Flow.trace_drop,
      `BoundaryDomains.Bounds.Flow.mass_lower,
      `BoundaryDomains.Bounds.Flow.mass_upper]
  requireSteps index `BoundaryDomains.Bounds.Flow.lift_packing
    [`BoundaryDomains.Bounds.Flow.lift_table,
      `BoundaryDomains.Bounds.Flow.factor_mask,
      `BoundaryDomains.Bounds.Spectral.mask_shift,
      `BoundaryDomains.Bounds.Flow.cover_iso,
      `BoundaryDomains.Bounds.Flow.cover_projection,
      `BoundaryDomains.Bounds.Flow.cover_orth]
  requireSteps index `BoundaryDomains.Bounds.Inertia.factor_inertia
    [`BoundaryDomains.Bounds.Inertia.comparison,
      `BoundaryDomains.Bounds.Inertia.off_positive,
      `BoundaryDomains.Bounds.Inertia.extend_bound,
      `BoundaryDomains.Bounds.Inertia.adjoint_bound,
      `BoundaryDomains.Bounds.Inertia.remainder_range]
  requireSteps index `BoundaryDomains.Bounds.Flow.two_volumes
    [`BoundaryDomains.Bounds.Flow.moving_solution,
      `BoundaryDomains.Bounds.Continuation.global_linear,
      `BoundaryDomains.Bounds.Flow.reciprocal,
      `BoundaryDomains.Bounds.Flow.ambient_deriv,
      `BoundaryDomains.Bounds.Flow.image_identity,
      `BoundaryDomains.Bounds.Flow.leak_zero,
      `BoundaryDomains.Bounds.Flow.jacobi,
      `BoundaryDomains.Bounds.Flow.det_at_one,
      `BoundaryDomains.Bounds.Flow.sum_deriv,
      `BoundaryDomains.Bounds.Flow.log_det_deriv]
  requireSteps index `BoundaryDomains.Bounds.Flow.moving_solution
    [`BoundaryDomains.Bounds.Continuation.timed_curve,
      `BoundaryDomains.Bounds.Continuation.local_linear,
      `BoundaryDomains.Bounds.Flow.stationary_product]
  requireSteps index `BoundaryDomains.Bounds.Flow.time_cap
    [`BoundaryDomains.Bounds.Flow.last_le_mean,
      `BoundaryDomains.Bounds.Flow.value_antitone,
      `BoundaryDomains.Bounds.Flow.average_bound,
      `BoundaryDomains.Bounds.Flow.two_volumes,
      `BoundaryDomains.Bounds.Flow.integrated_cost,
      `BoundaryDomains.Bounds.Level.integrated,
      `BoundaryDomains.Bounds.Flow.spectral_height,
      `BoundaryDomains.Bounds.Flow.layer_packing,
      `BoundaryDomains.Bounds.Flow.discarded,
      `BoundaryDomains.Bounds.Flow.compressed_table,
      `BoundaryDomains.Bounds.Spectral.normalized_pair]
  requireSteps index `BoundaryDomains.Bounds.Flow.integrated_cost
    [`BoundaryDomains.Bounds.Flow.list_volume,
      `BoundaryDomains.Bounds.Flow.list_nonneg,
      `BoundaryDomains.Bounds.Flow.shifted_height,
      `BoundaryDomains.Bounds.Level.count_integral,
      `BoundaryDomains.Bounds.Flow.count_cut]
  requireSteps index `BoundaryDomains.Bounds.Flow.dynamical_gap
    [`BoundaryDomains.Bounds.Flow.terminal_eq,
      `BoundaryDomains.Bounds.Flow.Run.converges,
      `BoundaryDomains.Bounds.Flow.restricted_limit,
      `BoundaryDomains.Bounds.Flow.best_limit,
      `BoundaryDomains.Bounds.Flow.approximate_start,
      `BoundaryDomains.Bounds.Flow.time_cap,
      `BoundaryDomains.Bounds.Flow.extend_path,
      `BoundaryDomains.Bounds.Flow.extend_value,
      `BoundaryDomains.Bounds.Flow.lift_packing,
      `BoundaryDomains.Bounds.Flow.reading_distance,
      `BoundaryDomains.Bounds.Flow.trajectory_distance,
      `BoundaryDomains.Bounds.Flow.trace_distance,
      `BoundaryDomains.Bounds.Flow.velocity_lipschitz,
      `BoundaryDomains.fixed_order_limit,
      `BoundaryDomains.envelope_tendsto]
  requireSteps index `BoundaryDomains.Bounds.Flow.approximate_start
    [`BoundaryDomains.Bounds.Flow.global_path,
      `BoundaryDomains.Bounds.Flow.extend_path,
      `BoundaryDomains.Bounds.Flow.extend_value,
      `BoundaryDomains.Bounds.Flow.lift_packing,
      `BoundaryDomains.Bounds.Flow.rank_bounds,
      `BoundaryDomains.Bounds.Flow.reading_distance]
  requireSteps index `BoundaryDomains.Bounds.Flow.observation_cost
    [`BoundaryDomains.Bounds.Flow.probe_obstruction,
      `BoundaryDomains.Bounds.Flow.probe_large,
      `BoundaryDomains.Bounds.Flow.probe_remainder,
      `BoundaryDomains.Bounds.Flow.least_observes,
      `BoundaryDomains.Bounds.Flow.observe_strict,
      `BoundaryDomains.Bounds.Flow.start_run,
      `BoundaryDomains.Bounds.Flow.order_barrier,
      `BoundaryDomains.Bounds.Flow.cap_below,
      `BoundaryDomains.Bounds.Flow.rank_barrier,
      `BoundaryDomains.Bounds.Flow.time_cap]
  requireSteps index `BoundaryDomains.Bounds.Flow.unit_dynamics
    [`BoundaryDomains.RootTable.unit_example,
      `BoundaryDomains.Bounds.Flow.dynamical_gap,
      `BoundaryDomains.Bounds.Flow.fixed_window_readings]
  requireSteps index `BoundaryDomains.Bounds.Anchor.exact_subtraction
    [`BoundaryDomains.Bounds.Anchor.orders_iff,
      `BoundaryDomains.Bounds.Anchor.minimum_shift,
      `BoundaryDomains.Bounds.Anchor.scaled_test,
      `BoundaryDomains.Bounds.Anchor.point_to_gram,
      `BoundaryDomains.Bounds.Anchor.gram_to_point,
      `BoundaryDomains.Bounds.Anchor.read_points,
      `BoundaryDomains.Bounds.Anchor.build_points,
      `BoundaryDomains.Bounds.Anchor.residual_model,
      `BoundaryDomains.Bounds.Anchor.anchor_isometry,
      `BoundaryDomains.Bounds.Anchor.count_remaining,
      `BoundaryDomains.Bounds.Anchor.residual_perp,
      `BoundaryDomains.Bounds.Anchor.antipodal,
      `BoundaryDomains.Bounds.Anchor.signed_length]
  requireSteps index `BoundaryDomains.Bounds.Anchor.fixed_profile
    [`BoundaryDomains.Bounds.Anchor.read_frame,
      `BoundaryDomains.Bounds.Anchor.plot_frame,
      `BoundaryDomains.Bounds.Anchor.Represents.sum_trace,
      `BoundaryDomains.Bounds.Anchor.Represents.positive_dimension,
      `BoundaryDomains.Bounds.Anchor.frame_change,
      `BoundaryDomains.Bounds.Anchor.trace_cross,
      `BoundaryDomains.Bounds.Anchor.distance_matrix,
      `BoundaryDomains.Bounds.Anchor.read_points,
      `BoundaryDomains.Bounds.Anchor.build_points,
      `BoundaryDomains.IsProjection.basis]
  requireSteps index `BoundaryDomains.Bounds.Anchor.labels_simplex
    [`BoundaryDomains.Bounds.Anchor.label_system,
      `BoundaryDomains.Bounds.Anchor.dimension_budget,
      `BoundaryDomains.Bounds.Anchor.flat_labels,
      `BoundaryDomains.Bounds.Anchor.vertex_tag,
      `BoundaryDomains.Bounds.Anchor.simplex_coordinates,
      `BoundaryDomains.Bounds.Anchor.code,
      `BoundaryDomains.Bounds.Anchor.sign_family,
      `BoundaryDomains.Bounds.Anchor.fresh_word,
      `BoundaryDomains.Bounds.Anchor.sign_moment,
      `BoundaryDomains.Bounds.Anchor.moment_bound,
      `BoundaryDomains.Bounds.Anchor.Labels.independent]
  requireSteps index `BoundaryDomains.Bounds.Anchor.joint_conversion
    [`BoundaryDomains.Bounds.Anchor.labels_simplex,
      `BoundaryDomains.Bounds.Anchor.aspect_input,
      `BoundaryDomains.Bounds.Anchor.Labels.all_pairs,
      `BoundaryDomains.Bounds.Anchor.exact_subtraction]
  requireSteps index `BoundaryDomains.Bounds.Bridge.common_bounds
    [`BoundaryDomains.Bounds.Bridge.raised_test,
      `BoundaryDomains.Bounds.Bridge.corrections,
      `BoundaryDomains.Bounds.Bridge.tag_adjacent,
      `BoundaryDomains.Bounds.Bridge.edge_colors,
      `BoundaryDomains.Bounds.Bridge.signed_mean,
      `BoundaryDomains.Bounds.Bridge.mean_bound,
      `BoundaryDomains.Bounds.Bridge.read_gram,
      `BoundaryDomains.Bounds.Bridge.simplex_exists]
  requireSteps index `BoundaryDomains.Bounds.Bridge.common_scale
    [`BoundaryDomains.Bounds.Bridge.common_bounds,
      `BoundaryDomains.Bounds.Bridge.scaled_budget]
  requireSteps index `BoundaryDomains.Bounds.Port.fixed_distance
    [`BoundaryDomains.Bounds.Weighted.fixed_graph,
      `BoundaryDomains.Bounds.Bridge.common_scale,
      `BoundaryDomains.Bounds.Bridge.original_points,
      `BoundaryDomains.Bounds.Port.bundle_hard,
      `BoundaryDomains.Bounds.Port.diagonal_trace,
      `BoundaryDomains.Bounds.Weighted.rows_lower,
      `BoundaryDomains.Bounds.Port.dimension_extra,
      `BoundaryDomains.Bounds.Weighted.matching_upper,
      `BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.Port.weighted_metric,
      `BoundaryDomains.Bounds.Port.scalar_lower,
      `BoundaryDomains.Bounds.Weighted.internal_oriented,
      `BoundaryDomains.Bounds.Expanders.on_subset]
  requireSteps index `BoundaryDomains.Bounds.LocalIndex.diagonal_poles
    [`BoundaryDomains.Bounds.LocalIndex.integral_factors,
      `BoundaryDomains.Bounds.LocalIndex.factor_count,
      `BoundaryDomains.Bounds.LocalIndex.inputs_kernel,
      `BoundaryDomains.Bounds.LocalIndex.residues_onto,
      `BoundaryDomains.Bounds.LocalIndex.reduced_matrix,
      `BoundaryDomains.Bounds.LocalIndex.one_congruence]
  requireSteps index `BoundaryDomains.Bounds.LocalIndex.index_price
    [`BoundaryDomains.Bounds.LocalIndex.index_log,
      `BoundaryDomains.Bounds.LocalIndex.sum_pole,
      `BoundaryDomains.Bounds.LocalIndex.unit_pivot]
  requireSteps index `BoundaryDomains.Bounds.Bag.tree_gram
    [`BoundaryDomains.Bounds.Bag.one_bag,
      `BoundaryDomains.Bounds.Bag.rank_bag,
      `BoundaryDomains.Bounds.glue_factors,
      `BoundaryDomains.Bounds.Bag.residual_rank,
      `BoundaryDomains.Bounds.Bag.represent_four,
      `BoundaryDomains.Bounds.Bag.select_length,
      `BoundaryDomains.Bounds.Bag.gram_step]
  requireSteps index `BoundaryDomains.Bounds.Bag.sharp_unit_bag
    [`BoundaryDomains.Bounds.Bag.no_seven,
      `BoundaryDomains.Bounds.Bag.last_column,
      `BoundaryDomains.Bounds.Bag.length_witness,
      `BoundaryDomains.Bounds.Bag.extend_identity,
      `BoundaryDomains.Bounds.Bag.forced_length]
  requireSteps index `BoundaryDomains.Bounds.Flow.neutral_observation
    [`BoundaryDomains.Bounds.Flow.observation_cost,
      `BoundaryDomains.Joint.joint_realization,
      `BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair,
      `BoundaryDomains.Cubic.compose_window,
      `BoundaryDomains.WindowTransfer.strict_eq]
  requireSteps index `BoundaryDomains.Bounds.Flow.log_length
    [`BoundaryDomains.Bounds.Flow.flag_unit_speed,
      `BoundaryDomains.Bounds.Flow.flag_derivative,
      `BoundaryDomains.Bounds.Flow.flag_endpoint]
  requireSteps index `BoundaryDomains.Bounds.Budget.simultaneous_optimizations
    [`BoundaryDomains.Bounds.Budget.corrected_limit,
      `BoundaryDomains.Bounds.Budget.Trial.upper,
      `BoundaryDomains.Bounds.Budget.Trial.decay,
      `BoundaryDomains.Bounds.Budget.span_run,
      `BoundaryDomains.Bounds.Budget.individual_spread,
      `BoundaryDomains.Bounds.Budget.apply_budget,
      `BoundaryDomains.Bounds.Inertia.factor_inertia,
      `BoundaryDomains.Bounds.Budget.reduce_rank,
      `BoundaryDomains.Bounds.Budget.extreme_line,
      `BoundaryDomains.Bounds.Budget.positive_packing,
      `BoundaryDomains.Bounds.Budget.surviving_rank,
      `BoundaryDomains.Bounds.Budget.integrated_charge,
      `BoundaryDomains.Bounds.Budget.price_measurable]
  requireSteps index `BoundaryDomains.Bounds.Budget.finite_time_estimates
    [`BoundaryDomains.Bounds.Budget.balanced_rate,
      `BoundaryDomains.Bounds.Budget.attained_rate,
      `BoundaryDomains.Bounds.Budget.cap_window,
      `BoundaryDomains.Bounds.Budget.cap_rate,
      `BoundaryDomains.Bounds.Budget.Trial.upper,
      `BoundaryDomains.Bounds.Flow.soft_le_best]
  requireSteps index `BoundaryDomains.Bounds.Local.local_maps
    [`BoundaryDomains.Bounds.Local.fixed_rule,
      `BoundaryDomains.Bounds.Local.small_sample,
      `BoundaryDomains.Bounds.Local.squared_error,
      `BoundaryDomains.Bounds.Local.chain_cost,
      `BoundaryDomains.Bounds.Local.gibbs_peak,
      `BoundaryDomains.Bounds.Preference.cube_point]
  requireSteps index `BoundaryDomains.Bounds.Local.two_degrees
    [`BoundaryDomains.Bounds.Local.local_maps,
      `BoundaryDomains.Bounds.grouped_blocks,
      `BoundaryDomains.Bounds.Local.lifted_cross]
  requireSteps index `BoundaryDomains.Bounds.Preference.cube_point
    [`BoundaryDomains.Bounds.Preference.balanced,
      `BoundaryDomains.Bounds.Preference.face_parity,
      `BoundaryDomains.Bounds.Preference.cell_parity,
      `BoundaryDomains.Bounds.Preference.grid_witness]
  requireSteps index `BoundaryDomains.Bounds.Congruence.orthogonal_approximation
    [`BoundaryDomains.Bounds.Congruence.no_return,
      `BoundaryDomains.Bounds.Congruence.return_power,
      `BoundaryDomains.Bounds.Congruence.maximal_support,
      `BoundaryDomains.Bounds.Congruence.axis_det,
      `BoundaryDomains.Bounds.Congruence.integer_vector]
  requireSteps index `BoundaryDomains.Bounds.Capacity.kernel_strict
    [`BoundaryDomains.Bounds.Capacity.count_range,
      `BoundaryDomains.Bounds.Capacity.kernel_projector,
      `BoundaryDomains.Bounds.Capacity.exact_range,
      `BoundaryDomains.Bounds.Capacity.retained_norm]
  requireSteps index `BoundaryDomains.Bounds.Capacity.small_spectrum
    [`BoundaryDomains.Program.threshold_range,
      `BoundaryDomains.Bounds.Capacity.count_range,
      `BoundaryDomains.Bounds.Capacity.retained_norm,
      `BoundaryDomains.Bounds.Capacity.cut_range,
      `BoundaryDomains.Bounds.Capacity.gram_total]
  requireSteps index `BoundaryDomains.Bounds.Capacity.exact_fill
    [`BoundaryDomains.Bounds.Capacity.amplified_places,
      `BoundaryDomains.Bounds.Capacity.gram_gap,
      `BoundaryDomains.Bounds.Capacity.unitary_pair]
  requireSteps index `BoundaryDomains.Bounds.Capacity.soft_fill
    [`BoundaryDomains.Bounds.Capacity.total_edges,
      `BoundaryDomains.Bounds.Capacity.placed_cross,
      `BoundaryDomains.Bounds.Capacity.allocate]
  requireSteps index `BoundaryDomains.Bounds.Capacity.word_decode
    [`BoundaryDomains.Bounds.Capacity.bill_read,
      `BoundaryDomains.Bounds.Capacity.signed_bill,
      `BoundaryDomains.Bounds.Capacity.gram_tiles,
      `BoundaryDomains.Bounds.Capacity.edge_tiles]
  requireSteps index `BoundaryDomains.Bounds.Panels.calibrated_read
    [`BoundaryDomains.Bounds.Panels.read_diagram,
      `BoundaryDomains.Bounds.Panels.read_extra,
      `BoundaryDomains.Bounds.Panels.one_tuple,
      `BoundaryDomains.Bounds.Panels.read_test]
  requireSteps index `BoundaryDomains.Bounds.Panels.calibrated_write
    [`BoundaryDomains.Bounds.Panels.write_diagram,
      `BoundaryDomains.Bounds.Panels.write_shape,
      `BoundaryDomains.Bounds.Panels.attach_pair,
      `BoundaryDomains.Bounds.Panels.rank_pair]
  requireSteps index `BoundaryDomains.Bounds.Capacity.capacity_comparison
    [`BoundaryDomains.Bounds.Capacity.decode_compression,
      `BoundaryDomains.Bounds.Capacity.kernel_strict,
      `BoundaryDomains.Bounds.Capacity.small_spectrum,
      `BoundaryDomains.Bounds.Capacity.realize_strict,
      `BoundaryDomains.Bounds.Capacity.realize_local,
      `BoundaryDomains.Bounds.Capacity.soft_fill,
      `BoundaryDomains.Bounds.Capacity.exact_fill,
      `BoundaryDomains.Bounds.Congruence.orthogonal_approximation,
      `BoundaryDomains.Bounds.Capacity.local_defect,
      `BoundaryDomains.Bounds.Capacity.rotation_tuple,
      `BoundaryDomains.Bounds.Capacity.word_encode,
      `BoundaryDomains.Bounds.Capacity.word_decode]
  requireSteps index `BoundaryDomains.Bounds.Capacity.edge_price
    [`BoundaryDomains.Bounds.Capacity.price_comparison,
      `BoundaryDomains.Bounds.Capacity.trace_comparison,
      `BoundaryDomains.Bounds.Capacity.lower_rank,
      `BoundaryDomains.Bounds.Capacity.coord_upper,
      `BoundaryDomains.Bounds.Capacity.prime_value,
      `BoundaryDomains.Bounds.Capacity.tail_local,
      `BoundaryDomains.Bounds.Capacity.sum_exponential,
      `BoundaryDomains.Bounds.LogPotential.coeff_at_nullity]
  requireSteps index `BoundaryDomains.Bounds.Capacity.price_criterion
    [`BoundaryDomains.Bounds.Capacity.trace_comparison,
      `BoundaryDomains.Bounds.Capacity.bounded_approach_iff,
      `BoundaryDomains.Bounds.Capacity.bounded_lines,
      `BoundaryDomains.Bounds.Capacity.coordinate_window]
  requireSteps index `BoundaryDomains.Bounds.direction_variation
    [`BoundaryDomains.Bounds.exact_variation,
      `BoundaryDomains.Bounds.direction_orthogonal,
      `BoundaryDomains.Bounds.weight_isUnit,
      `BoundaryDomains.Bounds.move_ortho_nonneg,
      `BoundaryDomains.Bounds.move_cross_nonneg,
      `BoundaryDomains.Bounds.move_ortho,
      `BoundaryDomains.Bounds.move_cross,
      `BoundaryDomains.Bounds.raw_cross]
  requireSteps index `BoundaryDomains.Bounds.exact_variation
    [`BoundaryDomains.Bounds.move_ortho_nonneg,
      `BoundaryDomains.Bounds.move_cross_nonneg,
      `BoundaryDomains.Bounds.weight_isUnit,
      `BoundaryDomains.Bounds.move_ortho,
      `BoundaryDomains.Bounds.move_cross]
  requireSteps index `BoundaryDomains.Bounds.Loss.single_endpoints
    [`BoundaryDomains.Bounds.Loss.single_scores,
      `BoundaryDomains.Bounds.Loss.single_fits]
  requireSteps index `BoundaryDomains.Bounds.Loss.oriented_unit_graph
    [`BoundaryDomains.RootTable.unit_example,
      `BoundaryDomains.Bounds.Loss.single_orientation,
      `BoundaryDomains.Bounds.Loss.edge_count_once,
      `BoundaryDomains.Bounds.Loss.single_endpoints,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Bounds.Loss.oriented_copies
    [`BoundaryDomains.Bounds.Loss.edge_count_once]
  requireSteps index `BoundaryDomains.Bounds.Loss.unit_copy_extrema
    [`BoundaryDomains.Bounds.Loss.clone_law,
      `BoundaryDomains.Bounds.Loss.two_losses,
      `BoundaryDomains.Bounds.Loss.top_face_minimum,
      `BoundaryDomains.Bounds.Loss.strict_member,
      `BoundaryDomains.Bounds.Loss.copies_soft,
      `BoundaryDomains.Bounds.Loss.copies_envelope]
  requireSteps index `BoundaryDomains.Bounds.Loss.single_face_example
    [`BoundaryDomains.Bounds.Loss.oriented_unit_graph,
      `BoundaryDomains.RootTable.unit_example,
      `BoundaryDomains.Bounds.Loss.single_orientation,
      `BoundaryDomains.Bounds.Loss.single_fits,
      `BoundaryDomains.Bounds.Loss.single_endpoints,
      `BoundaryDomains.Bounds.Loss.edge_count_once,
      `BoundaryDomains.Bounds.Loss.oriented_copies,
      `BoundaryDomains.Bounds.Loss.unit_copy_extrema,
      `BoundaryDomains.Bounds.Loss.clone_law,
      `BoundaryDomains.Bounds.Loss.two_losses,
      `BoundaryDomains.Bounds.Loss.top_face_minimum,
      `BoundaryDomains.Bounds.Loss.strict_member,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Bounds.hard_groups
    [`BoundaryDomains.Bounds.common_frames,
      `BoundaryDomains.Bounds.loss_zero,
      `BoundaryDomains.Bounds.move_cross,
      `BoundaryDomains.Bounds.minimum_variation,
      `BoundaryDomains.Bounds.free_space]
  requireSteps index `BoundaryDomains.Bounds.weighted_certificate
    [`BoundaryDomains.Bounds.weight_scalar,
      `BoundaryDomains.Bounds.weighted_moment,
      `BoundaryDomains.Bounds.port_overlap,
      `BoundaryDomains.Bounds.representative]
  requireSteps index `BoundaryDomains.Bounds.ClusterTests.metric_lower
    [`BoundaryDomains.Bounds.bary_pair,
      `BoundaryDomains.Bounds.signed_error,
      `BoundaryDomains.Bounds.moment_bound]
  requireSteps index `BoundaryDomains.Bounds.cluster_of_expansion
    [`BoundaryDomains.Bounds.Expansion.coarea,
      `BoundaryDomains.Bounds.finite_median,
      `BoundaryDomains.Bounds.mean_minimizes]
  requireSteps index `BoundaryDomains.Bounds.ClusterTests.gram_lower
    [`BoundaryDomains.Bounds.gram_error,
      `BoundaryDomains.Bounds.Poincare.matrix,
      `BoundaryDomains.Bounds.representative,
      `BoundaryDomains.Bounds.moment_bound]
  requireSteps index `BoundaryDomains.Bounds.Reduction.real_affine_support
    [`BoundaryDomains.Bounds.Reduction.extend_affine,
      `BoundaryDomains.Bounds.Reduction.real_support,
      `BoundaryDomains.Bounds.Reduction.minimal_support]
  requireSteps index `BoundaryDomains.Bounds.Reduction.complex_affine_support
    [`BoundaryDomains.Bounds.Reduction.extend_affine,
      `BoundaryDomains.Bounds.Reduction.complex_support,
      `BoundaryDomains.Bounds.Reduction.minimal_support]
  requireSteps index `BoundaryDomains.Bounds.Anchor.profile_input
    [`BoundaryDomains.Bounds.Anchor.joint_conversion,
      `BoundaryDomains.Bounds.Anchor.fixed_profile]
  requireSteps index `BoundaryDomains.Bounds.Anchor.both_error_models
    [`BoundaryDomains.Bounds.Anchor.joint_conversion,
      `BoundaryDomains.Bounds.Anchor.relative_minima]
  requireSteps index `BoundaryDomains.Bounds.Bridge.arbitrary_labels
    [`BoundaryDomains.Bounds.Bridge.common_bounds,
      `BoundaryDomains.Bounds.Bridge.read_orders]
  requireSteps index `BoundaryDomains.Bounds.Port.distance_from_cuts
    [`BoundaryDomains.Bounds.expansion_from_cuts,
      `BoundaryDomains.Bounds.Weighted.test_graph,
      `BoundaryDomains.Bounds.Port.build_lift,
      `BoundaryDomains.Bounds.Port.width_degree,
      `BoundaryDomains.Bounds.Port.weighted_metric]
  requireSteps index `BoundaryDomains.Bounds.Flow.spanning_observation
    [`BoundaryDomains.Bounds.Flow.neutral_profile_observation,
      `BoundaryDomains.Bounds.Flow.least_on_span,
      `BoundaryDomains.Bounds.Budget.span_run]
  requireSteps index `BoundaryDomains.Bounds.Flow.neutral_profile_observation
    [`BoundaryDomains.Bounds.Flow.observation_cost,
      `BoundaryDomains.Bounds.Flow.order_barrier,
      `BoundaryDomains.Bounds.Flow.least_observes,
      `BoundaryDomains.Bounds.Spectral.strict_pos]
  requireSteps index `BoundaryDomains.Bounds.Bag.finite_tree_gram
    [`BoundaryDomains.Bounds.Bag.connected_order,
      `BoundaryDomains.Bounds.Bag.exit_walk,
      `BoundaryDomains.Bounds.Bag.parent_in_support,
      `BoundaryDomains.Bounds.Bag.visit_compatible,
      `BoundaryDomains.Bounds.Bag.tree_gram,
      `BoundaryDomains.Bounds.Bag.one_bag,
      `BoundaryDomains.Bounds.Bag.represent_four]
  requireSteps index `BoundaryDomains.Bounds.Bag.tree_width
    [`BoundaryDomains.Bounds.Bag.rank_width]
  requireSteps index `BoundaryDomains.Bounds.LocalIndex.smith_changes
    [`BoundaryDomains.Bounds.LocalIndex.changed_kernel,
      `BoundaryDomains.Bounds.LocalIndex.changed_onto,
      `BoundaryDomains.Bounds.LocalIndex.local_quotient,
      `BoundaryDomains.Bounds.LocalIndex.input_annihilator,
      `BoundaryDomains.Bounds.LocalIndex.digit_annihilator,
      `BoundaryDomains.Bounds.LocalIndex.max_pole]
  requireSteps index `BoundaryDomains.Bounds.Bag.continuous_bag
    [`BoundaryDomains.Bounds.Bag.real_length,
      `BoundaryDomains.Bounds.Bag.continuous_factor,
      `BoundaryDomains.Bounds.Bag.pivot]
  requireSteps index `BoundaryDomains.Bounds.Bag.exact_tree_rank
    [`BoundaryDomains.Bounds.Bag.connected_order,
      `BoundaryDomains.Bounds.Bag.parent_in_support,
      `BoundaryDomains.Bounds.Bag.continuous_bag,
      `BoundaryDomains.Bounds.glue_factors,
      `BoundaryDomains.Bounds.Bag.rank_bag]
  requireSteps index `BoundaryDomains.Bounds.ClusterTests.matching_overlap
    [`BoundaryDomains.Bounds.ClusterTests.lower,
      `BoundaryDomains.Bounds.gram_error,
      `BoundaryDomains.Bounds.small_block_energy,
      `BoundaryDomains.Bounds.frame_overlap]
  requireSteps index `BoundaryDomains.Bounds.Weighted.label_certificate
    [`BoundaryDomains.Bounds.weighted_certificate,
      `BoundaryDomains.Bounds.Weighted.row_nonempty,
      `BoundaryDomains.Bounds.Weighted.symm_weights,
      `BoundaryDomains.Bounds.Weighted.in_labels]
  requireSteps index `BoundaryDomains.Bounds.Expanders.searchEdges_spec
    [`BoundaryDomains.Bounds.Expanders.checkEdges_iff,
      `BoundaryDomains.Bounds.Expanders.candidate_mem,
      `BoundaryDomains.Bounds.Expanders.internal_graph]
  requireSteps index `BoundaryDomains.Bounds.Weighted.matching_count
    [`BoundaryDomains.Bounds.Weighted.twice_matching,
      `BoundaryDomains.Bounds.copy_count,
      `BoundaryDomains.Bounds.Weighted.matching_fibre,
      `BoundaryDomains.Bounds.Weighted.edge_labels]
  requireSteps index `BoundaryDomains.Bounds.Weighted.graph_parameters
    [`BoundaryDomains.Bounds.Weighted.fixed_graph,
      `BoundaryDomains.Bounds.Weighted.matching_count,
      `BoundaryDomains.Bounds.Weighted.label_total,
      `BoundaryDomains.Bounds.Weighted.matching_multiplicity,
      `BoundaryDomains.Bounds.Weighted.hard_rows,
      `BoundaryDomains.Bounds.Weighted.weighted_degrees,
      `BoundaryDomains.Bounds.Weighted.zero_row,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.Expanders.internal_graph]
  requireSteps index `BoundaryDomains.Bounds.Port.fixed_weighted_columns
    [`BoundaryDomains.Bounds.Weighted.graph_parameters,
      `BoundaryDomains.Bounds.Port.build_lift,
      `BoundaryDomains.Bounds.Port.weighted_metric,
      `BoundaryDomains.Bounds.Expansion.poincare]
  requireSteps index `BoundaryDomains.Bounds.Petersen.tensor_ports
    [`BoundaryDomains.Bounds.Petersen.integer_gram,
      `BoundaryDomains.Bounds.Petersen.port_order,
      `BoundaryDomains.Bounds.Petersen.tensor_positive,
      `BoundaryDomains.Bounds.Petersen.tensor_parameter,
      `BoundaryDomains.Bounds.Petersen.tensor_frames,
      `BoundaryDomains.Bounds.Weighted.graph_parameters,
      `BoundaryDomains.Bounds.Expansion.poincare]
  requireSteps index `BoundaryDomains.Bounds.Petersen.clique_gap
    [`BoundaryDomains.Bounds.Petersen.clique_max,
      `BoundaryDomains.Bounds.Petersen.clique_bound,
      `BoundaryDomains.Bounds.Petersen.two_options,
      `BoundaryDomains.Bounds.Petersen.tensor_ports,
      `BoundaryDomains.Bounds.Petersen.realized_ratio,
      `BoundaryDomains.Bounds.Expansion.poincare]
  requireSteps index `BoundaryDomains.Bounds.Petersen.tensor_metric
    [`BoundaryDomains.Bounds.Port.fixed_weighted_columns,
      `BoundaryDomains.Bounds.Petersen.precise_threshold,
      `BoundaryDomains.Bounds.Petersen.separate_column,
      `BoundaryDomains.Bounds.Petersen.tensor_parameter,
      `BoundaryDomains.Bounds.Expansion.poincare]
  requireSteps index `BoundaryDomains.Bounds.Sparse.six_ports
    [`BoundaryDomains.Bounds.Sparse.edge_by_edge,
      `BoundaryDomains.Bounds.Sparse.full_clusters,
      `BoundaryDomains.Bounds.ClusterTests.gram_lower,
      `BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.cluster_of_expansion]
  requireSteps index `BoundaryDomains.Bounds.Bag.path_dimension
    [`BoundaryDomains.Bounds.Bag.pair_criterion,
      `BoundaryDomains.Bounds.Bag.sharp_unit_bag]
  requireSteps index `BoundaryDomains.Bounds.Bag.triangle_inconsistent
    [`BoundaryDomains.Bounds.Sparse.identity_cross]
  requireSteps index `BoundaryDomains.Bounds.Experiment.opposite_attained
    [`BoundaryDomains.Bounds.Experiment.opposite_lower]
  requireSteps index `BoundaryDomains.Bounds.Patterns.optimum_total
    [`BoundaryDomains.Bounds.Patterns.totals,
      `BoundaryDomains.Bounds.Patterns.below_total,
      `BoundaryDomains.Bounds.Patterns.downward,
      `BoundaryDomains.Bounds.Patterns.select_rank]
  requireSteps index `BoundaryDomains.Bounds.Patterns.frontier
    [`BoundaryDomains.Bounds.Patterns.at_window,
      `BoundaryDomains.Bounds.Patterns.closed_at_threshold]
  requireSteps index `BoundaryDomains.Bounds.Patterns.rational_threshold
    [`BoundaryDomains.Bounds.Patterns.rational_sandwich,
      `BoundaryDomains.Bounds.Patterns.closed_at_threshold,
      `BoundaryDomains.rational_table]
  requireSteps index `BoundaryDomains.Bounds.Patterns.finite_maximum
    [`BoundaryDomains.Bounds.Patterns.supporting_tuple,
      `BoundaryDomains.Bounds.Patterns.finite_feasible]
  requireSteps index `BoundaryDomains.Bounds.Oriented.oriented_inequalities
    [`BoundaryDomains.Bounds.Oriented.value_lower,
      `BoundaryDomains.Bounds.Oriented.value_upper,
      `BoundaryDomains.Bounds.Oriented.cut_card,
      `BoundaryDomains.Bounds.Oriented.low_space,
      `BoundaryDomains.Bounds.Oriented.root_cross,
      `BoundaryDomains.Bounds.Oriented.from_table]
  requireSteps index `BoundaryDomains.Bounds.Oriented.oriented_endpoints
    [`BoundaryDomains.Bounds.Oriented.all_upper,
      `BoundaryDomains.Bounds.Oriented.all_lower,
      `BoundaryDomains.Bounds.Oriented.all_soft,
      `BoundaryDomains.envelope_tendsto]
  requireSteps index `BoundaryDomains.Bounds.JointBudget.isolated_limit
    [`BoundaryDomains.Bounds.JointBudget.middle_schedule,
      `BoundaryDomains.Bounds.JointBudget.middle_value,
      `BoundaryDomains.Bounds.JointBudget.isolated_sequence,
      `BoundaryDomains.Bounds.Patterns.uniform_isolation,
      `BoundaryDomains.Bounds.JointBudget.rounded_allowed,
      `BoundaryDomains.GridCost.simultaneous_grid]
  requireSteps index `BoundaryDomains.Bounds.JointBudget.alternating
    [`BoundaryDomains.Bounds.JointBudget.interleaved_caps,
      `BoundaryDomains.Bounds.JointBudget.choose_stage,
      `BoundaryDomains.Bounds.JointBudget.strict_schedule,
      `BoundaryDomains.Bounds.JointBudget.soft_schedule,
      `BoundaryDomains.Bounds.JointBudget.soft_allowed,
      `BoundaryDomains.budget_exact,
      `BoundaryDomains.GridCost.simultaneous_grid]
  requireSteps index `BoundaryDomains.Bounds.Spectral.prescribed_widths
    [`BoundaryDomains.Bounds.Spectral.realified_above,
      `BoundaryDomains.Bounds.Spectral.rational_close,
      `BoundaryDomains.Bounds.Spectral.regular_positive,
      `BoundaryDomains.Bounds.Spectral.regular_shift,
      `BoundaryDomains.Bounds.Spectral.doubled_identity,
      `BoundaryDomains.Bounds.Spectral.doubled_zero,
      `BoundaryDomains.Bounds.Spectral.field_factor]
  requireSteps index `BoundaryDomains.Bounds.Capacity.target_growth
    [`BoundaryDomains.Bounds.Capacity.price_comparison,
      `BoundaryDomains.Bounds.Capacity.fee_growth]
  requireSteps index `BoundaryDomains.Bounds.Capacity.half_spread
    [`BoundaryDomains.Bounds.Capacity.at_limit,
      `BoundaryDomains.Bounds.Capacity.Schedule.term,
      `BoundaryDomains.Bounds.Capacity.Schedule.included_iff,
      `BoundaryDomains.Bounds.Capacity.schedule_exists,
      `BoundaryDomains.RootTable.three_values,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Bounds.Capacity.unit_spread
    [`BoundaryDomains.Bounds.Capacity.at_limit,
      `BoundaryDomains.RootTable.unit_graph,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Bounds.Capacity.zero_bill
    [`BoundaryDomains.Bounds.Capacity.joint_spread,
      `BoundaryDomains.Bounds.Capacity.trace_pos_of_missing,
      `BoundaryDomains.Bounds.Capacity.zero_cost_witness,
      `BoundaryDomains.Bounds.Capacity.decode_compression,
      `BoundaryDomains.Bounds.Capacity.strict_rows,
      `BoundaryDomains.Bounds.Capacity.schedule_exists,
      `BoundaryDomains.Joint.joint_realization]
  requireSteps index `BoundaryDomains.Bounds.TriangleGrid.enumeration
    [`BoundaryDomains.Bounds.TriangleGrid.trial_size,
      `BoundaryDomains.Bounds.TriangleGrid.digits_card,
      `BoundaryDomains.Bounds.TriangleGrid.search_exact,
      `BoundaryDomains.Bounds.TriangleGrid.accept_iff,
      `BoundaryDomains.Bounds.TriangleGrid.table_digits,
      `BoundaryDomains.Bounds.TriangleGrid.recover,
      `BoundaryDomains.Bounds.TriangleGrid.amount_eq,
      `BoundaryDomains.FiniteTest.verified_iff,
      `BoundaryDomains.FiniteTest.integral_edge,
      `BoundaryDomains.FiniteTest.integer_trace,
      `BoundaryDomains.budget_le,
      `BoundaryDomains.Fits.le_budget]
  requireSteps index `BoundaryDomains.Bounds.LocalIndex.shared_lattice
    [`BoundaryDomains.Bounds.LocalIndex.index_power,
      `BoundaryDomains.Bounds.LocalIndex.smith_index]
  requireSteps index `BoundaryDomains.Bounds.LocalIndex.projected_index
    [`BoundaryDomains.Bounds.LocalIndex.repeated_projection,
      `BoundaryDomains.Bounds.LocalIndex.fifth_num,
      `BoundaryDomains.Bounds.LocalIndex.fifth_projection,
      `BoundaryDomains.Bounds.LocalIndex.paired_inner,
      `BoundaryDomains.Bounds.LocalIndex.index_log,
      `BoundaryDomains.Bounds.LocalIndex.factor_count]
  requireSteps index `BoundaryDomains.Bounds.LocalIndex.iterate_positive
    [`BoundaryDomains.Bounds.LocalIndex.scalar_cost,
      `BoundaryDomains.Bounds.LocalIndex.reciprocal_display]
  requireSteps index `BoundaryDomains.Bounds.Words.joint_observables
    [`BoundaryDomains.Bounds.JointBudget.allowance_eq,
      `BoundaryDomains.Bounds.Words.polynomial_error,
      `BoundaryDomains.Bounds.Words.trace_norm,
      `BoundaryDomains.Bounds.Words.word_error,
      `BoundaryDomains.Bounds.Words.word_norm,
      `BoundaryDomains.GridCost.simultaneous_grid]
  requireSteps index `BoundaryDomains.Bounds.TwoIdeals.strict_ideals
    [`BoundaryDomains.Bounds.TwoIdeals.two_ideals,
      `BoundaryDomains.Bounds.TwoIdeals.cutoff,
      `BoundaryDomains.Bounds.TwoIdeals.fading_rank,
      `BoundaryDomains.Bounds.TwoIdeals.of_rank,
      `BoundaryDomains.Bounds.TwoIdeals.hs_rank,
      `BoundaryDomains.RankRing.Tower.null.add,
      `BoundaryDomains.RankRing.Tower.null.adjoint,
      `BoundaryDomains.psd_trace_le_rank_norm]
  requireSteps index `BoundaryDomains.Bounds.TwoIdeals.rank_limit
    [`BoundaryDomains.Bounds.TwoIdeals.rank_criterion,
      `BoundaryDomains.Bounds.TwoIdeals.edge_limits,
      `BoundaryDomains.Bounds.TwoIdeals.same_order_repair,
      `BoundaryDomains.spectral_repair]
  requireSteps index `BoundaryDomains.Bounds.TwoIdeals.graph_lifts
    [`BoundaryDomains.Bounds.TwoIdeals.lift_words,
      `BoundaryDomains.Bounds.TwoIdeals.lift_class,
      `BoundaryDomains.Bounds.TwoIdeals.TraceNull.means,
      `BoundaryDomains.Bounds.TwoIdeals.upper_score,
      `BoundaryDomains.Bounds.TwoIdeals.measured_lift,
      `BoundaryDomains.Bounds.TwoIdeals.lifted_edges,
      `BoundaryDomains.Bounds.TwoIdeals.product_error,
      `BoundaryDomains.Tracial.round_selfadjoint,
      `BoundaryDomains.trace_to_window]
  requireSteps index `BoundaryDomains.Bounds.TwoIdeals.ideal_endpoints
    [`BoundaryDomains.Bounds.TwoIdeals.trace_realization,
      `BoundaryDomains.Bounds.Loss.prescribed_orders,
      `BoundaryDomains.Bounds.Loss.strict_member,
      `BoundaryDomains.Bounds.Loss.soft_member,
      `BoundaryDomains.Bounds.TwoIdeals.rank_criterion,
      `BoundaryDomains.Bounds.TwoIdeals.trace_criterion]
  requireSteps index `BoundaryDomains.Bounds.LocalIndex.shared_depth
    [`BoundaryDomains.Bounds.LocalIndex.denominator_lcm]
  requireSteps index `BoundaryDomains.Bounds.ApproximateFrame.approximate_table
    [`BoundaryDomains.Bounds.ApproximateFrame.certified_plane,
      `BoundaryDomains.Bounds.ApproximateFrame.rounded_frame,
      `BoundaryDomains.Bounds.ApproximateFrame.rounded_entry,
      `BoundaryDomains.GridCost.entry_error,
      `BoundaryDomains.GridCost.half_grid_bound,
      `BoundaryDomains.GridCost.normalized_distance,
      `BoundaryDomains.GridCost.product_error,
      `BoundaryDomains.GridCost.clear_grid]
  requireSteps index `BoundaryDomains.Bounds.Sparse.full_clusters
    [`BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.cluster_of_expansion]
  requireSteps index `BoundaryDomains.Bounds.Port.scalar_lower
    [`BoundaryDomains.Bounds.Expansion.poincare]
  requireSteps index `BoundaryDomains.Bounds.Port.weighted_metric
    [`BoundaryDomains.Bounds.Expansion.poincare]
  requireSteps index `BoundaryDomains.Bounds.AlgFrame.algebraic_common_frames
    [`BoundaryDomains.Bounds.AlgFrame.algebraic_witness,
      `BoundaryDomains.Bounds.AlgFrame.algebraic_cross,
      `BoundaryDomains.Bounds.AlgFrame.floor_algebraic,
      `BoundaryDomains.Bounds.common_frames]
  requireSteps index `BoundaryDomains.Bounds.AlgFrame.algebraic_witness
    [`BoundaryDomains.Bounds.AlgFrame.samples_interval,
      `BoundaryDomains.Bounds.AlgFrame.samples_radial,
      `BoundaryDomains.Bounds.AlgFrame.samples_ortho,
      `BoundaryDomains.Bounds.AlgFrame.gram,
      `BoundaryDomains.Bounds.AlgFrame.entry_sum,
      `BoundaryDomains.Bounds.AlgFrame.entry_mul,
      `BoundaryDomains.Bounds.AlgFrame.agrees,
      `BoundaryDomains.FiniteTest.all_samples,
      `BoundaryDomains.FiniteTest.maximal_samples]

/- Further applications of the twelve hypotheses. A path has to reach the
lemma that constructs the data from the application’s own assumptions. -/
private def fromConstruction1 (index : ProofIndex) : IO Unit := do
  requireSteps index `BoundaryDomains.Bounds.Budget.half_chart
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Bounds.Budget.half_gap_times
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Bounds.Budget.unit_chart
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Bounds.Budget.unit_gap_times
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Bounds.Capacity.joint_spread
    [`BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Bounds.Capacity.zero_bill
    [`BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Bounds.Flow.neutral_observation
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Bounds.Flow.unit_dynamics
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Bounds.Loss.strict_face_example
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Bounds.Petersen.clique_gap
    [`BoundaryDomains.Bounds.Expanders.internal_graph]
  requireSteps index `BoundaryDomains.Bounds.Petersen.tensor_metric
    [`BoundaryDomains.Bounds.Expanders.internal_graph]
  requireSteps index `BoundaryDomains.Bounds.Petersen.tensor_ports
    [`BoundaryDomains.Bounds.Expanders.internal_graph]
  requireSteps index `BoundaryDomains.Bounds.Port.fixed_weighted_columns
    [`BoundaryDomains.Bounds.Expanders.internal_graph]
  requireSteps index `BoundaryDomains.Bounds.Sparse.six_count_bound
    [`BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.cluster_of_expansion]
  requireSteps index `BoundaryDomains.Bounds.Sparse.six_minimum
    [`BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.cluster_of_expansion]
  requireSteps index `BoundaryDomains.Bounds.Weighted.certified_graph
    [`BoundaryDomains.Bounds.Expanders.internal_graph]
  requireSteps index `BoundaryDomains.Bounds.gram_from_cuts
    [`BoundaryDomains.Bounds.scalar_from_cuts,
      `BoundaryDomains.Bounds.count_of_degree,
      `BoundaryDomains.Bounds.ClusterTests.matching_overlap]
  requireSteps index `BoundaryDomains.Bounds.error_at_budget
    [`BoundaryDomains.Bounds.symmetric_frames,
      `BoundaryDomains.Bounds.radial_relative]
  requireSteps index `BoundaryDomains.Bounds.Weighted.for_internal_graphs
    [`BoundaryDomains.Bounds.incident_card,
      `BoundaryDomains.Bounds.crossing_card,
      `BoundaryDomains.Bounds.Weighted.test_graph,
      `BoundaryDomains.Bounds.Weighted.input_lower,
      `BoundaryDomains.Bounds.Weighted.hard_neighbor_iff,
      `BoundaryDomains.Bounds.Weighted.zero_edge_budget,
      `BoundaryDomains.Bounds.error_at_budget]
  requireSteps index `BoundaryDomains.Bounds.Weighted.input_lower
    [`BoundaryDomains.Bounds.Expansion.poincare]
  requireSteps index `BoundaryDomains.Bounds.Weighted.rows_lower
    [`BoundaryDomains.Bounds.Expansion.poincare]
  requireSteps index `BoundaryDomains.Bounds.Weighted.trace_obstruction
    [`BoundaryDomains.Bounds.Expansion.poincare]
  requireSteps index `BoundaryDomains.Bounds.Worst.gram_lower
    [`BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.cluster_of_expansion]
  requireSteps index `BoundaryDomains.Bounds.Worst.gram_witness
    [`BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.cluster_of_expansion]
  requireSteps index `BoundaryDomains.Bounds.Worst.metric_lower
    [`BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.cluster_of_expansion]
  requireSteps index `BoundaryDomains.Bounds.Worst.metric_witness_large
    [`BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.cluster_of_expansion]
  requireSteps index `BoundaryDomains.Clip.unit_available
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.CodeGraph.Diagram.cubic_parameters
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.CodeGraph.Diagram.cubic_spec
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.CodeGraph.Diagram.layer_bounds
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.CodeGraph.Diagram.layers_spec
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.CodeGraph.Input.cubic_values
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.CodeGraph.Input.pair_values
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.CodeGraph.assemble_spec
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.CodeGraph.clock_quota
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.CodeGraph.degree_algorithm
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.CodeGraph.pair_algorithm
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.CodeGraph.printer_readings
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.CodeGraph.rateGraph_law
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.CodeGraph.rate_outputs
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.CodeGraph.seal_spec
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.ports_transfer]
  requireSteps index `BoundaryDomains.CodeGraph.seal_window
    [`BoundaryDomains.Cubic.ports_transfer]
  requireSteps index `BoundaryDomains.CodeGraph.series_algorithm
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]

private def fromConstruction2 (index : ProofIndex) : IO Unit := do
  requireSteps index `BoundaryDomains.CodeGraph.series_spec
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Controller.cubic_prices
    [`BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Controller.one_graph
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Controller.printed_exact
    [`BoundaryDomains.Controller.repair_subring]
  requireSteps index `BoundaryDomains.Controller.printed_limit
    [`BoundaryDomains.Controller.repairs_top]
  requireSteps index `BoundaryDomains.Controller.universal_series
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Cubic.path_expansion
    [`BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Discount.complementary_gaps
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Discount.criteria_graph
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Discount.evaluation_graph
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Discount.halting_degree
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Discount.independent_degrees
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Discount.universal_reading
    [`BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.MIPHalting.listed_inputs
    [`BoundaryDomains.Effective.PrintedGames.listed_uniform]
  requireSteps index `BoundaryDomains.Effective.MIPHalting.retained_family
    [`BoundaryDomains.Effective.PrintedGames.listed_uniform,
      `BoundaryDomains.Effective.PrintedGames.separated_listed,
      `BoundaryDomains.Saturation.Arena.trimmed_constant]
  requireSteps index `BoundaryDomains.Effective.PrintedGames.halting
    [`BoundaryDomains.Saturation.Arena.constant]
  requireSteps index `BoundaryDomains.Effective.PrintedGames.separated_listed
    [`BoundaryDomains.Saturation.Arena.trimmed_constant]
  requireSteps index `BoundaryDomains.Effective.busy_family_interpreters
    [`BoundaryDomains.Effective.PrintedGames.halting]
  requireSteps index `BoundaryDomains.Effective.degree_barrier
    [`BoundaryDomains.CodeGraph.Diagram.cubic_spec,
      `BoundaryDomains.CodeGraph.paths_spec,
      `BoundaryDomains.CodeGraph.seal_spec,
      `BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Controller.GamePrint.finite,
      `BoundaryDomains.Controller.GamePrint.supply,
      `BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.equality_hardness
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.fixed_gap_complete
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.fixed_gap_hardness
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.low_equality
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.low_perfect
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.perfect_equality
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.positive_gap_hardness
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.safe_equivalence
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.soft_co_equality
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Effective.soft_co_perfect
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Isolator.diagram_components
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Isolator.effective_joint
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Isolator.layer_near
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Joint.CostLayer.cubic
    [`BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Joint.aligned_minimum
    [`BoundaryDomains.star_transfer]
  requireSteps index `BoundaryDomains.Joint.aligned_readings
    [`BoundaryDomains.star_transfer]
  requireSteps index `BoundaryDomains.Joint.complementary_program
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Joint.diagram_orders
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Joint.endpoint_example
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Joint.independent_programs
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Joint.joint_orders
    [`BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]

private def fromConstruction3 (index : ProofIndex) : IO Unit := do
  requireSteps index `BoundaryDomains.Bounds.Spectral.algebraic_readings
    [`BoundaryDomains.Bounds.Spectral.alg_zero_mass,
      `BoundaryDomains.Bounds.Spectral.spectral_readings,
      `BoundaryDomains.Bounds.LogPotential.moving]
  requireSteps index `BoundaryDomains.Bounds.Spectral.rational_price_liminf
    [`BoundaryDomains.Bounds.Spectral.price_liminf,
      `BoundaryDomains.Bounds.Spectral.rational_price_floor]
  requireSteps index `BoundaryDomains.Bounds.Spectral.algebraic_price_liminf
    [`BoundaryDomains.Bounds.Spectral.price_liminf,
      `BoundaryDomains.Bounds.Spectral.algebraic_price_floor]
  requireSteps index `BoundaryDomains.Bounds.expansion_from_cuts
    [`BoundaryDomains.Bounds.Expansion.mk,
      `BoundaryDomains.Bounds.incident_card,
      `BoundaryDomains.Bounds.crossing_card]
  requireSteps index `BoundaryDomains.Bounds.cluster_from_cuts
    [`BoundaryDomains.Bounds.ClusterTests.mk,
      `BoundaryDomains.Bounds.scalar_from_cuts,
      `BoundaryDomains.Bounds.count_of_degree]
  requireSteps index `BoundaryDomains.Bounds.Experiment.affine_reverse_real
    [`BoundaryDomains.Bounds.Experiment.affine_upper_real,
      `BoundaryDomains.Bounds.Experiment.affine_lower]
  requireSteps index `BoundaryDomains.Bounds.Experiment.sharp_scales
    [`BoundaryDomains.Bounds.Experiment.price_scale,
      `BoundaryDomains.Bounds.Experiment.price_minimum]
  requireSteps index `BoundaryDomains.Joint.joint_realization
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Joint.joint_slack_law
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Joint.limiting_graph
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Joint.neutral_slack
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Joint.realize_three
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Joint.regularize
    [`BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Joint.two_cost_layers
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Phase.first_floor_upper
    [`BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Phase.unit_floor_upper
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Program.limit_switch_best
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Program.limit_switch_values
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Program.limit_switch_vanishes
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RankRing.all_fail
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RankRing.first_hs
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RankRing.graphs_fail
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RankRing.models_fail
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RankRing.scalar_nonextension
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RankRing.separable_fails
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RankRing.separable_obstruction
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RankRing.source_fails
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RankRing.three_obstructions
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Rates.power_graph
    [`BoundaryDomains.Cubic.cubic_conversion,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Rates.root_example
    [`BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.Rates.two_rates
    [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.thread_transfer]
  requireSteps index `BoundaryDomains.RootTable.arbitrary_prime_program
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.first_floor
    [`BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.first_price
    [`BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.half_minimum
    [`BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.main_graph
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.main_windows
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.original_best_zero
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.original_limits
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.prime_exact_price
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.prime_loss
    [`BoundaryDomains.Forms.CentralPair.direct_expansion]
  requireSteps index `BoundaryDomains.RootTable.vanishing_assignment
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.Bounds.Weighted.oriented_graph
    [`BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.Expansion.poincare]
  requireSteps index `BoundaryDomains.Bounds.Weighted.realized_graph
    [`BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.count_of_degree]
  requireSteps index `BoundaryDomains.Bounds.moment_graph
    [`BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.cluster_of_expansion]
  requireSteps index `BoundaryDomains.Bounds.projection_moment
    [`BoundaryDomains.Bounds.ClusterTests.mk]
  requireSteps index `BoundaryDomains.Bounds.scalar_from_cuts
    [`BoundaryDomains.Bounds.Expansion.mk,
      `BoundaryDomains.Bounds.incident_card,
      `BoundaryDomains.Bounds.crossing_card,
      `BoundaryDomains.Bounds.expansion_from_cuts]
  requireSteps index `BoundaryDomains.Bounds.scalar_graph
    [`BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.Expansion.poincare]
  requireSteps index `BoundaryDomains.Effective.MIPHalting.listed_gap_inputs
    [`BoundaryDomains.Saturation.Arena.trimmed_constant,
      `BoundaryDomains.Effective.PrintedGames.listed_uniform]
  requireSteps index `BoundaryDomains.Effective.MIPHalting.retained_with_gap
    [`BoundaryDomains.Saturation.Arena.trimmed_constant,
      `BoundaryDomains.Effective.PrintedGames.listed_uniform,
      `BoundaryDomains.Effective.PrintedGames.separated_listed]
  requireSteps index `BoundaryDomains.RootTable.full_table_charges
    [`BoundaryDomains.RootTable.central_pair,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion]
  requireSteps index `BoundaryDomains.RootTable.full_table_expansion
    [`BoundaryDomains.RootTable.central_pair]
  requireSteps index `BoundaryDomains.RootTable.full_table_kernel
    [`BoundaryDomains.RootTable.central_pair,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion]
  requireSteps index `BoundaryDomains.Bounds.Port.distance_from_cuts
    [`BoundaryDomains.Bounds.expansion_from_cuts,
      `BoundaryDomains.Bounds.Expansion.poincare]
  requireSteps index `BoundaryDomains.Bounds.Weighted.for_internal_graphs
    [`BoundaryDomains.Bounds.expansion_from_cuts,
      `BoundaryDomains.Bounds.Expansion.poincare]
  requireSteps index `BoundaryDomains.Bounds.cluster_from_cuts
    [`BoundaryDomains.Bounds.expansion_from_cuts]
  requireSteps index `BoundaryDomains.Bounds.gram_from_cuts
    [`BoundaryDomains.Bounds.expansion_from_cuts,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.cluster_from_cuts]
  requireSteps index `BoundaryDomains.Discount.paid_schedule
    [`BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Controller.GamePrint.finite,
      `BoundaryDomains.Controller.GamePrint.supply]
  requireSteps index `BoundaryDomains.Effective.upper_cut_consequences
    [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.RootTable.central_pair]

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let names := Audit.paperTheorems ++ Audit.theoreticalTheorems
  if names.isEmpty then throw <| IO.userError "No theorems to compare."
  let nameSet : NameSet := names.foldl (fun s n => s.insert n) {}
  let challenge ← importModules #[{ module := `Challenge }] {}
  let solution ← importModules #[{ module := `Solution }] {}
  if solution.allImportedModuleNames.contains `Challenge then
    throw <| IO.userError "Solution imports Challenge."
  if challenge.allImportedModuleNames.contains `Solution ||
      challenge.allImportedModuleNames.contains `BoundaryDomains ||
      challenge.allImportedModuleNames.any isProofModule then
    throw <| IO.userError "The exercise file imports the solution."
  for (roots, layer) in [(Audit.paperTheorems, `Paper), (Audit.theoreticalTheorems, `Theoretical)] do
    for n in roots do
      let some i := solution.getModuleIdxFor? n
        | throw <| IO.userError s!"No source module for {n}"
      let owner := solution.header.moduleNames[i.toNat]!
      unless layer.isPrefixOf owner do
        throw <| IO.userError s!"Expected {n} in {layer}, found {owner}"
  if nameSet.size != names.size then throw <| IO.userError "Duplicate root."
  let mut visited : NameSet := {}
  let mut queue : Array Name := names
  let mut idx := 0
  while idx < queue.size do
    let n := queue[idx]!
    idx := idx + 1
    if visited.contains n then continue
    visited := visited.insert n
    let isCh := match challenge.getModuleIdxFor? n with
      | some i => challenge.header.moduleNames[i.toNat]! == `Challenge
      | none => true
    let isSo := match solution.getModuleIdxFor? n with
      | some i => isProofModule solution.header.moduleNames[i.toNat]!
      | none => true
    if nameSet.contains n && (!isCh || !isSo) then
      throw <| IO.userError s!"Wrong owner for {n}"
    if !isCh && !isSo then continue
    let some ciC := challenge.find? n | throw <| IO.userError s!"Missing in Challenge: {n}"
    let some ciS := solution.find? n | throw <| IO.userError s!"Missing in Solution: {n}"
    if nameSet.contains n then
      let .thmInfo _ := ciC | throw <| IO.userError s!"Challenge entry is not a theorem: {n}"
      let .thmInfo _ := ciS | throw <| IO.userError s!"Solution entry is not a theorem: {n}"
    unless ciC.levelParams == ciS.levelParams && eqExprStrict ciC.type ciS.type do
      throw <| IO.userError s!"Different type for {n}"
    for c in ciC.type.getUsedConstants do
      if !visited.contains c then queue := queue.push c
    unless nameSet.contains n do
      match ciC.value? (allowOpaque := true), ciS.value? (allowOpaque := true) with
      | some vC, some vS =>
        unless eqExprStrict vC vS do
          throw <| IO.userError s!"Different auxiliary value for {n}"
        for c in vC.getUsedConstants do
          if !visited.contains c then queue := queue.push c
      | none, none => pure ()
      | _, _ => throw <| IO.userError s!"Different auxiliary constant kind for {n}"
  IO.println s!"Identical theorem types and auxiliary constants in separate environments: {names.size} theorems ({visited.size} visited)."
  (← IO.getStdout).flush
  let index := proofIndex solution nameSet
  verifyFoundations index
  verifyInverse index
  verifyBounds index
  fromConstruction1 index
  fromConstruction2 index
  fromConstruction3 index
  IO.println "Verified the transitive proof dependencies in all three volumes."
