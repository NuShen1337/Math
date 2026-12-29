import Solution
import Audit.Predicates
import Audit.PaperRoots
import Audit.Passages
import Audit.TheoreticalRoots
import Lean

/-!
# Comparison with the three papers

The number, printed page and kind locate the result in its volume. Each list of
inputs names exactly the registered literature assumptions in the linked theorem
types. The first list of theorems gives the conclusions, sometimes as several
separate statements. The second list identifies auxiliary steps and constructions.
The notes compare the hypotheses and conclusions by hand.
The executable check below verifies the index and the links to replay roots.
It cannot read a PDF or check that its prose is equivalent to a Lean type.

* proved lists the results that give the printed assertion.
* relative gives the printed result under explicitly registered literature inputs.
* part names proved steps and identifies what the paper supplies in addition.
* paper marks a proof that still needs a formal counterpart.
* citation points to a result taken from another paper.
-/

namespace Audit
open Lean Elab Command

inductive Scope where
  | proved | relative | part | paper | citation
deriving DecidableEq

structure Correspondence where
  number : String
  page : Nat
  kind : String
  scope : Scope
  inputs : List Name
  conclusions : List Name
  auxiliaries : List Name
  comparison : String

def Correspondence.proofs (item : Correspondence) : List Name :=
  item.conclusions ++ item.auxiliaries

/-- Record which statement or definition uses each name. A few definitions,
such as the tracial quotient, depend on supporting proofs and live outside
the Statement layer. Follow them as well. For theorems only the type counts. -/
private def users (env : Environment) (targets : List Name) (proofs : Bool := false) :
    Std.HashMap Name (List Name) := Id.run do
  let mut pending := targets
  let mut seen : NameSet := {}
  let mut index : Std.HashMap Name (List Name) := {}
  while let n :: rest := pending do
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[i.toNat]!
    unless [`Statement, `Theoretical, `Paper, `BoundaryDomains].any (·.isPrefixOf owner) do
      continue
    let some info := env.find? n | continue
    let deps := if proofs then
        match info.value? (allowOpaque := true) with
        | some value => value.getUsedConstants.toList
        | none => []
      else
        let extra := match info with
          | .inductInfo ind => ind.ctors
          | .defnInfo d => d.value.getUsedConstants.toList
          | _ => []
        info.type.getUsedConstants.toList ++ extra
    for dep in deps do
      index := index.insert dep (n :: index.getD dep [])
      if !seen.contains dep then pending := dep :: pending
  return index

/-- The reverse search includes uses hidden behind aliases and structure fields. -/
private def downstream (index : Std.HashMap Name (List Name)) (inputs : List Name) : NameSet := Id.run do
  let mut pending := inputs
  let mut seen : NameSet := {}
  while let n :: rest := pending do
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    pending := index.getD n [] ++ pending
  return seen


private def usersOf (index : Std.HashMap Name (List Name)) (input : Name) : NameSet :=
  downstream index [input]

/-! ## Hypotheses of the printed results

A general estimate can take a construction as an input. Each concrete
application has to supply it. These lists include every exported lemma with
the indicated input, even through a definition or a structure. The last
eight lists record the cited hypotheses. CompareStatements follows proof
dependencies to the actual constructions. -/

private def premiseUses : Array (Name × List Name) := #[
  (`BoundaryDomains.Saturation.Constant, [`BoundaryDomains.Effective.Games.retained_interval,
      `BoundaryDomains.Effective.Separated.connected,
      `BoundaryDomains.Effective.Separated.early_signal,
      `BoundaryDomains.Effective.Separated.entry_run,
      `BoundaryDomains.Effective.Separated.equal_endpoints,
      `BoundaryDomains.Effective.Separated.eventual_solver,
      `BoundaryDomains.Effective.Separated.first,
      `BoundaryDomains.Effective.Separated.first_signal,
      `BoundaryDomains.Effective.Separated.flat,
      `BoundaryDomains.Effective.Separated.four_order,
      `BoundaryDomains.Effective.Separated.four_test,
      `BoundaryDomains.Effective.Separated.hard_padding,
      `BoundaryDomains.Effective.Separated.lower_change,
      `BoundaryDomains.Effective.Separated.maximum_run,
      `BoundaryDomains.Effective.Separated.member_graph,
      `BoundaryDomains.Effective.Separated.member_minimum,
      `BoundaryDomains.Effective.Separated.near_le_hit,
      `BoundaryDomains.Effective.Separated.no_first,
      `BoundaryDomains.Effective.Separated.order_run,
      `BoundaryDomains.Effective.Separated.pad_hit,
      `BoundaryDomains.Effective.Separated.reflection,
      `BoundaryDomains.Effective.Separated.rho,
      `BoundaryDomains.Effective.Separated.signal,
      `BoundaryDomains.Effective.Separated.soft_score,
      `BoundaryDomains.Effective.Separated.soft_solver,
      `BoundaryDomains.Effective.Separated.strict_halts,
      `BoundaryDomains.Effective.Separated.strict_works,
      `BoundaryDomains.Effective.Separated.target_query,
      `BoundaryDomains.Effective.Separated.transfer,
      `BoundaryDomains.Effective.Separated.true_score,
      `BoundaryDomains.Effective.Separated.upper_change,
      `BoundaryDomains.Effective.Separated.value_le,
      `BoundaryDomains.Effective.busy_comparison,
      `BoundaryDomains.Effective.busy_degree,
      `BoundaryDomains.Effective.busy_growth,
      `BoundaryDomains.Effective.supplied_window,
      `BoundaryDomains.Effective.transfer_constant,
      `BoundaryDomains.Effective.worst_dimensions,
      `BoundaryDomains.Saturation.Constant.base_cap,
      `BoundaryDomains.Saturation.Constant.base_fraction,
      `BoundaryDomains.Saturation.Constant.base_hit,
      `BoundaryDomains.Saturation.Constant.base_hit_no,
      `BoundaryDomains.Saturation.Constant.base_pos,
      `BoundaryDomains.Saturation.Constant.base_signal,
      `BoundaryDomains.Saturation.Constant.cap_floor,
      `BoundaryDomains.Saturation.Constant.cap_side,
      `BoundaryDomains.Saturation.Constant.endpoints,
      `BoundaryDomains.Saturation.Constant.extend_hit,
      `BoundaryDomains.Saturation.Constant.four,
      `BoundaryDomains.Saturation.Constant.four_envelope,
      `BoundaryDomains.Saturation.Constant.octuple,
      `BoundaryDomains.Saturation.Constant.padded_cap,
      `BoundaryDomains.Saturation.Constant.padded_signal,
      `BoundaryDomains.Saturation.Constant.remove_near,
      `BoundaryDomains.Saturation.Constant.side_size,
      `BoundaryDomains.Saturation.Constant.size_bound,
      `BoundaryDomains.Saturation.Constant.soft_yes,
      `BoundaryDomains.Saturation.Constant.window]),
  (`BoundaryDomains.Effective.Uniform, [`BoundaryDomains.Effective.Games.retained_interval,
      `BoundaryDomains.Effective.Separated.connected,
      `BoundaryDomains.Effective.Separated.early_signal,
      `BoundaryDomains.Effective.Separated.entry_run,
      `BoundaryDomains.Effective.Separated.equal_endpoints,
      `BoundaryDomains.Effective.Separated.eventual_solver,
      `BoundaryDomains.Effective.Separated.first,
      `BoundaryDomains.Effective.Separated.first_signal,
      `BoundaryDomains.Effective.Separated.flat,
      `BoundaryDomains.Effective.Separated.four_order,
      `BoundaryDomains.Effective.Separated.four_test,
      `BoundaryDomains.Effective.Separated.hard_padding,
      `BoundaryDomains.Effective.Separated.lower_change,
      `BoundaryDomains.Effective.Separated.maximum_run,
      `BoundaryDomains.Effective.Separated.member_graph,
      `BoundaryDomains.Effective.Separated.member_minimum,
      `BoundaryDomains.Effective.Separated.near_le_hit,
      `BoundaryDomains.Effective.Separated.no_first,
      `BoundaryDomains.Effective.Separated.order_run,
      `BoundaryDomains.Effective.Separated.pad_hit,
      `BoundaryDomains.Effective.Separated.reflection,
      `BoundaryDomains.Effective.Separated.rho,
      `BoundaryDomains.Effective.Separated.signal,
      `BoundaryDomains.Effective.Separated.soft_score,
      `BoundaryDomains.Effective.Separated.soft_solver,
      `BoundaryDomains.Effective.Separated.strict_halts,
      `BoundaryDomains.Effective.Separated.strict_works,
      `BoundaryDomains.Effective.Separated.target_query,
      `BoundaryDomains.Effective.Separated.transfer,
      `BoundaryDomains.Effective.Separated.true_score,
      `BoundaryDomains.Effective.Separated.upper_change,
      `BoundaryDomains.Effective.Separated.value_le,
      `BoundaryDomains.Effective.Uniform.base,
      `BoundaryDomains.Effective.Uniform.bound,
      `BoundaryDomains.Effective.Uniform.failure_run,
      `BoundaryDomains.Effective.Uniform.members,
      `BoundaryDomains.Effective.Uniform.overhead_run,
      `BoundaryDomains.Effective.Uniform.padded,
      `BoundaryDomains.Effective.Uniform.reflect_program,
      `BoundaryDomains.Effective.Uniform.size,
      `BoundaryDomains.Effective.Uniform.strict_run,
      `BoundaryDomains.Effective.Uniform.tests,
      `BoundaryDomains.Effective.busy_comparison,
      `BoundaryDomains.Effective.busy_degree,
      `BoundaryDomains.Effective.busy_growth,
      `BoundaryDomains.Effective.supplied_window,
      `BoundaryDomains.Effective.worst_dimensions]),
  (`BoundaryDomains.Effective.Separated, [`BoundaryDomains.Effective.Games.retained_interval,
      `BoundaryDomains.Effective.Separated.connected,
      `BoundaryDomains.Effective.Separated.early_signal,
      `BoundaryDomains.Effective.Separated.entry_run,
      `BoundaryDomains.Effective.Separated.equal_endpoints,
      `BoundaryDomains.Effective.Separated.eventual_solver,
      `BoundaryDomains.Effective.Separated.first,
      `BoundaryDomains.Effective.Separated.first_signal,
      `BoundaryDomains.Effective.Separated.flat,
      `BoundaryDomains.Effective.Separated.four_order,
      `BoundaryDomains.Effective.Separated.four_test,
      `BoundaryDomains.Effective.Separated.hard_padding,
      `BoundaryDomains.Effective.Separated.lower_change,
      `BoundaryDomains.Effective.Separated.maximum_run,
      `BoundaryDomains.Effective.Separated.member_graph,
      `BoundaryDomains.Effective.Separated.member_minimum,
      `BoundaryDomains.Effective.Separated.near_le_hit,
      `BoundaryDomains.Effective.Separated.no_first,
      `BoundaryDomains.Effective.Separated.order_run,
      `BoundaryDomains.Effective.Separated.pad_hit,
      `BoundaryDomains.Effective.Separated.reflection,
      `BoundaryDomains.Effective.Separated.rho,
      `BoundaryDomains.Effective.Separated.signal,
      `BoundaryDomains.Effective.Separated.soft_score,
      `BoundaryDomains.Effective.Separated.soft_solver,
      `BoundaryDomains.Effective.Separated.strict_halts,
      `BoundaryDomains.Effective.Separated.strict_works,
      `BoundaryDomains.Effective.Separated.target_query,
      `BoundaryDomains.Effective.Separated.transfer,
      `BoundaryDomains.Effective.Separated.true_score,
      `BoundaryDomains.Effective.Separated.upper_change,
      `BoundaryDomains.Effective.Separated.value_le,
      `BoundaryDomains.Effective.busy_comparison,
      `BoundaryDomains.Effective.busy_degree,
      `BoundaryDomains.Effective.busy_growth,
      `BoundaryDomains.Effective.supplied_window,
      `BoundaryDomains.Effective.worst_dimensions]),
  (`BoundaryDomains.Controller.Repairs, [`BoundaryDomains.Controller.Costs.all_times,
      `BoundaryDomains.Controller.Costs.initial,
      `BoundaryDomains.Controller.Costs.payment,
      `BoundaryDomains.Controller.restore_core,
      `BoundaryDomains.Controller.scheduled_bound]),
  (`BoundaryDomains.Controller.Reads, [`BoundaryDomains.Controller.Costs.all_times,
      `BoundaryDomains.Controller.factor_run,
      `BoundaryDomains.Controller.matrix_run,
      `BoundaryDomains.Controller.printed_exact,
      `BoundaryDomains.Controller.printed_limit,
      `BoundaryDomains.Controller.scheduled_bound]),
  (`BoundaryDomains.Controller.Supplies, [`BoundaryDomains.Controller.Supplies.prefix,
      `BoundaryDomains.Controller.Supplies.prefix_multiples,
      `BoundaryDomains.Controller.printed_exact,
      `BoundaryDomains.Controller.printed_limit,
      `BoundaryDomains.Controller.printed_upper]),
  (`BoundaryDomains.RankCost.ExpansionBound, [`BoundaryDomains.RankCost.rank_charge,
      `BoundaryDomains.RankCost.unweighted_charge,
      `BoundaryDomains.RankCost.weighted_charge,
      `BoundaryDomains.RootTable.multiplicity_bound]),
  (`BoundaryDomains.Forms.CentralPair, [`BoundaryDomains.Forms.CentralPair.angle,
      `BoundaryDomains.Forms.CentralPair.average_translate,
      `BoundaryDomains.Forms.CentralPair.chosen_forms,
      `BoundaryDomains.Forms.CentralPair.common_forms,
      `BoundaryDomains.Forms.CentralPair.cross_bound,
      `BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.energy_of_near_minimum,
      `BoundaryDomains.Forms.CentralPair.exceptional,
      `BoundaryDomains.Forms.CentralPair.fixed_inner,
      `BoundaryDomains.Forms.CentralPair.near_energy,
      `BoundaryDomains.Forms.CentralPair.near_inner,
      `BoundaryDomains.Forms.CentralPair.original_loss,
      `BoundaryDomains.Forms.CentralPair.projection_bound,
      `BoundaryDomains.Forms.CentralPair.split_bound,
      `BoundaryDomains.Forms.CentralPair.split_energy,
      `BoundaryDomains.Forms.CentralPair.split_preserves,
      `BoundaryDomains.Forms.CentralPair.stationary_energy,
      `BoundaryDomains.Forms.CentralPair.tangent_energy,
      `BoundaryDomains.Forms.CentralPair.three_table_word,
      `BoundaryDomains.Forms.CentralPair.translate,
      `BoundaryDomains.Forms.CentralPair.trivial_center,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion,
      `BoundaryDomains.Forms.CentralPair.weighted_loss,
      `BoundaryDomains.Forms.CentralPair.zero_inner,
      `BoundaryDomains.VectorAction.central_mean,
      `BoundaryDomains.VectorAction.central_shift,
      `BoundaryDomains.VectorAction.exceptional,
      `BoundaryDomains.VectorAction.group_angle,
      `BoundaryDomains.VectorAction.mean_norm,
      `BoundaryDomains.VectorAction.passive,
      `BoundaryDomains.VectorAction.projection_bound,
      `BoundaryDomains.VectorAction.split_bound,
      `BoundaryDomains.VectorAction.split_energy,
      `BoundaryDomains.VectorAction.split_keep,
      `BoundaryDomains.VectorAction.zero_overlap]),
  (`BoundaryDomains.WindowTransfer, [`BoundaryDomains.CodeGraph.iso_window,
      `BoundaryDomains.CodeGraph.triple_transfer,
      `BoundaryDomains.Cubic.compose_window,
      `BoundaryDomains.Cubic.window_value,
      `BoundaryDomains.Joint.CostLayer.shift,
      `BoundaryDomains.Joint.component_shift,
      `BoundaryDomains.Joint.lower_shift,
      `BoundaryDomains.Joint.near_shift,
      `BoundaryDomains.Rates.graph_endpoints,
      `BoundaryDomains.Rates.graph_missing,
      `BoundaryDomains.Rates.graph_orders,
      `BoundaryDomains.Rates.joint_law,
      `BoundaryDomains.Rates.strict_cost,
      `BoundaryDomains.Rates.strict_cover,
      `BoundaryDomains.Rates.strict_levels,
      `BoundaryDomains.WindowTransfer.minimum,
      `BoundaryDomains.WindowTransfer.readings,
      `BoundaryDomains.WindowTransfer.sandwich,
      `BoundaryDomains.WindowTransfer.soft_eq,
      `BoundaryDomains.WindowTransfer.strict_eq,
      `BoundaryDomains.strict_neutral_loss,
      `BoundaryDomains.three_parameter_cost,
      `BoundaryDomains.three_parameter_maximum,
      `BoundaryDomains.three_parameter_readings]),
  (`BoundaryDomains.Bounds.Expansion, [`BoundaryDomains.Bounds.Expansion.coarea,
      `BoundaryDomains.Bounds.Expansion.count,
      `BoundaryDomains.Bounds.Expansion.incidence,
      `BoundaryDomains.Bounds.Expansion.poincare,
      `BoundaryDomains.Bounds.Expansion.small_support,
      `BoundaryDomains.Bounds.Port.scalar_lower,
      `BoundaryDomains.Bounds.Port.soft_degree,
      `BoundaryDomains.Bounds.Port.weighted_metric,
      `BoundaryDomains.Bounds.Sparse.port_degree,
      `BoundaryDomains.Bounds.Weighted.input_lower,
      `BoundaryDomains.Bounds.Weighted.linked_degree,
      `BoundaryDomains.Bounds.Weighted.rows_lower,
      `BoundaryDomains.Bounds.Weighted.test_graph,
      `BoundaryDomains.Bounds.Weighted.trace_obstruction,
      `BoundaryDomains.Bounds.Weighted.weighted_degrees,
      `BoundaryDomains.Bounds.Weighted.zero_row,
      `BoundaryDomains.Bounds.cluster_of_expansion]),
  (`BoundaryDomains.Bounds.Poincare, [`BoundaryDomains.Bounds.ClusterTests.gram_lower,
      `BoundaryDomains.Bounds.ClusterTests.lower,
      `BoundaryDomains.Bounds.ClusterTests.matching_overlap,
      `BoundaryDomains.Bounds.ClusterTests.metric_lower,
      `BoundaryDomains.Bounds.ClusterTests.overlap_lower,
      `BoundaryDomains.Bounds.Poincare.matrix,
      `BoundaryDomains.Bounds.Sparse.internal_link,
      `BoundaryDomains.Bounds.Sparse.metric_witness,
      `BoundaryDomains.Bounds.Sparse.port_valid,
      `BoundaryDomains.Bounds.Weighted.label_certificate,
      `BoundaryDomains.Bounds.Weighted.label_degree,
      `BoundaryDomains.Bounds.Weighted.whole_moment,
      `BoundaryDomains.Bounds.Worst.link_member,
      `BoundaryDomains.Bounds.projection_moment,
      `BoundaryDomains.Bounds.weighted_certificate]),
  (`BoundaryDomains.Bounds.ClusterTests, [`BoundaryDomains.Bounds.ClusterTests.gram_lower,
      `BoundaryDomains.Bounds.ClusterTests.lower,
      `BoundaryDomains.Bounds.ClusterTests.matching_overlap,
      `BoundaryDomains.Bounds.ClusterTests.metric_lower,
      `BoundaryDomains.Bounds.ClusterTests.overlap_lower,
      `BoundaryDomains.Bounds.Sparse.internal_link,
      `BoundaryDomains.Bounds.Sparse.metric_witness,
      `BoundaryDomains.Bounds.Sparse.port_valid,
      `BoundaryDomains.Bounds.Worst.link_member]),
  (`BoundaryDomains.EtrInput.OrdinaryInversion, [`BoundaryDomains.EtrInput.inversion_input,
      `BoundaryDomains.EtrInput.named_complete,
      `BoundaryDomains.EtrInput.single_complete,
      `BoundaryDomains.EtrInput.single_hard_family,
      `BoundaryDomains.EtrInput.single_reduction,
      `BoundaryDomains.EtrInput.source_step]),
  (`BoundaryDomains.RealInput.Ordinary, [`BoundaryDomains.Attained.attained_language,
      `BoundaryDomains.Attained.bounded_decider,
      `BoundaryDomains.Attained.enumerable,
      `BoundaryDomains.Attained.integer_enumeration,
      `BoundaryDomains.Attained.integer_language,
      `BoundaryDomains.Attained.integer_test,
      `BoundaryDomains.Attained.order_obstruction,
      `BoundaryDomains.Attained.test_reaches,
      `BoundaryDomains.Discount.criteria_graph,
      `BoundaryDomains.Discount.evaluation_graph,
      `BoundaryDomains.Discount.universal_reading,
      `BoundaryDomains.Effective.MIPHalting.retained_family,
      `BoundaryDomains.Effective.MIPHalting.retained_with_gap,
      `BoundaryDomains.Effective.arithmetic_jump,
      `BoundaryDomains.Effective.arithmetic_levels,
      `BoundaryDomains.Effective.attained_cut,
      `BoundaryDomains.Effective.bound_computes,
      `BoundaryDomains.Effective.busy_family,
      `BoundaryDomains.Effective.busy_family_interpreters,
      `BoundaryDomains.Effective.degree_barrier,
      `BoundaryDomains.Effective.dyadic_comparisons,
      `BoundaryDomains.Effective.exact_criteria,
      `BoundaryDomains.Effective.fixed_positive_rational,
      `BoundaryDomains.Effective.margin_order,
      `BoundaryDomains.Effective.other_cuts,
      `BoundaryDomains.Effective.upper_cut_consequences,
      `BoundaryDomains.Effective.promise_evaluation,
      `BoundaryDomains.Effective.reads_from_order,
      `BoundaryDomains.Effective.reduction_chain,
      `BoundaryDomains.Effective.safe_window,
      `BoundaryDomains.Effective.series_collapse,
      `BoundaryDomains.Effective.series_evaluation,
      `BoundaryDomains.Effective.series_soft,
      `BoundaryDomains.Effective.series_strict,
      `BoundaryDomains.Effective.strict_orders_frequent,
      `BoundaryDomains.Effective.supplied_window_degree,
      `BoundaryDomains.Effective.unbounded_strict_cost,
      `BoundaryDomains.FiniteTest.cap_search,
      `BoundaryDomains.FiniteTest.order_value,
      `BoundaryDomains.HomInput.standard_attained,
      `BoundaryDomains.KernelDecision.decide_kernel,
      `BoundaryDomains.RealInput.finite_order,
      `BoundaryDomains.RealInput.real_decision]),
  (`BoundaryDomains.HomInput.OrdinaryOdd, [`BoundaryDomains.Attained.integer_hardness,
      `BoundaryDomains.HomInput.odd_input,
      `BoundaryDomains.HomInput.standard_attained]),
  (`BoundaryDomains.HomInput.OrdinaryCycle, [`BoundaryDomains.Attained.integer_undecidable,
      `BoundaryDomains.Attained.order_obstruction,
      `BoundaryDomains.HomInput.cycle_input,
      `BoundaryDomains.HomInput.standard_attained]),
  (`BoundaryDomains.Effective.MIPHalting, [`BoundaryDomains.CodeGraph.all_inputs,
      `BoundaryDomains.CodeGraph.degree_algorithm,
      `BoundaryDomains.CodeGraph.pair_algorithm,
      `BoundaryDomains.Controller.contest_conditions,
      `BoundaryDomains.Controller.halting_contests,
      `BoundaryDomains.Discount.complementary_gaps,
      `BoundaryDomains.Discount.contest_indices,
      `BoundaryDomains.Discount.evaluation_graph,
      `BoundaryDomains.Discount.halting_degree,
      `BoundaryDomains.Discount.independent_degrees,
      `BoundaryDomains.Discount.paid_list,
      `BoundaryDomains.Discount.paid_schedule,
      `BoundaryDomains.Discount.prescribed,
      `BoundaryDomains.Discount.price_selection,
      `BoundaryDomains.Discount.universal_reading,
      `BoundaryDomains.Effective.MIPHalting.constant_intervals,
      `BoundaryDomains.Effective.MIPHalting.doubled,
      `BoundaryDomains.Effective.MIPHalting.games,
      `BoundaryDomains.Effective.MIPHalting.listed_gap_inputs,
      `BoundaryDomains.Effective.MIPHalting.listed_inputs,
      `BoundaryDomains.Effective.MIPHalting.numeric,
      `BoundaryDomains.Effective.MIPHalting.retained_family,
      `BoundaryDomains.Effective.MIPHalting.retained_with_gap,
      `BoundaryDomains.Effective.MIPHalting.separated,
      `BoundaryDomains.Effective.MIPHalting.vector_games,
      `BoundaryDomains.Effective.Measures.soft_jump,
      `BoundaryDomains.Effective.Separates.inseparable,
      `BoundaryDomains.Effective.UnitGraph.opposites,
      `BoundaryDomains.Effective.busy_family,
      `BoundaryDomains.Effective.busy_family_interpreters,
      `BoundaryDomains.Effective.degree_barrier,
      `BoundaryDomains.Effective.measures_jump,
      `BoundaryDomains.Effective.no_half,
      `BoundaryDomains.Effective.series_evaluation,
      `BoundaryDomains.Effective.series_strict,
      `BoundaryDomains.Effective.strict_iff_jump,
      `BoundaryDomains.Effective.supplied_window_degree]),
  (`BoundaryDomains.Effective.MNYCompression, [`BoundaryDomains.Effective.MNYCompression.stages,
      `BoundaryDomains.Discount.criteria_graph,
      `BoundaryDomains.Discount.universal_reading,
      `BoundaryDomains.Effective.MNYCompression.checkers,
      `BoundaryDomains.Effective.MNYCompression.games,
      `BoundaryDomains.Effective.MNYCompression.labelled,
      `BoundaryDomains.Effective.MNYCompression.labelled_unattained,
      `BoundaryDomains.Effective.MNYCompression.programs,
      `BoundaryDomains.Effective.MNYCompression.retained_checkers,
      `BoundaryDomains.Effective.MNYCompression.saturation,
      `BoundaryDomains.Effective.MNYCompression.scores,
      `BoundaryDomains.Effective.UnitGraph.fixed_program,
      `BoundaryDomains.Effective.UnitGraph.reverse_program,
      `BoundaryDomains.Effective.equality_hardness,
      `BoundaryDomains.Effective.exact_criteria,
      `BoundaryDomains.Effective.fixed_gap_complete,
      `BoundaryDomains.Effective.fixed_gap_hardness,
      `BoundaryDomains.Effective.fixed_positive_rational,
      `BoundaryDomains.Effective.high_hardness,
      `BoundaryDomains.Effective.other_cuts,
      `BoundaryDomains.Effective.upper_cut_consequences,
      `BoundaryDomains.Effective.partition_hardness,
      `BoundaryDomains.Effective.perfect_equality,
      `BoundaryDomains.Effective.perfect_hardness,
      `BoundaryDomains.Effective.positive_gap_hardness,
      `BoundaryDomains.Effective.reduction_chain,
      `BoundaryDomains.Effective.saturation_hardness,
      `BoundaryDomains.Effective.series_collapse,
      `BoundaryDomains.Effective.strict_equal_hardness]),
  (`BoundaryDomains.Bounds.Bag.MeyerDiagonal, [`BoundaryDomains.Bounds.Bag.MeyerDiagonal.rational,
      `BoundaryDomains.Bounds.Bag.coordinate_search,
      `BoundaryDomains.Bounds.Bag.diagonal_length,
      `BoundaryDomains.Bounds.Bag.represent_length,
      `BoundaryDomains.Bounds.Bag.tested_minimum,
      `BoundaryDomains.Bounds.Bag.common_rows,
      `BoundaryDomains.Bounds.Bag.finite_tree_gram,
      `BoundaryDomains.Bounds.Bag.four_lengths,
      `BoundaryDomains.Bounds.Bag.inside_bag,
      `BoundaryDomains.Bounds.Bag.one_bag,
      `BoundaryDomains.Bounds.Bag.represent_four,
      `BoundaryDomains.Bounds.Bag.select_length,
      `BoundaryDomains.Bounds.Bag.tree_gram,
      `BoundaryDomains.Bounds.Bag.two_pairs]),
  (`BoundaryDomains.Factor.SiegelFourSquares, [`BoundaryDomains.Factor.SiegelFourSquares.including_zero,
      `BoundaryDomains.Bounds.Capacity.joint_spread,
      `BoundaryDomains.Bounds.Capacity.zero_bill,
      `BoundaryDomains.Bounds.Flow.neutral_observation,
      `BoundaryDomains.CodeGraph.Input.build_spec,
      `BoundaryDomains.CodeGraph.Input.compilation_estimates,
      `BoundaryDomains.CodeGraph.Input.cubic_values,
      `BoundaryDomains.CodeGraph.Input.pair_values,
      `BoundaryDomains.CodeGraph.Input.physical_accounting,
      `BoundaryDomains.CodeGraph.Input.shorten_correct,
      `BoundaryDomains.CodeGraph.all_inputs,
      `BoundaryDomains.CodeGraph.assemble_spec,
      `BoundaryDomains.CodeGraph.clock_quota,
      `BoundaryDomains.CodeGraph.common_input,
      `BoundaryDomains.CodeGraph.degree_algorithm,
      `BoundaryDomains.CodeGraph.describe_correct,
      `BoundaryDomains.CodeGraph.pair_algorithm,
      `BoundaryDomains.CodeGraph.printer_readings,
      `BoundaryDomains.CodeGraph.rateGraph_law,
      `BoundaryDomains.CodeGraph.rate_outputs,
      `BoundaryDomains.CodeGraph.series_algorithm,
      `BoundaryDomains.CodeGraph.series_spec,
      `BoundaryDomains.Compiler.compiled_program,
      `BoundaryDomains.Compiler.numbered_compiled,
      `BoundaryDomains.Compiler.numbered_strict,
      `BoundaryDomains.Compiler.numbered_values,
      `BoundaryDomains.Compiler.original_strict_write,
      `BoundaryDomains.Compiler.program_realization,
      `BoundaryDomains.Compiler.sharp_joint_long,
      `BoundaryDomains.Compiler.strict_graph,
      `BoundaryDomains.Compiler.strict_long,
      `BoundaryDomains.Controller.common_cost,
      `BoundaryDomains.Controller.cubic_prices,
      `BoundaryDomains.Controller.graph_exact,
      `BoundaryDomains.Controller.graph_limit,
      `BoundaryDomains.Controller.one_graph,
      `BoundaryDomains.Controller.printed_exact,
      `BoundaryDomains.Controller.printed_limit,
      `BoundaryDomains.Controller.printed_upper,
      `BoundaryDomains.Controller.program_upper,
      `BoundaryDomains.Controller.universal_series,
      `BoundaryDomains.Discount.complementary_gaps,
      `BoundaryDomains.Discount.criteria_graph,
      `BoundaryDomains.Discount.evaluation_graph,
      `BoundaryDomains.Discount.halting_degree,
      `BoundaryDomains.Discount.independent_degrees,
      `BoundaryDomains.Discount.paid_list,
      `BoundaryDomains.Discount.paid_schedule,
      `BoundaryDomains.Discount.price_selection,
      `BoundaryDomains.Discount.universal_reading,
      `BoundaryDomains.Effective.degree_barrier,
      `BoundaryDomains.Factor.field_mean,
      `BoundaryDomains.Factor.four_gram_squares,
      `BoundaryDomains.Factor.gram_spectrum,
      `BoundaryDomains.Factor.local_squares,
      `BoundaryDomains.Factor.mean_from_four,
      `BoundaryDomains.Factor.minimum_mean,
      `BoundaryDomains.Factor.simultaneous_squares,
      `BoundaryDomains.Factor.supported_squares,
      `BoundaryDomains.Isolator.diagram_components,
      `BoundaryDomains.Isolator.effective_joint,
      `BoundaryDomains.Joint.arithmetic_graph,
      `BoundaryDomains.Joint.arithmetic_layer,
      `BoundaryDomains.Joint.complementary_program,
      `BoundaryDomains.Joint.diagram_orders,
      `BoundaryDomains.Joint.endpoint_example,
      `BoundaryDomains.Joint.independent_programs,
      `BoundaryDomains.Joint.joint_orders,
      `BoundaryDomains.Joint.joint_realization,
      `BoundaryDomains.Joint.joint_slack_law,
      `BoundaryDomains.Joint.limiting_graph,
      `BoundaryDomains.Joint.limiting_layer,
      `BoundaryDomains.Joint.neutral_slack,
      `BoundaryDomains.Joint.quartic_layer,
      `BoundaryDomains.Joint.realize_three,
      `BoundaryDomains.Joint.two_cost_layers,
      `BoundaryDomains.Rates.power_graph,
      `BoundaryDomains.Rates.root_example,
      `BoundaryDomains.Rates.two_rates])
]

private partial def inputTypes : Expr → List Expr
  | .forallE _ ty body _ => ty :: inputTypes body
  | .mdata _ body => inputTypes body
  | .letE _ _ val body _ => inputTypes (body.instantiate1 val)
  | e => if e.isApp && e.getAppFn.isLambda then inputTypes e.headBeta else []

private def hasInput (affected : NameSet) (ty : Expr) : Bool :=
  (inputTypes ty).any fun arg => arg.getUsedConstants.any (affected.contains ·)

/-- Reviewed sources of construction data. Two proofs build a structure
directly from ordinary edge counts or scalar estimates. CompareStatements
also checks the constructor and the intermediate steps in those proofs. -/
private def builders : List (Name × List Name) := [
  (`BoundaryDomains.Saturation.Constant, [`BoundaryDomains.Saturation.Arena.constant,
      `BoundaryDomains.Saturation.Arena.trimmed_constant]),
  (`BoundaryDomains.Effective.Uniform, [`BoundaryDomains.Effective.PrintedGames.uniform,
      `BoundaryDomains.Effective.PrintedGames.listed_uniform]),
  (`BoundaryDomains.Effective.Separated, [`BoundaryDomains.Effective.PrintedGames.halting,
      `BoundaryDomains.Effective.PrintedGames.separated_listed]),
  (`BoundaryDomains.Controller.Repairs, [`BoundaryDomains.Controller.repair_subring,
      `BoundaryDomains.Controller.repairs_top]),
  (`BoundaryDomains.Controller.Reads, [`BoundaryDomains.Controller.GamePrint.finite,
      `BoundaryDomains.Controller.GraphPrint.finite,
      `BoundaryDomains.Controller.GraphPrint.product]),
  (`BoundaryDomains.Controller.Supplies, [`BoundaryDomains.Controller.GamePrint.supply,
      `BoundaryDomains.Controller.GraphPrint.strict_supply,
      `BoundaryDomains.Controller.GraphPrint.soft_supply]),
  (`BoundaryDomains.RankCost.ExpansionBound, [`BoundaryDomains.Forms.CentralPair.direct_expansion,
      `BoundaryDomains.Forms.CentralPair.uniform_expansion]),
  (`BoundaryDomains.Forms.CentralPair, [`BoundaryDomains.RootTable.central_pair]),
  (`BoundaryDomains.WindowTransfer, [`BoundaryDomains.Cubic.fan_transfer,
      `BoundaryDomains.Cubic.ports_transfer,
      `BoundaryDomains.Cubic.thread_transfer,
      `BoundaryDomains.Cubic.path_expansion,
      `BoundaryDomains.CodeGraph.seal_window,
      `BoundaryDomains.CodeGraph.path_window,
      `BoundaryDomains.star_transfer]),
  (`BoundaryDomains.Bounds.Expansion, [`BoundaryDomains.Bounds.Expanders.internal_graph,
      `BoundaryDomains.Bounds.expansion_from_cuts]),
  (`BoundaryDomains.Bounds.Poincare, [`BoundaryDomains.Bounds.Expansion.poincare]),
  (`BoundaryDomains.Bounds.ClusterTests, [`BoundaryDomains.Bounds.cluster_of_expansion,
      `BoundaryDomains.Bounds.projection_moment,
      `BoundaryDomains.Bounds.cluster_from_cuts])
]

/-- For each registered condition, find all proofs depending on a consumer.
When the condition is absent from the new theorem's inputs, the proof
must also reach one of the reviewed constructions for that condition. -/
private def checkBuilders (env : Environment) (roots : Array Name) : CommandElabM Unit := do
  let idx := users env roots.toList true
  let mut checked : NameSet := {}
  let mut totals : NameSet := {}
  let mut pairs : Nat := 0
  for (h, sources) in builders do
    unless contracts.any (·.1 == h) && !checked.contains h && !sources.isEmpty do
      throwError "Missing, repeated or unknown construction source for {h}"
    checked := checked.insert h
    let some (_, inputs) := premiseUses.find? (·.1 == h) | throwError "No consumers for {h}"
    let assumed := inputs.foldl (fun (s : NameSet) n => s.insert n) {}
    for b in sources do
      unless roots.contains b && !assumed.contains b do
        throwError "The proposed builder {b} is missing or assumes {h}"
    let depends := downstream idx inputs
    let supplied := downstream idx sources
    for n in roots do
      if depends.contains n && !assumed.contains n then
        unless supplied.contains n do
          throwError "{n} uses a lemma requiring {h} without a reviewed construction"
        totals := totals.insert n
        pairs := pairs + 1
  unless checked.size == contracts.size do throwError "A construction source is missing"
  logInfo m!"Checked {pairs} construction uses in {totals.size} proofs for {checked.size} conditions."

/-- Compare the actual input sets, in both directions, with the reviewed lists. -/
private def checkContracts (env : Environment) (items : Array Correspondence)
    (index : Std.HashMap Name (List Name)) : CommandElabM Unit := do
  let mapped : NameSet := items.foldl (fun acc item =>
    item.proofs.foldl (fun acc n => acc.insert n) acc) {}
  let registered : NameSet := (contracts ++ externalHypotheses).foldl (fun acc p => acc.insert p.1) {}
  let mut reviewed : NameSet := {}
  let mut abstractRoots : NameSet := {}
  let cited := externalHypotheses.map (·.1)
  let mut relativeRoots : NameSet := {}
  for (h, allowed) in premiseUses do
    unless registered.contains h && !reviewed.contains h do
      throwError "Duplicate or unknown premise {h}"
    reviewed := reviewed.insert h
    let affected := usersOf index h
    let mut seen : NameSet := {}
    for n in paperTheorems ++ theoreticalTheorems do
      let some info := env.find? n | throwError "Missing proved declaration {n}"
      if hasInput affected info.type then
        seen := seen.insert n
        if cited.contains h then
          relativeRoots := relativeRoots.insert n
        else
          abstractRoots := abstractRoots.insert n
        unless allowed.contains n do logError m!"{n} has an unreviewed premise involving {h}"
    for n in allowed do
      unless seen.contains n do logError m!"{n} is no longer a consumer of {h}"
    unless seen.size == allowed.length do logError m!"Check the input list for {h}"
  unless reviewed.size == registered.size do throwError "A registered premise has no review"
  let linked : Nat := mapped.foldl (fun i n => if abstractRoots.contains n then i+1 else i) 0
  logInfo m!"Checked {mapped.size} distinct linked results. {linked} take a construction hypothesis."
  logInfo m!"Over all proof roots, {abstractRoots.size} take a construction hypothesis and {relativeRoots.size} take a literature input."

/-- An earlier version took these three statements from outside the library.
They must now have proofs with no hypotheses, and cannot be arguments of the
exported results, even through another local definition. -/
private def checkDischarged (env : Environment)
    (index : Std.HashMap Name (List Name)) : CommandElabM Unit := do
  let closed := [
    (`BoundaryDomains.FiniteTest.RealSampling, `BoundaryDomains.FiniteTest.realSampling),
    (`BoundaryDomains.RankRing.FactorComparison, `BoundaryDomains.RankRing.factorComparison),
    (`BoundaryDomains.RankRing.NormalSupportCuts, `BoundaryDomains.RankRing.normalSupportCuts)]
  for (claim, proof) in closed do
    let some (.thmInfo t) := env.find? proof | throwError "Missing internal proof {proof}"
    unless t.type.isConstOf claim && theoreticalTheorems.contains proof do
      throwError "A proof of {claim} is no longer unconditional"
    let affected := usersOf index claim
    for n in paperTheorems ++ theoreticalTheorems do
      let some info := env.find? n | throwError "Missing proved theorem {n}"
      if hasInput affected info.type then throwError "{n} assumes the proved result {claim}"

/-- The cited predicates stop at the external mathematics. In particular,
a source on games may supply games, never the graph reductions being proved. -/
private def checkLiterature (env : Environment)
    (index : Std.HashMap Name (List Name)) : CommandElabM Unit := do
  let conversions := [
    (`BoundaryDomains.RealInput.Ordinary, `BoundaryDomains.FiniteTest.RealDecision,
      `BoundaryDomains.RealInput.real_decision),
    (`BoundaryDomains.EtrInput.OrdinaryInversion, `BoundaryDomains.FiniteTest.InversionHardness,
      `BoundaryDomains.EtrInput.inversion_input),
    (`BoundaryDomains.HomInput.OrdinaryOdd, `BoundaryDomains.Attained.OddHardness,
      `BoundaryDomains.HomInput.odd_input),
    (`BoundaryDomains.HomInput.OrdinaryCycle, `BoundaryDomains.Attained.CycleUndecidable,
      `BoundaryDomains.HomInput.cycle_input)]
  for (ordinary, internal, proof) in conversions do
    let some (.thmInfo t) := env.find? proof | throwError "Missing coding proof {proof}"
    let .forallE _ a b _ := t.type | throwError "Expected one coding input to {proof}"
    unless a.isConstOf ordinary && b.isConstOf internal && paperTheorems.contains proof do
      throwError "The change of coding in {proof} has extra assumptions or a different conclusion"
    if (usersOf index internal).contains ordinary then
      throwError "The citation {ordinary} assumes the internal encoding {internal}"
  let requirements : List (Name × List Name) := [
    (`BoundaryDomains.RealInput.Ordinary,
      [`Computable, `BoundaryDomains.EtrInput.Arithmetic, `BoundaryDomains.EtrInput.text,
        `BoundaryDomains.RealInput.elementary, `BoundaryDomains.EtrInput.finiteEquality]),
    (`BoundaryDomains.EtrInput.OrdinaryInversion,
      [`Turing.TM2ComputableInPolyTime, `BoundaryDomains.EtrInput.text, `BoundaryDomains.EtrInput.write,
        `BoundaryDomains.EtrInput.finiteRoot, `BoundaryDomains.EtrInput.finiteInversion]),
    (`BoundaryDomains.HomInput.OrdinaryOdd,
      [`Computable, `BoundaryDomains.Effective.programHalts, `BoundaryDomains.HomInput.oddInput]),
    (`BoundaryDomains.HomInput.OrdinaryCycle,
      [`Computable, `BoundaryDomains.HomInput.cycleInput]),
    (`BoundaryDomains.Effective.MIPHalting,
      [`BoundaryDomains.Effective.ruleAlgorithm, `BoundaryDomains.Effective.sampledQuestions,
        `BoundaryDomains.Effective.programHalts, `BoundaryDomains.Saturation.Measurement,
        `BoundaryDomains.Bounds.energy, `BoundaryDomains.Effective.selfConsistent,
        `BoundaryDomains.Effective.tensorSuccess]),
    (`BoundaryDomains.Effective.MNYCompression,
      [`BoundaryDomains.Effective.ruleAlgorithm, `BoundaryDomains.Effective.uniformQuestions,
        `BoundaryDomains.Effective.PrefixTest, `BoundaryDomains.Effective.haltingSentence,
        `BoundaryDomains.Effective.finiteScore, `BoundaryDomains.Effective.fullSync]),
    (`BoundaryDomains.Factor.SiegelFourSquares, [`FiniteDimensional, `AlgHom, `Ne, `HPow.hPow]),
    (`BoundaryDomains.Bounds.Bag.MeyerDiagonal, [`Int, `HPow.hPow, `Exists])]
  let typed := [
    (`BoundaryDomains.Effective.MIPHalting, [`BoundaryDomains.Effective.drawCount,
      `BoundaryDomains.Effective.tensorAction]),
    (`BoundaryDomains.Effective.MNYCompression, [`BoundaryDomains.Effective.FiniteTrace,
      `BoundaryDomains.Effective.acceptance, `BoundaryDomains.Saturation.Measurement,
      `BoundaryDomains.Effective.PrefixTest.mk]),
    (`BoundaryDomains.HomInput.OrdinaryOdd, [`BoundaryDomains.HomInput.assignment,
      `BoundaryDomains.Attained.PairsOfFive]),
    (`BoundaryDomains.HomInput.OrdinaryCycle, [`BoundaryDomains.HomInput.assignment]),
    (`BoundaryDomains.EtrInput.OrdinaryInversion, [`BoundaryDomains.EtrInput.Arithmetic.names,
      `BoundaryDomains.EtrInput.rowNames, `BoundaryDomains.FiniteTest.Clause.holds]),
    (`BoundaryDomains.RealInput.Ordinary, [`BoundaryDomains.EtrInput.Arithmetic.names,
      `BoundaryDomains.EtrInput.Arithmetic.eval])]
  for (source, required) in typed do
    for n in required do
      unless (usersOf index n).contains source do
        throwError "The premises of {source} have lost {n}"
  let forbidden := [`BoundaryDomains.EtrInput.root, `BoundaryDomains.EtrInput.satisfies,
    `BoundaryDomains.RealInput.parts, `BoundaryDomains.RealInput.represents,
    `BoundaryDomains.Effective.GameAlgorithm, `BoundaryDomains.Effective.CodedStages,
    `BoundaryDomains.Effective.TaggedTest, `BoundaryDomains.Effective.branchWeight,
    `BoundaryDomains.Effective.mixedPlay, `BoundaryDomains.Effective.finitePlay,
    `BoundaryDomains.Effective.oracularPlay, `BoundaryDomains.Effective.checkThrough,
    `BoundaryDomains.Saturation.Arena.sound, `BoundaryDomains.Saturation.Arena.loss,
    `BoundaryDomains.Saturation.Arena.vectorLoss, `BoundaryDomains.Effective.PrintedGames,
    `BoundaryDomains.Effective.Halt, `BoundaryDomains.Effective.tailStep,
    `BoundaryDomains.Effective.separate, `BoundaryDomains.Saturation.Arena.approaches,
    `BoundaryDomains.Saturation.Arena.perfect, `BoundaryDomains.Saturation.Saturated,
    `BoundaryDomains.Attained.attained, `BoundaryDomains.FiniteTest.CompleteExistsReal,
    `BoundaryDomains.strict, `BoundaryDomains.soft, `BoundaryDomains.optimum, `BoundaryDomains.capped]
    ++ contracts.toList.map (·.1)
  let sources := externalHypotheses.map (·.1)
  unless sources.size == requirements.length do throwError "Literature register changed"
  for (source, expected) in requirements do
    unless sources.contains source do throwError "Unreviewed literature input list"
    let some (.defnInfo d) := env.find? source | throwError "Missing statement {source}"
    let names := d.value.getUsedConstants
    for n in expected do
      unless names.contains n do logError m!"The cited input {source} no longer specifies {n}"
    for n in forbidden do
      if (usersOf index n).contains source then
        logError m!"The cited input {source} depends on the project conclusion {n}"
  logInfo m!"Checked {sources.size} citation boundaries, the finite source models, four changes of encoding and three unconditional proofs."


/-- The four printed results with a conditional statement. The exact
list for each individual conclusion is checked separately below. -/
private def statedConditions (number : String) : List Name :=
  match number with
  | "II 2.3" => [`BoundaryDomains.WindowTransfer]
  | "III 8.1" => [`BoundaryDomains.Bounds.Poincare]
  | "III 6.2" => [`BoundaryDomains.Bounds.Expansion]
  | "III 6.3" => [`BoundaryDomains.Bounds.ClusterTests, `BoundaryDomains.Bounds.Poincare]
  | _ => []

/-- A condition on an estimate cannot pass to a graph existence statement
listed beside it, even within the same numbered result. -/
private def conditionalStatements : List (String × Name × List Name) := [
  ("II 2.3", `BoundaryDomains.WindowTransfer.readings, [`BoundaryDomains.WindowTransfer]),
  ("II 2.3", `BoundaryDomains.three_parameter_cost, [`BoundaryDomains.WindowTransfer]),
  ("II 2.3", `BoundaryDomains.WindowTransfer.strict_eq, [`BoundaryDomains.WindowTransfer]),
  ("II 2.3", `BoundaryDomains.WindowTransfer.soft_eq, [`BoundaryDomains.WindowTransfer]),
  ("II 2.3", `BoundaryDomains.three_parameter_maximum, [`BoundaryDomains.WindowTransfer]),
  ("III 6.2", `BoundaryDomains.Bounds.Expansion.poincare, [`BoundaryDomains.Bounds.Expansion]),
  ("III 6.3", `BoundaryDomains.Bounds.ClusterTests.lower, [`BoundaryDomains.Bounds.Poincare, `BoundaryDomains.Bounds.ClusterTests]),
  ("III 6.3", `BoundaryDomains.Bounds.projection_moment, [`BoundaryDomains.Bounds.Poincare]),
  ("III 8.1", `BoundaryDomains.Bounds.Weighted.label_certificate, [`BoundaryDomains.Bounds.Poincare]),
  ("III 8.1", `BoundaryDomains.Bounds.Weighted.label_degree, [`BoundaryDomains.Bounds.Poincare])
]

/-- Inputs allowed on auxiliary lemmas need not be legitimate hypotheses
of the conclusions. In particular a paper cannot claim to finish a reduction
by citing only the intermediate statement in our internal coding. -/
private def checkConclusions (env : Environment) (items : Array Correspondence)
    (index : Std.HashMap Name (List Name)) : CommandElabM Unit := do
  let derived := [`BoundaryDomains.FiniteTest.RealDecision, `BoundaryDomains.FiniteTest.InversionHardness,
    `BoundaryDomains.Attained.OddHardness, `BoundaryDomains.Attained.CycleUndecidable,
    `BoundaryDomains.FiniteTest.RealSampling, `BoundaryDomains.RankRing.FactorComparison,
    `BoundaryDomains.RankRing.NormalSupportCuts]
  let boundaries := (contracts.toList.map (·.1) ++ derived ++
    externalHypotheses.toList.map (·.1)).map fun n => (n, usersOf index n)
  let mut rows : Nat := 0
  let mut abstractCount : Nat := 0
  for item in items do
    if item.conclusions.isEmpty then throwError "{item.number} only lists auxiliary results"
    let expected := item.inputs ++ statedConditions item.number
    if !(statedConditions item.number).isEmpty then abstractCount := abstractCount + 1
    let mut actual : NameSet := {}
    let mut seen : NameSet := {}
    for n in item.conclusions do
      if item.auxiliaries.contains n || seen.contains n then
        throwError "{item.number} repeats a conclusion {n}"
      seen := seen.insert n
      let some (.thmInfo t) := env.find? n | throwError "Missing conclusion {n}"
      let localConditions := match conditionalStatements.find? fun (num, decl, _) =>
          num == item.number && decl == n with
        | some (_, _, conditions) => conditions
        | none => []
      for h in localConditions do
        unless (statedConditions item.number).contains h && hasInput (usersOf index h) t.type do
          throwError "{item.number} changed the registered assumptions on {n} for {h}"
      for (source, affected) in boundaries do
        if hasInput affected t.type then
          unless item.inputs.contains source || localConditions.contains source do
            throwError "{item.number} does not allow {source} on {n}"
          actual := actual.insert source

    for n in expected do
      unless actual.contains n do
        logError m!"{item.number} has no concluding theorem using the stated input {n}"
    rows := rows + 1
  for (num, n, _) in conditionalStatements do
    unless items.any (fun entry => entry.number == num && entry.conclusions.contains n) do
      throwError "{num} is missing the reviewed conditional theorem {n}"
  logInfo m!"Checked the conclusion lists for {rows} numbered results. {abstractCount} have stated construction hypotheses."

/-- An unnumbered consequence after II 31.1 uses real decision to
compute a finite maximum. The decision algorithm after II 21.3 has its own
real feasibility input. Neither input belongs to the preceding result. The
cubic examples following III 15.5 use Siegel via II 9.1. The remaining entries isolate individual statements whose inputs can be obscured
by a more general result in the same section. -/
private def readings : List (Name × List Name) := [
  (`BoundaryDomains.Along.axis_error, []),
  (`BoundaryDomains.Along.calibrated_reference, []),
  (`BoundaryDomains.Along.compressed_polynomial, []),
  (`BoundaryDomains.Along.entry_equivalence, []),
  (`BoundaryDomains.Along.ideal_iff, []),
  (`BoundaryDomains.Along.in_corner, []),
  (`BoundaryDomains.Along.insert_class, []),
  (`BoundaryDomains.Along.model_corner, []),
  (`BoundaryDomains.Along.original_model, []),
  (`BoundaryDomains.Along.polynomial_zero, []),
  (`BoundaryDomains.Along.quotient_eq, []),
  (`BoundaryDomains.Along.reference_corner, []),
  (`BoundaryDomains.Along.square_limit, []),
  (`BoundaryDomains.Along.tau_limit, []),
  (`BoundaryDomains.Along.trace_corner, []),
  (`BoundaryDomains.Along.trace_properties, []),
  (`BoundaryDomains.Attained.integer_enumeration, [`BoundaryDomains.RealInput.Ordinary]),
  (`BoundaryDomains.Attained.integer_hardness, [`BoundaryDomains.HomInput.OrdinaryOdd]),
  (`BoundaryDomains.Attained.integer_test, [`BoundaryDomains.RealInput.Ordinary]),
  (`BoundaryDomains.Attained.integer_undecidable, [`BoundaryDomains.HomInput.OrdinaryCycle]),
  (`BoundaryDomains.Attained.order_obstruction, [`BoundaryDomains.RealInput.Ordinary, `BoundaryDomains.HomInput.OrdinaryCycle]),
  (`BoundaryDomains.Binary.answer_gram, []),
  (`BoundaryDomains.Binary.context_iff, []),
  (`BoundaryDomains.Binary.context_invert, []),
  (`BoundaryDomains.Binary.context_optimum, []),
  (`BoundaryDomains.Bounds.Anchor.Represents.anchor_penalty, []),
  (`BoundaryDomains.Bounds.Anchor.Represents.singular_values, []),
  (`BoundaryDomains.Bounds.Anchor.contraction_signs, []),
  (`BoundaryDomains.Bounds.Anchor.frame_singular_values, []),
  (`BoundaryDomains.Bounds.Anchor.marked_change, []),
  (`BoundaryDomains.Bounds.Anchor.relative_minima, []),
  (`BoundaryDomains.Bounds.Bag.coordinate_search, [`BoundaryDomains.Bounds.Bag.MeyerDiagonal]),
  (`BoundaryDomains.Bounds.Bag.induced_completion, []),
  (`BoundaryDomains.Bounds.Bag.represent_length, [`BoundaryDomains.Bounds.Bag.MeyerDiagonal]),
  (`BoundaryDomains.Bounds.Bag.restrict_completion, []),
  (`BoundaryDomains.Bounds.Bag.tested_continuous, []),
  (`BoundaryDomains.Bounds.Bag.tested_minimum, [`BoundaryDomains.Bounds.Bag.MeyerDiagonal]),
  (`BoundaryDomains.Bounds.Bag.zero_height, []),
  (`BoundaryDomains.Bounds.Budget.Trial.fee_deviation, []),
  (`BoundaryDomains.Bounds.Budget.Trial.sharp_decay, []),
  (`BoundaryDomains.Bounds.Budget.actual_inertia, []),
  (`BoundaryDomains.Bounds.Budget.attained_difference, []),
  (`BoundaryDomains.Bounds.Budget.complementary_side, []),
  (`BoundaryDomains.Bounds.Budget.fee_mean, []),
  (`BoundaryDomains.Bounds.Budget.half_chart, []),
  (`BoundaryDomains.Bounds.Budget.half_gap_times, []),
  (`BoundaryDomains.Bounds.Budget.independent_inertia, []),
  (`BoundaryDomains.Bounds.Budget.independent_run, []),
  (`BoundaryDomains.Bounds.Budget.inertia_rotation, []),
  (`BoundaryDomains.Bounds.Budget.layer_bounds, []),
  (`BoundaryDomains.Bounds.Budget.outer_dimension, []),
  (`BoundaryDomains.Bounds.Budget.price_sum, []),
  (`BoundaryDomains.Bounds.Budget.retained_charge, []),
  (`BoundaryDomains.Bounds.Budget.scalar_difference, []),
  (`BoundaryDomains.Bounds.Budget.single_loss, []),
  (`BoundaryDomains.Bounds.Budget.source_inertia, []),
  (`BoundaryDomains.Bounds.Budget.target_inertia, []),
  (`BoundaryDomains.Bounds.Budget.unit_chart, []),
  (`BoundaryDomains.Bounds.Budget.unit_gap_times, []),
  (`BoundaryDomains.Bounds.Capacity.count_small_positive, []),
  (`BoundaryDomains.Bounds.Capacity.small_trace_large_rank, []),
  (`BoundaryDomains.Bounds.Experiment.affine_lower, []),
  (`BoundaryDomains.Bounds.Experiment.affine_reverse, []),
  (`BoundaryDomains.Bounds.Experiment.all_order_counterexample, []),
  (`BoundaryDomains.Bounds.Experiment.conflicting_minima, []),
  (`BoundaryDomains.Bounds.Experiment.integer_inverse, []),
  (`BoundaryDomains.Bounds.Experiment.inverse_counterexample, []),
  (`BoundaryDomains.Bounds.Experiment.joint_caps, []),
  (`BoundaryDomains.Bounds.Experiment.linear_rates, []),
  (`BoundaryDomains.Bounds.Experiment.open_certificate, []),
  (`BoundaryDomains.Bounds.Experiment.row_transfer, []),
  (`BoundaryDomains.Bounds.Experiment.square_scale, []),
  (`BoundaryDomains.Bounds.Experiment.squared_rates, []),
  (`BoundaryDomains.Bounds.Experiment.transfer_minimum, []),
  (`BoundaryDomains.Bounds.Experiment.transfer_obstruction, []),
  (`BoundaryDomains.Bounds.Flow.Run.mean_converges, []),
  (`BoundaryDomains.Bounds.Flow.bounded_observation, []),
  (`BoundaryDomains.Bounds.Flow.column_layer, []),
  (`BoundaryDomains.Bounds.Flow.exponential_band, []),
  (`BoundaryDomains.Bounds.Flow.joint_motion, []),
  (`BoundaryDomains.Bounds.Flow.log_spread, []),
  (`BoundaryDomains.Bounds.Flow.loss_of_orthogonality, []),
  (`BoundaryDomains.Bounds.Flow.metric_layer, []),
  (`BoundaryDomains.Bounds.Flow.moving_edge, []),
  (`BoundaryDomains.Bounds.Flow.repeated_line, []),
  (`BoundaryDomains.Bounds.FrameCode.algebraic_table, []),
  (`BoundaryDomains.Bounds.FrameCode.computed_frame, []),
  (`BoundaryDomains.Bounds.FrameCode.from_input, []),
  (`BoundaryDomains.Bounds.FrameCode.full_path, []),
  (`BoundaryDomains.Bounds.FrameCode.input_ready, []),
  (`BoundaryDomains.Bounds.FrameCode.rank_certificate, []),
  (`BoundaryDomains.Bounds.FrameCode.reconstructed, []),
  (`BoundaryDomains.Bounds.FrameCode.sample_column, []),
  (`BoundaryDomains.Bounds.FrameCode.sample_elimination, []),
  (`BoundaryDomains.Bounds.FrameCode.sweep_sound, []),
  (`BoundaryDomains.Bounds.Inertia.complex_dimension, []),
  (`BoundaryDomains.Bounds.Inertia.complex_index, []),
  (`BoundaryDomains.Bounds.Inertia.drop_source, []),
  (`BoundaryDomains.Bounds.Inertia.drop_target, []),
  (`BoundaryDomains.Bounds.Inertia.index_transport, []),
  (`BoundaryDomains.Bounds.Local.center_gram, []),
  (`BoundaryDomains.Bounds.Local.equilateral, []),
  (`BoundaryDomains.Bounds.Local.expected_loss, []),
  (`BoundaryDomains.Bounds.Local.sharp_close_output, []),
  (`BoundaryDomains.Bounds.Local.simultaneous_loss, []),
  (`BoundaryDomains.Bounds.LocalIndex.coordinate_length, []),
  (`BoundaryDomains.Bounds.LocalIndex.independent_length, []),
  (`BoundaryDomains.Bounds.LocalIndex.local_smith, []),
  (`BoundaryDomains.Bounds.LocalIndex.shared_extremes, []),
  (`BoundaryDomains.Bounds.LocalIndex.sorted_changes, []),
  (`BoundaryDomains.Bounds.LocalIndex.square_integral, []),
  (`BoundaryDomains.Bounds.LogPotential.absolute_prices, []),
  (`BoundaryDomains.Bounds.Loss.free_alternative, []),
  (`BoundaryDomains.Bounds.Loss.line_losses, []),
  (`BoundaryDomains.Bounds.Loss.no_reverse_constant, []),
  (`BoundaryDomains.Bounds.Loss.origin_member, []),
  (`BoundaryDomains.Bounds.Oriented.orientation_gap, []),
  (`BoundaryDomains.Bounds.Petersen.incidence_form, []),
  (`BoundaryDomains.Bounds.Petersen.incidence_positive, []),
  (`BoundaryDomains.Bounds.Petersen.split_spaces, []),
  (`BoundaryDomains.Bounds.Petersen.three_actions, []),
  (`BoundaryDomains.Bounds.Port.hard_columns, []),
  (`BoundaryDomains.Bounds.Port.metric_count, []),
  (`BoundaryDomains.Bounds.Port.port_clique, []),
  (`BoundaryDomains.Bounds.Port.width_degree, []),
  (`BoundaryDomains.Bounds.Reduction.chain_length, []),
  (`BoundaryDomains.Bounds.Reduction.complex_descent, []),
  (`BoundaryDomains.Bounds.Reduction.complex_shift_exists, []),
  (`BoundaryDomains.Bounds.Reduction.full_gram, []),
  (`BoundaryDomains.Bounds.Reduction.full_gram_minimum, []),
  (`BoundaryDomains.Bounds.Reduction.joint_completion, []),
  (`BoundaryDomains.Bounds.Reduction.no_triangle_completion, []),
  (`BoundaryDomains.Bounds.Reduction.null_direction, []),
  (`BoundaryDomains.Bounds.Reduction.real_descent, []),
  (`BoundaryDomains.Bounds.Reduction.real_shift_exists, []),
  (`BoundaryDomains.Bounds.Schur.rejection_certificate, []),
  (`BoundaryDomains.Bounds.Schur.same_edge_test, []),
  (`BoundaryDomains.Bounds.Sparse.six_affine_size, []),
  (`BoundaryDomains.Bounds.Sparse.six_count_bound, []),
  (`BoundaryDomains.Bounds.Spectral.cut_finite, []),
  (`BoundaryDomains.Bounds.Spectral.edge_pair, []),
  (`BoundaryDomains.Bounds.Spectral.edgewise_graph, []),
  (`BoundaryDomains.Bounds.Spectral.edgewise_reconstruction, []),
  (`BoundaryDomains.Bounds.Spectral.empty_log, []),
  (`BoundaryDomains.Bounds.Spectral.finite_diagonal, []),
  (`BoundaryDomains.Bounds.Spectral.high_trace, []),
  (`BoundaryDomains.Bounds.Spectral.oriented_sum, []),
  (`BoundaryDomains.Bounds.Weighted.certified_graph, []),
  (`BoundaryDomains.Bounds.Weighted.negative_budget, []),
  (`BoundaryDomains.Bounds.Weighted.one_copy, []),
  (`BoundaryDomains.Bounds.Weighted.whole_moment, [`BoundaryDomains.Bounds.Poincare]),
  (`BoundaryDomains.Bounds.WindowPadding.deficit_formula, []),
  (`BoundaryDomains.Bounds.WindowPadding.exact_block, []),
  (`BoundaryDomains.Bounds.WindowPadding.full_cap, []),
  (`BoundaryDomains.Bounds.WindowPadding.rational_loss, []),
  (`BoundaryDomains.Bounds.WindowPadding.residue_values, []),
  (`BoundaryDomains.Bounds.Worst.affine_chart, []),
  (`BoundaryDomains.Bounds.Worst.aspect_iff, []),
  (`BoundaryDomains.Bounds.Worst.component_test, []),
  (`BoundaryDomains.Bounds.Worst.fresh_radius, []),
  (`BoundaryDomains.Bounds.Worst.gram_column_bound, []),
  (`BoundaryDomains.Bounds.Worst.gram_maximum, []),
  (`BoundaryDomains.Bounds.Worst.gram_window, []),
  (`BoundaryDomains.Bounds.Worst.labels_iff, []),
  (`BoundaryDomains.Bounds.Worst.largest_cluster, []),
  (`BoundaryDomains.Bounds.Worst.metric_affine_bound, []),
  (`BoundaryDomains.Bounds.Worst.metric_maximum, []),
  (`BoundaryDomains.Bounds.Worst.metric_window, []),
  (`BoundaryDomains.Bounds.Worst.metric_output, []),
  (`BoundaryDomains.Bounds.Worst.min_scale, []),
  (`BoundaryDomains.Bounds.Worst.same_radius, []),
  (`BoundaryDomains.Bounds.Worst.universal_costs, []),
  (`BoundaryDomains.Bounds.covers_iff_closedTests, []),
  (`BoundaryDomains.Bounds.empty_load, []),
  (`BoundaryDomains.Bounds.least_estimate, []),
  (`BoundaryDomains.Bounds.least_load, []),
  (`BoundaryDomains.Bounds.lost_phase, []),
  (`BoundaryDomains.Bounds.orientation_choice, []),
  (`BoundaryDomains.Bounds.orientation_unique, []),
  (`BoundaryDomains.Bounds.range_frame_iff, []),
  (`BoundaryDomains.Bounds.range_overlap, []),
  (`BoundaryDomains.Bounds.symmetric_local_frames, []),
  (`BoundaryDomains.Bounds.zero_multiplier, []),
  (`BoundaryDomains.Clock.Curve.first_orbit_sum, []),
  (`BoundaryDomains.Clock.Curve.orbit_series, []),
  (`BoundaryDomains.Clock.Curve.ratio_growth, []),
  (`BoundaryDomains.Clock.Curve.second_orbit_sum, []),
  (`BoundaryDomains.Clock.Lift.rational_selection, []),
  (`BoundaryDomains.Clock.Trajectory.both_rates, []),
  (`BoundaryDomains.Clock.Trajectory.eight_sites, []),
  (`BoundaryDomains.Clock.Trajectory.exact_error, []),
  (`BoundaryDomains.Clock.Trajectory.increment_bounds, []),
  (`BoundaryDomains.Clock.scale_product, []),
  (`BoundaryDomains.CodeGraph.Diagram.cubic_parameters, []),
  (`BoundaryDomains.CodeGraph.path_window, []),
  (`BoundaryDomains.Compiler.Row.kernel_image, []),
  (`BoundaryDomains.Compiler.Row.scaled_vertex, []),
  (`BoundaryDomains.Compiler.full_representatives, []),
  (`BoundaryDomains.Compiler.full_witness, []),
  (`BoundaryDomains.Compiler.light_example, []),
  (`BoundaryDomains.Compiler.mark_fractions, []),
  (`BoundaryDomains.Compiler.near_saturation, []),
  (`BoundaryDomains.Compiler.normalized_readback, []),
  (`BoundaryDomains.Compiler.optimal_panels, []),
  (`BoundaryDomains.Compiler.panel_estimates, []),
  (`BoundaryDomains.Compiler.positive_remainder, []),
  (`BoundaryDomains.Controller.correction_identity, []),
  (`BoundaryDomains.Corners.join_rank_window, []),
  (`BoundaryDomains.Coupled.corner_distance, []),
  (`BoundaryDomains.Coupled.four_answer_optimum, []),
  (`BoundaryDomains.Cubic.recorded_transfer, []),
  (`BoundaryDomains.Cycle.first_increase, []),
  (`BoundaryDomains.Cycle.five_parameters, []),
  (`BoundaryDomains.Cycle.order_drop, []),
  (`BoundaryDomains.Diagonal.classical_value, []),
  (`BoundaryDomains.Diagonal.entangled_lower, []),
  (`BoundaryDomains.Diagonal.packing_lower, []),
  (`BoundaryDomains.Diagonal.pentagon_margin, []),
  (`BoundaryDomains.Diagonal.select_projection, []),
  (`BoundaryDomains.Diagonal.select_total, []),
  (`BoundaryDomains.Diagonal.selector_average, []),
  (`BoundaryDomains.Diagonal.selector_complete, []),
  (`BoundaryDomains.Diagonal.selector_mem, []),
  (`BoundaryDomains.Diagonal.selector_weight, []),
  (`BoundaryDomains.Diagonal.shared_randomness, []),
  (`BoundaryDomains.Diagonal.vertex_success, []),
  (`BoundaryDomains.Digit.countable_pairs, []),
  (`BoundaryDomains.Digit.weighted_reading, []),
  (`BoundaryDomains.Discount.Tracks.prefix_approximation, []),
  (`BoundaryDomains.Discount.Weights.term_divides, []),
  (`BoundaryDomains.Effective.Computes.partial_select, []),
  (`BoundaryDomains.Effective.attained_cut, [`BoundaryDomains.RealInput.Ordinary]),
  (`BoundaryDomains.Effective.margin_order, [`BoundaryDomains.RealInput.Ordinary]),
  (`BoundaryDomains.Effective.margin_output, []),
  (`BoundaryDomains.Effective.parameter_length, []),
  (`BoundaryDomains.FiniteTest.lift_read, []),
  (`BoundaryDomains.FiniteTest.order_value, [`BoundaryDomains.RealInput.Ordinary]),
  (`BoundaryDomains.FiniteTest.parallel_ranks, []),
  (`BoundaryDomains.FiniteTest.rank_queries, []),
  (`BoundaryDomains.FiniteTest.read_quotient, []),
  (`BoundaryDomains.FiniteTest.read_sequence, []),
  (`BoundaryDomains.FiniteTest.source_count, []),
  (`BoundaryDomains.FiniteTest.trace_determinant, []),
  (`BoundaryDomains.Flips.bounded_realizable_iff, []),
  (`BoundaryDomains.Flips.parameter_chain, []),
  (`BoundaryDomains.Flips.two_questions, []),
  (`BoundaryDomains.Forms.cutoff_energy, []),
  (`BoundaryDomains.Forms.cutoff_pair, []),
  (`BoundaryDomains.Forms.cutoff_projection, []),
  (`BoundaryDomains.Forms.metric_pullback, []),
  (`BoundaryDomains.Forms.midpoint_coordinates, []),
  (`BoundaryDomains.Forms.swap_tangent_sign, []),
  (`BoundaryDomains.Forms.tangent_coordinates, []),
  (`BoundaryDomains.Gauge.normalized_error, []),
  (`BoundaryDomains.Joint.dense_entries, []),
  (`BoundaryDomains.Joint.minimum_without_period, []),
  (`BoundaryDomains.KernelDecision.decide_kernel, [`BoundaryDomains.RealInput.Ordinary]),
  (`BoundaryDomains.KernelDecision.degree_bound, []),
  (`BoundaryDomains.KernelDecision.diagonal_line, []),
  (`BoundaryDomains.KernelDecision.evaluate_system, []),
  (`BoundaryDomains.KernelDecision.kernel_reduction, []),
  (`BoundaryDomains.KernelDecision.matrix_test, []),
  (`BoundaryDomains.KernelDecision.rational_inputs, []),
  (`BoundaryDomains.KernelDecision.sample_kernel, []),
  (`BoundaryDomains.KernelDecision.two_sided_kernel, []),
  (`BoundaryDomains.KernelDecision.unit_test, []),
  (`BoundaryDomains.KernelDecision.vector_test, []),
  (`BoundaryDomains.KernelDecision.word_length, []),
  (`BoundaryDomains.Oracular.endpoint_marginal, []),
  (`BoundaryDomains.Oracular.full_score, []),
  (`BoundaryDomains.Oracular.link_test, []),
  (`BoundaryDomains.Oracular.product_marginal, []),
  (`BoundaryDomains.Oracular.product_measurement, []),
  (`BoundaryDomains.Oracular.read_measurement, []),
  (`BoundaryDomains.Oracular.singleton_action, []),
  (`BoundaryDomains.Oracular.unique_marginals, []),
  (`BoundaryDomains.OrderAudit.boundary_identity, []),
  (`BoundaryDomains.OrderAudit.common_lcm, []),
  (`BoundaryDomains.OrderAudit.join_envelope_at, []),
  (`BoundaryDomains.OrderAudit.join_equality, []),
  (`BoundaryDomains.OrderAudit.projection_distance, []),
  (`BoundaryDomains.OrderAudit.projection_intersection, []),
  (`BoundaryDomains.OrderAudit.realify_norm, []),
  (`BoundaryDomains.OrderAudit.round_in_support, []),
  (`BoundaryDomains.OrderAudit.scalar_rank, []),
  (`BoundaryDomains.OrderAudit.split_at_window, []),
  (`BoundaryDomains.Phase.common_product, []),
  (`BoundaryDomains.Phase.cutoff_product, []),
  (`BoundaryDomains.Phase.drop_two, []),
  (`BoundaryDomains.Phase.dyadic_room, []),
  (`BoundaryDomains.Phase.dyadic_tail, []),
  (`BoundaryDomains.Phase.gaussian_coefficient, []),
  (`BoundaryDomains.Phase.gaussian_nonvanishing, []),
  (`BoundaryDomains.Phase.plane_nonvanishing, []),
  (`BoundaryDomains.Phase.sharp_theta, []),
  (`BoundaryDomains.Plateau.rounded_slope, []),
  (`BoundaryDomains.Program.doubled_count, []),
  (`BoundaryDomains.Program.half_scale_charge, []),
  (`BoundaryDomains.Program.limiting_invariant, []),
  (`BoundaryDomains.Program.maximum_scale, []),
  (`BoundaryDomains.Program.padded_difference, []),
  (`BoundaryDomains.Program.padded_spectrum, []),
  (`BoundaryDomains.Program.path_thirds, []),
  (`BoundaryDomains.Program.price_in_field, []),
  (`BoundaryDomains.Program.rational_costs, []),
  (`BoundaryDomains.Program.rectangular_add, []),
  (`BoundaryDomains.Program.rectangular_contract, []),
  (`BoundaryDomains.Program.rectangular_minimum, []),
  (`BoundaryDomains.Program.rectangular_scale, []),
  (`BoundaryDomains.Program.slow_spectra, []),
  (`BoundaryDomains.RankCost.gaussian_irreducible, []),
  (`BoundaryDomains.RankRing.maximum_rk, []),
  (`BoundaryDomains.RankRing.scalar_nonextension, []),
  (`BoundaryDomains.RankRing.separable_obstruction, []),
  (`BoundaryDomains.Rates.signal_geometric, []),
  (`BoundaryDomains.Rates.signal_linear, []),
  (`BoundaryDomains.Rates.signal_power, []),
  (`BoundaryDomains.RootTable.arbitrary_prime_program, []),
  (`BoundaryDomains.RootTable.characteristic_values, []),
  (`BoundaryDomains.RootTable.prime_clock, []),
  (`BoundaryDomains.RootTable.prime_loss, []),
  (`BoundaryDomains.RootTable.prime_numerator, []),
  (`BoundaryDomains.Short.denominator_bits, []),
  (`BoundaryDomains.Short.depth_bits, []),
  (`BoundaryDomains.Short.explicit_size, []),
  (`BoundaryDomains.Short.full_rank_limit, []),
  (`BoundaryDomains.Short.gate_bits, []),
  (`BoundaryDomains.Short.repeated_product, []),
  (`BoundaryDomains.Simultaneous.coupled_cost, []),
  (`BoundaryDomains.Simultaneous.double_rank, []),
  (`BoundaryDomains.Simultaneous.fee_cut, []),
  (`BoundaryDomains.Simultaneous.fixed_corner, []),
  (`BoundaryDomains.Simultaneous.lifted_value, []),
  (`BoundaryDomains.Simultaneous.limiting_value, []),
  (`BoundaryDomains.Simultaneous.optimum_tests, []),
  (`BoundaryDomains.Simultaneous.product_costs, []),
  (`BoundaryDomains.Simultaneous.read_tests, []),
  (`BoundaryDomains.Simultaneous.reflection, []),
  (`BoundaryDomains.Simultaneous.sandwich_fee, []),
  (`BoundaryDomains.Simultaneous.simultaneous_graph, []),
  (`BoundaryDomains.Simultaneous.trim_tests, []),
  (`BoundaryDomains.Simultaneous.write_tests, []),
  (`BoundaryDomains.Tracial.TracePairing.ball_iff, []),
  (`BoundaryDomains.Tracial.TracePairing.formula, []),
  (`BoundaryDomains.Tracial.normal_trace_criterion, []),
  (`BoundaryDomains.Tracial.predual_separation, []),
  (`BoundaryDomains.Tracial.predual_two, []),
  (`BoundaryDomains.Tracial.signed_variance, []),
  (`BoundaryDomains.unbounded_alternatives, []),
  (`BoundaryDomains.EtrInput.single_complete, [`BoundaryDomains.EtrInput.OrdinaryInversion]),
  (`BoundaryDomains.EtrInput.single_hard_family, [`BoundaryDomains.EtrInput.OrdinaryInversion]),
  (`BoundaryDomains.EtrInput.single_reduction, [`BoundaryDomains.EtrInput.OrdinaryInversion]),
  (`BoundaryDomains.EtrInput.single_formula, []),
  (`BoundaryDomains.EtrInput.single_rows, []),
  (`BoundaryDomains.FiniteTape.compose_timed, []),
  (`BoundaryDomains.FiniteTape.collapse_certificate, []),
  (`BoundaryDomains.ThreeCNF.order_one_reduction, []),
  (`BoundaryDomains.ThreeCNF.single_transfer, []),
  (`BoundaryDomains.ThreeCNF.one_cap, []),
  (`BoundaryDomains.ThreeCNF.one_score, []),
  (`BoundaryDomains.ThreeCNF.short_reduction, []),
  (`BoundaryDomains.ThreeCNF.short_machine, []),
  (`BoundaryDomains.ThreeCNF.short_threshold, []),
  (`BoundaryDomains.ThreeCNF.padding_machine, []),
  (`BoundaryDomains.Magic.magic_square, []),
  (`BoundaryDomains.Magic.square_clock, []),
  (`BoundaryDomains.Magic.spectral_admissible, []),
  (`BoundaryDomains.Magic.spectral_excluded, []),
  (`BoundaryDomains.Bounds.Weighted.constant_ports, []),
  (`BoundaryDomains.Bounds.Weighted.port_growth, []),
  (`BoundaryDomains.Bounds.Schur.sweep_ratio, []),
  (`BoundaryDomains.Bounds.Schur.inspect_iff, []),
  (`BoundaryDomains.Bounds.Schur.rational_rejection, []),
  (`BoundaryDomains.Bounds.Schur.positive_block, []),
  (`BoundaryDomains.Bounds.Schur.pivot_cases, []),
  (`BoundaryDomains.Bounds.Schur.intermediate_size, []),
  (`BoundaryDomains.Bounds.Schur.certified_inspect, []),
  (`BoundaryDomains.Bounds.Schur.certified_check, []),
  (`BoundaryDomains.Bounds.Schur.minor_factorial, []),
  (`BoundaryDomains.Bounds.Schur.stage_lengths, []),
  (`BoundaryDomains.Bounds.Schur.residual_correct, []),
  (`BoundaryDomains.Bounds.Schur.test_real, []),
  (`BoundaryDomains.Bounds.Schur.edge_certificate, []),
  (`BoundaryDomains.Bounds.Schur.grid_edge, []),
  (`BoundaryDomains.Bounds.Schur.grid_enumeration, []),
  (`BoundaryDomains.Effective.degree_barrier, [`BoundaryDomains.Factor.SiegelFourSquares, `BoundaryDomains.Effective.MIPHalting, `BoundaryDomains.RealInput.Ordinary]),
  (`BoundaryDomains.Effective.strict_orders_frequent, [`BoundaryDomains.RealInput.Ordinary]),
  (`BoundaryDomains.Effective.finite_strict_order, []),
  (`BoundaryDomains.Effective.unbounded_strict_cost, [`BoundaryDomains.RealInput.Ordinary]),
  (`BoundaryDomains.Effective.bound_computes, [`BoundaryDomains.RealInput.Ordinary]),
  (`BoundaryDomains.Effective.reads_from_order, [`BoundaryDomains.RealInput.Ordinary]),
  (`BoundaryDomains.Effective.cap_accuracy, []),
  (`BoundaryDomains.Effective.busy_family, [`BoundaryDomains.Effective.MIPHalting, `BoundaryDomains.RealInput.Ordinary]),
  (`BoundaryDomains.HomInput.standard_attained, [`BoundaryDomains.HomInput.OrdinaryOdd, `BoundaryDomains.HomInput.OrdinaryCycle, `BoundaryDomains.RealInput.Ordinary]),
  (`BoundaryDomains.EtrInput.named_complete, [`BoundaryDomains.EtrInput.OrdinaryInversion]),
  (`BoundaryDomains.FiniteTest.sample_order, []),
  (`BoundaryDomains.FiniteTest.sample_cap, []),
  (`BoundaryDomains.RootTable.chosen_repair_energy, []),
  (`BoundaryDomains.Compiler.compiled_program, [`BoundaryDomains.Factor.SiegelFourSquares]),
  (`BoundaryDomains.Compiler.compile_complex, []),
  (`BoundaryDomains.Joint.joint_realization, [`BoundaryDomains.Factor.SiegelFourSquares]),
  (`BoundaryDomains.RankRing.mapped_support, []),
  (`BoundaryDomains.RankRing.rational_support_pin, []),
  (`BoundaryDomains.RankRing.universal_transfer, []),
  (`BoundaryDomains.Moment.factor_mixed_test, []),
  (`BoundaryDomains.Moment.factor_complex_test, []),
  (`BoundaryDomains.Discount.evaluation_graph, [`BoundaryDomains.Factor.SiegelFourSquares, `BoundaryDomains.Effective.MIPHalting, `BoundaryDomains.RealInput.Ordinary]),
  (`BoundaryDomains.Discount.criteria_graph, [`BoundaryDomains.Factor.SiegelFourSquares, `BoundaryDomains.Effective.MNYCompression, `BoundaryDomains.RealInput.Ordinary]),
  (`BoundaryDomains.Bounds.AlgFrame.algebraic_common_frames, []),
  (`BoundaryDomains.Bounds.Bag.exact_tree_rank, []),
  (`BoundaryDomains.Bounds.Bag.continuous_bag, []),
  (`BoundaryDomains.Bounds.Bag.finite_tree_gram, [`BoundaryDomains.Bounds.Bag.MeyerDiagonal]),
  (`BoundaryDomains.Bounds.Capacity.joint_spread, [`BoundaryDomains.Factor.SiegelFourSquares]),
  (`BoundaryDomains.Bounds.Capacity.zero_bill, [`BoundaryDomains.Factor.SiegelFourSquares]),
  (`BoundaryDomains.Bounds.Capacity.unit_spread, []),
  (`BoundaryDomains.Bounds.Capacity.half_spread, [])]

/-- Both indices use the page of the first relevant passage. Adjacent
sections may begin on the same page. -/
private def pageInSection (pages : Array Nat) (s p : Nat) : Bool :=
  0 < s && s < pages.size && pages[s-1]! ≤ p && p ≤ pages[s]!

private def checkPassages (env : Environment) (roots : NameSet)
    (index : Std.HashMap Name (List Name)) : CommandElabM Unit := do
  let internal := [`BoundaryDomains.FiniteTest.RealDecision, `BoundaryDomains.FiniteTest.InversionHardness,
    `BoundaryDomains.Attained.OddHardness, `BoundaryDomains.Attained.CycleUndecidable,
    `BoundaryDomains.FiniteTest.RealSampling, `BoundaryDomains.RankRing.FactorComparison,
    `BoundaryDomains.RankRing.NormalSupportCuts]
  let registered := (contracts ++ externalHypotheses).toList.map (·.1)
  let boundaries := (internal ++ registered).map fun h => (h, usersOf index h)
  let mut linked : NameSet := {}
  let mut links : Nat := 0
  let mut pos : Nat := 0
  let mut sections : Nat := 0
  unless sectionPages.map (·.1) == #["I", "II", "III"] do
    throwError "Unexpected volumes in the passage index"
  for (volume, count, pages) in sectionPages do
    let mut prev : Nat := 0
    let mut page : Nat := 0
    let mut titles : Std.HashSet String := {}
    for _ in [:count] do
      let some row := passages[pos]? | throwError "Incomplete index for {volume}"
      unless row.volume == volume && prev ≤ row.sectionNumber && row.sectionNumber ≤ prev+1 &&
          page ≤ row.page && pageInSection pages row.sectionNumber row.page do
        throwError "Check section order and page of {row.subject} in {volume}"
      unless !row.subject.isEmpty && !titles.contains row.subject && !row.evidence.isEmpty do
        throwError "Empty or repeated entry in {volume} at {pos}"
      titles := titles.insert row.subject
      prev := row.sectionNumber
      page := row.page
      pos := pos + 1
      let mut used : NameSet := {}
      let mut names : NameSet := {}
      for proof in row.evidence do
        unless roots.contains proof && !names.contains proof do
          throwError "Unlisted or duplicated theorem {proof} in {row.subject}"
        let some (.thmInfo t) := env.find? proof | throwError "Missing proof of {proof}"
        for (h, affected) in boundaries do
          if hasInput affected t.type then
            unless registered.contains h && row.inputs.contains h do
              throwError "{row.subject} uses {h} through {proof}"
            used := used.insert h
        names := names.insert proof
        linked := linked.insert proof
        links := links + 1
      unless used.size == row.inputs.length do
        throwError "Extra or repeated input for {row.subject}"
    unless prev+1 == pages.size do throwError "Missing final section in {volume}"
    sections := sections + prev
  unless pos == passages.size do throwError "Unaccounted passage after Volume III"
  logInfo m!"Checked {pos} passages in {sections} sections, with {links} links to {linked.size} distinct proofs."

private def checkPrintedPage (item : Correspondence) : CommandElabM Unit := do
  let [volume, label] := item.number.splitOn " " | throwError "Invalid number {item.number}"
  let [s, _] := label.splitOn "." | throwError "Invalid local label {label}"
  let some chap := s.toNat? | throwError "Invalid section {s}"
  unless sectionPages.any (fun (v, _, pages) => volume == v && pageInSection pages chap item.page) do
    throwError "Check printed page {item.page} for {item.number}"

private def checkReadings (env : Environment) (roots : NameSet)
    (index : Std.HashMap Name (List Name)) : CommandElabM Unit := do
  let hypotheses := externalHypotheses ++ contracts
  let boundaries := hypotheses.map fun (n, _) => (n, usersOf index n)
  let mut seen : NameSet := {}
  for (n, allowed) in readings do
    unless roots.contains n && !seen.contains n do throwError "Check separate statement {n}"
    seen := seen.insert n
    let some (.thmInfo t) := env.find? n | throwError "No proof of {n}"
    let mut inputs : NameSet := {}
    for (source, affected) in boundaries do
      if hasInput affected t.type then
        unless allowed.contains source do throwError "{n} assumes {source}"
        inputs := inputs.insert source
    unless inputs.size == allowed.length do throwError "Incorrect input list for {n}"
  logInfo m!"Checked the precise assumptions of {seen.size} separate statements."

def volumeI : Array Correspondence := #[
  ⟨"I 1.1", 4, "proposition", .proved, [],
    [`BoundaryDomains.Flips.pairing, `BoundaryDomains.Flips.attained_count, `BoundaryDomains.Flips.realizable_iff],
    [`BoundaryDomains.Flips.reads_unique, `BoundaryDomains.Flips.bounded_realizable_iff, `BoundaryDomains.Flips.two_questions],
    "The endpoint change count runs over increasing local systems. Pairwise compatibility is equivalent to realizability, and compressing constant runs yields the upper bound while the ordered independent set attains the same count, including the endpoint xor."⟩,
  ⟨"I 2.1", 5, "theorem", .proved, [],
    [`BoundaryDomains.Flips.exact_embedding, `BoundaryDomains.Flips.table_embedding, `BoundaryDomains.Flips.quantum_maximum, `BoundaryDomains.Flips.window_embedding],
    [`BoundaryDomains.Flips.fold_at_window, `BoundaryDomains.Flips.clique_span, `BoundaryDomains.Flips.section_window_le, `BoundaryDomains.Flips.parameter_chain, `BoundaryDomains.Flips.Measurements.columns],
    "The same recognizer uses 2n+clog₂(n)+2 coordinates, has size at most n(9n+8)+1 and vanishes at both extremes. The section and opening-record map preserve the order, total rank and coefficient field. Row completeness and equal-vertex exclusion are both enforced in the quantum transfer."⟩,
  ⟨"I 3.1", 9, "theorem", .proved, [],
    [`BoundaryDomains.Cycle.odd_cycle, `BoundaryDomains.Cycle.endpoints],
    [`BoundaryDomains.Dedicated.winning_pentagon, `BoundaryDomains.Dedicated.pair_complete, `BoundaryDomains.Dedicated.joint_trace, `BoundaryDomains.Dedicated.uniform_success, `BoundaryDomains.Dedicated.plane_reward, `BoundaryDomains.Magic.magic_square, `BoundaryDomains.Magic.square_clock, `BoundaryDomains.Magic.signs_exact, `BoundaryDomains.Magic.independence, `BoundaryDomains.Magic.no_consistent_six, `BoundaryDomains.Magic.five_positive, `BoundaryDomains.Magic.line_commute, `BoundaryDomains.Magic.line_parity, `BoundaryDomains.Magic.spectral_excluded, `BoundaryDomains.Magic.spectral_admissible, `BoundaryDomains.Magic.joint_complete, `BoundaryDomains.Magic.edge_zero, `BoundaryDomains.Magic.six_measurements, `BoundaryDomains.Magic.quantum, `BoundaryDomains.Magic.rank_bound, `BoundaryDomains.Magic.all_orders, `BoundaryDomains.Magic.four_dimensions, `BoundaryDomains.Magic.table_entries, `BoundaryDomains.Diagonal.classical_value, `BoundaryDomains.Diagonal.shared_randomness, `BoundaryDomains.Diagonal.select_projection, `BoundaryDomains.Diagonal.select_total, `BoundaryDomains.Diagonal.selector_complete, `BoundaryDomains.Diagonal.selector_weight, `BoundaryDomains.Diagonal.vertex_success, `BoundaryDomains.Diagonal.selector_average, `BoundaryDomains.Diagonal.selector_mem, `BoundaryDomains.Diagonal.entangled_lower, `BoundaryDomains.Diagonal.packing_lower, `BoundaryDomains.Diagonal.pentagon_margin, `BoundaryDomains.Cycle.five_parameters, `BoundaryDomains.Cycle.first_increase],
    "The cycle is encoded by alternating the vertices of Fin (k+1) and Fin k and adding the closing edge. For positive d the first threshold is sin(π/(2(2k+1))). The middle rank is natural division of (2k+1)d by two, with the jump included and one excluded, for both real and complex fields. The adjacent pentagon example evaluates the stated strategy and gives a lower bound. The square earlier in Section 3 is a separate example. The six contexts give a graph on 24 local assignments. The Pauli calculation gives six complete measurements and a rational packing of rank 24 in order four. The clock for this graph has 55 bits and values 10 and 12. The diagonal game admits the exact classical optimum for any positive number of slots. The five-cycle bound comes from a finite bipartite strategy, including the inactive outcome and any number of unused slots. The result is a strict lower bound against the packing formula, without any claim of optimality for the quantum strategy."⟩,
  ⟨"I 4.1", 10, "theorem", .proved, [],
    [`BoundaryDomains.commuting_beta, `BoundaryDomains.beta_tendsto, `BoundaryDomains.traceValue_tendsto, `BoundaryDomains.Flips.signed_endpoints, `BoundaryDomains.Flips.projected_supremum, `BoundaryDomains.Flips.conjectures_iff],
    [`BoundaryDomains.price_bounds, `BoundaryDomains.Flips.soft_fold_le, `BoundaryDomains.Pricing.graph_price, `BoundaryDomains.Pricing.double_edges, `BoundaryDomains.Pricing.same_fits, `BoundaryDomains.Dedicated.cycle_price, `BoundaryDomains.Dedicated.cycle_price_lipschitz, `BoundaryDomains.Dedicated.winning_pentagon],
    "A single orientation charges each unordered edge exactly once. Reversing a product takes its adjoint, so the orientation preserves every operator window. The commuting maximum, both limiting quantities, and the finite upper bound at the square root of 1/λ all use this convention."⟩,
  ⟨"I 5.1", 12, "theorem", .relative, [`BoundaryDomains.RealInput.Ordinary, `BoundaryDomains.HomInput.OrdinaryOdd, `BoundaryDomains.HomInput.OrdinaryCycle],
    [`BoundaryDomains.HomInput.standard_attained, `BoundaryDomains.Attained.hom_reduction, `BoundaryDomains.Attained.short_hom, `BoundaryDomains.Attained.truncate_at_order, `BoundaryDomains.Attained.integer_enumeration, `BoundaryDomains.Attained.integer_undecidable, `BoundaryDomains.Attained.integer_hardness, `BoundaryDomains.Attained.order_obstruction],
    [`BoundaryDomains.Attained.attained_language, `BoundaryDomains.Attained.cycle_family, `BoundaryDomains.Attained.enumerable, `BoundaryDomains.Attained.build_clocks, `BoundaryDomains.Flips.game_value, `BoundaryDomains.Flips.game_at_order, `BoundaryDomains.Flips.game_threshold_reduction, `BoundaryDomains.Attained.integer_language, `BoundaryDomains.Attained.integer_cycle_family, `BoundaryDomains.Attained.short_patterns, `BoundaryDomains.HomInput.odd_input, `BoundaryDomains.HomInput.cycle_input, `BoundaryDomains.HomInput.domain_of_list, `BoundaryDomains.HomInput.zero_decider, `BoundaryDomains.HomInput.source_names, `BoundaryDomains.HomInput.target_names, `BoundaryDomains.HomInput.row_orth, `BoundaryDomains.HomInput.diagonal_obstruction, `BoundaryDomains.HomInput.clique_obstruction, `BoundaryDomains.HomInput.forget_direction, `BoundaryDomains.HomInput.assignment_iff, `BoundaryDomains.HomInput.read_code, `BoundaryDomains.HomInput.named_odd, `BoundaryDomains.HomInput.named_cycle, `BoundaryDomains.HomInput.canonical, `BoundaryDomains.HomInput.graph_languages, `BoundaryDomains.HomInput.odd_equivalent, `BoundaryDomains.HomInput.cycle_equivalent, `BoundaryDomains.Oracular.singleton_action, `BoundaryDomains.Oracular.endpoint_marginal, `BoundaryDomains.Oracular.product_marginal, `BoundaryDomains.Oracular.link_test, `BoundaryDomains.Oracular.read_measurement, `BoundaryDomains.Oracular.product_measurement, `BoundaryDomains.Oracular.unique_marginals, `BoundaryDomains.Oracular.full_score, `BoundaryDomains.Attained.integer_test, `BoundaryDomains.Effective.specialize_blank, `BoundaryDomains.Effective.programHalts_enumerable],
    "The fixed-target reduction uses non-oracular row measurements and threshold 2|X| in the same order. An arbitrary integer target is encoded as a difference of naturals. Each of the three masks uses at most (3|X||Y|+2)² bits. The enumeration needs real feasibility. Hardness for KG(5,2) and undecidability for the five-cycle are the two cited inputs. The two citations need only partial-recursive domains and total computable functions on ordinary row-major relation matrices. The proof reads both target relations literally, derives row orthogonality, symmetrizes directional inputs, sends loops to an impossible clique, and constructs bounded canonical codes in the other direction. These reductions give the signed target and the five-cycle subfamily. The separate edge-context construction proves the oracular version at the same order in all four fields. Its singleton marginals determine each edge measurement uniquely. The two hardness inputs concern the non-oracular version."⟩,
  ⟨"I 6.1", 15, "theorem", .proved, [],
    [`BoundaryDomains.Family.gain_limit, `BoundaryDomains.Family.uniform_comparison],
    [`BoundaryDomains.Family.compact_variation, `BoundaryDomains.Family.common_window, `BoundaryDomains.Family.replace_under_cap, `BoundaryDomains.Tickets.first_budget],
    "Family specifies only uniform upper and lower bounds and monotonicity in each variable on nonnegative windows. gain subtracts the reference at the same cap. Two applications of the limit formula give the second local-discrepancy term and the first plain difference."⟩,
  ⟨"I 6.2", 15, "theorem", .proved, [],
    [`BoundaryDomains.Family.escape_interval, `BoundaryDomains.Family.escape_diameter, `BoundaryDomains.Family.two_targets, `BoundaryDomains.Family.uniform_iff, `BoundaryDomains.OrderAudit.escape_iff_divergence],
    [`BoundaryDomains.Tickets.finite_tickets, `BoundaryDomains.Tickets.offer_bound, `BoundaryDomains.Tickets.sample_family],
    "The IsLUB hypothesis relates positive-window scores to actual realizations of cost at most d+1. The interval inclusions, metric diameter, two-target criterion and uniform-budget characterization use no attainment hypothesis. The escape test also equals divergence of the least actual costs on the feasible windows."⟩,
  ⟨"I 8.1", 17, "lemma", .proved, [],
    [`BoundaryDomains.optimum_attained, `BoundaryDomains.optimum_eq_peakRank, `BoundaryDomains.Reaches.multiple, `BoundaryDomains.OrderAudit.integer_grid, `BoundaryDomains.OrderAudit.fixed_grid],
    [`BoundaryDomains.score_le, `BoundaryDomains.grid_reaches, `BoundaryDomains.OrderAudit.edge_totals, `BoundaryDomains.OrderAudit.one_short, `BoundaryDomains.OrderAudit.capped_iff, `BoundaryDomains.OrderAudit.scalar_rank, `BoundaryDomains.Cycle.order_drop],
    "A maximizing table and an integer numerator at most n d are exhibited together. The grid lock applies to every integer target and nonnegative slack with dε<1. Amplification uses a positive multiple in the original coefficient field."⟩,
  ⟨"I 8.2", 17, "theorem", .proved, [],
    [`BoundaryDomains.rational_eq_gaussian, `BoundaryDomains.real_eq_complex, `BoundaryDomains.rational_fixed_limit, `BoundaryDomains.rational_iterated_limit, `BoundaryDomains.soft_invariant, `BoundaryDomains.OrderAudit.both_orders],
    [`BoundaryDomains.envelope_tendsto, `BoundaryDomains.three_domains, `BoundaryDomains.separation, `BoundaryDomains.OrderAudit.rational_fixed_tendsto, `BoundaryDomains.OrderAudit.realify_norm],
    "Realification acts across orders, while rational density and compactness identify the right limit at a fixed order with the real optimum in that order. The rational and Gaussian strict readings agree after taking the supremum. The limiting readings agree for all four fields."⟩,
  ⟨"I 8.3", 18, "corollary", .proved, [],
    [`BoundaryDomains.rational_middle, `BoundaryDomains.rational_soft_iff],
    [],
    "rational_middle chooses a single positive order before all positive tolerances. rational_soft_iff permits a new order after the independent tolerance and score slack are given. These are separate quantifier assertions on the same table predicate."⟩,
  ⟨"I 9.1", 19, "lemma", .proved, [],
    [`BoundaryDomains.integral_product, `BoundaryDomains.OrderAudit.exact_denominator, `BoundaryDomains.OrderAudit.least_integral_product],
    [`BoundaryDomains.cleared_edge, `BoundaryDomains.OrderAudit.common_lcm, `BoundaryDomains.OrderAudit.boundary_identity],
    "The clearing product is b_P b_T. Both inequalities hold for arbitrary positive clearing integers and hence for the least ones. The matrix denominator construction includes both Gaussian coordinates. Positive rank supplies the nonzero-product premise."⟩,
  ⟨"I 9.2", 19, "theorem", .proved, [],
    [`BoundaryDomains.GridCost.simultaneous_grid, `BoundaryDomains.GridCost.fixed_bounds, `BoundaryDomains.GridCost.capped_bounds, `BoundaryDomains.GridCost.rank_equivalence],
    [`BoundaryDomains.GridCost.realize_vector, `BoundaryDomains.OrderAudit.projection_distance],
    "The grid is ceil(8d/η) and the common bound is (2N)^(2nd). The rounded witness preserves every vertex rank simultaneously, with one clearing denominator bounded by B. The capped comparison applies the same estimate with D and allows all smaller positive orders."⟩,
  ⟨"I 9.3", 20, "corollary", .proved, [],
    [`BoundaryDomains.GridCost.threshold_cost, `BoundaryDomains.GridCost.least_bits, `BoundaryDomains.GridCost.bit_length],
    [],
    "The strict rational shortfall and real feasibility apply to the same d and target. threshold_cost gives the actual minimum and the stated ceilings through z=1. least_bits identifies the minimum bit count, and bit_length proves two-sided growth at zero."⟩,
  ⟨"I 9.4", 20, "proposition", .proved, [],
    [`BoundaryDomains.six_limits],
    [],
    "Each nested limit is justified by convergence before using limUnder. Closing the window while the denominator remains fixed gives the rational endpoint in three orders, while releasing only the denominator before closure gives the complex endpoint. The two remaining permutations give the common limiting value."⟩,
  ⟨"I 10.1", 21, "theorem", .proved, [],
    [`BoundaryDomains.repair, `BoundaryDomains.spectral_penalty, `BoundaryDomains.best_correction, `BoundaryDomains.field_repair, `BoundaryDomains.strict_rank_penalty, `BoundaryDomains.OrderAudit.correct_edges],
    [`BoundaryDomains.Pricing.sharp_edge, `BoundaryDomains.Pricing.deficit_identity, `BoundaryDomains.Pricing.common_bounds, `BoundaryDomains.SpectralExample.rational_obstruction, `BoundaryDomains.penalty_max],
    "The repair acts in the original space and gives P_v Q_v = Q_v simultaneously. Only the selected edge corrections are charged. The spectral threshold counts singular values strictly above z. The maximum is over unrestricted tables and the zero-window version respects every coefficient field."⟩,
  ⟨"I 10.2", 21, "corollary", .proved, [],
    [`BoundaryDomains.trace_to_window, `BoundaryDomains.denominator_cost, `BoundaryDomains.OrderAudit.least_vertex_cost],
    [`BoundaryDomains.Pricing.total_trace, `BoundaryDomains.Pricing.cube_repair],
    "For complex tables trace_to_window retains the order and loses at most the normalized trace cost divided by z². The exact rational bound uses product ranks and one least clearing denominator for each vertex, with no extra dimension factor."⟩,
  ⟨"I 10.3", 22, "proposition", .proved, [],
    [`BoundaryDomains.Residual.unitary_cost, `BoundaryDomains.Residual.strict_program],
    [`BoundaryDomains.Pricing.signed_exchange, `BoundaryDomains.Pricing.least_price, `BoundaryDomains.Residual.same_threshold, `BoundaryDomains.Residual.normalized_example, `BoundaryDomains.Residual.normalization_gap],
    "For the vertex residual I−U the minimum equals n minus the graph optimum at every nonnegative window. At zero this holds over all four fields. The scaled residual (I−U)/2 has the same minimum up to 1/2, but gives zero instead of one on a single edge at 9/10."⟩,
  ⟨"I 11.1", 23, "theorem", .proved, [],
    [`BoundaryDomains.two_intervals, `BoundaryDomains.point_costs, `BoundaryDomains.arithmetic_interval, `BoundaryDomains.limit_interval, `BoundaryDomains.above_soft, `BoundaryDomains.escape_endpoints, `BoundaryDomains.escape_scores, `BoundaryDomains.escape_width, `BoundaryDomains.distinct_escape_scores, `BoundaryDomains.upper_endpoint_not_escaping],
    [`BoundaryDomains.soft_invariant, `BoundaryDomains.uniform_below_middle, `BoundaryDomains.finite_below_soft, `BoundaryDomains.cost_tendsto_top, `BoundaryDomains.uniform_escape, `BoundaryDomains.uniform_above_soft, `BoundaryDomains.order_of_window_budget, `BoundaryDomains.Reaches.gaussian_of_complex, `BoundaryDomains.tendsto_positive_cost, `BoundaryDomains.Pricing.plateau_targets, `BoundaryDomains.RootTable.half_intervals, `BoundaryDomains.RootTable.joined_targets],
    "The bound below A is chosen before the field and the window. At intermediate targets every positive window is feasible and the costs diverge in each field. Above a single small interval is infeasible in all fields. The point-cost laws distinguish equality cases."⟩,
  ⟨"I 11.2", 24, "theorem", .proved, [],
    [`BoundaryDomains.uniform_stability, `BoundaryDomains.stable_iff],
    [`BoundaryDomains.Pricing.order_tendsto, `BoundaryDomains.Pricing.fixed_price, `BoundaryDomains.Pricing.signed_exchange],
    "Both limits compare scores at the same positive order or cap, respectively. stable_iff chooses one upper tolerance before all orders and all smaller positive windows."⟩,
  ⟨"I 11.3", 24, "proposition", .proved, [],
    [`BoundaryDomains.mixed_supremum, `BoundaryDomains.mixed_limit, `BoundaryDomains.two_readings],
    [],
    "mixedScores uses one positive order with independent optimizers at z and zero. A nonempty loopless graph supplies a vertex of strict value at least one, so both reconstructed readings are positive and both divisions are valid."⟩,
  ⟨"I 12.1", 25, "theorem", .relative, [`BoundaryDomains.RealInput.Ordinary],
    [`BoundaryDomains.FiniteTest.real_reductions, `BoundaryDomains.FiniteTest.cap_search, `BoundaryDomains.FiniteTest.sample_order, `BoundaryDomains.FiniteTest.sample_cap, `BoundaryDomains.FiniteVerify.polynomial_verifier, `BoundaryDomains.FiniteTest.input_verifier, `BoundaryDomains.FiniteTest.bounded_run, `BoundaryDomains.FiniteTest.enumerates_optimum, `BoundaryDomains.RealInput.finite_order, `BoundaryDomains.FiniteTest.parallel_ranks, `BoundaryDomains.FiniteTest.order_value],
    [`BoundaryDomains.FiniteTest.query_decidable, `BoundaryDomains.FiniteTest.finite_search, `BoundaryDomains.FiniteTest.integer_criterion, `BoundaryDomains.FiniteTest.integer_enumeration, `BoundaryDomains.FiniteTest.realSampling, `BoundaryDomains.FiniteTest.algebraic_sample, `BoundaryDomains.FiniteTest.lift_regular_root, `BoundaryDomains.RealInput.real_decision, `BoundaryDomains.RealInput.primitive_translation, `BoundaryDomains.RealInput.builder, `BoundaryDomains.RealInput.build_exact, `BoundaryDomains.RealInput.test_equivalence, `BoundaryDomains.RealInput.ordinary_machine, `BoundaryDomains.RealInput.effective_test, `BoundaryDomains.RealInput.rational_digits, `BoundaryDomains.RealInput.key_digits, `BoundaryDomains.RealInput.binary_number, `BoundaryDomains.RealInput.fraction_digits, `BoundaryDomains.ThreeCNF.order_one_reduction, `BoundaryDomains.ThreeCNF.graph_machine, `BoundaryDomains.ThreeCNF.query_machine, `BoundaryDomains.ThreeCNF.order_query, `BoundaryDomains.ThreeCNF.thresholds, `BoundaryDomains.ThreeCNF.one_score, `BoundaryDomains.ThreeCNF.one_cap, `BoundaryDomains.ThreeCNF.binary_projection, `BoundaryDomains.ThreeCNF.scalar_support, `BoundaryDomains.ThreeCNF.independence, `BoundaryDomains.ThreeCNF.clauses_iff, `BoundaryDomains.ThreeCNF.adjacency, `BoundaryDomains.ThreeCNF.request_length, `BoundaryDomains.ThreeCNF.print_graph, `BoundaryDomains.ThreeCNF.formula_injective, `BoundaryDomains.ThreeCNF.query_injective, `BoundaryDomains.ThreeCNF.single_transfer, `BoundaryDomains.ThreeCNF.short_reduction, `BoundaryDomains.ThreeCNF.short_machine, `BoundaryDomains.ThreeCNF.padding_machine, `BoundaryDomains.ThreeCNF.short_threshold, `BoundaryDomains.ThreeCNF.pad_iff, `BoundaryDomains.ThreeCNF.padded_count, `BoundaryDomains.ThreeCNF.pad_word, `BoundaryDomains.Bounds.Schur.same_edge_test, `BoundaryDomains.Bounds.Schur.rejection_certificate, `BoundaryDomains.FiniteTest.trace_determinant, `BoundaryDomains.FiniteTest.rank_queries, `BoundaryDomains.Effective.Computes.partial_select, `BoundaryDomains.Effective.margin_order, `BoundaryDomains.Effective.margin_output, `BoundaryDomains.RealInput.ones_elementary, `BoundaryDomains.RealInput.ones_eval, `BoundaryDomains.RealInput.represents.add, `BoundaryDomains.RealInput.represents.mul, `BoundaryDomains.RealInput.represents_constant, `BoundaryDomains.RealInput.parts_correct, `BoundaryDomains.RealInput.sumWord_prim, `BoundaryDomains.RealInput.mulWord_prim, `BoundaryDomains.RealInput.ones_prim, `BoundaryDomains.RealInput.parts_ops, `BoundaryDomains.RealInput.partsRow_prim, `BoundaryDomains.RealInput.parts_prior, `BoundaryDomains.RealInput.parts_row_exact, `BoundaryDomains.RealInput.parts_prim, `BoundaryDomains.RealInput.cleared_equation, `BoundaryDomains.RealInput.cleared_test, `BoundaryDomains.EtrInput.finiteEquality_iff],
    "Tarski supplies a Boolean decision on elementary existential equalities. The signed polynomial is written with two unsigned parts and a positive denominator. This computable translation carries no polynomial-time claim. The size estimate applies to the original binary system. Algebraic witnesses and the denominator search are separate proofs."⟩,
  ⟨"I 12.2", 26, "lemma", .proved, [],
    [`BoundaryDomains.Bounded.bounded_machine, `BoundaryDomains.Bounded.bounded_compiler, `BoundaryDomains.FiniteTest.eleven_axes, `BoundaryDomains.FiniteTest.eleven_dvd, `BoundaryDomains.FiniteTest.limit_model, `BoundaryDomains.Bounded.compiled_quotient, `BoundaryDomains.Bounded.nonzero_tracial, `BoundaryDomains.Bounded.Transduces.finite_alphabet, `BoundaryDomains.Bounded.arbitrary_lists],
    [`BoundaryDomains.Bounded.pattern_printer, `BoundaryDomains.Bounded.block_printer, `BoundaryDomains.FiniteTest.read_model, `BoundaryDomains.FiniteTest.write_model, `BoundaryDomains.Bounded.quotient_printer, `BoundaryDomains.Bounded.covered_numbering, `BoundaryDomains.Bounded.scan_edge, `BoundaryDomains.Bounded.Transduces.tm2, `BoundaryDomains.FiniteTest.source_count, `BoundaryDomains.FiniteTest.lift_read, `BoundaryDomains.FiniteTest.read_sequence, `BoundaryDomains.Along.ideal_iff, `BoundaryDomains.Along.quotient_eq, `BoundaryDomains.Along.polynomial_zero, `BoundaryDomains.Along.tau_limit, `BoundaryDomains.Along.square_limit, `BoundaryDomains.Along.trace_properties, `BoundaryDomains.Along.original_model, `BoundaryDomains.Along.axis_error, `BoundaryDomains.Along.entry_equivalence, `BoundaryDomains.Along.insert_class, `BoundaryDomains.Along.insert_injective, `BoundaryDomains.Along.insert_off, `BoundaryDomains.Along.trace_corner, `BoundaryDomains.Along.corner_cover, `BoundaryDomains.Along.in_corner, `BoundaryDomains.Along.reference_corner, `BoundaryDomains.Along.compressed_polynomial, `BoundaryDomains.Along.model_corner, `BoundaryDomains.Along.calibrated_reference, `BoundaryDomains.FiniteTest.read_quotient, `BoundaryDomains.Bounded.EquationList.pad_injective, `BoundaryDomains.Bounded.EquationList.input_length, `BoundaryDomains.Bounded.EquationList.original_row, `BoundaryDomains.Bounded.EquationList.inactive_row, `BoundaryDomains.Bounded.EquationList.model_iff, `BoundaryDomains.Bounded.quotient_rename, `BoundaryDomains.Bounded.EquationList.quotient_iff],
    "One binary machine handles every list over a fixed finite family of equation types. An extra wire and zero rows remove the assumptions of positive row count and full wire coverage. The encoding is injective with an explicit quadratic bound. Finite models correspond at the same order and over the same field, and quotient models correspond for every free ultrafilter. The graph has 11q vertices, the closed window bound through 1/32768, the order 11m lift and the same-field readout."⟩,
  ⟨"I 12.3", 27, "proposition", .relative, [`BoundaryDomains.EtrInput.OrdinaryInversion],
    [`BoundaryDomains.EtrInput.single_complete, `BoundaryDomains.EtrInput.single_formula, `BoundaryDomains.EtrInput.single_reduction, `BoundaryDomains.EtrInput.single_hard_family, `BoundaryDomains.EtrInput.single_rows, `BoundaryDomains.EtrInput.named_complete, `BoundaryDomains.EtrInput.named_tables, `BoundaryDomains.FiniteTest.fixed_orders, `BoundaryDomains.FiniteTest.fixed_membership, `BoundaryDomains.EtrInput.binary_encoders],
    [`BoundaryDomains.FiniteTest.fixed_etr_complete, `BoundaryDomains.FiniteTest.ratio_member, `BoundaryDomains.FiniteTest.compiled_reduction, `BoundaryDomains.Bounded.timed_reductions, `BoundaryDomains.Bounded.replica_printer, `BoundaryDomains.Bounded.replica_scores, `BoundaryDomains.FiniteTest.printed_growth, `BoundaryDomains.FiniteTest.inversion_numbering, `BoundaryDomains.FiniteTest.reduction_bounds, `BoundaryDomains.FiniteTest.presentation_budget, `BoundaryDomains.FiniteTest.trace_character, `BoundaryDomains.FiniteTest.inv_sound, `BoundaryDomains.FiniteTest.even_model, `BoundaryDomains.Bounded.quotient_printer, `BoundaryDomains.Bounded.Stack.Can.tm2, `BoundaryDomains.Bounded.Stack.Can.binary_tm2, `BoundaryDomains.Bounded.Stack.Runs.output, `BoundaryDomains.Bounded.Stack.Runs.simulate, `BoundaryDomains.Bounded.Stack.Layout.distinct_io, `BoundaryDomains.Bounded.Stack.division_tally, `BoundaryDomains.Bounded.Stack.width_tally, `BoundaryDomains.Bounded.Stack.shift_tally, `BoundaryDomains.Bounded.Stack.bit_tally, `BoundaryDomains.Bounded.Transduces.tm2, `BoundaryDomains.Bounded.Transduces.finite_alphabet, `BoundaryDomains.Bounded.Printer.stack, `BoundaryDomains.Bounded.Stack.evaluate, `BoundaryDomains.Bounded.Stack.WordProgram.counted, `BoundaryDomains.FiniteTape.fixed_complete, `BoundaryDomains.FiniteTape.pipeline_iff, `BoundaryDomains.FiniteTape.finite_machine, `BoundaryDomains.FiniteTape.step_iff, `BoundaryDomains.EtrInput.inversion_input, `BoundaryDomains.EtrInput.equation_iff, `BoundaryDomains.EtrInput.compaction, `BoundaryDomains.EtrInput.rewrite_emit, `BoundaryDomains.EtrInput.compact_emit, `BoundaryDomains.EtrInput.address_count, `BoundaryDomains.EtrInput.compact_length, `BoundaryDomains.EtrInput.text_injective, `BoundaryDomains.EtrInput.write_injective, `BoundaryDomains.EtrInput.name_machine, `BoundaryDomains.EtrInput.index_machine, `BoundaryDomains.EtrInput.restrict_machine, `BoundaryDomains.FiniteTape.collapse_certificate, `BoundaryDomains.FiniteTape.compose_timed, `BoundaryDomains.FiniteTape.splice_steps, `BoundaryDomains.FiniteTape.output_length, `BoundaryDomains.FiniteTape.single_iff, `BoundaryDomains.EtrInput.Arithmetic.eval_congr, `BoundaryDomains.EtrInput.finiteEquality_iff, `BoundaryDomains.EtrInput.finiteRoot_iff, `BoundaryDomains.EtrInput.row_congr, `BoundaryDomains.EtrInput.finiteInversion_iff],
    "The same graph realizes all perfect multiples of order 11 over the complex field and order 22 over the reals on yes instances. On no instances even the approximate value falls below the quota. Only the hardness direction uses the external ETR-INV reduction. The input and output names there are binary. The proof renumbers them by first occurrence in the list of argument positions. Each direction has one polynomial-time TM2 with finite control and finite stack alphabets. The output stack of a stage becomes the input stack of the next. The two runs take exactly the sum of their step counts. A bound on the number of pushes in one transition gives the polynomial bound on intermediate length."⟩,
  ⟨"I 13.1", 28, "theorem", .relative, [`BoundaryDomains.RealInput.Ordinary],
    [`BoundaryDomains.envelope_ge_dyadic, `BoundaryDomains.soft_ge_dyadic, `BoundaryDomains.limit_gap_dyadic, `BoundaryDomains.Effective.dyadic_comparisons, `BoundaryDomains.Effective.arithmetic_levels],
    [`BoundaryDomains.FiniteTest.query_decidable, `BoundaryDomains.Effective.Graph.arithmetic_ge, `BoundaryDomains.Effective.Graph.arithmetic_le, `BoundaryDomains.Effective.rational_lower, `BoundaryDomains.Effective.attained_cut],
    "Each comparison uses all dyadic tolerances and a positive finite order at each tolerance. The gap test compares all strict orders against positive-window supremum witnesses. The arithmetical classification uses real closed field decision for the finite queries."⟩,
  ⟨"I 14.1", 29, "lemma", .proved, [],
    [`BoundaryDomains.strict_sum, `BoundaryDomains.soft_sum, `BoundaryDomains.strict_join, `BoundaryDomains.soft_join, `BoundaryDomains.join_window_bound],
    [`BoundaryDomains.Clip.strict_add, `BoundaryDomains.Clip.soft_add, `BoundaryDomains.Corners.join_rank_window, `BoundaryDomains.OrderAudit.split_at_window, `BoundaryDomains.OrderAudit.join_envelope_at, `BoundaryDomains.OrderAudit.round_in_support],
    "The strict and soft values add under disjoint union and take the maximum under join. The shrinking join estimate works before the limit, while block amplification synchronizes orders for sums. At a positive target tolerance w the two orthogonal corners have complementary orders, which may include zero. Each original vertex retains its rank. The input tolerance is min(1/2,w/4) cubed divided by one plus the size of the first side."⟩,
  ⟨"I 14.2", 30, "theorem", .relative, [`BoundaryDomains.RealInput.Ordinary, `BoundaryDomains.Effective.MNYCompression],
    [`BoundaryDomains.Clip.threshold_graph, `BoundaryDomains.Effective.fixed_positive_rational, `BoundaryDomains.Effective.UnitGraph.fixed_program, `BoundaryDomains.Effective.unit_graph_exists],
    [`BoundaryDomains.Effective.MNYCompression.saturation, `BoundaryDomains.CyclicCost.cover_count, `BoundaryDomains.CyclicCost.minimum_reading],
    "For every fixed positive rational threshold, real decision gives membership and effective compression supplies the hardness family. The graph-valued reduction is computable, connected and accompanied by a computable integer strict value in every order. The unit gadget itself is unconditional."⟩,
  ⟨"I 16.1", 32, "lemma", .proved, [],
    [`BoundaryDomains.RankCost.four_roots, `BoundaryDomains.RankCost.test_irreducible, `BoundaryDomains.RankCost.nonreal_pair, `BoundaryDomains.RankCost.real_expanding, `BoundaryDomains.RankCost.orbit_degree, `BoundaryDomains.RootTable.main_length],
    [`BoundaryDomains.RootTable.generated_clock, `BoundaryDomains.RootTable.sector_multiplicity, `BoundaryDomains.RootTable.measured_phase, `BoundaryDomains.RootTable.RegularOrder.capacity],
    "The polynomial is X⁴−X³−X²−X+1 over ℚ. The aroots set in ℂ has cardinal four, consists of the nonreal conjugate unit pair and a positive reciprocal pair with larger root above 3/2. The orbit argument proves irreducibility."⟩,
  ⟨"I 17.1", 34, "theorem", .proved, [],
    [`BoundaryDomains.Forms.triangle, `BoundaryDomains.Forms.hermitian_triangle, `BoundaryDomains.Forms.tangent_cross, `BoundaryDomains.Forms.tangent_trace, `BoundaryDomains.Forms.tangent_offset],
    [`BoundaryDomains.Forms.outside_mass, `BoundaryDomains.Forms.cutoff_count, `BoundaryDomains.Forms.cutoff_square, `BoundaryDomains.Forms.cutoff_energy, `BoundaryDomains.Forms.cutoff_pair, `BoundaryDomains.Forms.cutoff_projection, `BoundaryDomains.Forms.center_contraction, `BoundaryDomains.Forms.tangent_coordinates, `BoundaryDomains.Forms.midpoint_coordinates, `BoundaryDomains.Forms.swap_tangent_sign],
    "The trace-energy estimate has denominator 23040. Conjugation by the inverse positive square root identifies both terms of each cyclic trace and all three Frobenius norms with the displayed tangents. The cutoff proof also bounds the trace of the ordered square by nine times the unweighted square trace plus eighteen times the spectral variance."⟩,
  ⟨"I 18.1", 37, "lemma", .proved, [],
    [`BoundaryDomains.LocalRepair.uniform_matrix, `BoundaryDomains.LocalRepair.generator_bound, `BoundaryDomains.LocalRepair.finite_generators],
    [],
    "For a finite subgroup-generating set of size at most ν and N≥2, the result gives a single homomorphism into the same GL_d with simultaneous distance at most (6ν+2)R/N. No identity normalization is needed for this repair."⟩,
  ⟨"I 18.2", 38, "lemma", .proved, [],
    [`BoundaryDomains.RootTable.characteristic_angle, `BoundaryDomains.RootTable.root_count, `BoundaryDomains.RootTable.table_count],
    [`BoundaryDomains.VectorAction.group_angle, `BoundaryDomains.VectorAction.projection_bound, `BoundaryDomains.Forms.CentralPair.angle, `BoundaryDomains.RootTable.central_pair],
    "CentralPair asks for generation, centrality, a swap identity and distributivity. These are proved from the tensor-centre group. The unitary representation estimate is valid even if only the first vector is perpendicular to the full fixed space."⟩,
  ⟨"I 19.1", 39, "lemma", .proved, [],
    [`BoundaryDomains.Forms.nearAt_stationary, `BoundaryDomains.Forms.stationary_triple, `BoundaryDomains.Forms.chosen_centers, `BoundaryDomains.Forms.projected_bound],
    [`BoundaryDomains.Forms.nearAt_of_totalLoss, `BoundaryDomains.Forms.near_totalLoss_of_metricLoss],
    "At an arbitrary admissible triple within η/2 of the infimum of the midpoint log-determinant loss, the three group averages of the conjugated tangents have squared Frobenius norm at most 16η simultaneously."⟩,
  ⟨"I 19.2", 40, "proposition", .proved, [],
    [`BoundaryDomains.RootTable.chosen_repair_energy, `BoundaryDomains.Forms.metricLoss_near, `BoundaryDomains.Forms.metricLoss_nonneg],
    [`BoundaryDomains.Forms.CentralPair.chosen_forms, `BoundaryDomains.Forms.CentralPair.common_forms, `BoundaryDomains.RootTable.central_pair, `BoundaryDomains.Forms.midpointLoss_eq, `BoundaryDomains.Forms.CentralPair.energy_of_near_minimum, `BoundaryDomains.Forms.CentralPair.near_energy, `BoundaryDomains.Forms.CentralPair.stationary_energy, `BoundaryDomains.Forms.CentralPair.tangent_energy, `BoundaryDomains.Forms.CentralPair.cross_bound, `BoundaryDomains.RootTable.repair_options],
    "The same arbitrary triple near the midpoint-loss infimum obeys the energy inequality with 2^42 and every nonnegative δ satisfying the three common-label rank bounds. Both repairs supply these bounds. No minimizing triple is assumed to exist. For either cost R or 242 R/N, repairs of all three linked tables can be fixed before the accuracy parameter. At every positive accuracy the near-minimizers exist and every eligible triple satisfies the energy bound."⟩,
  ⟨"I 19.3", 40, "theorem", .proved, [],
    [`BoundaryDomains.RootTable.geometric_multiplicity, `BoundaryDomains.RootTable.multiplicity_min, `BoundaryDomains.RootTable.forty_generators, `BoundaryDomains.RootTable.full_table_kernel],
    [`BoundaryDomains.Forms.CentralPair.direct_expansion, `BoundaryDomains.Forms.CentralPair.uniform_expansion, `BoundaryDomains.RootTable.central_pair, `BoundaryDomains.RootTable.multiplicity_bound, `BoundaryDomains.RootTable.table_count, `BoundaryDomains.Forms.characteristic_prime, `BoundaryDomains.Forms.word_pullback, `BoundaryDomains.Forms.word_on_subspace, `BoundaryDomains.Forms.exponential_budget, `BoundaryDomains.Forms.metric_pullback, `BoundaryDomains.RootTable.full_table_expansion, `BoundaryDomains.RootTable.table_floor_le],
    "For all nonempty words and every |μ|≥3/2, the kernel dimension satisfies both bounds on one common assignment. The coefficient is l(1+2^51 l²). ExpansionBound is derived uniformly under field automorphisms, then specialized at the identity to get the stated eigenspace. The common subspace is obtained by pulling every good letter space back through the preceding partial word. Its dimension estimate and the norm bound exp(1/4) hold on the same subspace. For every admissible prime the uniform repair alone gives the minimum of the two bounds since the table has at least 242 entries. This version permits an arbitrary invertible identity label."⟩,
  ⟨"I 20.1", 41, "theorem", .proved, [],
    [`BoundaryDomains.RootTable.two_charges, `BoundaryDomains.RootTable.coarse_floor, `BoundaryDomains.RootTable.sharp_charge, `BoundaryDomains.RootTable.both_original_limits, `BoundaryDomains.RootTable.full_table_charges],
    [`BoundaryDomains.Forms.CentralPair.weighted_loss, `BoundaryDomains.Forms.CentralPair.original_loss, `BoundaryDomains.RootTable.unit_loss, `BoundaryDomains.RootTable.first_loss, `BoundaryDomains.RootTable.main_length, `BoundaryDomains.RootTable.exact_minimum, `BoundaryDomains.RootTable.first_best, `BoundaryDomains.RootTable.original_floor, `BoundaryDomains.RootTable.original_numerator, `BoundaryDomains.RootTable.original_prices, `BoundaryDomains.RootTable.original_small, `BoundaryDomains.RootTable.characteristic_values, `BoundaryDomains.RootTable.prime_loss, `BoundaryDomains.RootTable.full_table_expansion, `BoundaryDomains.RootTable.table_floor_le],
    "Both charges refer to one invertible labelled assignment with unitary Z. The short generating set gives 484J/N, with J computed at length 720. The positive floor now holds for the minimum over the original list on just the group labels and Z. At arbitrary admissible primes the signed word and the reverse word of inverses use the same alphabet and the same rank sum."⟩,
  ⟨"I 21.1", 43, "theorem", .proved, [],
    [`BoundaryDomains.Compiler.short_equations, `BoundaryDomains.Compiler.global_exact, `BoundaryDomains.Compiler.global_threshold, `BoundaryDomains.Compiler.global_cap, `BoundaryDomains.Compiler.global_simple, `BoundaryDomains.RootTable.original_recovery, `BoundaryDomains.RootTable.original_restored, `BoundaryDomains.Compiler.graph_of_rows, `BoundaryDomains.Compiler.QuadraticInput.fixed_graph],
    [`BoundaryDomains.Compiler.global_size, `BoundaryDomains.Compiler.rank_recovery, `BoundaryDomains.Compiler.short_equations_on, `BoundaryDomains.RootTable.main_rows, `BoundaryDomains.RootTable.original_prices, `BoundaryDomains.Compiler.Row.kernel_image, `BoundaryDomains.Compiler.positive_remainder, `BoundaryDomains.Compiler.full_representatives, `BoundaryDomains.Compiler.near_saturation, `BoundaryDomains.Compiler.signed_expression, `BoundaryDomains.Compiler.Row.expression, `BoundaryDomains.Compiler.QuadraticInput.atom_is_unitary, `BoundaryDomains.Compiler.QuadraticInput.extend_feasible, `BoundaryDomains.Compiler.QuadraticInput.final_sum, `BoundaryDomains.Compiler.QuadraticInput.product_error, `BoundaryDomains.Compiler.QuadraticInput.extended_values, `BoundaryDomains.Compiler.QuadraticInput.extended_charge, `BoundaryDomains.Compiler.QuadraticInput.rank_restriction],
    "One fixed graph works simultaneously at every order. Rows can be compiled directly, including an empty list. Five quadratic terms need up to ten steps. Recording their products separately preserves the original minimum and gives the same forward tolerance, including a zero sum. The all-order cap holds through 2⁻²⁷."⟩,
  ⟨"I 21.2", 44, "lemma", .proved, [],
    [`BoundaryDomains.Reader.reader_read, `BoundaryDomains.Reader.reader_extend, `BoundaryDomains.Reader.AxisMap.graph_columns, `BoundaryDomains.Reader.AxisMap.graph_zero, `BoundaryDomains.Reader.reader_size],
    [`BoundaryDomains.Reader.cliques_alone, `BoundaryDomains.Reader.reader_extend_field],
    "An exact table satisfies all row-column disagreement edges. The six full cliques alone admit unequal ranks in order one. With the edges imposed the two column-two outputs have the asserted signed graph ranges, and the converse keeps the original frame and specified isometry."⟩,
  ⟨"I 22.1", 48, "lemma", .proved, [],
    [`BoundaryDomains.rank_comparison],
    [`BoundaryDomains.OrderAudit.projection_intersection],
    "The low-rank part and small-norm part of the difference are bounded by hC and hz respectively. The proof uses the strict inequality hz<1 and does not divide the rank charge by the order."⟩,
  ⟨"I 24.1", 51, "lemma", .proved, [],
    [`BoundaryDomains.Factor.completion_original, `BoundaryDomains.Factor.full_form, `BoundaryDomains.Factor.completion],
    [`BoundaryDomains.Alignment.polar_rank],
    "The source and target Gram matrices are arbitrary positive definite matrices over the chosen field. The repeated isometry stays in that field and the defect is measured by the rank of A⁻¹X*BX−I. The standard form comparison uses the same repeat factor."⟩,
  ⟨"I 24.2", 52, "proposition", .proved, [],
    [`BoundaryDomains.Compiler.global_strict_comparison, `BoundaryDomains.Compiler.global_read_charge, `BoundaryDomains.Compiler.strict_recovery, `BoundaryDomains.Compiler.global_strict_comparison_on],
    [`BoundaryDomains.RootTable.main_rows],
    "The original undirected graph has the two order changes m to ma and 11m to 11ma. The strict identity uses the infimum over every positive m. All occurrences are read together from one tuple using a single coefficient extension."⟩,
  ⟨"I 24.3", 53, "lemma", .proved, [],
    [`BoundaryDomains.Factor.scale_order, `BoundaryDomains.Factor.scale_cancel, `BoundaryDomains.Factor.gaussian_even, `BoundaryDomains.Factor.rational_four, `BoundaryDomains.Factor.no_three],
    [],
    "The entry restriction and T*T=3I imply divisibility by two for Gaussian rationals and four for rationals. The proof rules out a sum of two rational squares equal to three. Invertibility follows from the equation."⟩,
  ⟨"I 24.4", 53, "theorem", .proved, [],
    [`BoundaryDomains.RootTable.three_values, `BoundaryDomains.RootTable.rational_orders, `BoundaryDomains.Compiler.global_order_law, `BoundaryDomains.Compiler.full_order, `BoundaryDomains.RootTable.rational_price, `BoundaryDomains.RootTable.three_values_on],
    [`BoundaryDomains.RootTable.half_graph, `BoundaryDomains.RootTable.main_rows, `BoundaryDomains.RootTable.half_intervals, `BoundaryDomains.RankCost.gaussian_irreducible],
    "One graph and quota give all four soft maxima up to 2⁻²⁷. The rational and Gaussian strict order laws are equivalences for positive orders with divisors 44 and 22. A single positive common multiple works for both real and complex attainment."⟩,
  ⟨"I 25.1", 54, "proposition", .proved, [],
    [`BoundaryDomains.RootTable.weighted_graph, `BoundaryDomains.RootTable.unit_price, `BoundaryDomains.RootTable.unit_lower, `BoundaryDomains.RootTable.small_residuals, `BoundaryDomains.RootTable.both_original_limits, `BoundaryDomains.RootTable.unit_graph_on],
    [`BoundaryDomains.RootTable.main_rows, `BoundaryDomains.RootTable.assigned_price, `BoundaryDomains.RootTable.recovery_loss, `BoundaryDomains.Compiler.short_equations, `BoundaryDomains.RootTable.original_small, `BoundaryDomains.RootTable.prime_clock, `BoundaryDomains.RootTable.prime_exact_price],
    "The row list has 2J copies of every product, two separate 718-register calculations of the same word, and one quartic. The very same H₁, with 11B vertices, satisfies the 11d identity, the arbitrary-order upper bound and positive-window attainment."⟩,
  ⟨"I 25.2", 54, "theorem", .proved, [],
    [`BoundaryDomains.RootTable.unit_example, `BoundaryDomains.RootTable.unit_graph, `BoundaryDomains.RootTable.complete_unit_join, `BoundaryDomains.Flips.labelled_projective, `BoundaryDomains.Flips.label_values],
    [`BoundaryDomains.RootTable.weighted_graph, `BoundaryDomains.unit_join, `BoundaryDomains.RootTable.unit_graph_on, `BoundaryDomains.Flips.signed_gap, `BoundaryDomains.Flips.join_alternation, `BoundaryDomains.Flips.signed_endpoints, `BoundaryDomains.Flips.window_embedding, `BoundaryDomains.RootTable.joined_targets, `BoundaryDomains.Pricing.one_charge_level, `BoundaryDomains.RootTable.measured_rows, `BoundaryDomains.RootTable.measured_graph, `BoundaryDomains.RootTable.arbitrary_prime_program, `BoundaryDomains.OrderAudit.join_equality],
    "The independent side has B−1 vertices and is joined to the H₁ of the preceding proposition. This connected graph has 12B−1 vertices. Every positive order attains B−1 at zero in each field. All four maxima equal B through 2⁻²⁸."⟩,
  ⟨"I 27.1", 61, "theorem", .relative, [`BoundaryDomains.Effective.MNYCompression],
    [`BoundaryDomains.Effective.MNYCompression.labelled, `BoundaryDomains.Effective.MNYCompression.labelled_unattained, `BoundaryDomains.Effective.totality_specialization, `BoundaryDomains.Effective.MNYCompression.retained_checkers, `BoundaryDomains.Effective.PrintedGames.retained, `BoundaryDomains.Saturation.Arena.trimmed_saturation],
    [`BoundaryDomains.Effective.PrintedGames.saturation, `BoundaryDomains.Effective.tailStep.dyadic, `BoundaryDomains.Saturation.Arena.saturation, `BoundaryDomains.Saturation.Arena.reverse_game, `BoundaryDomains.Saturation.Arena.attains_iff, `BoundaryDomains.Saturation.Arena.no_attainment, `BoundaryDomains.Effective.tailStep.oracular, `BoundaryDomains.Effective.oracularPlay.restrict, `BoundaryDomains.Saturation.strict_deficit, `BoundaryDomains.Saturation.Arena.vacancy_formula, `BoundaryDomains.Saturation.Arena.trimmed_strategy, `BoundaryDomains.Saturation.Arena.trimmed_window, `BoundaryDomains.Saturation.Arena.trimmed_soft, `BoundaryDomains.Saturation.corrected_product, `BoundaryDomains.Saturation.repair_rows, `BoundaryDomains.Saturation.table_strategy_full, `BoundaryDomains.Saturation.Arena.reverse_full_window, `BoundaryDomains.Effective.checker_code, `BoundaryDomains.Effective.sentence_code, `BoundaryDomains.Effective.sentence_level, `BoundaryDomains.Effective.MNYCompression.checkers, `BoundaryDomains.Effective.MNYCompression.programs, `BoundaryDomains.Effective.Graph.fallback_scores, `BoundaryDomains.Effective.Games.kept_numbering, `BoundaryDomains.Effective.Games.listed_numbering, `BoundaryDomains.Saturation.Arena.trimmed_charge, `BoundaryDomains.Effective.MNYCompression.games, `BoundaryDomains.Effective.GameAlgorithm.printed, `BoundaryDomains.Effective.ordinary_test, `BoundaryDomains.Effective.checkThrough_dom, `BoundaryDomains.Effective.checkThrough_partrec, `BoundaryDomains.Effective.CodedStages.true_prefix, `BoundaryDomains.Effective.CodedStages.false_prefix, `BoundaryDomains.Effective.TaggedTest.loss, `BoundaryDomains.Effective.TaggedTest.oracular, `BoundaryDomains.Effective.tracePairing_injective, `BoundaryDomains.Effective.tracePairing_surjective, `BoundaryDomains.Effective.FiniteTrace.density, `BoundaryDomains.Effective.finite_spectral_resolution, `BoundaryDomains.Effective.FiniteTrace.choose_projection, `BoundaryDomains.Effective.rejection_mem, `BoundaryDomains.Effective.rejection_trace, `BoundaryDomains.Effective.rejection_restrict, `BoundaryDomains.Effective.acceptance_add_rejection, `BoundaryDomains.Effective.FiniteTrace.total, `BoundaryDomains.Effective.finiteScore_iff, `BoundaryDomains.Effective.fullSync_iff, `BoundaryDomains.Effective.finitePlay.extract, `BoundaryDomains.Effective.finitePlay.mixture, `BoundaryDomains.Effective.finitePlay_of_measurement, `BoundaryDomains.Effective.finitePlay_of_table, `BoundaryDomains.Effective.finitePlay.mono, `BoundaryDomains.Effective.not_fullSync_iff, `BoundaryDomains.Effective.prefix_count, `BoundaryDomains.Effective.prefix_mass, `BoundaryDomains.Effective.PrefixTest.tagged, `BoundaryDomains.Effective.compressed_table, `BoundaryDomains.Effective.MNYCompression.stages, `BoundaryDomains.Effective.specialize_level, `BoundaryDomains.Effective.haltingSentence_iff, `BoundaryDomains.Effective.uniform_algorithm, `BoundaryDomains.Effective.GameAlgorithm.reindex],
    "The verifier and the single-step compression guarantee come from the construction of Mousavi, Nezhadi and Yuen. Their Theorem 6.2(2) gives only synchronous value one. The finite trace argument, the two branch masses and the simultaneous decrease of loss give the required commutation on nontrivial question pairs. The negative and nonattainment claims use Theorem 6.2(4,5)."⟩,
  ⟨"I 28.1", 62, "lemma", .proved, [],
    [`BoundaryDomains.Correction.rational_correction, `BoundaryDomains.Correction.order_witness, `BoundaryDomains.Correction.corrected_soft, `BoundaryDomains.Effective.uniform_correction, `BoundaryDomains.PrintedCorrection.order_witness],
    [`BoundaryDomains.Effective.Run.reader, `BoundaryDomains.Effective.numbered_reader_adj, `BoundaryDomains.Effective.reader_endpoints, `BoundaryDomains.PrintedCorrection.rational_correction, `BoundaryDomains.PrintedCorrection.positive_bound, `BoundaryDomains.PrintedCorrection.edge_bit, `BoundaryDomains.CyclicCost.minimum_reading],
    "The graph uses l=4s, one shared frame, five new contexts per pair of width l and B=4(K_l+e_l)+5. Its vertex count plus four is C_s l. The Boolean edge test, rational projections in order 4s, and the score penalty 5c/D on a common positive interval establish both endpoints."⟩,
  ⟨"I 28.2", 63, "proposition", .relative, [`BoundaryDomains.RealInput.Ordinary, `BoundaryDomains.Effective.MNYCompression],
    [`BoundaryDomains.Effective.other_cuts, `BoundaryDomains.Effective.partition_hardness, `BoundaryDomains.Effective.UnitGraph.reverse_program, `BoundaryDomains.Effective.equality_level, `BoundaryDomains.Effective.positive_gap_level],
    [`BoundaryDomains.Effective.perfect_level, `BoundaryDomains.Clip.reverse_signal, `BoundaryDomains.Clip.strict_add, `BoundaryDomains.Clip.soft_add, `BoundaryDomains.Effective.Run.upper_problem, `BoundaryDomains.Effective.UnitGraph.upper_problem, `BoundaryDomains.Effective.upper_cut_consequences],
    "Checked the domains of StrictEqual, FullPartition, Equality, PositiveGap and Perfect. FullPartition includes the bounded code of an onto clique assignment. other_cuts proves the four complexity pairs by many-one reductions and explicit quantifier tests using the finite real decision and compression inputs."⟩,
  ⟨"I 28.3", 64, "corollary", .relative, [`BoundaryDomains.Effective.MIPHalting],
    [`BoundaryDomains.Effective.no_half, `BoundaryDomains.Effective.UnitGraph.opposites, `BoundaryDomains.Effective.MIPHalting.doubled, `BoundaryDomains.Effective.Separates.inseparable],
    [`BoundaryDomains.Effective.no_complement, `BoundaryDomains.Clip.two_promises, `BoundaryDomains.Effective.MIPHalting.games, `BoundaryDomains.Effective.execute_partrec, `BoundaryDomains.Effective.GameAlgorithm.printed, `BoundaryDomains.Effective.halting_from_vector_games, `BoundaryDomains.Effective.tensorAction_eq, `BoundaryDomains.Effective.selfConsistent.matrix, `BoundaryDomains.Effective.tensor_energy, `BoundaryDomains.Effective.tensor_total, `BoundaryDomains.Effective.tensor_budget, `BoundaryDomains.Effective.tensor_scale, `BoundaryDomains.Effective.energy_scale_real, `BoundaryDomains.Effective.perfect_vector, `BoundaryDomains.Effective.sound_vector, `BoundaryDomains.Effective.MIPHalting.vector_games, `BoundaryDomains.Effective.specialize_blank, `BoundaryDomains.Effective.drawCount_computable, `BoundaryDomains.Effective.sampled_algorithm, `BoundaryDomains.Effective.GameAlgorithm.reindex],
    "The doubled halting graph has a deficit of at least one in the negative case. Two connected outputs reverse the promise values, excluding both enumerations by precomposition. A rational algorithm with error strictly below one half yields a separator even on this restricted promise. The halting input has two lists of measurements. Disjoint question labels, the trace witness and the conversion to graphs are proved here."⟩,
  ⟨"I 29.1", 65, "theorem", .relative, [`BoundaryDomains.RealInput.Ordinary, `BoundaryDomains.Effective.MIPHalting],
    [`BoundaryDomains.Effective.supplied_window_degree, `BoundaryDomains.Effective.cap_selection],
    [`BoundaryDomains.Effective.Separated.soft_solver, `BoundaryDomains.Saturation.Constant.four, `BoundaryDomains.Effective.MIPHalting.separated, `BoundaryDomains.Saturation.Constant.four_envelope, `BoundaryDomains.Effective.SuppliesCaps.by_size, `BoundaryDomains.Saturation.Arena.reverse_window, `BoundaryDomains.Saturation.Arena.vertex_comparison, `BoundaryDomains.Saturation.Arena.trimmed_small, `BoundaryDomains.Saturation.Arena.trimmed_constant, `BoundaryDomains.Effective.MIPHalting.listed_inputs],
    "SuppliesCaps takes two positive rationals. UnitCaps and SoftCaps use exactly 2 to the power minus ceil(log₂(4n)). Finite cap comparison on four copies uses 4m−3/2. The new estimate counts the actual retained vertices, including varying row sizes, and covers rz<1."⟩,
  ⟨"I 29.2", 65, "lemma", .proved, [],
    [`BoundaryDomains.Clip.clipping, `BoundaryDomains.Clip.clip_unit, `BoundaryDomains.Clip.rational_shift, `BoundaryDomains.Clip.clipped_plateau, `BoundaryDomains.Effective.positive_equivalences_direct, `BoundaryDomains.Effective.zero_equivalences_direct, `BoundaryDomains.Effective.UnitGraph.prescribed_clip, `BoundaryDomains.Effective.clipping_class],
    [`BoundaryDomains.Effective.UnitGraph.cut, `BoundaryDomains.Effective.Run.multiple, `BoundaryDomains.Effective.UnitGraph.formula, `BoundaryDomains.Effective.UnitGraph.zone_decision, `BoundaryDomains.Effective.UnitGraph.zone_structure, `BoundaryDomains.Effective.UnitGraph.zone_order_one, `BoundaryDomains.Effective.signed_signals, `BoundaryDomains.Effective.uniform_offsets, `BoundaryDomains.Effective.UnitGraph.index_run, `BoundaryDomains.Clip.choose_sizes, `BoundaryDomains.Effective.UnitGraph.valid_input],
    "prescribed_clip computes the graph and integer simultaneously for given s and signed q with sq integral. Its decomposition of sq into two naturals covers negative q. The output satisfies the exact isomorphism-closed class inequality, every-order plateau and prescribed positive part, including η=0."⟩,
  ⟨"I 29.3", 66, "theorem", .relative, [`BoundaryDomains.RealInput.Ordinary, `BoundaryDomains.Effective.MNYCompression],
    [`BoundaryDomains.Effective.safe_window, `BoundaryDomains.Effective.reduction_chain, `BoundaryDomains.Effective.exact_criteria, `BoundaryDomains.Effective.promise_evaluation],
    [`BoundaryDomains.Effective.uniform_window, `BoundaryDomains.Effective.Safe.measure, `BoundaryDomains.Effective.UnitGraph.cut, `BoundaryDomains.Effective.post_two, `BoundaryDomains.Effective.GapSolver.measure, `BoundaryDomains.Effective.lower_promise, `BoundaryDomains.Effective.upper_promise, `BoundaryDomains.Effective.unit_graph_exists],
    "With Run X jump and the finite real decision procedure, safe_window equates uniform 2⁻ᵏ evaluation separately to each complement enumeration and to a single size-dependent window on the class. The quantified UnitGraph is available from unit_graph_exists. Compression enters the auxiliary completeness criterion, not the equivalence itself."⟩,
  ⟨"I 30.1", 68, "lemma", .relative, [`BoundaryDomains.Effective.MIPHalting],
    [`BoundaryDomains.Effective.MIPHalting.constant_intervals],
    [`BoundaryDomains.Effective.halting_from_vector_games, `BoundaryDomains.Saturation.Arena.perfect_rows, `BoundaryDomains.Saturation.Arena.uniform_half, `BoundaryDomains.Saturation.Constant.window, `BoundaryDomains.Saturation.Constant.endpoints, `BoundaryDomains.Effective.MIPHalting.listed_inputs, `BoundaryDomains.Effective.separate.dimensions, `BoundaryDomains.Effective.PrintedGames.separated_listed, `BoundaryDomains.Saturation.Arena.trimmed_constant, `BoundaryDomains.Effective.Games.retained_interval, `BoundaryDomains.Effective.parameter_length, `BoundaryDomains.Effective.MIPHalting.listed_gap_inputs],
    "The two-player vector-game input yields separated tracial games with m questions. All answer pairs survive. The table has exactly m times the answer count vertices. Its padding has order n and threshold 8m or 8m−3 throughout the closed interval from zero to 1/(4n), with a strict finite hit in either case. On the unpadded graph the half-unit endpoint gap follows from soundness before any positive-window loss."⟩,
  ⟨"I 30.2", 68, "theorem", .relative, [`BoundaryDomains.RealInput.Ordinary, `BoundaryDomains.Effective.MIPHalting],
    [`BoundaryDomains.Effective.busy_family, `BoundaryDomains.Effective.busy_family_interpreters, `BoundaryDomains.Effective.MIPHalting.retained_family, `BoundaryDomains.Effective.MIPHalting.retained_with_gap],
    [`BoundaryDomains.Effective.worst_dimensions, `BoundaryDomains.Effective.Uniform.reflect_program, `BoundaryDomains.Effective.Separated.reflection, `BoundaryDomains.Effective.busy_comparison, `BoundaryDomains.Effective.busy_degree, `BoundaryDomains.Effective.busy_growth, `BoundaryDomains.Saturation.Constant.remove_near, `BoundaryDomains.Saturation.Constant.base_signal, `BoundaryDomains.Saturation.Constant.padded_signal, `BoundaryDomains.Saturation.Constant.extend_hit, `BoundaryDomains.Effective.hit_iff, `BoundaryDomains.Effective.Separated.eventual_solver, `BoundaryDomains.Effective.BB_dominates, `BoundaryDomains.Effective.standard_universal, `BoundaryDomains.Effective.Universal.rescale, `BoundaryDomains.Effective.Universal.scales, `BoundaryDomains.Effective.MIPHalting.listed_gap_inputs],
    "With the finite real decision procedure and halting games as inputs, the same labelled padding is used inside the isomorphism-closed size family, the membership test, both exact minima and both maxima. Reflection and simulation yield the eventual strict lower and weak upper Busy Beaver bounds, both halting degrees and eventual domination. The clock change works for every Universal interpreter. The gap of (27.7), its halting witness, and all padded dimensions refer to the same printed family."⟩
]

def volumeII : Array Correspondence := #[
  ⟨"II 2.1", 4, "lemma", .proved, [],
    [`BoundaryDomains.optimum_sum, `BoundaryDomains.envelope_sum, `BoundaryDomains.Readings.add, `BoundaryDomains.full_sum_iff],
    [`BoundaryDomains.Joint.four_and_six],
    "The fixed-order sum uses one positive order and one nonnegative window in both components. Multiples synchronize independent witnesses for the all-order supremum. Separate caps force both component scores to attain their targets at exactly the same order."⟩,
  ⟨"II 2.2", 5, "theorem", .proved, [],
    [`BoundaryDomains.assemble_readings, `BoundaryDomains.assemble_cost, `BoundaryDomains.assemble_log, `BoundaryDomains.assemble_maximum],
    [],
    "The three individual caps hold at every positive order. On the disjoint sum one minimum D now gives the attained maximum, both bounds involving lcm and both logarithmic bounds. Uniqueness identifies the two minima in the arithmetic and logarithmic estimates."⟩,
  ⟨"II 2.3", 5, "proposition", .proved, [],
    [`BoundaryDomains.WindowTransfer.readings, `BoundaryDomains.three_parameter_cost, `BoundaryDomains.WindowTransfer.strict_eq, `BoundaryDomains.WindowTransfer.soft_eq, `BoundaryDomains.three_parameter_maximum],
    [`BoundaryDomains.Minimum.maximizing_order, `BoundaryDomains.windowTransfer_iff_optima, `BoundaryDomains.WindowTransfer.sandwich],
    "The two implications for every threshold are equivalent to inequalities between fixed-order maxima. The return window is Bz. All three caps and the neutral minimum apply there. Witnesses at a common w < z give the upper bound after synchronization and rational approximation. The first threshold witness is the least maximizing order, between l and twice the three-way least common multiple, for every field."⟩,
  ⟨"II 3.1", 6, "lemma", .proved, [],
    [`BoundaryDomains.Program.cyclic_division, `BoundaryDomains.Program.divided_read, `BoundaryDomains.Program.cycle_cost, `BoundaryDomains.Program.Feasible.cyclic],
    [`BoundaryDomains.Program.half_scale_charge, `BoundaryDomains.Program.maximum_scale],
    "The marked rows, orbit tests and letter crossings form a finite list. For every field, the read comparison preserves d and the write comparison uses md at twice the tolerance. Both infima divide by m. The executable scalar printer uses this division operation."⟩,
  ⟨"II 4.1", 7, "lemma", .proved, [],
    [`BoundaryDomains.rational_scalar_block],
    [],
    "The quaternion block has two four-dimensional summands. Both products with the transpose are identities over the rationals and the defect is exactly the prescribed scalar, including the endpoints zero and one."⟩,
  ⟨"II 4.2", 7, "theorem", .proved, [],
    [`BoundaryDomains.Program.shared_cost, `BoundaryDomains.Program.translated_rate, `BoundaryDomains.Program.rational_sites, `BoundaryDomains.Isolator.effective_shared, `BoundaryDomains.Isolator.printed_cost, `BoundaryDomains.Isolator.printed_rate, `BoundaryDomains.Isolator.algebraic_iff_defines],
    [`BoundaryDomains.Program.shared_lower, `BoundaryDomains.Program.isolating_test, `BoundaryDomains.Isolator.search_terminates, `BoundaryDomains.Isolator.search_spec, `BoundaryDomains.Isolator.certificate_exists, `BoundaryDomains.Isolator.accepts_iff, `BoundaryDomains.Isolator.divide_iff, `BoundaryDomains.Isolator.test_isolates, `BoundaryDomains.Isolator.row_price, `BoundaryDomains.Program.path_thirds],
    "The input is a rational polynomial and a closed rational interval with exactly one real root there. Endpoint tests, a finite interpolation check for divisibility and the sign checks give a terminating search even for repeated roots. The printed rows have infimum x in every field. Actual rational tables achieve cost at most x + 1/n in order k times n for all sufficiently large n."⟩,
  ⟨"II 5.1", 9, "proposition", .proved, [],
    [`BoundaryDomains.Program.arithmetic_switch, `BoundaryDomains.Program.arithmetic_price, `BoundaryDomains.Program.arithmetic_zero],
    [],
    "The quartic obstruction preserves the rational price at every fixed order. An explicit complex order-one table annihilates all rows, giving both complex endpoints zero."⟩,
  ⟨"II 5.2", 9, "lemma", .proved, [],
    [`BoundaryDomains.Phase.unit_program, `BoundaryDomains.Phase.unit_rate, `BoundaryDomains.RootTable.unit_lower],
    [],
    "The same fixed list on the two-register construction gives rank sum at least d for every complex table of order d. The phase witnesses give a finite order at each sufficiently small positive t with the claimed logarithmic rate and all operator norms at most t."⟩,
  ⟨"II 5.3", 10, "proposition", .proved, [],
    [`BoundaryDomains.Phase.limiting_switch, `BoundaryDomains.Program.limit_switch_price, `BoundaryDomains.Program.restrict_unitary],
    [],
    "The two strict prices follow from restricting to the active subspace and using the unit program on its complement. For each small t the theorem supplies a complex table at the stated order with every residual norm at most t and price zero."⟩,
  ⟨"II 6.1", 10, "lemma", .proved, [],
    [`BoundaryDomains.Clock.ordered_estimates, `BoundaryDomains.Ordered.sorted_le, `BoundaryDomains.Clock.Curve.sorted_pairs],
    [`BoundaryDomains.Clock.scale_product],
    "Both ordered eigenvalue lists come from one pair of positive contractions. Positivity gives their Hermitian certificates. The comparison uses separate increasing orderings without any commutation hypothesis and keeps both coefficients of the power term."⟩,
  ⟨"II 6.2", 11, "lemma", .proved, [],
    [`BoundaryDomains.Clock.rational_lift],
    [`BoundaryDomains.Clock.Lift.rational_selection, `BoundaryDomains.Clock.Lift.search, `BoundaryDomains.Clock.Lift.select_spec, `BoundaryDomains.Clock.Trajectory.increment_bounds, `BoundaryDomains.Clock.Trajectory.power_bounds, `BoundaryDomains.Clock.Trajectory.both_rates],
    "For any positive powers and positive rational coefficients summing to one, the lift selects rational r in (0,1] and h in [0,1] with the exact prescribed reading. This includes y equal to one."⟩,
  ⟨"II 6.3", 11, "theorem", .proved, [],
    [`BoundaryDomains.Clock.clock_obstruction, `BoundaryDomains.Clock.spectral_crossing, `BoundaryDomains.Clock.matrix_path, `BoundaryDomains.Clock.block_comparison],
    [],
    "The obstruction excludes a zero block error at every positive dimension. Spectral crossing supplies a positive constant and an explicit cutoff b times (1/4) raised to gamma. The exponent is 1 minus the reciprocal of gamma."⟩,
  ⟨"II 6.4", 13, "theorem", .proved, [],
    [`BoundaryDomains.Clock.neutral_program, `BoundaryDomains.Clock.Trajectory.assignment, `BoundaryDomains.Clock.clock_lower, `BoundaryDomains.Clock.clock_upper, `BoundaryDomains.Clock.neutral_endpoints],
    [`BoundaryDomains.Clock.Trajectory.exact_error, `BoundaryDomains.Clock.Trajectory.eight_sites, `BoundaryDomains.Clock.Trajectory.both_rates],
    "One trajectory supplies rational tables at orders 8 times 2^N for both thresholds. The complex zero-window cost stays positive at every finite order. Least positive-window orders in all four fields obey two bounds with common constants, and both unrestricted costs vanish."⟩,
  ⟨"II 7.1", 13, "theorem", .relative, [`BoundaryDomains.Factor.SiegelFourSquares],
    [`BoundaryDomains.Compiler.compiled_program, `BoundaryDomains.Compiler.compile_complex, `BoundaryDomains.Compiler.compiler_factor, `BoundaryDomains.CodeGraph.Input.compilation_estimates, `BoundaryDomains.CodeGraph.describe_bounds, `BoundaryDomains.CodeGraph.Input.physical_accounting],
    [`BoundaryDomains.CodeGraph.Input.window_bounds],
    "The numbered graph has 11 times its quota in vertices. The complex comparisons hold at order 11m up to 2^(-102) with scale 2^107 times the shortening factor. The rational construction at order 88m uses the stated Siegel input. The same graph supplies all three readings and the physical-order tests."⟩,
  ⟨"II 7.2", 13, "proposition", .proved, [],
    [`BoundaryDomains.Program.order_accounting, `BoundaryDomains.Program.table_to_cost, `BoundaryDomains.Program.cost_to_table, `BoundaryDomains.CodeGraph.Input.every_order],
    [],
    "The readings follow from the preceding complex and rational inequalities. The per-order cap and the reverse implication for every field use just the complex inequalities and field inclusion. A zero-cost input at m writes at 11m, while a full table at D reads a complex input at D."⟩,
  ⟨"II 8.1", 14, "theorem", .proved, [],
    [`BoundaryDomains.Cubic.cubic_conversion, `BoundaryDomains.Cubic.path_expansion, `BoundaryDomains.Cubic.port_completion, `BoundaryDomains.star_transfer, `BoundaryDomains.CodeGraph.Diagram.cubic_parameters],
    [`BoundaryDomains.star_cost, `BoundaryDomains.CodeGraph.Diagram.cubic_spec, `BoundaryDomains.CodeGraph.paths_spec, `BoundaryDomains.CodeGraph.fullPairs_port, `BoundaryDomains.CodeGraph.seal_spec, `BoundaryDomains.CodeGraph.fullPairs_spec, `BoundaryDomains.CodeGraph.nextPairs_spec, `BoundaryDomains.CodeGraph.mem_shortWalks, `BoundaryDomains.CodeGraph.path_window, `BoundaryDomains.Cubic.recorded_transfer],
    "The executable cubic conversion preserves connectedness of the output, degree three, the girth lower bound, the integer shift and the transfer at positive windows. Its exact order-by-order identity holds independently in each field. The implementation allows arbitrary natural girth bounds. The explicit order, additive shift, return factor and common window come from the implemented paths and odd-cycle ports."⟩,
  ⟨"II 9.1", 15, "theorem", .relative, [`BoundaryDomains.Factor.SiegelFourSquares],
    [`BoundaryDomains.Joint.joint_realization, `BoundaryDomains.Joint.realize_three, `BoundaryDomains.Joint.log_orders, `BoundaryDomains.Joint.strict_orders, `BoundaryDomains.Isolator.effective_joint],
    [`BoundaryDomains.strict_neutral_loss, `BoundaryDomains.Isolator.diagram_components, `BoundaryDomains.Isolator.printed_dyadic, `BoundaryDomains.Isolator.arithmetic_near, `BoundaryDomains.Isolator.limiting_near, `BoundaryDomains.Isolator.layer_near, `BoundaryDomains.Isolator.finite_maximum, `BoundaryDomains.Isolator.interior_of_algebraic, `BoundaryDomains.Isolator.algebraic_iff_defines, `BoundaryDomains.Joint.endpoint_example, `BoundaryDomains.Joint.read_exponent, `BoundaryDomains.Joint.nested_bounds, `BoundaryDomains.Joint.dense_entries],
    "From the two polynomial and interval inputs the graph algorithm prints one cubic graph and an integer quota. This same output has all four strict readings, the common soft endpoint, strict loss at least 1/d, matching reciprocal cost bounds and an attained positive-window maximum at logarithmic order comparable to z raised to minus alpha. Siegel enters the strict compiler. Every real algebraic number lies strictly inside a rational interval isolating it as the unique zero of a rational polynomial. A positive derivative gives an isolated zero via the slope, and a finite rational coefficient list represents the polynomial. Conversely, even data with a root on the boundary define an algebraic number. The algorithms consume the finite data as their inputs. Two connected graphs with identical endpoints and the same attained interval have different exponents, recovered from the double logarithm."⟩,
  ⟨"II 10.1", 17, "theorem", .proved, [],
    [`BoundaryDomains.two_tolerance_lower, `BoundaryDomains.two_tolerance, `BoundaryDomains.no_saving, `BoundaryDomains.slack_order, `BoundaryDomains.Joint.integer_slack],
    [`BoundaryDomains.Joint.rational_tolerance, `BoundaryDomains.Joint.no_common_denominator],
    "The relaxed minimum is sandwiched for every signed integer target. A second table at the original window gives the improved upper bound. The equality case includes εd = 1. No cap assumption is used."⟩,
  ⟨"II 10.2", 17, "corollary", .relative, [`BoundaryDomains.Factor.SiegelFourSquares],
    [`BoundaryDomains.Joint.neutral_slack, `BoundaryDomains.two_tolerance, `BoundaryDomains.Joint.clock_component, `BoundaryDomains.CodeGraph.clock_quota],
    [`BoundaryDomains.Joint.joint_slack_law, `BoundaryDomains.Joint.zero_gap_slack, `BoundaryDomains.Joint.power_cost, `BoundaryDomains.Joint.no_gain, `BoundaryDomains.Joint.slack_shift, `BoundaryDomains.Joint.strict_infinite],
    "The cubic conversion of the numbered neutral graph has the computed quota and rational witnesses at orders 704 times 2^n. Choosing the next dyadic level gives the constant 1408 for every positive z and all slack in (0,1]. The strict compiler uses Siegel. For the joint graph the proof also treats power and smaller slacks, the obstruction at zero window, and the shifted reciprocal estimate above a positive gap."⟩,
  ⟨"II 11.1", 18, "theorem", .proved, [],
    [`BoundaryDomains.exact_period, `BoundaryDomains.tail_density, `BoundaryDomains.residual_list, `BoundaryDomains.score_deficit, `BoundaryDomains.Joint.integer_period],
    [`BoundaryDomains.Joint.minimum_without_period],
    "The universal divisibility property identifies the gcd of the full orders. The exact tail lists one nonnegative defect per residue, zero only at residue zero. Every eventual period is divisible by the gcd and the positive-order counting ratio tends to its reciprocal."⟩,
  ⟨"II 11.2", 18, "corollary", .relative, [`BoundaryDomains.Factor.SiegelFourSquares],
    [`BoundaryDomains.Joint.joint_realization, `BoundaryDomains.Joint.two_adic_law, `BoundaryDomains.Joint.period_lower, `BoundaryDomains.Joint.period_upper, `BoundaryDomains.Isolator.effective_joint],
    [`BoundaryDomains.period_gcd, `BoundaryDomains.Isolator.interior_of_algebraic],
    "For the same numbered cubic graph and quota as in Section 9, the least eventual period is 11 times a power of two at every sufficiently small positive window. The exponent has both bounds with power alpha divided by 1 + alpha, uniformly in the field. The graph uses the strict compiler with Siegel."⟩,
  ⟨"II 12.1", 19, "proposition", .proved, [],
    [`BoundaryDomains.Coupled.coupled_squares, `BoundaryDomains.Coupled.model, `BoundaryDomains.Coupled.period],
    [`BoundaryDomains.Binary.context_optimum, `BoundaryDomains.Binary.answer_gram, `BoundaryDomains.Binary.context_invert, `BoundaryDomains.Binary.context_iff, `BoundaryDomains.Coupled.four_answer_optimum, `BoundaryDomains.Digit.countable_pairs],
    "The construction uses 6r + 16 times the binomial coefficient of r choose 2 contexts and four vertices per context. In each field the full orders are exactly the positive multiples of 4^r. The same number divides every eventual defect period and is itself a period."⟩,
  ⟨"II 14.1", 21, "lemma", .proved, [],
    [`BoundaryDomains.Program.fixed_limit, `BoundaryDomains.Program.fixed_plateau, `BoundaryDomains.Program.varying_limit, `BoundaryDomains.Program.limiting_iff_model, `BoundaryDomains.Program.HSModel.norm_limit],
    [`BoundaryDomains.Program.rectangular_minimum, `BoundaryDomains.Program.rectangular_add, `BoundaryDomains.Program.rectangular_contract, `BoundaryDomains.Program.rectangular_scale, `BoundaryDomains.Short.full_rank_limit],
    "At a fixed complex order the threshold cost stabilizes near zero. Passing to varying orders uses the Hilbert–Schmidt estimates in both directions. The model condition is a sequence of feasible tables with actual residuals tending to zero."⟩,
  ⟨"II 14.2", 22, "theorem", .proved, [],
    [`BoundaryDomains.Short.shortening, `BoundaryDomains.Short.short_size, `BoundaryDomains.Short.equation_size, `BoundaryDomains.Program.two_phases, `BoundaryDomains.Program.strict_iff_rank],
    [`BoundaryDomains.Short.row_identity, `BoundaryDomains.Short.average_value, `BoundaryDomains.Short.chains_error, `BoundaryDomains.Short.equation_build, `BoundaryDomains.Short.denominator_bits, `BoundaryDomains.Short.depth_bits, `BoundaryDomains.Short.gate_bits, `BoundaryDomains.Short.explicit_size, `BoundaryDomains.Short.repeated_product],
    "The row list is finite and nonempty. Each row uses at most eight charged letters. The same input-dependent factor controls reading in every field and writing over the complex numbers at the original order. Zero-window prices and both model equivalences follow for the entire list."⟩,
  ⟨"II 15.1", 24, "lemma", .proved, [],
    [`BoundaryDomains.Reader.reader_read, `BoundaryDomains.Reader.reader_extend, `BoundaryDomains.Reader.AxisMap.graph_columns, `BoundaryDomains.Reader.AxisMap.graph_zero, `BoundaryDomains.Reader.reader_size],
    [`BoundaryDomains.Binary.answer_gram, `BoundaryDomains.Reader.cliques_alone],
    "Full cliques give two equal-rank selected axes and one partial isometry between their ranges. The column identities recover both signed graph spaces. Conversely, any such map on the four prescribed equal-rank axes extends the given full frame."⟩,
  ⟨"II 15.2", 26, "proposition", .proved, [],
    [`BoundaryDomains.Compiler.direct_construction, `BoundaryDomains.Compiler.graph_witness, `BoundaryDomains.Compiler.light_realize, `BoundaryDomains.Program.square_minimum, `BoundaryDomains.Compiler.light_joint, `BoundaryDomains.Compiler.signed_row_graphs],
    [`BoundaryDomains.Compiler.light_simple, `BoundaryDomains.Compiler.cut_rank, `BoundaryDomains.Compiler.bill_bound, `BoundaryDomains.Compiler.Row.scaled_vertex],
    "The first simple graph has eleven times its quota in vertices and quota at most 3161 times the number of rows. At each order the strict bound has factor 1/11. One Hilbert–Schmidt minimizer supplies the upper bound at every positive window and the reverse estimate up to 1/40."⟩,
  ⟨"II 16.1", 26, "lemma", .proved, [],
    [`BoundaryDomains.Gauge.Estimate.add, `BoundaryDomains.Gauge.Estimate.adjoint, `BoundaryDomains.Gauge.Estimate.mul_left, `BoundaryDomains.Gauge.Estimate.mul_right, `BoundaryDomains.Gauge.Estimate.scale, `BoundaryDomains.Gauge.Estimate.enlarge, `BoundaryDomains.Gauge.Estimate.smaller, `BoundaryDomains.Gauge.polar, `BoundaryDomains.Gauge.projection],
    [`BoundaryDomains.Gauge.normalized_error, `BoundaryDomains.Compiler.panel_estimates, `BoundaryDomains.Compiler.normalized_readback, `BoundaryDomains.Compiler.mark_fractions],
    "The rules cover all three gauges. The denominator conversion has factor square root of eleven in the costly direction. Polar correction chooses one unitary valid for every gauge and the projection estimate imposes Lz < 1 precisely for the separate-error case."⟩,
  ⟨"II 17.1", 29, "lemma", .proved, [],
    [`BoundaryDomains.Gauge.whole_column, `BoundaryDomains.Gauge.column_cost, `BoundaryDomains.Gauge.block_contraction],
    [],
    "Normalization uses the nonempty specified set of coordinates and the full column identity. One unitary works for every admissible gauge on each specified coordinate with coefficient 23 times L and normalization by the square root of the set size."⟩,
  ⟨"II 17.2", 30, "theorem", .proved, [],
    [`BoundaryDomains.Compiler.first_graph, `BoundaryDomains.Compiler.light_reverse, `BoundaryDomains.Compiler.light_minimum, `BoundaryDomains.Compiler.light_strict, `BoundaryDomains.Compiler.light_joint, `BoundaryDomains.Compiler.signed_row_graphs],
    [`BoundaryDomains.Compiler.light_soft, `BoundaryDomains.Compiler.light_defect, `BoundaryDomains.Compiler.track_rank, `BoundaryDomains.Compiler.track_mean, `BoundaryDomains.Compiler.light_example],
    "For the first graph the complex strict deficit is bounded below by the original price divided by 2^200 and above by that price divided by 11. The reverse square estimate uses the same order, list size and 1/40 cutoff. The endpoint equalities characterize the two different model conditions."⟩,
  ⟨"II 17.3", 30, "theorem", .proved, [],
    [`BoundaryDomains.Compiler.sharp_comparison, `BoundaryDomains.Compiler.sharp_remainder, `BoundaryDomains.Compiler.sharp_realize, `BoundaryDomains.Compiler.sharp_count, `BoundaryDomains.Compiler.weighted_optimum, `BoundaryDomains.Compiler.sharp_joint_short, `BoundaryDomains.Compiler.signed_row_graphs],
    [`BoundaryDomains.Compiler.rank_recovery, `BoundaryDomains.Compiler.optimal_panels, `BoundaryDomains.Compiler.full_witness, `BoundaryDomains.Compiler.Row.expression],
    "At multiplicity 2^240 the short list has the stated two comparisons for every positive order and every window through 2^(-102). The lower price uses 2^107 times the window. Neither direction assumes a zero optimum."⟩,
  ⟨"II 17.4", 31, "corollary", .proved, [],
    [`BoundaryDomains.Compiler.compiled_endpoints, `BoundaryDomains.Compiler.compile_complex, `BoundaryDomains.Compiler.sharp_comparison, `BoundaryDomains.Program.cost_endpoints, `BoundaryDomains.Program.read_limiting, `BoundaryDomains.Program.build_limiting],
    [],
    "At zero threshold the two price bounds coincide for each order. Their envelope and limiting consequences give both endpoint formulas and the exact gap. The complex argument does not require a rational sum-of-squares hypothesis."⟩,
  ⟨"II 18.1", 32, "theorem", .relative, [`BoundaryDomains.Factor.SiegelFourSquares],
    [`BoundaryDomains.Factor.minimum_mean, `BoundaryDomains.Factor.four_gram_squares, `BoundaryDomains.Factor.rational_average_lower, `BoundaryDomains.Factor.ratio_all, `BoundaryDomains.Factor.simultaneous_squares],
    [`BoundaryDomains.Factor.finish_average, `BoundaryDomains.Factor.supported_squares, `BoundaryDomains.Factor.onRange_value, `BoundaryDomains.Factor.ratio_identity, `BoundaryDomains.Factor.onRange_kernel, `BoundaryDomains.Factor.local_squares, `BoundaryDomains.Factor.SiegelFourSquares.including_zero],
    "The scalar obstruction gives the lower bounds 8, 4, 2 and 1 for Q, Q(i), R and C. Every real embedding of the generated number field sends the nonzero spectral ratio to a positive value. Siegel supplies the four squares. Each resulting polynomial vanishes on the kernel, and the sum of squares equals the ratio on the whole spectrum."⟩,
  ⟨"II 18.2", 32, "lemma", .proved, [],
    [`BoundaryDomains.Factor.completion, `BoundaryDomains.Alignment.polar_rank, `BoundaryDomains.Factor.full_form, `BoundaryDomains.Factor.completion_original],
    [],
    "The Gram forms of the two equal-dimensional spaces can differ. The resulting amplified matrix is invertible, preserves the two forms and lies over the original coefficient field. Multiplication by the invertible source Gram form leaves the defect rank unchanged."⟩,
  ⟨"II 18.3", 34, "theorem", .relative, [`BoundaryDomains.Factor.SiegelFourSquares],
    [`BoundaryDomains.Compiler.strict_graph, `BoundaryDomains.Compiler.original_strict_write, `BoundaryDomains.Compiler.original_strict_read, `BoundaryDomains.Compiler.sharp_short_strict, `BoundaryDomains.Compiler.sharp_joint_long, `BoundaryDomains.Compiler.sharp_joint_short, `BoundaryDomains.Compiler.signed_row_graphs],
    [`BoundaryDomains.Program.doubled_count, `BoundaryDomains.Program.rational_costs, `BoundaryDomains.Program.price_in_field, `BoundaryDomains.Program.limiting_invariant],
    "One sharp graph supports the complex comparisons and all strict field transfers. Reading uses the completion multiplier a_F. Writing uses b_F for a general list and a_F for a short list. The Siegel input enters the rational averaging step for the general list."⟩,
  ⟨"II 19.1", 35, "theorem", .proved, [],
    [`BoundaryDomains.Program.return_price, `BoundaryDomains.Program.return_strict, `BoundaryDomains.Residual.same_threshold, `BoundaryDomains.Residual.strict_program, `BoundaryDomains.Plateau.orientation_count, `BoundaryDomains.Plateau.orientation_optimum],
    [`BoundaryDomains.Program.oriented_tests, `BoundaryDomains.Program.single_return, `BoundaryDomains.Program.linear_counter],
    "With one orientation per undirected edge the list has exactly one row per vertex and one per edge. The fixed-order complex identity includes the cutoff 1/2. At zero threshold the same list yields the exact identity in each field."⟩,
  ⟨"II 19.2", 36, "corollary", .proved, [],
    [`BoundaryDomains.Program.same_gap_graph, `BoundaryDomains.Program.same_gap, `BoundaryDomains.Program.return_endpoints, `BoundaryDomains.Program.single_return],
    [],
    "Compiling that oriented list gives one simple sharp graph with its row identities, physical orders 11d and integer quota. The shift is exactly the quota minus the vertex count. The strict and limiting shifts agree, so the complex gap is unchanged."⟩,
  ⟨"II 19.3", 36, "lemma", .proved, [],
    [`BoundaryDomains.Program.slow_copy, `BoundaryDomains.Program.pad_charge, `BoundaryDomains.Program.pad_trace, `BoundaryDomains.Program.limiting_sequence],
    [`BoundaryDomains.Program.padded_spectrum, `BoundaryDomains.Program.padded_difference, `BoundaryDomains.Program.slow_spectra],
    "The selected indices and copy counts tend to infinity. Both the original order and the leftover identity block have vanishing relative size. The exact direct-sum formula for every threshold and every test records the contribution of the remainder."⟩,
  ⟨"II 19.4", 36, "proposition", .proved, [],
    [`BoundaryDomains.Tracial.support_formula, `BoundaryDomains.Tracial.support_representatives, `BoundaryDomains.Program.common_optimizer],
    [],
    "The minimum is over unitaries in the actual quotient. The annihilator criterion computes right supports. One sequence of representatives on the fixed sequence of matrix orders works for every free ultrafilter on those orders, with the support masses converging ordinarily."⟩,
  ⟨"II 20.1", 38, "lemma", .proved, [],
    [`BoundaryDomains.Tracial.fixed_source, `BoundaryDomains.Tracial.fixed_factor, `BoundaryDomains.Tracial.equations_iff, `BoundaryDomains.Tracial.complete_ball],
    [`BoundaryDomains.Tracial.finite_isometry, `BoundaryDomains.Tracial.small_from_range, `BoundaryDomains.RankRing.maximum_rk, `BoundaryDomains.Tracial.signed_variance],
    "The fixed matrix quotient satisfies the intrinsic finite-factor conditions, including trace-metric completeness of the operator ball, faithful trace, scalar center and full projection trace range. The equations equivalence lifts every unitary and checks the actual rational polynomials."⟩,
  ⟨"II 20.2", 38, "lemma", .proved, [],
    [`BoundaryDomains.RankRing.support_comparison, `BoundaryDomains.RankRing.star_injective, `BoundaryDomains.RankRing.mapped_support, `BoundaryDomains.RankRing.factorComparison, `BoundaryDomains.RankRing.normalSupportCuts],
    [`BoundaryDomains.RankRing.count_invariant, `BoundaryDomains.RankRing.rk_range, `BoundaryDomains.RankRing.rk_gram, `BoundaryDomains.Tracial.FiniteFactor.traces, `BoundaryDomains.Tracial.FiniteFactor.of_no_minimal, `BoundaryDomains.Tracial.FiniteFactor.no_minimal, `BoundaryDomains.Tracial.small_from_splitting, `BoundaryDomains.Tracial.FiniteFactor.compare_projections, `BoundaryDomains.Tracial.FiniteFactor.gram_cuts, `BoundaryDomains.Tracial.FiniteFactor.amplify, `BoundaryDomains.Tracial.matrixTrace_re],
    "The quotient allows unbounded representatives. Arbitrarily small positive traces are equivalent to absence of minimal projections. Comparison and completeness give every trace in the unit interval. The proof constructs support projections and bounded inverse cuts. Passing from the normalized matrix trace to a rectangular corner recovers the sum on the diagonal. A support exists for every input and the image rank equals its trace without assuming injectivity or continuity."⟩,
  ⟨"II 20.3", 39, "theorem", .proved, [],
    [`BoundaryDomains.RankRing.universal_transfer, `BoundaryDomains.RankRing.five_equivalent, `BoundaryDomains.RankRing.list_from_gap, `BoundaryDomains.RankRing.separable_transfer, `BoundaryDomains.RankRing.first_no_rank, `BoundaryDomains.RankRing.normalize_embedding, `BoundaryDomains.RankRing.finite_mixed_sample],
    [`BoundaryDomains.RankRing.generated_map, `BoundaryDomains.Tracial.generated_factor, `BoundaryDomains.RankRing.normalized_corner, `BoundaryDomains.RankRing.oriented_trace, `BoundaryDomains.RankRing.controlled_negligible, `BoundaryDomains.RankRing.metric_scale, `BoundaryDomains.RankRing.bounded_representative, `BoundaryDomains.RankRing.unequal_scalars_full_rank, `BoundaryDomains.RankRing.algebraic_fixed, `BoundaryDomains.RankRing.rectangular_rank_limit, `BoundaryDomains.RankRing.mixed_coordinate, `BoundaryDomains.RankRing.scalar_nonextension, `BoundaryDomains.RankRing.separable_obstruction, `BoundaryDomains.Tracial.normal_trace_criterion, `BoundaryDomains.Tracial.predual_separation, `BoundaryDomains.Tracial.predual_two, `BoundaryDomains.Tracial.TracePairing.ball_iff, `BoundaryDomains.Tracial.TracePairing.formula],
    "The equivalences are proved independently of the counterexample. Matrix representatives of a trace-preserving embedding may use any index set. A generated factor with separable operator ball in the trace metric gives the separable case. The fixed source from Section 20.1 and the first-volume obstruction refute all five assertions. Following II 20.3, the corner keeps at least half the order at every coordinate. One choice of conjugation fixes every complex algebraic scalar in rank. The same rank representation descends through bounded lifts to a complex-linear, trace-preserving matrix embedding. One finite unitary assignment approximates arbitrary complex moments and the support traces of algebraic rectangular polynomials. The predual criterion gives the exact trace norm and both estimates on the unit ball under a faithful normal tracial state."⟩,
  ⟨"II 20.4", 41, "lemma", .proved, [],
    [`BoundaryDomains.RankRing.interval_gate, `BoundaryDomains.RankRing.lower_comparison, `BoundaryDomains.RankRing.upper_comparison, `BoundaryDomains.RankRing.interval_in_factor, `BoundaryDomains.RankRing.rational_support_pin],
    [`BoundaryDomains.RankRing.pin_source, `BoundaryDomains.RankRing.rectangular_cost, `BoundaryDomains.RankRing.residual_distance],
    "The spectral projection is characterized by the one-eigenspace of S. The two opposite comparisons charge the respective entry-rank sums divided by k times the physical order. Both include the normalized rank of the skew defect without division by k. The trace interval has witnesses in the source exactly on the stated range. The rectangular support test counts the residuals of the two support identities and of the comparison equations separately."⟩,
  ⟨"II 20.5", 41, "proposition", .proved, [],
    [`BoundaryDomains.RankRing.finite_obstruction, `BoundaryDomains.RankRing.price_bound, `BoundaryDomains.RankRing.reserved_lift, `BoundaryDomains.RankRing.gate_model, `BoundaryDomains.Moment.factor_source_test, `BoundaryDomains.Moment.factor_mixed_test, `BoundaryDomains.Moment.factor_joint_test, `BoundaryDomains.Moment.factor_complex_test, `BoundaryDomains.Moment.joint_rank_sample, `BoundaryDomains.RankRing.oriented_obstruction],
    [`BoundaryDomains.RankRing.slot_witness, `BoundaryDomains.Moment.mixed_test, `BoundaryDomains.Moment.source_test, `BoundaryDomains.Moment.rational_center, `BoundaryDomains.Moment.source_witness, `BoundaryDomains.Moment.finite_trace_test, `BoundaryDomains.Moment.trace_diagnostic, `BoundaryDomains.Moment.imaginary_test, `BoundaryDomains.Moment.sign_corner, `BoundaryDomains.Moment.approximate_center, `BoundaryDomains.Moment.factor_component_test, `BoundaryDomains.Moment.quotient_joint_corner, `BoundaryDomains.Moment.factor_imaginary_test, `BoundaryDomains.Moment.exact_center, `BoundaryDomains.Moment.imaginary_rank_rows, `BoundaryDomains.Moment.factor_center, `BoundaryDomains.Tracial.FiniteFactor.mean_witness, `BoundaryDomains.Moment.ring_test],
    "The list uses the prescribed integer quotas, denominator and graph. Any feasible source projections satisfying the trace lower bounds suffice. The finite price estimate first gives coefficient one and hence the required coefficient 1 + maximum degree. The lifted tuple gives a Hilbert–Schmidt model. A single imaginary unit serves every moment and every new witness. Restricting to one sign leaves at least half the order. Repair costs at most six times the largest relative centrality or square error per variable occurrence. The subsequent trace test works in any II₁ factor. A cyclic average of a refined spectral chain gives the two extra unitaries. The same polynomial controls the error in each finite dimension."⟩,
  ⟨"II 21.1", 44, "lemma", .proved, [],
    [`BoundaryDomains.Free.matrix_repair, `BoundaryDomains.Free.factor_repair, `BoundaryDomains.Free.Layout.Valid.repair, `BoundaryDomains.Free.factor_model],
    [`BoundaryDomains.Free.radial, `BoundaryDomains.Free.triangle, `BoundaryDomains.Free.four_paths, `BoundaryDomains.Free.Frame.Valid.read, `BoundaryDomains.Free.Frame.write],
    "The integer 107 + (2N + 1) times the recursive repair cost depends only on the axis count and the finite layout depth. The rooted tests include either reader orientation, triangles and four-coordinate copies. In matrix orders Nd and in a finite factor, the bound applies to each exposed projection. The tracial comparison and support cuts are proved internally."⟩,
  ⟨"II 21.2", 45, "corollary", .proved, [],
    [`BoundaryDomains.Free.terminal_formula, `BoundaryDomains.Free.terminal_order, `BoundaryDomains.Free.terminal_limit, `BoundaryDomains.Free.product_maximum, `BoundaryDomains.Common.kernel_graph, `BoundaryDomains.Common.common_kernel_graph, `BoundaryDomains.Common.Wiring.joint_subspaces, `BoundaryDomains.Common.wiring_exists],
    [`BoundaryDomains.Free.Terminals.ideal_value, `BoundaryDomains.Common.terminal_range, `BoundaryDomains.Common.project_from_terminal_range, `BoundaryDomains.Common.terminal_from_project_range, `BoundaryDomains.Common.Wiring.terminal_ranges, `BoundaryDomains.Common.Wiring.write, `BoundaryDomains.Common.Columns.contacts, `BoundaryDomains.Common.Columns.lift_length, `BoundaryDomains.Common.root_payment, `BoundaryDomains.Free.Scale.corner_meet, `BoundaryDomains.Free.Scale.occurrence_charge, `BoundaryDomains.Free.Scale.identical_charge, `BoundaryDomains.Free.test_on_pieces],
    "The copy count exceeds the layout cost times the sum of terminal weights multiplied by their exposed neighbor counts. One graph attains the terminal maximum at every positive order Nd and in the tracial limit. The comparison and support cuts used for the tracial repair are internal. The common-kernel application keeps all the tested equations on one terminal range."⟩,
  ⟨"II 21.3", 46, "proposition", .proved, [],
    [`BoundaryDomains.Orbit.finite_witness],
    [`BoundaryDomains.KernelDecision.unit_test, `BoundaryDomains.KernelDecision.matrix_test, `BoundaryDomains.KernelDecision.kernel_reduction, `BoundaryDomains.KernelDecision.padded_get, `BoundaryDomains.KernelDecision.rational_inputs, `BoundaryDomains.KernelDecision.span_kills, `BoundaryDomains.KernelDecision.reducing_kernel, `BoundaryDomains.KernelDecision.image_span, `BoundaryDomains.KernelDecision.two_sided_kernel, `BoundaryDomains.KernelDecision.diagonal_line, `BoundaryDomains.KernelDecision.sample_kernel],
    "The span of the orbit through the allowed word length contains the nonzero kernel vector. Completing the partial actions on this span preserves all the tested words and gives dimension at most the sum of the powers of twice the number of letters, including length zero. The two-dimensional example and the two-sided ideal criterion account for the distinction between a common kernel and a reducing subspace. The decision algorithm following the proposition is indexed separately since it invokes real decision."⟩,
  ⟨"II 22.1", 46, "theorem", .proved, [],
    [`BoundaryDomains.Minimum.minimum_graph, `BoundaryDomains.Minimum.meet_order, `BoundaryDomains.Minimum.meet_limit, `BoundaryDomains.Minimum.same_writer],
    [`BoundaryDomains.Minimum.matched_slots, `BoundaryDomains.Minimum.collapse_table, `BoundaryDomains.CodeGraph.Diagram.lower_spec, `BoundaryDomains.CodeGraph.Input.unchanged_window, `BoundaryDomains.CodeGraph.ordered_write, `BoundaryDomains.CodeGraph.pairedRows_eq, `BoundaryDomains.Simultaneous.fee_cut, `BoundaryDomains.Simultaneous.trim_tests, `BoundaryDomains.Simultaneous.double_rank, `BoundaryDomains.Simultaneous.fixed_corner, `BoundaryDomains.Simultaneous.sandwich_fee, `BoundaryDomains.Simultaneous.lifted_value, `BoundaryDomains.Simultaneous.coupled_cost, `BoundaryDomains.Simultaneous.reflection, `BoundaryDomains.Simultaneous.write_tests, `BoundaryDomains.Simultaneous.read_tests, `BoundaryDomains.Simultaneous.optimum_tests, `BoundaryDomains.Simultaneous.matrix_eval, `BoundaryDomains.Simultaneous.matrix_min, `BoundaryDomains.Simultaneous.order_value, `BoundaryDomains.Simultaneous.product_costs, `BoundaryDomains.Simultaneous.limiting_value, `BoundaryDomains.Simultaneous.simultaneous_graph, `BoundaryDomains.Minimum.rent_cases, `BoundaryDomains.Minimum.rent_bound, `BoundaryDomains.Minimum.price_slots],
    "The numbered minimum graph has multiplier eleven and a computed nonnegative integer shift. It realizes the two strict order optima by their minimum, the two endpoint minima and the positive-window lower bound at the unchanged window. The printed compiler reserves cancelling constants before shortening. The preceding construction also realizes arbitrary simultaneous compressed tests, with repeated labels and loops permitted. The same graph realizes both the finite optimum and the trace maximum for every free ultrafilter."⟩,
  ⟨"II 22.2", 47, "lemma", .proved, [],
    [`BoundaryDomains.Column.universal],
    [],
    "For every positive b the column uses 2b minus 1 letters. The first identity makes each evaluation an isometry. The reverse direction realizes every prescribed isometry in the same complex order, including the one-block case."⟩,
  ⟨"II 22.3", 49, "corollary", .proved, [],
    [`BoundaryDomains.Minimum.truncate_graph, `BoundaryDomains.Minimum.minimum_graph, `BoundaryDomains.Clip.rational_shift, `BoundaryDomains.CodeGraph.Diagram.truncated_spec],
    [`BoundaryDomains.CodeGraph.constant_spec, `BoundaryDomains.CodeGraph.ones_value],
    "The truncation algorithm takes a numbered graph and a nonnegative rational t. Dividing a list of constant unit tests realizes numerator minus t in both costs. Adding isolated vertices gives the constant graph, and the minimum printer gives the two truncated endpoints with the returned integer shift."⟩,
  ⟨"II 23.1", 49, "proposition", .proved, [],
    [`BoundaryDomains.Phase.composite_phase, `BoundaryDomains.Phase.period_rate, `BoundaryDomains.Phase.unit_rate, `BoundaryDomains.Phase.three_phase_budgets, `BoundaryDomains.Phase.phase_budget_examples, `BoundaryDomains.Phase.calibrated_graphs, `BoundaryDomains.Phase.calibrated_optimum, `BoundaryDomains.Phase.calibrated_join],
    [`BoundaryDomains.Phase.first_phase_budget, `BoundaryDomains.Phase.unit_phase_budget, `BoundaryDomains.Phase.join_phase_budget, `BoundaryDomains.Phase.rate_equivalent, `BoundaryDomains.Phase.witness_interval, `BoundaryDomains.Phase.least_order_escape, `BoundaryDomains.Phase.minimum_rate, `BoundaryDomains.Phase.calibrated_rows, `BoundaryDomains.Phase.calibrated_edge, `BoundaryDomains.Phase.calibrated_score, `BoundaryDomains.Phase.exact_word_edge, `BoundaryDomains.Phase.split_word_edge, `BoundaryDomains.Phase.shifted_word_bound, `BoundaryDomains.Phase.theta_half, `BoundaryDomains.Phase.theta_double, `BoundaryDomains.Phase.count_four, `BoundaryDomains.Phase.erase_characteristic, `BoundaryDomains.Phase.prime_period_bound, `BoundaryDomains.Phase.single_budget, `BoundaryDomains.Phase.cutoff_product, `BoundaryDomains.Phase.first_power, `BoundaryDomains.Phase.higher_powers, `BoundaryDomains.Phase.sharp_theta],
    "The order is the product of the prescribed line-representation orders. All group and word equations hold before the quartic is evaluated. The estimate 10 times pi divided by the product and the logarithmic rate use this same construction. For the two floor graphs the edge widths are 30 and 8. Both graphs and the join share the inverse budget scale. The single cutoff argument gives the factor 24 in the logarithmic estimate. The proof for all large orders later in the paper uses a larger common budget."⟩,
  ⟨"II 23.2", 51, "theorem", .proved, [],
    [`BoundaryDomains.Plateau.slope_at_plateau, `BoundaryDomains.Plateau.secant, `BoundaryDomains.Plateau.graph_slope, `BoundaryDomains.Plateau.phase_graph_slopes, `BoundaryDomains.Plateau.plateau_intercept],
    [`BoundaryDomains.Plateau.overlap_hs, `BoundaryDomains.Plateau.orientation_count, `BoundaryDomains.Plateau.orientation_spectrum, `BoundaryDomains.Plateau.first_orders_slope, `BoundaryDomains.Plateau.block_count, `BoundaryDomains.Plateau.rounded_slope, `BoundaryDomains.Plateau.zero_expense_value, `BoundaryDomains.Plateau.full_expense_value, `BoundaryDomains.Plateau.right_limit, `BoundaryDomains.Plateau.finite_right_slope_iff],
    "Each unordered edge contributes exactly once. Its trace overlap equals the normalized squared Hilbert–Schmidt norm of the product. Both charges have the stated slope bounds and strict improvement. The right limit is q, while the value at zero is the strict endpoint. The slope measures a right derivative at zero exactly when these values coincide. For the two floor graphs and their join, near-optimal scores within gamma times the window retain the logarithmic order estimate for each fixed positive gamma. Rounding the number of blocks down loses at most a constant times the square of the window. The alternative reciprocal allocation also proves the dimension estimate for either cost."⟩,
  ⟨"II 24.1", 52, "lemma", .proved, [],
    [`BoundaryDomains.Phase.grass_tables, `BoundaryDomains.Phase.period_representation, `BoundaryDomains.Phase.space_size, `BoundaryDomains.Phase.planes_upper],
    [],
    "For each of the four allowed subspace dimensions every m-th root of unity can be realized simultaneously in the three tables. The counted space is the Grassmannian of that dimension over a field of the prescribed size, with the upper bound q raised to 36m."⟩,
  ⟨"II 24.2", 52, "lemma", .proved, [],
    [`BoundaryDomains.Phase.prime_avoidance, `BoundaryDomains.Phase.adjusted_test, `BoundaryDomains.Phase.exceptional_unique],
    [`BoundaryDomains.Phase.reduced_successor, `BoundaryDomains.Phase.gaussian_step, `BoundaryDomains.Phase.gaussian_top, `BoundaryDomains.Phase.gaussian_poly_monic, `BoundaryDomains.Phase.gaussian_poly_zero, `BoundaryDomains.Phase.gaussian_coefficient, `BoundaryDomains.Phase.gaussian_block, `BoundaryDomains.Phase.gaussian_blocks, `BoundaryDomains.Phase.period_coefficient, `BoundaryDomains.Phase.gaussian_nonvanishing, `BoundaryDomains.Phase.plane_nonvanishing],
    "For each fixed prime divisor the exceptional set has cardinality at most two. Every other admissible prime m admits one of the four permitted subspace dimensions whose order avoids that divisor. The nonvanishing equivalence holds for every multiple of the multiplicative order in range. The proof compares coefficients of a product over the finite field and the binomial expansion by whole periods."⟩,
  ⟨"II 24.3", 53, "proposition", .proved, [],
    [`BoundaryDomains.Phase.all_unit_orders, `BoundaryDomains.Phase.coprime_orders, `BoundaryDomains.Phase.bounded_conductor, `BoundaryDomains.Phase.budget_square_rate, `BoundaryDomains.Phase.dyadic_tail],
    [`BoundaryDomains.Phase.omit_log, `BoundaryDomains.Phase.omitted_pool, `BoundaryDomains.Phase.drop_two, `BoundaryDomains.Phase.common_product, `BoundaryDomains.Phase.dyadic_room, `BoundaryDomains.Phase.budget_mono, `BoundaryDomains.Phase.square_log_bound, `BoundaryDomains.Program.limited_on, `BoundaryDomains.Program.arithmetic_free, `BoundaryDomains.Joint.limiting_orders, `BoundaryDomains.Joint.arithmetic_orders],
    "The bounded conductor argument gives one threshold R at each sufficiently small t and the logarithmic bound on R itself. Every integer order above R admits a feasible complex tuple with each residual norm at most t. The dyadic choice has L at most 32 log(1/t), loses at most log(6p) plus twice log L after deleting two more primes, and gives every order from the square of the stated budget onward."⟩,
  ⟨"II 25.1", 54, "theorem", .proved, [],
    [`BoundaryDomains.Coupled.allowed_orders, `BoundaryDomains.Coupled.full_divides, `BoundaryDomains.Coupled.sufficient_order, `BoundaryDomains.Pauli.exact_signs],
    [`BoundaryDomains.Coupled.corner_distance],
    "For positive r and d the hypothesis is exactly r squared times z at most 10^(-6), including equality. The graph and quota are those from Section 12. The cap and the equivalence with divisibility by 4^r hold for each field. A single corrected family realizes both the exact sign relations and the stated distance bound in the original order."⟩,
  ⟨"II 26.1", 55, "lemma", .proved, [],
    [`BoundaryDomains.Clock.Curve.moving_comparison, `BoundaryDomains.Clock.Curve.index_barrier, `BoundaryDomains.Clock.Curve.compression_bound, `BoundaryDomains.Clock.Curve.fast_increment, `BoundaryDomains.Clock.Curve.fast_increasing],
    [`BoundaryDomains.Clock.Curve.sorted_pairs, `BoundaryDomains.Clock.Curve.ratio_growth],
    "The fast comparison is strictly increasing and 1-Lipschitz. Its increments are at least three quarters of the input increment. Both ordered inequalities hold on the same spectra as the basic comparison, without any commutation assumption. For positive x the comparison factor is (y/x)^(1−δ). A minimum of the tilted eigenvalue gives a barrier argument even at a collision."⟩,
  ⟨"II 26.2", 56, "lemma", .proved, [],
    [`BoundaryDomains.Clock.Curve.accumulated_advance, `BoundaryDomains.Clock.Curve.lead_bounds, `BoundaryDomains.Clock.Curve.potential_drop],
    [`BoundaryDomains.Clock.Curve.first_orbit_sum, `BoundaryDomains.Clock.Curve.second_orbit_sum, `BoundaryDomains.Clock.Curve.orbit_series],
    "The iterate starts at one. For every natural index, including zero, the accumulated comparison loses at most four fifths of the corresponding step size. Both series converge with the displayed upper bounds. The proof sums differences of the same piecewise rational and affine function used in the paper."⟩,
  ⟨"II 26.3", 57, "proposition", .proved, [],
    [`BoundaryDomains.Clock.Curve.valuation_obstruction, `BoundaryDomains.Clock.Curve.meet_depth, `BoundaryDomains.Clock.Curve.branches],
    [],
    "The valuation is the exponent of two in the physical clock order. The block error estimate has numerator equal to the step at that index and denominator exactly ten times one plus the index."⟩,
  ⟨"II 26.4", 57, "proposition", .proved, [],
    [`BoundaryDomains.Clock.Curve.clock_interpolation, `BoundaryDomains.Clock.Curve.parent_error, `BoundaryDomains.Clock.Curve.interpolate_step],
    [],
    "A feasible complex assignment exists at each order. The same allowance bounds the matrix block error and every residual of the seven-unitary list by the maximum of the logarithmic and valuation terms."⟩,
  ⟨"II 26.5", 58, "theorem", .relative, [`BoundaryDomains.Factor.SiegelFourSquares],
    [`BoundaryDomains.Joint.joint_realization, `BoundaryDomains.Joint.fixed_threshold, `BoundaryDomains.Joint.profile_law, `BoundaryDomains.Compiler.order_divides, `BoundaryDomains.Isolator.effective_joint],
    [`BoundaryDomains.Joint.clock_window_lower, `BoundaryDomains.Joint.dense_upper, `BoundaryDomains.Isolator.interior_of_algebraic, `BoundaryDomains.Joint.diagram_orders, `BoundaryDomains.Joint.dyadic_orders, `BoundaryDomains.Joint.sparse_orders, `BoundaryDomains.Joint.odd_orders],
    "The output graph of the algebraic-input algorithm satisfies the lower and upper profile bounds for every positive physical order in all four fields. The upper window has an actual table at that exact order. The two-adic least-period law holds simultaneously. The graph uses Siegel through its strict compiler. At physical order 11d the two explicit sequences use j at least 1 and j at least 8. Every positive odd d has the fixed lower obstruction."⟩,
  ⟨"II 27.1", 59, "theorem", .relative, [`BoundaryDomains.Factor.SiegelFourSquares],
    [`BoundaryDomains.Rates.two_rates, `BoundaryDomains.Rates.clock_floor, `BoundaryDomains.Rates.clock_ceiling, `BoundaryDomains.CodeGraph.rate_outputs, `BoundaryDomains.CodeGraph.rateGraph_law],
    [`BoundaryDomains.Rates.joint_law, `BoundaryDomains.Rates.ladder_price, `BoundaryDomains.Rates.root_example, `BoundaryDomains.Rates.power_at_root, `BoundaryDomains.Rates.log_at_root, `BoundaryDomains.Rates.signal_linear, `BoundaryDomains.Rates.signal_geometric, `BoundaryDomains.Rates.signal_power],
    "The rational exponent and girth determine two numbered cubic graphs and their integer quotas. The laws include strict nonattainment, reciprocal bounds at zero, full-target costs for zero slack and the two-sided minimum bounds at every positive slack up to one. The compilation uses Siegel. At exponent one the square-root slack favors strict approximation for the first graph and a full table for the second. The power sum includes the initial position. For multiplier one the geometric sum is the number of steps. The other case gives the full exceptional-coordinate exponent."⟩,
  ⟨"II 28.1", 61, "theorem", .relative, [`BoundaryDomains.Effective.MIPHalting, `BoundaryDomains.Factor.SiegelFourSquares],
    [`BoundaryDomains.Discount.complementary_gaps, `BoundaryDomains.Discount.halting_degree, `BoundaryDomains.Discount.price_selection, `BoundaryDomains.Joint.complementary_program, `BoundaryDomains.CodeGraph.Input.pair_values],
    [`BoundaryDomains.Controller.halting_contests, `BoundaryDomains.Controller.contest_decides, `BoundaryDomains.Controller.expanded_sound, `BoundaryDomains.Controller.expanded_perfect, `BoundaryDomains.Joint.complementary_branch, `BoundaryDomains.Joint.limiting_layer, `BoundaryDomains.Joint.quartic_layer, `BoundaryDomains.Joint.field_join_score, `BoundaryDomains.Joint.field_restriction, `BoundaryDomains.CodeGraph.pair_algorithm, `BoundaryDomains.CodeGraph.branch_value, `BoundaryDomains.Digit.weighted_reading, `BoundaryDomains.Controller.correction_identity, `BoundaryDomains.Controller.contest_conditions, `BoundaryDomains.Controller.Supplies.prefix_multiples, `BoundaryDomains.Controller.Law.left_mix, `BoundaryDomains.Controller.Law.right_mix, `BoundaryDomains.Controller.Law.tail_commute, `BoundaryDomains.Controller.Law.head_mul, `BoundaryDomains.Controller.Law.tail_mul, `BoundaryDomains.Controller.Law.read_test, `BoundaryDomains.Controller.repair_subring, `BoundaryDomains.Controller.Law.scan_comm, `BoundaryDomains.Controller.Law.scan_size, `BoundaryDomains.Controller.Law.deficit],
    "The halting and arbitrary c.e. cases both recover the degree of u and of 4 − u. Over the rationals the same shift is attained at every positive order. With the halting-game input and Siegel’s theorem, one fixed template now computes the cubic graph and its shift from the enumerator and the requested girth. One printer realizes the game schedule and the support and rank bounds without an outcome oracle."⟩,
  ⟨"II 28.2", 62, "lemma", .proved, [],
    [`BoundaryDomains.Payment.reward, `BoundaryDomains.Payment.hard_bound, `BoundaryDomains.Payment.perfect_orders, `BoundaryDomains.Payment.hard_payment, `BoundaryDomains.Controller.machine_rewards],
    [`BoundaryDomains.Controller.expanded_sound, `BoundaryDomains.Controller.expanded_perfect, `BoundaryDomains.Controller.partial_corner_bound, `BoundaryDomains.Controller.expanded_once, `BoundaryDomains.Controller.expanded_disjoint, `BoundaryDomains.Counter.date_eq, `BoundaryDomains.Counter.date_width, `BoundaryDomains.Counter.date_bounds, `BoundaryDomains.Counter.date_separation, `BoundaryDomains.Counter.Stream.typed],
    "The bound uses the unnormalized ranks of the three registers and pays twice the total defect. Positive orders and their multiples are actual witnesses. The disjoint question lists prevent counting a rejecting pair in both directions. The combined theorem derives the contest alternatives from soundness and perfect consistency."⟩,
  ⟨"II 30.1", 67, "lemma", .proved, [],
    [`BoundaryDomains.Rounding.five_effects],
    [],
    "Unitary rotation of the five diagonal effects preserves the sum and all ranks. The lower trace bound and the constructed upper bound agree at 2d plus the natural ceiling of the nonnegative real trace."⟩,
  ⟨"II 31.1", 69, "theorem", .relative, [`BoundaryDomains.Effective.MIPHalting, `BoundaryDomains.Factor.SiegelFourSquares],
    [`BoundaryDomains.CodeGraph.degree_algorithm, `BoundaryDomains.Discount.independent_degrees, `BoundaryDomains.Joint.independent_programs, `BoundaryDomains.Joint.two_cost_layers, `BoundaryDomains.CodeGraph.all_inputs],
    [`BoundaryDomains.Discount.price_selection, `BoundaryDomains.Discount.Tracks.liouville, `BoundaryDomains.Controller.halting_contests, `BoundaryDomains.Controller.contestData, `BoundaryDomains.Joint.arithmetic_layer, `BoundaryDomains.Joint.limiting_layer, `BoundaryDomains.Joint.CostLayer.interval, `BoundaryDomains.Compiler.SharpCode.budget_eq, `BoundaryDomains.Compiler.SharpCode.order_eq, `BoundaryDomains.Compiler.SharpCode.output_iso, `BoundaryDomains.Compiler.SharpCode.output_scores, `BoundaryDomains.Compiler.SharpCode.output_optimum, `BoundaryDomains.CodeGraph.Diagram.layers_spec, `BoundaryDomains.CodeGraph.Diagram.layer_bounds, `BoundaryDomains.CodeGraph.triple_transfer, `BoundaryDomains.CodeGraph.fixedRows_eq, `BoundaryDomains.CodeGraph.Input.limiting_compiled, `BoundaryDomains.CodeGraph.Input.arithmetic_layer, `BoundaryDomains.CodeGraph.Input.limiting_layer, `BoundaryDomains.CodeGraph.assemble_spec, `BoundaryDomains.Discount.contest_indices, `BoundaryDomains.Discount.listed_iff, `BoundaryDomains.Clock.clock_parameters, `BoundaryDomains.CodeGraph.Input.build_spec, `BoundaryDomains.Counter.word_template, `BoundaryDomains.Controller.contest_conditions, `BoundaryDomains.Controller.Supplies.prefix_multiples],
    "A single template is fixed before either enumerator index, the rational exponent and the girth. The output includes the shift. Each Price packages the upper cut, Liouville approximation and both oracle reductions. One interval and two constants work for the four fields, with strict loss at least 1/d. Inputs are the halting games and Siegel’s theorem. The separate consequence about near-optimal orders uses real decision to maximize the strict score under a finite cap. Every computable order bound fails at arbitrarily large precisions when the second set is noncomputable."⟩,
  ⟨"II 31.2", 69, "lemma", .proved, [],
    [`BoundaryDomains.Payment.rational_reward, `BoundaryDomains.Payment.rational_payment, `BoundaryDomains.Payment.soft_register_bound, `BoundaryDomains.Payment.rational_answers, `BoundaryDomains.Controller.machine_rewards],
    [`BoundaryDomains.Payment.certified, `BoundaryDomains.Controller.expanded_sound, `BoundaryDomains.Controller.expanded_perfect],
    "The certificate slots use L in both the complex upper estimate and the rational attainment statement. The true witness uses all multiples of 8dL after approximating the answer projections and certifying the cross terms. The factor four multiplies the total failed rank."⟩,
  ⟨"II 31.3", 70, "proposition", .relative, [`BoundaryDomains.Effective.MIPHalting, `BoundaryDomains.Factor.SiegelFourSquares],
    [`BoundaryDomains.Discount.price_selection, `BoundaryDomains.Discount.paid_list, `BoundaryDomains.Discount.prescribed, `BoundaryDomains.Discount.Tracks.interlaced, `BoundaryDomains.Discount.Tracks.liouville, `BoundaryDomains.Controller.common_cost, `BoundaryDomains.Controller.halting_contests, `BoundaryDomains.Discount.paid_schedule],
    [`BoundaryDomains.Discount.price_pattern, `BoundaryDomains.Discount.payment_tracks, `BoundaryDomains.Discount.Tracks.upper, `BoundaryDomains.Counter.contest_printer, `BoundaryDomains.CodeGraph.all_inputs, `BoundaryDomains.CodeGraph.common_input, `BoundaryDomains.Discount.listed_iff, `BoundaryDomains.Discount.contest_indices, `BoundaryDomains.Saturation.Arena.partial_loss, `BoundaryDomains.Saturation.Arena.perfect_rows, `BoundaryDomains.Effective.separate.zero, `BoundaryDomains.Controller.GamePrint.supply, `BoundaryDomains.Controller.GamePrint.finite, `BoundaryDomains.Controller.repair_matrix, `BoundaryDomains.Controller.repair_subring, `BoundaryDomains.Discount.Tracks.prefix_approximation, `BoundaryDomains.Discount.cost_formula, `BoundaryDomains.Discount.game_weights],
    "The interlaced bit series has the prescribed coefficients, sparse dates and known slot lengths. The game printer supplies genuine finite tables, and its finite lower estimate verifies Reads. Unitary repair over the original coefficient field follows by matching Gram matrices. The only external inputs are the halting games and Siegel’s theorem."⟩,
  ⟨"II 32.1", 71, "theorem", .relative, [`BoundaryDomains.Factor.SiegelFourSquares],
    [`BoundaryDomains.CodeGraph.series_algorithm, `BoundaryDomains.Controller.universal_series, `BoundaryDomains.Controller.one_graph, `BoundaryDomains.Controller.weight_tail, `BoundaryDomains.CodeGraph.series_spec],
    [`BoundaryDomains.Counter.graph_printer, `BoundaryDomains.Counter.word_printer, `BoundaryDomains.Counter.Typed.computable, `BoundaryDomains.Controller.graph_exact, `BoundaryDomains.Controller.graph_limit, `BoundaryDomains.Effective.positiveList_run, `BoundaryDomains.Effective.positiveList_size, `BoundaryDomains.Effective.positiveList_complete, `BoundaryDomains.Compiler.SharpCode.budget_eq, `BoundaryDomains.Compiler.SharpCode.output_optimum, `BoundaryDomains.Counter.printed_forever, `BoundaryDomains.Counter.timestamp_eq, `BoundaryDomains.Counter.timestamp_run, `BoundaryDomains.Counter.nextDate_spec, `BoundaryDomains.Effective.weighted_gaps, `BoundaryDomains.Effective.payment_difference, `BoundaryDomains.Effective.weighted_v_zero, `BoundaryDomains.Effective.weighted_u_zero, `BoundaryDomains.CodeGraph.printer_readings, `BoundaryDomains.Counter.graph_code, `BoundaryDomains.Counter.graph_interpreter, `BoundaryDomains.CodeGraph.Input.cubic_values, `BoundaryDomains.CodeGraph.Input.build_spec, `BoundaryDomains.Counter.graph_execution, `BoundaryDomains.Controller.OneSeries.after_date, `BoundaryDomains.Controller.GraphPrint.finite, `BoundaryDomains.Controller.GraphPrint.product, `BoundaryDomains.Controller.GraphPrint.strict_supply, `BoundaryDomains.Controller.GraphPrint.soft_supply, `BoundaryDomains.Controller.repair_subring, `BoundaryDomains.Controller.repairs_top, `BoundaryDomains.Controller.graph_conditions, `BoundaryDomains.Controller.Supplies.prefix_multiples],
    "A fixed interpreter maps any total nonempty graph sequence to one cubic output, including the integer shift, rational discount and computable dates. Finite and product lower bounds and the two supply lemmas discharge the controller hypotheses. All three values use the same timestamps. Siegel’s theorem supplies the field conversion. The printer is fixed before the field, matrix order and tracial model. Every finite prefix has a common order that works at all its positive multiples."⟩,
  ⟨"II 32.2", 72, "lemma", .proved, [],
    [`BoundaryDomains.Payment.raw_payment, `BoundaryDomains.Payment.support_payment, `BoundaryDomains.Payment.product_corner, `BoundaryDomains.Payment.soft_corner, `BoundaryDomains.Payment.amplified_payment, `BoundaryDomains.Payment.amplified_soft],
    [`BoundaryDomains.Tracial.Blocks.image_map, `BoundaryDomains.Tracial.Blocks.same_blocks, `BoundaryDomains.Tracial.Blocks.trace_blocks, `BoundaryDomains.Tracial.Blocks.lift_blocks],
    "The strict estimate uses unnormalized ranks and the corner identity H. Right support traces give the same estimate in the fixed product and in every finite matrix amplification with normalized trace. The coefficient is N + 1. Projection comparison and normal cuts are proved internally."⟩,
  ⟨"II 32.3", 74, "corollary", .relative, [`BoundaryDomains.RealInput.Ordinary, `BoundaryDomains.Effective.MIPHalting, `BoundaryDomains.Factor.SiegelFourSquares],
    [`BoundaryDomains.Discount.evaluation_graph, `BoundaryDomains.Effective.series_evaluation, `BoundaryDomains.Effective.series_strict, `BoundaryDomains.Effective.series_soft, `BoundaryDomains.Effective.series_total],
    [`BoundaryDomains.Effective.read_one, `BoundaryDomains.Effective.total_mass, `BoundaryDomains.Effective.measures_jump, `BoundaryDomains.Effective.positiveList_complete, `BoundaryDomains.Effective.from_left, `BoundaryDomains.Effective.from_right, `BoundaryDomains.Effective.uniform_graphs, `BoundaryDomains.Effective.locate_graph, `BoundaryDomains.Effective.series_unused, `BoundaryDomains.Effective.read_weighted],
    "For any computable covering enumeration and a given series, the lower and upper approximations prove the two equivalences for every oracle. They use ordinary real decision and the halting games. Constructing the cubic graph also uses Siegel. No compression theorem enters this corollary."⟩,
  ⟨"II 32.4", 74, "corollary", .relative, [`BoundaryDomains.RealInput.Ordinary, `BoundaryDomains.Effective.MNYCompression, `BoundaryDomains.Factor.SiegelFourSquares],
    [`BoundaryDomains.Discount.criteria_graph, `BoundaryDomains.Effective.series_collapse, `BoundaryDomains.Effective.series_soft, `BoundaryDomains.Effective.exact_criteria],
    [`BoundaryDomains.Effective.soft_jump_levels, `BoundaryDomains.Effective.post_two, `BoundaryDomains.Effective.UnitGraph.upper_cut_tests, `BoundaryDomains.Effective.low_equality, `BoundaryDomains.Effective.low_perfect],
    "The upper comparison reduces to both tests on one graph at one integer target. A negative threshold gives a positive gap. Real decision supplies the upper levels and compression gives hardness. Constructing the cubic graph also uses Siegel. The equivalences alone do not require the halting games."⟩
]

def volumeIII : Array Correspondence := #[
  ⟨"III 2.1", 4, "theorem", .proved, [],
    [`BoundaryDomains.Bounds.Worst.real_gram, `BoundaryDomains.Bounds.Worst.complex_gram, `BoundaryDomains.Bounds.Worst.metric],
    [`BoundaryDomains.Bounds.Worst.largest_cluster, `BoundaryDomains.Bounds.Worst.min_scale, `BoundaryDomains.Bounds.Worst.fresh_radius, `BoundaryDomains.Bounds.Worst.same_radius, `BoundaryDomains.Bounds.Worst.labels_iff, `BoundaryDomains.Bounds.Worst.component_test, `BoundaryDomains.Bounds.Worst.Test.component_subset, `BoundaryDomains.Bounds.Worst.gram_window, `BoundaryDomains.Bounds.Worst.metric_window, `BoundaryDomains.Bounds.Worst.aspect_iff, `BoundaryDomains.Bounds.Worst.point_distance, `BoundaryDomains.Bounds.Reduction.full_gram, `BoundaryDomains.Bounds.Reduction.full_gram_blocks, `BoundaryDomains.Bounds.Reduction.full_gram_minimum, `BoundaryDomains.Bounds.Reduction.joint_completion, `BoundaryDomains.Bounds.Reduction.no_triangle_completion, `BoundaryDomains.Bounds.Worst.gram_column_bound, `BoundaryDomains.Bounds.Worst.affine_chart, `BoundaryDomains.Bounds.Worst.affine_distances, `BoundaryDomains.Bounds.Worst.metric_affine_bound, `BoundaryDomains.Bounds.Worst.gram_nonempty, `BoundaryDomains.Bounds.Worst.metric_nonempty, `BoundaryDomains.Bounds.Worst.gram_maximum, `BoundaryDomains.Bounds.Worst.metric_maximum, `BoundaryDomains.Bounds.Worst.universal_costs, `BoundaryDomains.Bounds.range_frame_iff, `BoundaryDomains.Bounds.range_overlap, `BoundaryDomains.Bounds.phase_flip, `BoundaryDomains.Bounds.lost_phase],
    "The maximum lies in the set of minima. The upper and lower constructions cover zero tolerance and small n as well as the stated degree, group-size and aspect thresholds. The metric construction uses p = 1 + ceil(1 / gamma). The padding proof also covers the radius of the original signed simplices and keeps every original pairwise distance."⟩,
  ⟨"III 3.1", 5, "theorem", .proved, [],
    [`BoundaryDomains.Bounds.common_frames, `BoundaryDomains.Bounds.radialFloor_uniform, `BoundaryDomains.Bounds.budget_window, `BoundaryDomains.Bounds.AlgFrame.algebraic_common_frames, `BoundaryDomains.Bounds.AlgFrame.algebraic_witness, `BoundaryDomains.Bounds.symmetric_frames],
    [`BoundaryDomains.Bounds.AlgFrame.algebraic_cross, `BoundaryDomains.Bounds.AlgFrame.samples_radial, `BoundaryDomains.Bounds.AlgFrame.samples_ortho, `BoundaryDomains.Bounds.AlgFrame.samples_interval, `BoundaryDomains.Bounds.AlgFrame.fixed_entry, `BoundaryDomains.Bounds.orientation_unique, `BoundaryDomains.Bounds.orientation_choice, `BoundaryDomains.Bounds.symmetric_local_frames],
    "Both directions of each test use one family of frames. The pairwise lower bound retains both the larger and the smaller budget. The uniform tolerance bound includes zero load and order zero. The remark after the error bound follows by specializing to a common index of the algebraic sequences. Algebraicity of the tested cross-block entries and the endpoints suffices, even for a degenerate interval."⟩,
  ⟨"III 3.2", 6, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.beta_mem],
    [],
    "The normalized trace pairing lies in [0,1] by positivity and the lower bounds on the two projection ranks."⟩,
  ⟨"III 3.3", 6, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.direction_orthogonal, `BoundaryDomains.Bounds.direction_cross, `BoundaryDomains.Bounds.direction_self],
    [],
    "The sums of self and cross products of tangent directions are computed over both fields. The orthogonality condition places the directions in the tangent space."⟩,
  ⟨"III 3.4", 6, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.direction_variation, `BoundaryDomains.Bounds.exact_variation, `BoundaryDomains.Bounds.move_ortho, `BoundaryDomains.Bounds.move_cross, `BoundaryDomains.Bounds.move_ortho_nonneg, `BoundaryDomains.Bounds.move_cross_nonneg],
    [`BoundaryDomains.Bounds.weight_isUnit],
    "The frame identity and the exact Gram variation hold at every nonnegative parameter. The inverse factors remain on both sides of the full cross term."⟩,
  ⟨"III 3.5", 7, "corollary", .proved, [],
    [`BoundaryDomains.Bounds.uniform_error, `BoundaryDomains.Bounds.radial_relative, `BoundaryDomains.Bounds.error_at_budget],
    [],
    "A single realization satisfies all absolute error bounds. Absolute homogeneity transfers the radial estimate to the stated relative error."⟩,
  ⟨"III 4.1", 7, "theorem", .proved, [],
    [`BoundaryDomains.Bounds.hard_group_frames, `BoundaryDomains.Bounds.group_coordinates, `BoundaryDomains.Bounds.symmetric_frames],
    [],
    "Each group factors through its column span. Within-group Grams are exact, and the two orientations of every cross-group test use a common scalar."⟩,
  ⟨"III 4.2", 8, "proposition", .proved, [],
    [`BoundaryDomains.Bounds.Worst.metric_output, `BoundaryDomains.Bounds.no_contraction, `BoundaryDomains.Bounds.radial_points, `BoundaryDomains.Bounds.group_colors, `BoundaryDomains.Bounds.withColor_energy],
    [`BoundaryDomains.Bounds.Worst.metric_window, `BoundaryDomains.Bounds.Worst.metric_budget],
    "One configuration in the stated dimension preserves all hard distances and satisfies the one-sided interval on every soft edge. The extra color coordinates offset the possible loss from radial contraction. The distance statement and the squared estimates use the same points."⟩,
  ⟨"III 5.1", 8, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.Reduction.real_support, `BoundaryDomains.Bounds.Reduction.complex_support, `BoundaryDomains.Bounds.Reduction.minimal_support, `BoundaryDomains.Bounds.Reduction.real_affine_support, `BoundaryDomains.Bounds.Reduction.complex_affine_support],
    [`BoundaryDomains.Bounds.Reduction.real_support_dimension, `BoundaryDomains.Bounds.Reduction.complex_support_dimension, `BoundaryDomains.Bounds.Reduction.top_of_singular, `BoundaryDomains.Bounds.Reduction.step_rank, `BoundaryDomains.Bounds.Reduction.chain_length, `BoundaryDomains.Bounds.Reduction.no_infinite_shifts, `BoundaryDomains.Bounds.Reduction.null_direction, `BoundaryDomains.Bounds.Reduction.real_shift_exists, `BoundaryDomains.Bounds.Reduction.complex_shift_exists, `BoundaryDomains.Bounds.Reduction.real_descent, `BoundaryDomains.Bounds.Reduction.complex_descent],
    "Affine maps on the self-adjoint subspace take values in q real coordinates. Extension of the linear part preserves every affine value under rank reduction. The real and complex counts are m(m+1) ≤ 2q and m² ≤ q."⟩,
  ⟨"III 5.2", 9, "corollary", .proved, [],
    [`BoundaryDomains.Bounds.Reduction.real_frames, `BoundaryDomains.Bounds.Reduction.complex_frames, `BoundaryDomains.Bounds.Reduction.uniform_real, `BoundaryDomains.Bounds.Reduction.uniform_complex, `BoundaryDomains.Bounds.Reduction.distances],
    [`BoundaryDomains.Bounds.Sparse.six_edge_count, `BoundaryDomains.Bounds.Sparse.six_affine_size, `BoundaryDomains.Bounds.Sparse.six_minimum, `BoundaryDomains.Bounds.Sparse.six_floor, `BoundaryDomains.Bounds.Sparse.six_count_bound],
    "The real and complex counts use the separate block widths. The uniform bounds reduce the squared ranks to n times (Delta + 2) or (Delta + 1) times r squared. Distance constraints count each edge once."⟩,
  ⟨"III 6.1", 9, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.Expanders.internal_graph, `BoundaryDomains.Bounds.Expanders.on_subset, `BoundaryDomains.Bounds.Expanders.clusters, `BoundaryDomains.Bounds.Expanders.searchEdges_spec],
    [],
    "The finite counting argument uses ten permutations and removes loops and repeated edges. Transport to arbitrary finite vertex sets and the family of deleted-index sets gives degree at most 20 and expansion at least 1/10. The finite search enumerates edge sets and checks the cut inequalities over integers."⟩,
  ⟨"III 6.2", 10, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.Expansion.poincare, `BoundaryDomains.Bounds.scalar_from_cuts, `BoundaryDomains.Bounds.scalar_graph],
    [`BoundaryDomains.Bounds.incident_card, `BoundaryDomains.Bounds.crossing_card, `BoundaryDomains.Bounds.expansion_from_cuts],
    "Incident and crossing edge counts equal the two indicator sums on an orientation of a simple graph. Finite coarea and the two parts about a median give the variance estimate with 2D/h². A single graph on any specified finite ordered vertex set realizes h = 1/10, D = 20 and C = 4000."⟩,
  ⟨"III 6.3", 10, "theorem", .proved, [],
    [`BoundaryDomains.Bounds.ClusterTests.lower, `BoundaryDomains.Bounds.projection_moment, `BoundaryDomains.Bounds.moment_graph],
    [`BoundaryDomains.Bounds.cluster_of_expansion, `BoundaryDomains.Bounds.Expanders.clusters],
    "The scalar inequality and the internal edge counts are given here. The counts imply D ≥ 0 when k ≥ 2. Only off-diagonal ports need projections. The trace bound gives coefficients 6 and 3. For the construction a degree-21 graph is chosen before any field, rank, projections or tolerances."⟩,
  ⟨"III 6.4", 11, "corollary", .proved, [],
    [`BoundaryDomains.Bounds.Sparse.gram_obstruction, `BoundaryDomains.Bounds.gram_from_cuts],
    [`BoundaryDomains.Bounds.ClusterTests.gram_lower, `BoundaryDomains.Bounds.ClusterTests.matching_overlap, `BoundaryDomains.Bounds.Sparse.edge_by_edge, `BoundaryDomains.Bounds.Sparse.full_clusters, `BoundaryDomains.Bounds.Sparse.six_ports, `BoundaryDomains.Bounds.cluster_from_cuts],
    "The rank bound uses coefficient 24 on near-identity errors. Matching blocks of norm at most b add 3b² to the error term, with b = 0 giving exact matches. The ordinary edge and cut counts suffice for any supplied internal graphs, even when the window exceeds one."⟩,
  ⟨"III 7.1", 12, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.Simplex.signed_simplex, `BoundaryDomains.Bounds.Simplex.distance_window, `BoundaryDomains.Bounds.Simplex.recovered, `BoundaryDomains.Bounds.signed_error],
    [],
    "The signed simplex uses two copies of Fin p. All squared energies are in [1,min(Phi²,2)], and the barycentric readout works in every target dimension with cross error 12 epsilon / gamma."⟩,
  ⟨"III 7.2", 12, "proposition", .proved, [],
    [`BoundaryDomains.Bounds.Sparse.metric_obstruction, `BoundaryDomains.Bounds.Sparse.metric_degree],
    [`BoundaryDomains.Bounds.Sparse.metric_witness, `BoundaryDomains.Bounds.Expanders.clusters, `BoundaryDomains.Bounds.Sparse.edgeless, `BoundaryDomains.Bounds.Worst.largest_cluster, `BoundaryDomains.Bounds.Worst.min_scale, `BoundaryDomains.Bounds.Worst.fresh_radius, `BoundaryDomains.Bounds.Worst.same_radius],
    "Only off-diagonal labels enter the test. The sparse construction has 2p k(k-1) labels, group size at most 4p and degree at most 44p-1. Its lower bound uses C = 4000 and D = 20."⟩,
  ⟨"III 8.1", 14, "theorem", .proved, [],
    [`BoundaryDomains.Bounds.Weighted.fixed_graph, `BoundaryDomains.Bounds.Weighted.graph_parameters, `BoundaryDomains.Bounds.Weighted.matching_count, `BoundaryDomains.Bounds.Weighted.matching_multiplicity, `BoundaryDomains.Bounds.Petersen.tensor_ports, `BoundaryDomains.Bounds.Petersen.clique_gap, `BoundaryDomains.Bounds.Weighted.label_certificate, `BoundaryDomains.Bounds.Weighted.certified_graph, `BoundaryDomains.Bounds.Weighted.label_degree, `BoundaryDomains.Bounds.Weighted.realized_graph, `BoundaryDomains.Bounds.Weighted.for_internal_graphs],
    [`BoundaryDomains.Bounds.weighted_certificate, `BoundaryDomains.Bounds.Weighted.weighted_degrees, `BoundaryDomains.Bounds.Petersen.standard_frames, `BoundaryDomains.Bounds.Petersen.increasing, `BoundaryDomains.Bounds.Petersen.distinct_pairs, `BoundaryDomains.Bounds.Petersen.all_pairs, `BoundaryDomains.Bounds.Weighted.weight_injective, `BoundaryDomains.Bounds.Weighted.constant_word, `BoundaryDomains.Bounds.Weighted.constant_data, `BoundaryDomains.Bounds.Weighted.constant_ports, `BoundaryDomains.Bounds.Weighted.polynomial_small, `BoundaryDomains.Bounds.Weighted.port_growth, `BoundaryDomains.Bounds.Weighted.whole_gram, `BoundaryDomains.Bounds.Weighted.whole_parameters, `BoundaryDomains.Bounds.Weighted.complete_copies, `BoundaryDomains.Bounds.Weighted.whole_moment, `BoundaryDomains.Bounds.Weighted.one_copy, `BoundaryDomains.Bounds.Weighted.negative_budget, `BoundaryDomains.Bounds.Petersen.incidence_counts, `BoundaryDomains.Bounds.Petersen.incidence_products, `BoundaryDomains.Bounds.Petersen.incidence_degrees, `BoundaryDomains.Bounds.Petersen.incidence_sums, `BoundaryDomains.Bounds.Petersen.constant_moment, `BoundaryDomains.Bounds.Petersen.three_actions, `BoundaryDomains.Bounds.Petersen.split_spaces, `BoundaryDomains.Bounds.Petersen.incidence_form, `BoundaryDomains.Bounds.Petersen.incidence_positive, `BoundaryDomains.Bounds.Weighted.internal_oriented, `BoundaryDomains.Bounds.Weighted.oriented_graph, `BoundaryDomains.Bounds.count_of_degree, `BoundaryDomains.Bounds.incident_card, `BoundaryDomains.Bounds.poincare_of_card_le_one, `BoundaryDomains.Bounds.Weighted.negative_constant, `BoundaryDomains.Bounds.Weighted.zero_edge_budget, `BoundaryDomains.Bounds.expansion_from_cuts],
    "For given internal graphs double counting gives the edge budget from D alone. Only rows with at least two active ports require a scalar estimate. The 2-by-2 example explains the signs of κ and C. The construction fixes one orientation on each row, one matching and one graph before all tolerances. This graph realizes the stated counts, all projection estimates at C = 4000 and D = 20, both dimension bounds and the zero-window equality. Each empty row retains an isolated vertex. The matrix size example, the all-ones specialization and the tensor powers of the Petersen instance have separate proofs. For any supplied internal edge sets satisfying the ordinary degree and cut inequalities, a separate theorem gives the unscaled lower bound, the original dimension and the ceiling at load 22r for the same graph."⟩,
  ⟨"III 9.1", 15, "theorem", .proved, [],
    [`BoundaryDomains.Bounds.Local.two_degrees, `BoundaryDomains.Bounds.Local.sampled_output, `BoundaryDomains.Bounds.Local.close_output, `BoundaryDomains.Bounds.Local.sharp_close_output],
    [`BoundaryDomains.Bounds.Local.center_gram, `BoundaryDomains.Bounds.Local.sharp_lifted_cross, `BoundaryDomains.Bounds.Local.sharp_height, `BoundaryDomains.Bounds.Local.equilateral],
    "The two degree bounds apply without hard adjacencies and allow aspect 1. The construction combines a sampled output with the near-isometric bound using the same feasibility predicate."⟩,
  ⟨"III 9.2", 16, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.Local.local_maps, `BoundaryDomains.Bounds.Preference.cube_point, `BoundaryDomains.Bounds.Local.simultaneous_loss],
    [`BoundaryDomains.Bounds.Local.sign_difference, `BoundaryDomains.Bounds.Local.binary_four, `BoundaryDomains.Bounds.Local.sign_information, `BoundaryDomains.Bounds.Local.sample_four, `BoundaryDomains.Bounds.Local.expected_loss],
    "The loss is the squared Frobenius distance between the two maps plus the two squared errors in length. The same maps work on every edge. Controlling both binary outcomes gives the stronger numerator 32 log Δ + 1473, which also implies the bound with numerator 48 log Δ + 2329 for every positive degree bound."⟩,
  ⟨"III 10.1", 19, "proposition", .proved, [],
    [`BoundaryDomains.Bounds.Experiment.inverse_slack, `BoundaryDomains.Bounds.Experiment.attained_inverse, `BoundaryDomains.Bounds.Experiment.inverse_closure],
    [`BoundaryDomains.Bounds.Experiment.integer_inverse, `BoundaryDomains.Bounds.Experiment.joint_caps, `BoundaryDomains.Bounds.Experiment.efficient_iff, `BoundaryDomains.Bounds.Experiment.conflicting_minima, `BoundaryDomains.Bounds.Experiment.transfer_minimum, `BoundaryDomains.Bounds.Experiment.transfer_obstruction, `BoundaryDomains.Bounds.Experiment.affine_lower, `BoundaryDomains.Bounds.Experiment.affine_reverse, `BoundaryDomains.Bounds.Experiment.inverse_counterexample, `BoundaryDomains.Bounds.Experiment.all_order_counterexample, `BoundaryDomains.Bounds.Experiment.affine_reverse_real, `BoundaryDomains.Bounds.Experiment.affine_upper_real, `BoundaryDomains.Bounds.Experiment.sharp_scales, `BoundaryDomains.Bounds.Experiment.price_scale, `BoundaryDomains.Bounds.Experiment.price_minimum],
    "The actual and closed costs use extended-real infima and suprema, including empty fibers. Positive slack gives the comparison, attainment gives equality, and the closure formula follows by taking the supremum over the slack. Example 10.2 has a separate entry in the passage index."⟩,
  ⟨"III 10.3", 21, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.padding, `BoundaryDomains.Bounds.budget_remainder],
    [`BoundaryDomains.Bounds.Patterns.downward, `BoundaryDomains.Bounds.Patterns.totals, `BoundaryDomains.Bounds.Patterns.optimum_total, `BoundaryDomains.Bounds.Patterns.frontier, `BoundaryDomains.Bounds.Patterns.rational_sandwich, `BoundaryDomains.Bounds.Patterns.rational_threshold, `BoundaryDomains.Bounds.Patterns.finite_maximum, `BoundaryDomains.Bounds.Patterns.convex_support, `BoundaryDomains.Bounds.Patterns.homogeneous_support, `BoundaryDomains.Bounds.Patterns.all_ones, `BoundaryDomains.Bounds.Patterns.window_count, `BoundaryDomains.Bounds.Patterns.strict_increases, `BoundaryDomains.Bounds.WindowPadding.rational_loss, `BoundaryDomains.Bounds.WindowPadding.exact_block, `BoundaryDomains.Bounds.WindowPadding.pair_denominators, `BoundaryDomains.Bounds.WindowPadding.deficit_formula, `BoundaryDomains.Bounds.WindowPadding.residue_values, `BoundaryDomains.Bounds.WindowPadding.full_cap],
    "Direct sums combine the two exact-order values, including zero remainder. The cap comparison uses an unused block of at most B−1 dimensions and holds even when the cap exceeds the target order."⟩,
  ⟨"III 11.1", 22, "proposition", .proved, [],
    [`BoundaryDomains.Bounds.LocalIndex.diagonal_poles, `BoundaryDomains.Bounds.LocalIndex.smith_index, `BoundaryDomains.Bounds.LocalIndex.index_support, `BoundaryDomains.Bounds.LocalIndex.index_price, `BoundaryDomains.Bounds.LocalIndex.input_iff, `BoundaryDomains.Bounds.LocalIndex.residues_onto, `BoundaryDomains.Bounds.LocalIndex.smith_changes, `BoundaryDomains.Bounds.LocalIndex.local_smith],
    [`BoundaryDomains.Bounds.LocalIndex.residues_test, `BoundaryDomains.Bounds.Patterns.uniform_isolation, `BoundaryDomains.Bounds.JointBudget.allowance_eq, `BoundaryDomains.Bounds.JointBudget.rounded_allowed, `BoundaryDomains.Bounds.JointBudget.strict_schedule, `BoundaryDomains.Bounds.JointBudget.middle_value, `BoundaryDomains.Bounds.JointBudget.middle_schedule, `BoundaryDomains.Bounds.JointBudget.soft_schedule, `BoundaryDomains.Bounds.JointBudget.isolated_limit, `BoundaryDomains.Bounds.JointBudget.interleaved_caps, `BoundaryDomains.Bounds.JointBudget.alternating, `BoundaryDomains.Bounds.TriangleGrid.enumeration, `BoundaryDomains.Bounds.TriangleGrid.trial_size, `BoundaryDomains.Bounds.TriangleGrid.table_digits, `BoundaryDomains.Bounds.TriangleGrid.amount_eq, `BoundaryDomains.Bounds.TriangleGrid.search_exact, `BoundaryDomains.Bounds.LocalIndex.shared_lattice, `BoundaryDomains.Bounds.LocalIndex.pair_correction, `BoundaryDomains.Bounds.LocalIndex.repeated_projection, `BoundaryDomains.Bounds.LocalIndex.projected_index, `BoundaryDomains.Bounds.LocalIndex.scalar_cost, `BoundaryDomains.Bounds.LocalIndex.iterate_zero, `BoundaryDomains.Bounds.LocalIndex.iterate_positive, `BoundaryDomains.Bounds.LocalIndex.reciprocal_swap, `BoundaryDomains.Bounds.Words.word_error, `BoundaryDomains.Bounds.Words.polynomial_error, `BoundaryDomains.Bounds.Words.joint_observables, `BoundaryDomains.Bounds.LocalIndex.shared_depth, `BoundaryDomains.Bounds.LocalIndex.denominator_lcm, `BoundaryDomains.Bounds.ApproximateFrame.rounded_frame, `BoundaryDomains.Bounds.ApproximateFrame.approximate_table, `BoundaryDomains.Bounds.Schur.sweep_ratio, `BoundaryDomains.Bounds.Schur.pivot_cases, `BoundaryDomains.Bounds.Schur.positive_block, `BoundaryDomains.Bounds.Schur.inspect_iff, `BoundaryDomains.Bounds.Schur.rational_rejection, `BoundaryDomains.Bounds.Schur.certified_inspect, `BoundaryDomains.Bounds.Schur.certified_check, `BoundaryDomains.Bounds.Schur.intermediate_size, `BoundaryDomains.Bounds.Schur.minor_factorial, `BoundaryDomains.Bounds.Schur.stage_lengths, `BoundaryDomains.Bounds.Schur.residual_correct, `BoundaryDomains.Bounds.Schur.test_real, `BoundaryDomains.Bounds.Schur.edge_certificate, `BoundaryDomains.Bounds.Schur.grid_edge, `BoundaryDomains.Bounds.Schur.grid_enumeration, `BoundaryDomains.Bounds.Schur.same_edge_test, `BoundaryDomains.Bounds.Schur.rejection_certificate, `BoundaryDomains.Bounds.LocalIndex.sorted_changes, `BoundaryDomains.Bounds.LocalIndex.square_integral, `BoundaryDomains.Bounds.LocalIndex.shared_extremes, `BoundaryDomains.Bounds.LocalIndex.independent_length, `BoundaryDomains.Bounds.LocalIndex.coordinate_length, `BoundaryDomains.Bounds.FrameCode.algebraic_table, `BoundaryDomains.Bounds.FrameCode.rank_certificate, `BoundaryDomains.Bounds.FrameCode.computed_frame, `BoundaryDomains.Bounds.FrameCode.from_input, `BoundaryDomains.Bounds.FrameCode.input_ready, `BoundaryDomains.Bounds.FrameCode.frame_distances, `BoundaryDomains.Bounds.FrameCode.maximum_gap, `BoundaryDomains.Bounds.Words.moving_lines],
    "The local Smith bases exist for the given rectangular matrix. Split integral factors give the finite support bound. In arbitrary p-adic Smith coordinates the kernel of the residue map is exactly the input subgroup. The quotient exponent and its cardinality recover the maximum and sum of the negative depths. The finite enumeration that follows uses the division-free integer trace test. Section 11 also gives a second test by Schur elimination. The proof identifies each surviving entry by a bordered minor, bounds the numerator and denominator lengths and handles nonzero rows at zero pivots. The test works for Hermitian matrices with rational real and imaginary parts. On rejection a negative witness exists in the same field. The bounds cover the stored fractions and the integer operations before reduction. The Schur test and the trace recurrence agree on the grid trials."⟩,
  ⟨"III 12.1", 26, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.Loss.region_theorem, `BoundaryDomains.Bounds.Loss.region_iff, `BoundaryDomains.Bounds.Loss.prescribed_orders],
    [`BoundaryDomains.Bounds.Loss.line_losses, `BoundaryDomains.Bounds.Loss.free_alternative, `BoundaryDomains.Bounds.Loss.no_reverse_constant],
    "Membership is equivalent to a single sequence with both coordinate limits and vanishing trace error. Compactness, convexity, and attainment of the largest first coordinate use that same set."⟩,
  ⟨"III 12.2", 27, "theorem", .proved, [],
    [`BoundaryDomains.Bounds.Loss.single_face_example, `BoundaryDomains.Bounds.Loss.two_losses, `BoundaryDomains.Bounds.Loss.minimum_face, `BoundaryDomains.Bounds.Loss.top_face_minimum, `BoundaryDomains.Bounds.Loss.single_endpoints],
    [`BoundaryDomains.Bounds.Loss.clone_law, `BoundaryDomains.RootTable.unit_example, `BoundaryDomains.Bounds.Loss.oriented_unit_graph, `BoundaryDomains.Bounds.Loss.oriented_copies, `BoundaryDomains.Bounds.Loss.unit_copy_extrema, `BoundaryDomains.Bounds.Loss.edge_count_once],
    "All three extrema are taken on the same region. The oriented two-copy example has gap 2 and minimum at least 4 on the maximal-score face, with each edge counted once."⟩,
  ⟨"III 12.3", 27, "proposition", .proved, [],
    [`BoundaryDomains.Bounds.Loss.region_copies, `BoundaryDomains.Bounds.Loss.clone_law, `BoundaryDomains.Bounds.Loss.copies_at_order, `BoundaryDomains.Bounds.Loss.copies_soft, `BoundaryDomains.Bounds.Loss.unique_minimum],
    [`BoundaryDomains.Bounds.Loss.loss_remainder, `BoundaryDomains.Bounds.Oriented.oriented_inequalities, `BoundaryDomains.Bounds.Oriented.oriented_endpoints, `BoundaryDomains.Bounds.Oriented.cut_card, `BoundaryDomains.Bounds.Oriented.low_space, `BoundaryDomains.Bounds.TwoIdeals.strict_ideals, `BoundaryDomains.Bounds.TwoIdeals.two_ideals, `BoundaryDomains.Bounds.TwoIdeals.fading_rank, `BoundaryDomains.Bounds.TwoIdeals.rank_criterion, `BoundaryDomains.Bounds.TwoIdeals.rank_limit, `BoundaryDomains.Bounds.TwoIdeals.trace_criterion, `BoundaryDomains.Bounds.TwoIdeals.trace_realization, `BoundaryDomains.Bounds.TwoIdeals.lift_words, `BoundaryDomains.Bounds.TwoIdeals.graph_lifts, `BoundaryDomains.Bounds.TwoIdeals.ideal_endpoints, `BoundaryDomains.Bounds.Oriented.orientation_gap],
    "For loopless relations the reverse scaling averages over all copy selectors by a direct sum. The region scales by k and k², and the face inequality is strict for positive gap and k > 1."⟩,
  ⟨"III 13.1", 29, "lemma", .proved, [],
    [`BoundaryDomains.Factor.common_amplification, `BoundaryDomains.Factor.amplified_basis, `BoundaryDomains.Factor.gram_factor],
    [`BoundaryDomains.Bounds.Spectral.orthogonal_double],
    "One positive multiplier works for every input matrix over the chosen field. The two matrix identities give both inclusions for the amplified range, so the same multiplier applies to a concatenation spanning the family."⟩,
  ⟨"III 13.2", 31, "theorem", .proved, [],
    [`BoundaryDomains.Bounds.Spectral.spectral_cap, `BoundaryDomains.Bounds.Spectral.spectral_cost, `BoundaryDomains.Bounds.Spectral.strict_cap, `BoundaryDomains.Bounds.Spectral.strict_cost, `BoundaryDomains.Bounds.Spectral.normalized_cap, `BoundaryDomains.Bounds.Spectral.normalized_cost, `BoundaryDomains.Bounds.Spectral.cap_attained],
    [`BoundaryDomains.Bounds.Spectral.prescribed_widths, `BoundaryDomains.Bounds.Spectral.edge_pair, `BoundaryDomains.Bounds.Spectral.oriented_sum, `BoundaryDomains.Bounds.Spectral.edgewise_reconstruction, `BoundaryDomains.Bounds.Spectral.edgewise_graph, `BoundaryDomains.Bounds.Spectral.finite_diagonal, `BoundaryDomains.Bounds.Spectral.cut_finite, `BoundaryDomains.Bounds.Spectral.empty_optimum, `BoundaryDomains.Bounds.Spectral.positive_optimizer, `BoundaryDomains.Bounds.Spectral.capped_input, `BoundaryDomains.Bounds.Spectral.normalized_input, `BoundaryDomains.Bounds.Spectral.addition_norm, `BoundaryDomains.Bounds.Spectral.singular_trace, `BoundaryDomains.Bounds.Spectral.addition_trace],
    "The spectral and packing caps use the same positive order bound. The two cost inequalities use extended naturals to allow infeasibility, and the exact equalities at zero are separate conclusions."⟩,
  ⟨"III 14.1", 33, "theorem", .proved, [],
    [`BoundaryDomains.Bounds.LogPotential.shifted, `BoundaryDomains.Bounds.LogPotential.difference, `BoundaryDomains.Bounds.Spectral.field_factor, `BoundaryDomains.Bounds.Spectral.finite_reading, `BoundaryDomains.Bounds.Spectral.spectral_readings, `BoundaryDomains.Bounds.Spectral.gap_conversion],
    [`BoundaryDomains.Bounds.Spectral.empty_log],
    "The shifted determinant identity gives the finite reading. The suprema of the limiting mass and of the moving potential distinguish the strict endpoint of the indicated field from the complex soft endpoint."⟩,
  ⟨"III 14.2", 34, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.LogPotential.scalar_bound],
    [],
    "The natural-log estimate assumes x positive and 0 < s < 1, with the additive constant 1 / (exp 1 times log 2)."⟩,
  ⟨"III 14.3", 34, "theorem", .proved, [],
    [`BoundaryDomains.Bounds.Spectral.rational_price, `BoundaryDomains.Bounds.Spectral.algebraic_price, `BoundaryDomains.Bounds.Spectral.rational_price_floor, `BoundaryDomains.Bounds.Spectral.algebraic_price_floor, `BoundaryDomains.Bounds.Spectral.alg_ratio, `BoundaryDomains.Bounds.Spectral.alg_input, `BoundaryDomains.Bounds.Spectral.algebraic_readings, `BoundaryDomains.Bounds.Spectral.rational_price_liminf, `BoundaryDomains.Bounds.Spectral.algebraic_price_liminf],
    [`BoundaryDomains.Bounds.LogPotential.pseudo_in_base, `BoundaryDomains.Bounds.LogPotential.extended_height, `BoundaryDomains.Bounds.LogPotential.absolute_prices, `BoundaryDomains.Bounds.LogPotential.integral_formula, `BoundaryDomains.Bounds.LogPotential.local_degree_bound, `BoundaryDomains.Bounds.LogPotential.rational_height, `BoundaryDomains.Bounds.LogPotential.absolute_product, `BoundaryDomains.Bounds.Spectral.price_liminf],
    "The algebraic endpoint is a supremum over actual real algebraic tables. The Gram factor and table constructions identify its exact spectral reading. The first price uses relative height in the entry field and the second divides by the splitting-field degree before multiplying by the entry-field degree. Every strict lower test on the liminf holds eventually."⟩,
  ⟨"III 15.1", 35, "theorem", .proved, [],
    [`BoundaryDomains.Bounds.Capacity.capacity_comparison, `BoundaryDomains.Bounds.Capacity.edge_network, `BoundaryDomains.Bounds.Capacity.full_iff_sums, `BoundaryDomains.Bounds.Capacity.rank_comparison, `BoundaryDomains.Bounds.Capacity.trace_comparison, `BoundaryDomains.Bounds.Capacity.decode_at_order],
    [`BoundaryDomains.Bounds.Capacity.transfer_mass, `BoundaryDomains.Bounds.Capacity.mask_basis, `BoundaryDomains.Bounds.Capacity.basis_of_fixed, `BoundaryDomains.Bounds.Capacity.equal_contribution, `BoundaryDomains.Bounds.Capacity.scaled_axis_basis, `BoundaryDomains.Bounds.Capacity.left_contribution, `BoundaryDomains.Bounds.Capacity.pivot_gram, `BoundaryDomains.Bounds.Capacity.pivot_basis, `BoundaryDomains.Bounds.Capacity.axes_from_left, `BoundaryDomains.Bounds.Capacity.read_at_order, `BoundaryDomains.Bounds.Panels.arc_value, `BoundaryDomains.Bounds.Panels.one_tuple, `BoundaryDomains.Bounds.Panels.triangle_law, `BoundaryDomains.Bounds.Panels.unit_arcs, `BoundaryDomains.Bounds.Panels.decode_pair, `BoundaryDomains.Bounds.Panels.rank_pair, `BoundaryDomains.Bounds.Panels.attach_pair],
    "The padding and length are selected before the field and prime. Full tables impose the edge and clique conditions. The measured corner alone is localized, with scale (16k)² / (t(t+1)). Both infima and the trace threshold concern the original endpoints. On the given table the coordinate projection at the left endpoint recovers an axis basis over the original field, so the exact compression and both readings hold at D = (t + 2)s before any repetition."⟩,
  ⟨"III 15.2", 36, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.Capacity.kernel_strict, `BoundaryDomains.Bounds.Capacity.soft_subspace, `BoundaryDomains.Bounds.Capacity.small_spectrum],
    [],
    "Rank nullity gives the kernel dimension. Cutting the actual positive defect at eta produces a complex table in the same order with error 4 n b² k sqrt(eta) when k sqrt(eta) < 1/2."⟩,
  ⟨"III 15.3", 36, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.Capacity.exact_fill, `BoundaryDomains.Bounds.Capacity.soft_fill],
    [],
    "The constructed order is divisible by the input order. The mask is coordinate and has the required fraction. One orientation per edge gives the factor |E| b² k² w² in the order bound on the residual."⟩,
  ⟨"III 15.4", 38, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.Congruence.orthogonal_approximation],
    [],
    "Membership in the closure is proved for every real determinant-one orthogonal matrix in dimension at least five. Each congruence entry is a multiple of the given positive modulus in the single-prime localization."⟩,
  ⟨"III 15.5", 40, "theorem", .proved, [],
    [`BoundaryDomains.Bounds.Capacity.edge_price, `BoundaryDomains.Bounds.Capacity.price_comparison, `BoundaryDomains.Bounds.Capacity.compression_log, `BoundaryDomains.Bounds.Capacity.schedule_exists, `BoundaryDomains.Bounds.Capacity.fee_growth, `BoundaryDomains.Bounds.Capacity.price_criterion],
    [`BoundaryDomains.Bounds.Capacity.at_limit, `BoundaryDomains.Bounds.Capacity.target_growth, `BoundaryDomains.Bounds.Capacity.half_spread, `BoundaryDomains.Bounds.Capacity.unit_spread, `BoundaryDomains.Bounds.Capacity.zero_cost_witness, `BoundaryDomains.Bounds.Capacity.trace_pos_of_missing],
    "The schedule specifies the padding and a price on every table at each positive rational target. Its only price assumptions are the determinant lower bound and zero on coordinate corners. Existence of schedules and the inner infimum identity are proved separately. The two finite-group examples use no cited input. The adjacent cubic examples joint_spread and zero_bill use Siegel through II 9.1 and are checked separately."⟩,
  ⟨"III 16.1", 41, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.Flow.flow_exists, `BoundaryDomains.Bounds.Flow.dissipates, `BoundaryDomains.Bounds.Flow.global_path],
    [`BoundaryDomains.Bounds.Flow.Run.mean_converges, `BoundaryDomains.Bounds.Flow.repeated_line, `BoundaryDomains.Bounds.Flow.projection_uniqueness],
    "The constructed path solves the differential equation at every nonnegative time with the given initial projections. Rank conservation, the negative sum of squares with coefficient 2/R, and both value bounds hold on that path."⟩,
  ⟨"III 16.2", 42, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.Flow.two_volumes, `BoundaryDomains.Bounds.Flow.moving_solution, `BoundaryDomains.Bounds.Flow.column_volumes, `BoundaryDomains.Bounds.Flow.ambient_volume],
    [`BoundaryDomains.Bounds.Flow.exponential_band, `BoundaryDomains.Bounds.Flow.metric_layer, `BoundaryDomains.Bounds.Flow.column_layer],
    "The transported matrix and its inverse solve their respective differential equations. Both logarithmic determinants are evaluated on those same matrices for all positive terminal times."⟩,
  ⟨"III 17.1", 43, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.Flow.lift_packing, `BoundaryDomains.Bounds.Flow.lift_table],
    [],
    "The lifted table has order d plus total rank, preserves each rank, has exact edges, and is compared in operator norm to the zero-padded initial projections."⟩,
  ⟨"III 17.2", 44, "theorem", .proved, [],
    [`BoundaryDomains.Bounds.Flow.dynamical_gap, `BoundaryDomains.Bounds.Flow.restricted_limit, `BoundaryDomains.Bounds.Flow.terminal_eq, `BoundaryDomains.Bounds.Flow.best_limit, `BoundaryDomains.Bounds.Flow.time_cap, `BoundaryDomains.Bounds.Flow.integrated_cost],
    [`BoundaryDomains.Bounds.Flow.approximate_start, `BoundaryDomains.Bounds.Flow.extend_path, `BoundaryDomains.Bounds.Flow.extend_value, `BoundaryDomains.Bounds.Flow.projection_uniqueness, `BoundaryDomains.Bounds.Flow.rank_of_positive_score, `BoundaryDomains.Bounds.Flow.envelope_reading, `BoundaryDomains.Bounds.Flow.soft_le_best],
    "Each strict start has a limiting reading. The restricted suprema converge to the strict caps. The unrestricted limit is the soft endpoint and the supremum of individual limits is the strict endpoint."⟩,
  ⟨"III 18.1", 44, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.Inertia.factor_inertia, `BoundaryDomains.Bounds.Inertia.off_positive],
    [],
    "The spaces are finite-dimensional real inner product spaces. The factorization bounds the operator norm by 1/p and the remainder rank by the positive index of UU* minus TT*/p²."⟩,
  ⟨"III 18.2", 47, "theorem", .proved, [],
    [`BoundaryDomains.Bounds.Budget.simultaneous_optimizations, `BoundaryDomains.Bounds.Budget.corrected_limit, `BoundaryDomains.Bounds.Budget.unadjusted_eq, `BoundaryDomains.Bounds.Budget.pointwise_charge],
    [`BoundaryDomains.Bounds.Flow.log_spread, `BoundaryDomains.Bounds.Flow.joint_motion, `BoundaryDomains.Bounds.Budget.source_inertia, `BoundaryDomains.Bounds.Budget.target_inertia, `BoundaryDomains.Bounds.Budget.layer_bounds, `BoundaryDomains.Bounds.Budget.fee_mean, `BoundaryDomains.Bounds.Budget.Trial.fee_deviation, `BoundaryDomains.Bounds.Budget.Trial.sharp_decay, `BoundaryDomains.Bounds.Budget.single_loss, `BoundaryDomains.Bounds.Budget.retained_charge, `BoundaryDomains.Bounds.Budget.inertia_rotation, `BoundaryDomains.Bounds.Budget.price_sum, `BoundaryDomains.Bounds.Budget.actual_inertia, `BoundaryDomains.Bounds.Budget.independent_inertia, `BoundaryDomains.Bounds.Budget.retained_side, `BoundaryDomains.Bounds.Budget.complementary_side, `BoundaryDomains.Bounds.Budget.outer_dimension, `BoundaryDomains.Bounds.Budget.outer_test, `BoundaryDomains.Bounds.Inertia.complex_index, `BoundaryDomains.Bounds.Flow.prefix_derivative, `BoundaryDomains.Bounds.Flow.slice_rank, `BoundaryDomains.Bounds.Flow.slice_zero, `BoundaryDomains.Bounds.Flow.flag_unit_speed, `BoundaryDomains.Bounds.Flow.log_length, `BoundaryDomains.Bounds.Flow.center_energy],
    "The full-rank condition on the sum of the initial projections removes unused coordinates. The penalty integrates the spectral inertia cost to nT with parameter 5 n² T. The two suprema have separate limit proofs."⟩,
  ⟨"III 18.3", 47, "proposition", .proved, [],
    [`BoundaryDomains.Bounds.Budget.finite_time_estimates, `BoundaryDomains.Bounds.Budget.cap_rate, `BoundaryDomains.Bounds.Budget.balanced_rate],
    [`BoundaryDomains.Bounds.Budget.unit_gap_times, `BoundaryDomains.Bounds.Budget.half_gap_times],
    "A single positive plateau window gives both upper estimates at all T at least one. The lower bounds assume attainment and, for the lossless case, the mass identity on the initial ranges."⟩,
  ⟨"III 18.4", 48, "proposition", .relative, [`BoundaryDomains.Factor.SiegelFourSquares],
    [`BoundaryDomains.Bounds.Flow.neutral_observation, `BoundaryDomains.Bounds.Flow.observation_cost, `BoundaryDomains.Bounds.Flow.neutral_profile_observation, `BoundaryDomains.Bounds.Flow.spanning_observation],
    [`BoundaryDomains.Bounds.Flow.least_on_span],
    "Every graph with the two order estimates satisfies the stated threshold and order bounds. The existence of the neutral cubic family uses Siegel's four-square input through Volume II, Theorem 9.1. The observation argument itself uses neither Siegel nor the construction."⟩,
  ⟨"III 19.1", 49, "theorem", .proved, [],
    [`BoundaryDomains.Bounds.Experiment.certificate],
    [`BoundaryDomains.Bounds.Experiment.serial_witness, `BoundaryDomains.Bounds.Experiment.near_cost, `BoundaryDomains.Bounds.Experiment.open_budget, `BoundaryDomains.Bounds.Experiment.right_budget, `BoundaryDomains.Bounds.Experiment.integer_minimum, `BoundaryDomains.Bounds.Experiment.independent_orders, `BoundaryDomains.Bounds.Experiment.repetition_bound, `BoundaryDomains.Bounds.Experiment.opposite_attained, `BoundaryDomains.Bounds.Experiment.open_certificate, `BoundaryDomains.Bounds.Experiment.row_transfer, `BoundaryDomains.Bounds.Experiment.repeated_cost, `BoundaryDomains.Bounds.Experiment.separate_orders, `BoundaryDomains.Bounds.Experiment.sharing_cost],
    "Readout, the lower bound on certificate size, and construction from each input give both bounds on the extended-real infimum. The proof works even without monotonicity."⟩,
  ⟨"III 20.1", 50, "theorem", .relative, [`BoundaryDomains.Bounds.Bag.MeyerDiagonal],
    [`BoundaryDomains.Bounds.Bag.tree_gram, `BoundaryDomains.Bounds.Bag.rank_width, `BoundaryDomains.Bounds.Bag.sharp_one_bag, `BoundaryDomains.Bounds.Bag.sharp_unit_bag, `BoundaryDomains.Bounds.Bag.finite_tree_gram, `BoundaryDomains.Bounds.Bag.tree_width, `BoundaryDomains.Bounds.Bag.exact_tree_rank],
    [`BoundaryDomains.Bounds.Bag.path_dimension, `BoundaryDomains.Bounds.Bag.pair_criterion, `BoundaryDomains.Bounds.Bag.triangle_inconsistent, `BoundaryDomains.Bounds.Bag.MeyerDiagonal.rational, `BoundaryDomains.Bounds.Bag.scaled_coefficient, `BoundaryDomains.Bounds.Bag.all_path_orders],
    "The enumeration starts from a finite tree and connected column supports. Every parent edge is a bridge, forcing earlier shared columns into the parent. Adjacent agreement then gives the row bounds. The width and sharpness statements need no isotropy assumption. For real and complex entries exact_tree_rank proves the minimum without Meyer. The separate examples cover a path and a triangle."⟩,
  ⟨"III 20.2", 51, "lemma", .relative, [`BoundaryDomains.Bounds.Bag.MeyerDiagonal],
    [`BoundaryDomains.Bounds.Bag.one_bag, `BoundaryDomains.Bounds.Bag.inside_bag, `BoundaryDomains.Bounds.Bag.represent_four, `BoundaryDomains.Bounds.Bag.continuous_bag],
    [`BoundaryDomains.Bounds.Bag.coordinate_search, `BoundaryDomains.Bounds.Bag.represent_length, `BoundaryDomains.Bounds.Bag.MeyerDiagonal.rational, `BoundaryDomains.Bounds.Bag.scaled_coefficient],
    "Diagonal splitting gives a factor over the specified field. Rational compression of the diagonal uses four free lengths, Gaussian compression uses two, and the continuous fields use a single length."⟩,
  ⟨"III 20.3", 51, "lemma", .proved, [],
    [`BoundaryDomains.Alignment.align, `BoundaryDomains.Alignment.one_column, `BoundaryDomains.Alignment.reflection_unitary],
    [],
    "A unitary reflection matches one pair of columns at a time while fixing the preceding columns. No nonsingularity of the separator Gram matrix or arithmetic isotropy hypothesis is needed."⟩,
  ⟨"III 21.1", 53, "theorem", .proved, [],
    [`BoundaryDomains.Bounds.Bridge.original_points, `BoundaryDomains.Bounds.Bridge.neighbor_degree, `BoundaryDomains.Bounds.Bridge.common_bounds, `BoundaryDomains.Bounds.Bridge.common_scale, `BoundaryDomains.Bounds.Bridge.arbitrary_labels],
    [],
    "The original input has the aspect bound on all pairs. Both inequalities hold on the same distance instance, with the per-vertex soft sum, the 12/h readout, and the stated common tolerance multiplier."⟩,
  ⟨"III 21.2", 54, "corollary", .proved, [],
    [`BoundaryDomains.Bounds.Port.fixed_distance, `BoundaryDomains.Bounds.Port.fixed_weighted_columns, `BoundaryDomains.Bounds.Petersen.precise_threshold, `BoundaryDomains.Bounds.Petersen.tensor_metric, `BoundaryDomains.Bounds.Port.distance_from_cuts],
    [`BoundaryDomains.Bounds.Port.weighted_metric, `BoundaryDomains.Bounds.Port.scalar_lower, `BoundaryDomains.Bounds.Port.scalar_upper, `BoundaryDomains.Bounds.Port.hard_columns, `BoundaryDomains.Bounds.Port.metric_count, `BoundaryDomains.Bounds.Port.port_clique, `BoundaryDomains.Bounds.Port.width_degree],
    "The port graph, the scalar test, and a bounded-aspect input precede the universal tolerance. Both constants are explicit and the neighbor count is at most 2p(2r + 20)−1. One fixed weighted instance works in every window. For the tensor example the threshold is (2/5)^q."⟩,
  ⟨"III 22.1", 54, "lemma", .proved, [],
    [`BoundaryDomains.Bounds.Anchor.labels_simplex, `BoundaryDomains.Bounds.Anchor.label_system, `BoundaryDomains.Bounds.Anchor.flat_labels, `BoundaryDomains.Bounds.Anchor.joint_conversion],
    [],
    "The regular simplex and all labels use the same dimension. The bound is 32 chi log(2+n) / u² and the correlations are strict for distinct labels and for anchor-label pairs."⟩,
  ⟨"III 22.2", 55, "theorem", .proved, [],
    [`BoundaryDomains.Bounds.Anchor.exact_subtraction, `BoundaryDomains.Bounds.Anchor.orders_iff, `BoundaryDomains.Bounds.Anchor.read_points, `BoundaryDomains.Bounds.Anchor.build_points, `BoundaryDomains.Bounds.Anchor.joint_conversion, `BoundaryDomains.Bounds.Anchor.both_error_models],
    [`BoundaryDomains.Bounds.Anchor.relative_minima, `BoundaryDomains.Bounds.Anchor.contraction_signs, `BoundaryDomains.Bounds.Anchor.anchor_neighbors, `BoundaryDomains.Bounds.Anchor.sign_distance],
    "At each order m the marked distance feasibility is equivalent to m at least B and Gram feasibility at m−B. The bounded-aspect input is fixed before choosing the signs and nonnegative errors."⟩,
  ⟨"III 22.3", 56, "corollary", .proved, [],
    [`BoundaryDomains.Bounds.Anchor.fixed_profile, `BoundaryDomains.Bounds.Anchor.read_frame, `BoundaryDomains.Bounds.Anchor.plot_frame, `BoundaryDomains.Bounds.Anchor.Represents.sum_trace, `BoundaryDomains.Bounds.Anchor.profile_input],
    [`BoundaryDomains.Bounds.Anchor.frame_singular_values, `BoundaryDomains.Bounds.Anchor.Represents.singular_values, `BoundaryDomains.Bounds.Anchor.Represents.anchor_penalty, `BoundaryDomains.Bounds.Anchor.bounded_profiles, `BoundaryDomains.Bounds.Anchor.marked_change, `BoundaryDomains.Bounds.Anchor.entry_estimate, `BoundaryDomains.Bounds.Anchor.constant_norm],
    "The profile may have zero entries but has positive total rank. Each marked block is −2b² times the cross Gram. Both the trace and operator norm identities use the residual order m−B, and the converse handles any projections of the prescribed ranks."⟩
]

run_cmd do
  let env ← getEnv
  let proofs := paperTheorems ++ theoreticalTheorems
  let roots : NameSet := proofs.foldl (fun a n => a.insert n) {}
  let catalog := externalHypotheses.map (·.1)
  let index := users env proofs.toList
  checkReadings env roots index
  checkPassages env roots index
  checkDischarged env index
  checkLiterature env index
  checkConclusions env (volumeI ++ volumeII ++ volumeIII) index
  checkContracts env (volumeI ++ volumeII ++ volumeIII) index
  checkBuilders env proofs
  let dependencies := catalog.map fun h => (h, usersOf index h)
  let mut seen : Std.HashSet String := {}
  for (label, items, expected) in [("I", volumeI, 52), ("II", volumeII, 71), ("III", volumeIII, 52)] do
    unless items.size == expected do throwError "Check the number of results in Volume {label}"
    let mut full : Nat := 0
    let mut relative : Nat := 0
    let mut part : Nat := 0
    let mut paper : Nat := 0
    let mut cited : Nat := 0
    let mut page := 1
    for item in items do
      checkPrintedPage item
      if item.page < page || !(["proposition", "lemma", "theorem", "corollary"].contains item.kind) then
        throwError "Check printed location for {item.number}"
      page := item.page
      unless item.number.startsWith (label ++ " ") do throwError "Wrong volume for {item.number}"
      if item.comparison.trimAscii.isEmpty || seen.contains item.number then
        throwError "Missing comparison or duplicate result {item.number}"
      seen := seen.insert item.number
      match item.scope with
      | .proved => full := full + 1
      | .relative => relative := relative + 1
      | .part => part := part + 1
      | .paper => paper := paper + 1
      | .citation => cited := cited + 1
      if item.proofs.isEmpty == (item.scope == .proved || item.scope == .relative || item.scope == .part) then
        throwError "Check scope and proof names for {item.number}"
      let mut used : NameSet := {}
      for n in item.proofs do
        unless roots.contains n do throwError "{item.number} has no replay root {n}"
        let some (.thmInfo _) := env.find? n | throwError "{item.number} missing theorem {n}"
        for (hyp, affected) in dependencies do
          if affected.contains n then used := used.insert hyp
      unless (item.scope == .proved) == item.inputs.isEmpty do
        throwError "{item.number} has the wrong proof classification"
      let declared := item.inputs.foldl (fun (s : NameSet) n => s.insert n) {}
      unless declared.size == item.inputs.length do
        throwError "{item.number} repeats a literature input"
      for hyp in item.inputs do
        unless catalog.contains hyp && used.contains hyp do
          throwError "{item.number} lists an unknown or unused input {hyp}"
      for hyp in catalog do
        if used.contains hyp && !declared.contains hyp then
          throwError "{item.number} omits the input {hyp}"
    unless full + relative == expected do
      throwError "Volume {label} contains a result without a complete derivation"
    logInfo m!"Volume {label} — proved {full}, with cited inputs {relative}, partial {part}, paper {paper}, cited {cited}."

end Audit
