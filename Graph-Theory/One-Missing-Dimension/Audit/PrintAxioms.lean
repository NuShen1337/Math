import Solution
import Audit.PaperRoots

/-! The root index covers the named statements. The axiom pass also visits
all supporting declarations in the listed modules, including private proofs. -/

open Lean Elab Command DimensionAudit

set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  for (group, sources) in [(paper, paperModules), (theory, theoryModules), (statement, statementModules)] do
    if group.isEmpty then throwError "Empty theorem group"
    for m in sources do
      unless env.header.moduleNames.contains m do throwError "Missing solution module {m}"
    for n in group do
      if seen.contains n then throwError "Duplicate lemma {n}"
      seen := seen.insert n
      let some (.thmInfo th) := env.find? n | throwError "Expected theorem {n}"
      unless sources.contains (owner env n) do throwError "Unexpected module for {n}"
      if th.type.getForallBody.getAppFn.isConstOf `True then throwError "Trivial conclusion at {n}"
  let mut count : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if !localModule m then
      if data.constNames.any (fun n => [`TreeRank, `Fifteen, `PackingToRank].any (·.isPrefixOf n)) then
        throwError "Project declarations in unlisted module {m}"
      continue
    for n in data.constNames do
      let some info := env.find? n | throwError "Missing local declaration {n}"
      if let .axiomInfo _ := info then throwError "Local axiom {n}"
      let axs ← liftCoreM (collectAxioms n)
      unless axs.all permitted.contains do throwError "Unexpected axioms for {n} {axs}"
      count := count + 1
  let all := allTheorems env
  let ns := all.foldl (fun s n => s.insert n) ({} : NameSet)
  for n in paper ++ theory ++ statement do
    unless ns.contains n do throwError "Missing replay target {n}"
  logInfo m!"Checked {count} declarations, including {all.size} theorem declarations."
  logInfo m!"Named roots by layer: {paper.size} paper, {theory.size} theory, {statement.size} statement."
  logInfo m!"Permitted axioms: {permitted}"

#print axioms TreeRank.section16
#print axioms TreeRank.same_ranks
#print axioms TreeRank.Binary.graph_edges
#print axioms TreeRank.Binary.bd_gap
#print axioms Fifteen.Reader.exact_reader
#print axioms Fifteen.Reader.original_bounds
#print axioms Fifteen.common_tuple
#print axioms Fifteen.exact_profile
#print axioms Fifteen.specified_graph
#print axioms Fifteen.specified_twist
#print axioms Fifteen.different_budgets
#print axioms PackingToRank.sqrt_two_example
#print axioms PackingToRank.counterexample
#print axioms PackingToRank.seven_minimum
#print axioms PackingToRank.rational_unattained
#print axioms PackingToRank.two_speeds
#print axioms PackingToRank.prescribed_degree
#print axioms PackingToRank.transfer_degree
#print axioms PackingToRank.halting_rank
