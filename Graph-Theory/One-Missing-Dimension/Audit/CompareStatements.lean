import Audit.PaperRoots

/-! Compare the challenge definitions with the types of the solved theorems.
Neither environment imports the other. Bound names and source annotations
carry no mathematical information. Binder kinds and all other nodes must agree.
-/

open Lean DimensionAudit

private partial def sameStatement (a b : Expr) : Bool :=
  match a, b with
  | .mdata _ x, y | x, .mdata _ y => sameStatement x y
  | .forallE _ d b k, .forallE _ d' b' k'
  | .lam _ d b k, .lam _ d' b' k' => k == k' && sameStatement d d' && sameStatement b b'
  | .app f x, .app g y => sameStatement f g && sameStatement x y
  | .proj n i x, .proj m j y => n == m && i == j && sameStatement x y
  | .letE _ t v b d, .letE _ t' v' b' d' =>
    d == d' && sameStatement t t' && sameStatement v v' && sameStatement b b'
  | x, y => x.equal y

/-- The elaborator can factor out closed proofs of typeclass conditions
such as `Nat.AtLeastTwo 11`. Inline those internal proofs before comparing
the two expressions. Public definitions remain opaque to this operation. -/
private partial def inlineLocalProofs (env : Environment) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => do
      guard n.isInternal
      let m := owner env n
      guard (m == `Challenge || proofModule m)
      let .thmInfo t ← env.find? n | none
      return inlineLocalProofs env (t.value.instantiateLevelParams t.levelParams us)
    | _ => none

/-- Reapply the arguments of parameterized helper proofs. -/
private partial def reduceApplications (e : Expr) : Expr :=
  e.replace fun t =>
    if t.isApp && t.getAppFn.isLambda then some (reduceApplications t.headBeta) else none

/-- Follow proof values only. Stop at the library interface. -/
private def requireSteps (env : Environment) (root : Name) (dependencies : List Name)
    (excluded : List Name := []) :
    IO Unit := do
  unless questions.contains root && !dependencies.isEmpty && !dependencies.contains root do
    throw <| IO.userError s!"Invalid proof check for {root}"
  for n in dependencies ++ excluded do
    unless env.contains n do throw <| IO.userError s!"Unknown proof step {n}"
  let mut todo := [root]
  let mut visited : NameSet := {}
  let mut missing := dependencies
  while let n :: rest := todo do
    todo := rest
    if visited.contains n then continue
    visited := visited.insert n
    missing := missing.erase n
    if excluded.contains n then throw <| IO.userError s!"Unexpected proof dependency {n} in {root}"
    unless proofModule (owner env n) do continue
    let some info := env.find? n | continue
    let some value := info.value? (allowOpaque := true) | continue
    todo := value.getUsedConstants.toList ++ todo
  unless missing.isEmpty do throw <| IO.userError s!"Missing proof dependencies for {root} {missing}"
  IO.println s!"Verified {dependencies.length} proof dependencies of {root}, excluded {excluded.length}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let questions ← importModules #[{ module := `Challenge }] {}
  let proofs ← importModules #[{ module := `Solution }] {}
  if questions.header.moduleNames.any proofModule ||
      questions.header.moduleNames.contains `Solution ||
      proofs.header.moduleNames.contains `Challenge then
    throw <| IO.userError "The challenge and the solution must be imported separately"
  let mut seen : NameSet := {}
  let mut mismatches : Array Name := #[]
  for n in DimensionAudit.questions do
    if seen.contains n then throw <| IO.userError s!"Duplicate entry {n}"
    seen := seen.insert n
    let some (.defnInfo q) := questions.find? n | throw <| IO.userError s!"Missing question {n}"
    let some (.thmInfo p) := proofs.find? n | throw <| IO.userError s!"Missing theorem {n}"
    unless owner questions n == `Challenge && proofModule (owner proofs n) do
      throw <| IO.userError s!"Invalid source for {n}"
    unless q.type.isProp && q.levelParams.length == p.levelParams.length do
      throw <| IO.userError s!"Invalid proposition or universe count at {n}"
    let statement := reduceApplications <| inlineLocalProofs questions
      (q.value.instantiateLevelParams q.levelParams (p.levelParams.map Level.param))
    let target := reduceApplications (inlineLocalProofs proofs p.type)
    unless sameStatement statement target do
      mismatches := mismatches.push n
      continue
    for dep in statement.getUsedConstants do
      unless owner questions dep == owner proofs dep && owner questions dep != `Challenge do
        throw <| IO.userError s!"Expected a shared definition of {dep} in {n}"
    let .ok true := Kernel.isDefEq proofs {} statement p.type
      | throw <| IO.userError s!"Kernel conversion failed at {n}"
  if !mismatches.isEmpty then throw <| IO.userError s!"Statement mismatch at {mismatches}"
  if seen.isEmpty then throw <| IO.userError "No statements compared"
  for m in questions.header.moduleNames, data in questions.header.moduleData do
    if m == `Challenge then
      for n in data.constNames do
        if !n.isInternal && !seen.contains n then
          throw <| IO.userError s!"Unregistered question {n}"
  IO.println s!"Matched {seen.size} propositions in separate environments"
  requireSteps proofs `PackingToRank.counterexample [
    `PackingToRank.xiF_transfer, `PackingToRank.packing_of_representation,
    `PackingToRank.add_unused, `PackingToRank.representation_of_packing,
    `PackingToRank.quadratic_lower, `PackingToRank.quadratic_witness,
    `BoundaryDomains.Rounding.five_effects, `BoundaryDomains.Program.trace_above,
    `BoundaryDomains.Compiler.compiled_endpoints, `PackingToRank.lambda_irrational]
  requireSteps proofs `PackingToRank.seven_minimum [
    `PackingToRank.seven_charge, `PackingToRank.site_rank, `PackingToRank.residual_rank,
    `PackingToRank.sum_rank, `PackingToRank.quadratic_witness, `PackingToRank.quadratic_lower]
  requireSteps proofs `PackingToRank.rational_unattained [
    `PackingToRank.twist_obstruction, `PackingToRank.twist_witness,
    `PackingToRank.attained_transfer_iff, `BoundaryDomains.Compiler.compiled_endpoints]
  requireSteps proofs `PackingToRank.two_speeds [
    `PackingToRank.pell_window, `PackingToRank.quadratic_separation, `PackingToRank.twist_minimum,
    `PackingToRank.packingRank_union, `PackingToRank.quadratic_scale,
    `PackingToRank.reciprocal_scale]
  requireSteps proofs `PackingToRank.prescribed_degree [
    `PackingToRank.irreducible_radical, `PackingToRank.endpoint_field,
    `BoundaryDomains.Program.shared_cost, `BoundaryDomains.Compiler.compiled_endpoints]
  requireSteps proofs `TreeRank.section16 [
    `TreeRank.Binary.simultaneous, `TreeRank.Binary.bd_dimension, `TreeRank.Binary.bd_table,
    `BoundaryDomains.Fits.le_peakRank, `PackingToRank.rankDimension_transfer,
    `TreeRank.Binary.char_two_bound, `TreeRank.System.parity, `TreeRank.Binary.obstructed,
    `TreeRank.Shift.impossible, `TreeRank.local_relation, `TreeRank.System.recover,
    `TreeRank.compile_witness, `TreeRank.Tree.good, `TreeRank.Reflect.factors,
    `TreeRank.Fit.algebraic, `TreeRank.Algebraic.fit, `TreeRank.upper, `TreeRank.lower,
    `TreeRank.Binary.across_eq, `TreeRank.inverse_loss]
    [`PackingToRank.counterexample, `PackingToRank.rational_unattained,
     `Fifteen.compile, `BoundaryDomains.Compiler.compiled_endpoints,
     `BoundaryDomains.Discount.complementary_gaps]
  requireSteps proofs `TreeRank.Binary.bd_gap [`PackingToRank.transfer_gap, `TreeRank.Binary.bd_endpoint,
    `TreeRank.Binary.bd_budget]
  requireSteps proofs `Fifteen.specified_graph [
    `Fifteen.compile, `Fifteen.common_tuple, `Fifteen.Assignment.penalized,
    `Fifteen.Readings.data, `Fifteen.Readings.sign, `Fifteen.Readings.triangle, `Fifteen.Readings.copy,
    `Fifteen.Reader.anti, `Fifteen.Reader.comm, `Fifteen.Reader.read, `Fifteen.Reader.good,
    `Fifteen.Frame.extend, `Fifteen.Frame.realize, `Fifteen.col_pair, `Fifteen.col_cross,
    `Fifteen.seven_equivalence, `PackingToRank.seven_minimum, `PackingToRank.xiF_transfer,
    `PackingToRank.packingRank_multiple, `Fifteen.Assignment.collapse, `Fifteen.Assignment.lift,
    `Fifteen.order_G, `Fifteen.raw_seven, `Fifteen.seven_panels, `Fifteen.seven_Q]
    [`BoundaryDomains.Compiler.compiled_endpoints]
  requireSteps proofs `Fifteen.specified_twist [
    `Fifteen.twist_equivalence, `PackingToRank.twist_minimum, `Fifteen.compile, `Fifteen.order_C,
    `Fifteen.twist_Q, `Fifteen.twist_panels, `PackingToRank.attained_transfer_iff]
    [`BoundaryDomains.Compiler.compiled_endpoints]
  requireSteps proofs `Fifteen.different_budgets [
    `Fifteen.fast_profile, `Fifteen.same_size, `Fifteen.exact_G, `Fifteen.exact_C,
    `PackingToRank.quadratic_scale_at, `PackingToRank.reciprocal_scale_at,
    `PackingToRank.pell_window, `PackingToRank.quadratic_separation]

  requireSteps proofs `PackingToRank.sqrt_two_example [
    `PackingToRank.algebraic_packing, `BoundaryDomains.Program.shared_cost,
    `BoundaryDomains.Compiler.compiled_endpoints, `PackingToRank.xiF_transfer]
    [`PackingToRank.seven_minimum, `Fifteen.compile]

  requireSteps proofs `PackingToRank.transfer_degree [
    `PackingToRank.xiF_transfer, `PackingToRank.reads_inv, `PackingToRank.reads_add_nat]
    [`BoundaryDomains.Discount.complementary_gaps]
  requireSteps proofs `PackingToRank.halting_rank [
    `PackingToRank.transfer_degree, `BoundaryDomains.Discount.complementary_gaps,
    `BoundaryDomains.Effective.halting_list, `BoundaryDomains.Effective.no_decision,
    `PackingToRank.one_le_packingNumber, `PackingToRank.packingNumber_le_card]
