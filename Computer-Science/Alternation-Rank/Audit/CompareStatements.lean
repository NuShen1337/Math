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

private def proofClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut pending := [root]
  let mut seen : NameSet := {}
  while let n :: rest := pending do
    pending := rest
    if seen.contains n then continue
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless owner == `Solution || Name.isPrefixOf `Paper owner || Name.isPrefixOf `Theoretical owner do continue
    seen := seen.insert n
    if let some info := env.find? n then
      if let some v := info.value? (allowOpaque := true) then
        pending := v.getUsedConstants.toList ++ pending
  return seen

private def requireSteps (env : Environment) (root : Name) (steps : List Name) : IO Unit := do
  let used := proofClosure env root
  for step in steps do
    unless used.contains step do
      throw <| IO.userError s!"Proof of {root} does not reach {step}"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let names := Audit.paperTheorems ++ Audit.theoreticalTheorems
  if names.isEmpty then throw <| IO.userError "No theorems to compare."
  let nameSet : NameSet := names.foldl (fun s n => s.insert n) {}
  let challenge ← importModules #[{ module := `Challenge }] {}
  let solution ← importModules #[{ module := `Solution }] {}
  if solution.allImportedModuleNames.contains `Challenge then
    throw <| IO.userError "Solution imports Challenge."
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
      | some i => solution.header.moduleNames[i.toNat]! == `Solution
      | none => true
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
  requireSteps solution `NPOracle.compatibleChains [`NPOracle.chain_iff, `NPOracle.enable_respects, `NPOracle.enable_le_iff]
  requireSteps solution `NPOracle.h2H2Collapse [`NPOracle.H2Lowness.arvind_kobler_implies_parity_ph_sigma_two]
  requireSteps solution `NPOracle.fixedModBridgeFixedModH2Collapse [`NPOracle.FixedModH2.akLowness_of_h2, `NPOracle.FixedModH2.fixed_mod_h2_equalities]
  requireSteps solution `NPOracle.rgBridgeR4MetricCompleteMinRankDefault [`NPOracle.ReverseGame.r4_metric_complete_minRank, `NPOracle.GameComplexity.compileProbeNoLastActual_polytime]
  for root in [`NPOracle.g5NoQpAccthrGlobalGap, `NPOracle.g5NoQpAccthrMinRankLastBitGap,
      `NPOracle.g5NoQpAccthrMinRankGap, `NPOracle.g5NoQpAccthrGlobalEstimator,
      `NPOracle.g5NoQpAccthrMinRankEstimator] do
    requireSteps solution root [`NPOracle.GameComplexity.fixedTopology_of_feigeLovasz,
      `NPOracle.GameComplexity.MIPProtocol.fixedTopology]
  IO.println "Verified key transitive proof dependencies in Solution."
