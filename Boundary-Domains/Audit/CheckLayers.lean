import Solution
import Audit.PaperRoots
import Audit.TheoreticalRoots
import Lean

/-! Check the module layers and the public imports available to clients. -/

namespace Audit

open Lean Elab Command

private def layer (m : Name) : Option Nat :=
  if (`Statement).isPrefixOf m then some 0
  else if (`Theoretical).isPrefixOf m then some 1
  else if (`Paper).isPrefixOf m then some 2
  else if (`BoundaryDomains).isPrefixOf m then some 3
  else if m == `Solution then some 4
  else none

/-- Follow direct local imports from the requested entry point. Looking up a
declaration in the whole environment would also see anything added by Solution. -/
private def reachable (imports : Std.HashMap Name (Array Name)) (start : Name) : NameSet :=
  Id.run do
    let mut seen : NameSet := {}
    let mut todo := [start]
    while let name :: rest := todo do
      todo := rest
      if seen.contains name then continue
      seen := seen.insert name
      for dep in imports.getD name #[] do
        todo := dep :: todo
    return seen

run_cmd do
  let env ← getEnv
  let mut counts : Array Nat := #[0, 0, 0]
  let mut imports : Std.HashMap Name (Array Name) := {}
  for i in [:env.header.moduleNames.size] do
    let owner := env.header.moduleNames[i]!
    let some level := layer owner | continue
    if level < 3 then
      counts := counts.modify level (· + 1)
    let mut deps := #[]
    for item in env.header.moduleData[i]!.imports do
      let dep := item.module
      if dep == `Challenge || (`Audit).isPrefixOf dep then
        throwError "{owner} imports {dep}"
      if let some lower := layer dep then
        if lower > level then
          throwError "Upward dependency from {owner} to {dep}"
        deps := deps.push dep
    imports := imports.insert owner deps
  let all := reachable imports `BoundaryDomains
  let mut byVolume : NameSet := {}
  for vol in [`Foundations, `Inverse, `Bounds] do
    let entry := `BoundaryDomains ++ vol
    unless all.contains entry do
      throwError "BoundaryDomains does not import {entry}"
    let available := reachable imports entry
    for root in [`Statement, `Theoretical, `Paper] do
      let volumeRoot := root ++ vol
      unless available.contains volumeRoot do
        throwError "{entry} does not import {volumeRoot}"
      for (owner, _) in imports do
        if volumeRoot.isPrefixOf owner then
          unless available.contains owner do
            throwError "{entry} is missing {owner}"
          byVolume := byVolume.insert owner
  let roots := paperTheorems ++ theoreticalTheorems
  for n in roots do
    let some idx := env.getModuleIdxFor? n | throwError "Missing proof {n}"
    let owner := env.header.moduleNames[idx.toNat]!
    unless all.contains owner && byVolume.contains owner do
      throwError "The public imports do not expose {n} from {owner}"
  logInfo m!"Validated {counts[0]!} statement modules, {counts[1]!} supporting modules and {counts[2]!} paper modules. All {roots.size} theorems are available through BoundaryDomains and their volume imports."

end Audit
