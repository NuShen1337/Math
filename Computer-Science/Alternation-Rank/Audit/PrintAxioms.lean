import Solution
import Audit.PaperRoots
import Audit.TheoreticalRoots
import Lean.Util.CollectAxioms

open Lean Meta Elab Command

/-- Unfold `NPOracle` head aliases up to a bounded depth and reject conclusions reducing to `True`. -/
private partial def checkNotTrue (n : Name) (goal : Expr) (fuel : Nat := 12) : MetaM Unit := do
  if goal.isForall then
    forallTelescope goal fun _ body => checkNotTrue n body fuel
    return
  let head := goal.getAppFn.constName?.getD .anonymous
  if head == ``True then
    throwError "{n} concludes True"
  if fuel > 0 && Name.isPrefixOf `NPOracle head then
    if let some body ← unfoldDefinition? goal then
      checkNotTrue n body (fuel - 1)

run_cmd do
  let roots := Audit.paperTheorems ++ Audit.theoreticalTheorems
  if roots.isEmpty then throwError "Empty theorem list."
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  for n in roots do
    let some info := env.find? n | throwError "Unknown theorem {n}"
    let .thmInfo _ := info | throwError "Exported root is not a theorem: {n}"
    liftTermElabM do checkNotTrue n info.type
    let deps ← liftCoreM (collectAxioms n)
    unless deps.all allowed.contains do
      throwError "Unexpected axioms in {n}: {deps}"
  logInfo m!"Verified the axiom allowlist and non-trivial conclusions for {roots.size} theorem roots."
