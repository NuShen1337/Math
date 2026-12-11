import Solution
import Audit.ScalarRoots
import Lean.Util.CollectAxioms

open Lean Meta Elab Command

/-- Unfold project statement aliases while retaining the mathematics at the conclusion. -/
private partial def checkConclusion (n : Name) (goal : Expr) (publicRoot : Bool := true) (binders : Array Expr := #[]) : MetaM Unit := do
  if goal.isForall then
    forallTelescope goal fun xs body => checkConclusion n body publicRoot (binders ++ xs)
    return
  let head := goal.getAppFn.constName?.getD .anonymous
  if Name.isPrefixOf `NuSeal head then
    if let some body ← unfoldDefinition? goal then
      checkConclusion n body publicRoot binders
      return
  if ← withTransparency .all (isDefEq goal (mkConst ``True)) then throwError "{n} concludes True"
  unless publicRoot do return
  for x in binders do
    if (← inferType x) == goal then throwError "{n} repeats a premise"
  let a := goal.getAppArgs
  if [``Eq, ``Iff, ``LE.le].contains head && a.size ≥ 2 && a.back! == a[a.size-2]! then
    throwError "{n} concludes a reflexive relation"

run_cmd do
  if Audit.comparedTheorems.isEmpty || Audit.profileTheorems.isEmpty then
    throwError "Empty scalar theorem list."
  let roots := Audit.comparedTheorems ++ Audit.profileTheorems
  let env ← getEnv
  let mut checked : Nat := 0
  for (n, info) in env.constants.toList do
    let .thmInfo thm := info | continue
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless owner == `Solution || Name.isPrefixOf `Statement owner || Name.isPrefixOf `Paper owner do continue
    liftTermElabM do checkConclusion n thm.type false
    checked := checked + 1
  logInfo m!"Checked {checked} project theorem declarations for conclusions reducing to True."
  let allowed := [``propext, ``Quot.sound, ``Classical.choice]
  for n in roots do
    unless (← getEnv).contains n do throwError "Unknown theorem {n}"
    liftTermElabM do checkConclusion n (← getConstInfo n).type
    let deps ← liftCoreM (collectAxioms n)
    unless deps.all allowed.contains do throwError "Unexpected axioms in {n}: {deps}"
    logInfo m!"{n}: {deps}"
  logInfo m!"Verified the axiom allowlist for {roots.size} theorem roots."
