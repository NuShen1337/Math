import Solution
import Audit.PaperRoots
import Audit.TheoreticalRoots
import Lean.Util.CollectAxioms

open Lean Meta Elab Command

/-- Check every registered theorem type. Unfold definitions in constant
premises and conclusions, and reducible aliases when comparing a hypothesis
to the conclusion. Numerical equalities may hold by computation. -/
private def checkStatement (n : Name) (t : Expr) : MetaM Unit :=
  forallTelescope t fun xs body => do
    for x in xs do
      let ty ← inferType x
      if ty.isProp then throwError "Free proposition parameter in {n}"
      if ← isProp ty then
        withTransparency .all do
          if ← isDefEq ty (mkConst ``False) then throwError "Impossible premise {n}"
          if ← isDefEq ty (mkConst ``True) then throwError "Trivial premise {n}"
          if ← withTransparency .reducible (isDefEq ty body) then throwError "Repeated premise {n}"
    withTransparency .all do
      if ← isDefEq body (mkConst ``True) then throwError "{n} concludes True"
    if body.isAppOfArity ``Eq 3 || body.isAppOfArity ``Iff 2 then
      if body.appFn!.appArg! == body.appArg! then throwError "{n} has a reflexive conclusion"

run_cmd do
  let roots := Audit.paperTheorems ++ Audit.theoreticalTheorems
  if roots.isEmpty then throwError "Empty theorem list."
  let names : NameSet := roots.foldl (fun s n => s.insert n) {}
  unless names.size == roots.size do throwError "Duplicate root."
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  for n in roots do
    let some info := env.find? n | throwError "Unknown theorem {n}"
    let .thmInfo _ := info | throwError "Exported root is not a theorem: {n}"
    liftTermElabM do checkStatement n info.type
    let deps ← liftCoreM (collectAxioms n)
    unless deps.all allowed.contains do
      throwError "Unexpected axioms in {n}: {deps}"
  logInfo m!"Verified the axiom allowlist and non-trivial conclusions for {roots.size} theorem roots."
