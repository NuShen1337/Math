import Theoretical.Bounds.NativeGapLowerBound
import Theoretical.Bounds.NativeCCAWorkUpper
import Theoretical.Bounds.NativeBitINDLowerBound
import Theoretical.Bounds.NativeOracleK1
import Audit.SizeTables
import Audit.TheoreticalRoots
import Lean.Util.CollectAxioms

open Lean

open Elab Command in
run_cmd do
  for n in Audit.circuitBoundTheorems do
    let info ← getConstInfo n
    let trivial ← liftTermElabM do
      Meta.forallTelescope info.type fun _ goal =>
        Meta.withTransparency .all (Meta.isDefEq goal (mkConst ``True))
    if trivial then throwError "{n} concludes True"
    let deps ← liftCoreM (collectAxioms n)
    unless deps.all [``propext, ``Quot.sound, ``Classical.choice].contains do
      throwError "Unexpected axioms in {n}: {deps}"
  logInfo m!"CIRCUIT_BOUNDS_PASS: {Audit.circuitBoundTheorems.length} bounds, simulation, and ledger roots"
