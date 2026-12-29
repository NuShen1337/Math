import Statement.Inverse.EffectiveProgram.NumberedProgram
import Statement.Inverse.EffectiveSwitch.FixedRows
import Statement.Inverse.Switches.SwitchData

/-! # Two fixed transformations of a finite input -/

namespace BoundaryDomains.CodeGraph

open Program

def Input.arithmetic (A : Input) : Input :=
  fromExpr (Program.arithmetic A.expr)

set_option synthInstance.maxSize 2048 in
def Input.limiting (A : Input) : Input :=
  letI := letterEq
  letI := letterList
  letI := letterCode
  letI := indexCode
  fromExpr (limitGate A.expr fixedRows)

end BoundaryDomains.CodeGraph
