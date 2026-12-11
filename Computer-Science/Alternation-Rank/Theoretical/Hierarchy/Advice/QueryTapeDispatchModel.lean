import Theoretical.Machines.Core.StackCopyTMModel

namespace NPOracle.QueryTapeDispatch

inductive State where
  | copying (machine : StackCopyTM.Cfg Bool)
  | answered (reply : Bool)

/-- Each copying transition runs one existing finite TM₂ stack-copy step.
The designated oracle transition reads only the completed target tape. -/
def step (answer : List Bool → Bool) : State → Option State
  | .answered _ => none
  | .copying machine => match (StackCopyTM.machine (α := Bool)).step machine with
    | some next => some (.copying next)
    | none => some (.answered (answer (machine.stk .target)))

def start (word : List Bool) : State := .copying (StackCopyTM.start word [])

end NPOracle.QueryTapeDispatch
