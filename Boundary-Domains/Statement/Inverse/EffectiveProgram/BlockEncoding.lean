import Statement.Inverse.CounterCode.MachineData
import Mathlib.Logic.Encodable.Basic

/-! # Numbering the states of a nested counter program -/

namespace BoundaryDomains.Counter

open Controller

@[instance_reducible] def pcEncoding : (p : Cmd) → Encodable (block p).PC
  | .act _ _ _ => inferInstanceAs (Encodable Unit)
  | .seq p q => by
    letI := pcEncoding p
    letI := pcEncoding q
    exact inferInstanceAs (Encodable ((block p).PC ⊕ (block q).PC))
  | .loop _ p => by
    letI := pcEncoding p
    exact inferInstanceAs (Encodable (Option (block p).PC))

@[instance_reducible] def memoryEncoding (p : Cmd) : Encodable (CPU p) := by
  letI := pcEncoding p
  unfold CPU
  infer_instance

private def auxIndex : Aux → ℕ
  | .x => 0
  | .y => 1
  | .z => 2
  | .rate => 3
  | .mass => 4
  | .avg => 5
  | .power => 6
  | .total => 7

private def auxLabel : ℕ → Option Aux
  | 0 => some .x
  | 1 => some .y
  | 2 => some .z
  | 3 => some .rate
  | 4 => some .mass
  | 5 => some .avg
  | 6 => some .power
  | 7 => some .total
  | _ => none

instance : Encodable Aux := ⟨auxIndex, auxLabel, by intro a; cases a <;> rfl⟩

end BoundaryDomains.Counter
