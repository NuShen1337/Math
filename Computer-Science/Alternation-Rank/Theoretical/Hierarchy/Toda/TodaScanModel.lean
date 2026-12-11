import Theoretical.Hierarchy.Toda.TodaNetworkModel

namespace NPOracle.TodaExistential.Network

open ParityIsolation

variable {α : Type} {n k : Nat}

abbrev Cells (n k : Nat) := Fin (n + 1) × Fin k

def scan (start : Transcript k) (step : Fin n → Fin k → UnboundedFormula (α ⊕ Fin k))
    (finish : UnboundedFormula (Fin k)) : Network α (Cells n k) :=
  let cell (i : Fin (n + 1)) (j : Fin k) : α ⊕ Cells n k := .inr (i, j)
  ⟨.both (.all fun j => .agree (.input (cell 0 j)) (.literal (start j)))
    (.all fun i : Fin n => .all fun j =>
      .agree (.input (cell i.succ j)) (place (fun h => (i.castSucc, h)) (step i j))),
   finish.renameInputs (cell (Fin.last n))⟩

abbrev VoteCells (r : Nat) := Cells (2 * r) (r + 1)

/-- Column j records whether the running number of yes votes strictly exceeds j. -/
def votes {r : Nat} (wire : Wires α (2 * r)) : Network α (VoteCells r) :=
  scan (fun _ => false) (fun i j =>
    .select (.input (.inl (wire i)))
      (Fin.cases (.literal true) (fun h => .input (.inr h.castSucc)) j)
      (.input (.inr j))) (.input (Fin.last r))

abbrev HashCells (n : Nat) := Cells n (n + 2)

def paddedRow (m : Fin (n + 3)) (tape : Tape n m.val) (j : Fin (n + 2)) : Row n :=
  if h : j.val < m.val then tape ⟨j.val, h⟩ else (0, 0)

/-- Pad the shorter hash tables with zero rows, so that every selector
block uses the same number of auxiliary wires. -/
def hashTest (m : Fin (n + 3)) (tape : Tape n m.val) (wire : Wires α n) : Network α (HashCells n) :=
  scan (fun j => boolBit (paddedRow m tape j).2) (fun i j =>
    .xor (.input (.inr j))
      (if boolBit ((paddedRow m tape j).1 i) then .input (.inl (wire i)) else .literal false))
    (.all fun j => .neg (.input j))

end NPOracle.TodaExistential.Network
