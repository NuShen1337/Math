import Statement.Inverse.CounterCode.MachineData

/-! # Computing successive payment dates directly from the printing program -/

namespace BoundaryDomains.Counter

/-- Every lower time bound has a later or simultaneous end marker. -/
def KeepsPrinting (p : Cmd) : Prop :=
  ∀ a : ℕ, ∃ t : ℕ, a ≤ t ∧ (printer p t).endRow = true

def nextDate (p : Cmd) (h : KeepsPrinting p) (a : ℕ) : ℕ :=
  Nat.find (h a)

/-- Payment zero is the first completed row. Each new search starts one
tick after the preceding payment, without reading any graph data. -/
def timestamp (p : Cmd) (h : KeepsPrinting p) : ℕ → ℕ
  | 0 => nextDate p h 0
  | i+1 => nextDate p h (timestamp p h i + 1)

end BoundaryDomains.Counter
