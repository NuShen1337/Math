import Statement.Inverse.CounterCode.Alphabet

/-! # Delay proportional to the previous runtime -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

def delay (D : ℕ → ℕ) (i m : ℕ) := D i+128*(i+2)^4*(m+1)

def postpone (d p : Cmd) := Cmd.seq d (.seq (clear 2) p)

def push (c : ℕ) (s : File) : File
  | 0 => c
  | i+1 => s i

def measure : Cmd → Cmd
  | .act i m x => .seq (bump 0) (.act (i+1) m x)
  | .seq p q => .seq (measure p) (measure q)
  | .loop i p => .seq (bump 0) (.loop (i+1) (.seq (measure p) (bump 0)))

def turn (p : Cmd) := Cmd.seq (pour 0 2) (measure p)

end BoundaryDomains.Counter
