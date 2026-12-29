import Statement.Inverse.CounterCode.StreamData

/-! # Specializing a word printer at a numerical parameter -/

namespace BoundaryDomains.Counter

open Controller

def literal : ℕ → Cmd
  | 0 => clear 2
  | n+1 => .seq (literal n) (bump 2)

def overwrite (p : Cmd) := Cmd.seq p (returnTo 3 0)

/-- The wrappers pair a parameter with the current row number, then recover
the next row number after the printer has advanced. -/
structure Template where
  before : Cmd
  writeRow : Cmd
  after : Cmd

def Template.body (P : Template) (e : ℕ) :=
  Cmd.seq (.seq (literal e) (overwrite P.before)) (.seq P.writeRow (overwrite P.after))

def Template.atIndex (P : Template) (e : ℕ) := turn (P.body e)

def sectionAt {A : Type} (f : ℕ → A) (e i : ℕ) := f (Nat.pair e i)

def nextIndex (x : ℕ) := (x-1).unpair.2+1

end BoundaryDomains.Counter
