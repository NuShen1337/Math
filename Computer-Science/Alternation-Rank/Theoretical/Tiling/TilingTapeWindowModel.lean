import Mathlib.Data.Fin.Basic

namespace NPOracle.GridTiling.TapeWindow

/-- A tile records one cell and its immediate horizontal neighbors. Missing
neighbors at the two ends of the tape have no symbol. -/
@[ext] structure Window (A : Type) where
  left : Option A
  center : A
  right : Option A
  deriving DecidableEq

variable {A : Type} {n : Nat}

def atCell (row : Fin (n + 1) → A) (i : Fin (n + 1)) : Window A where
  left := if h : 0 < i.val then some (row ⟨i.val - 1, by omega⟩) else none
  center := row i
  right := if h : i.val + 1 < n + 1 then some (row ⟨i.val + 1, h⟩) else none

structure Consistent (row : Fin (n + 1) → Window A) : Prop where
  first : (row 0).left = none
  last : (row (Fin.last n)).right = none
  adjacent : ∀ i j : Fin (n + 1), i.val + 1 = j.val →
    (row i).right = some (row j).center ∧ (row j).left = some (row i).center

abbrev LocalRule (A : Type) := Window A → A → Prop

structure Tableau {time : Nat} (rule : LocalRule A) (tiles : Fin (time + 1) → Fin (n + 1) → Window A) : Prop where
  row : ∀ t, Consistent (tiles t)
  transition : ∀ t u : Fin (time + 1), t.val + 1 = u.val → ∀ i, rule (tiles t i) (tiles u i).center

def Feed {time : Nat} (rule : LocalRule A) (rows : Fin (time + 1) → Fin (n + 1) → A) : Prop :=
  ∀ t u : Fin (time + 1), t.val + 1 = u.val → ∀ i, rule (atCell (rows t) i) (rows u i)

end NPOracle.GridTiling.TapeWindow
