import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.GridTiling.TapeRow

inductive HeadPosition (Q : Type) where
  | before | head (state : Q) | after
  deriving DecidableEq, Fintype

variable {Q : Type}

def neighboring : HeadPosition Q → HeadPosition Q → Bool
  | .before, .before | .before, .head _ | .head _, .after | .after, .after => true
  | _, _ => false

def headPosition {n : Nat} (head : Fin n) (state : Q) (cell : Fin n) : HeadPosition Q :=
  if cell < head then .before else if cell = head then .head state else .after

structure WellFormed {n : Nat} (row : Fin (n + 1) → HeadPosition Q) : Prop where
  first : row 0 ≠ .after
  last : row (Fin.last n) ≠ .before
  adjacent : ∀ i j : Fin (n + 1), i.val + 1 = j.val → neighboring (row i) (row j) = true

end NPOracle.GridTiling.TapeRow
