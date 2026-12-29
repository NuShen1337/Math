import Statement.Foundations.FiniteTestRational.IntegerResidual
import Mathlib.Data.Nat.Size

/-! # Exact Schur elimination on a pair of rational arrays -/

namespace BoundaryDomains.Bounds.Schur

open Matrix
variable {V : Type}

/-- Real and imaginary coordinates of a matrix, stored as exact rational entries. -/
abbrev Data (V : Type) := Matrix V V ℚ × Matrix V V ℚ

def step (M : Data V) (k : V) : Data V :=
  let a := M.1 k k
  if a = 0 then M else
    (Matrix.of fun i j => M.1 i j - (M.1 i k * M.1 k j - M.2 i k * M.2 k j) / a,
     Matrix.of fun i j => M.2 i j - (M.1 i k * M.2 k j + M.2 i k * M.1 k j) / a)

/-- Test the full stored row. All earlier rows and columns have already been zeroed. -/
def gate [Fintype V] (M : Data V) (k : V) : Bool :=
  decide (0 ≤ M.1 k k ∧ (M.1 k k = 0 → ∀ j, M.1 k j = 0 ∧ M.2 k j = 0))

def inspect [Fintype V] (M : Data V) : List V → Bool
  | [] => true
  | k :: ks => gate M k && inspect (step M k) ks

def check {d : ℕ} (H : Matrix (Fin d) (Fin d) ℚ) : Bool :=
  inspect (H,0) (List.finRange d)

def sweep (M : Data V) (xs : List V) : Data V :=
  xs.foldl step M

def record (s : Data V × List V) (k : V) : Data V × List V :=
  (step s.1 k, if s.1.1 k k = 0 then s.2 else k :: s.2)

def pivots (M : Data V) (xs : List V) : List V :=
  (xs.foldl record (M,[])).2

end BoundaryDomains.Bounds.Schur
