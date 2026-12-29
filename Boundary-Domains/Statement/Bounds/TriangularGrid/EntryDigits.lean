import Statement.Foundations.FiniteTestRational.RatTableData
import Mathlib.Data.Sym.Card

/-! # One signed digit per unordered coordinate pair -/

namespace BoundaryDomains.Bounds.TriangleGrid

open Matrix FiniteTest Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type} {d b p q D B : ℕ}


abbrev Digits (V : Type) (d b : ℕ) :=
  V → Sym2 (Fin d) → Fin (2*b+1)

abbrev Trial (V : Type) (D B : ℕ) :=
  Σ i : Fin D, Σ j : Fin B, Digits V (i.val+1) (j.val+1)

def matrices (c : Digits V d b) (v : V) : IntBlock d :=
  Matrix.of fun i j => ⟨((c v s(i,j)).val:ℤ) - b,0⟩

def amount [Fintype V] (c : Digits V d b) : ℚ :=
  (∑ v, (((matrices c v).trace.re : ℤ) : ℚ)) / (d*b:ℚ)

end BoundaryDomains.Bounds.TriangleGrid
