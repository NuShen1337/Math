import Statement.Bounds.LocalIndex.SmithData

/-! # Projection blocks on disjoint coordinate pairs -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix
open scoped Classical

variable {d p r : ℕ}

def pick (a : Fin r → Fin d) : Block ℤ d r :=
  Matrix.of fun i j => if i = a j then 1 else 0

def columns (a b : Fin r → Fin d) : Block ℤ d r :=
  pick a + (2:ℤ) • pick b

def fifths (N : Block ℤ d d) : Block ℚ d d :=
  Matrix.of fun i j => (N i j : ℚ) / 5

def paired (a b : Fin r → Fin d) : Block ℚ d d :=
  fifths (columns a b * (columns a b)ᵀ)

end BoundaryDomains.Bounds.LocalIndex
