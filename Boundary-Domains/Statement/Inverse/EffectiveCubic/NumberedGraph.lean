import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # Finite graphs given by their adjacency bits -/

namespace BoundaryDomains.CodeGraph

structure Diagram where
  n : ℕ
  edge : Fin n → Fin n → Bool
  symm : ∀ i j, edge i j = edge j i
  loopless : ∀ i, edge i i = false

def Diagram.G (D : Diagram) : SimpleGraph (Fin D.n) where
  Adj i j := D.edge i j = true
  symm.symm i j h := (D.symm j i).trans h
  loopless.irrefl i h := Bool.false_ne_true ((D.loopless i).symm.trans h)

instance (D : Diagram) : DecidableRel D.G.Adj :=
  fun i j => inferInstanceAs (Decidable (D.edge i j = true))

end BoundaryDomains.CodeGraph
