import Statement.Inverse.TraceGate.TraceGateData

/-! # Representing the slot algebra on the physical direct sum -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

def packGrid (k d : ℕ) : SlotBox k d ≃ Square (k*d) :=
  (Matrix.comp (Fin k) (Fin k) (Fin d) (Fin d) ℂ).trans
    (reindex finProdFinEquiv finProdFinEquiv)

def slotHeight (x : ℝ) (n : ℕ) : ℕ := n - ⌊(1-x)*n⌋₊

end BoundaryDomains.RankRing
