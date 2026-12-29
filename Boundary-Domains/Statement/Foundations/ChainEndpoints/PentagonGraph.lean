import Statement.Foundations.Experiments.CycleData
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! # The simple graph underlying the five oriented exclusions -/

noncomputable section
namespace BoundaryDomains.Cycle

open Matrix Finset Real
open scoped Classical Matrix Matrix.Norms.L2Operator

def pentagonGraph : SimpleGraph (Vertex 2) where
  Adj u v := edges 2 u v ∨ edges 2 v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro u h
    have he : edges 2 u u := h.elim id id
    rcases u with i|j
    · exact (by decide : (0:Fin 3) ≠ Fin.last 2) (he.1.symm.trans he.2)
    · contradiction⟩

end BoundaryDomains.Cycle
