import Theoretical.Foundations.ClauseGraph.OccurrenceReader
import Theoretical.Foundations.LoopQuotient.AdjacencyWord

/-! # The bounded printer writes the entire adjacency matrix and all numerical fields -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Effective Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A : Type} {S : Frame A} {p : A → Formula} {i j : A → ℕ}

theorem print_graph : Emit (base formulaCode) (fun p => graphCode (graph p)) := by
  refine emit_adjacency graph conflictAt bit_correct (read_rows.mul (.const 3)) ?_
  exact read_edge (Pull.up.comp Pull.up) Quick.index.up Quick.index

theorem natural_code (n : ℕ) :
    ratCode (n:ℚ) = binary n ++ binary 0 ++ binary 1 := by
  have h : (-(n:ℤ)).toNat = 0 := by omega
  simp [ratCode,h]

theorem print_target : Emit (base formulaCode) (fun p => ratCode (p.rows:ℚ)) := by
  apply (((emit_binary read_rows).append (emit_binary (.const 0))).append
    (emit_binary (.const 1))).ext
  intro p
  exact (natural_code p.rows).symm

theorem print_query (z : ℚ) :
    Emit (base formulaCode) (fun p => queryCode z (request p)) :=
  (Emit.literal (unitCode 1)).append
    ((Emit.literal (ratCode z)).append (print_target.append print_graph))

end BoundaryDomains.ThreeCNF
