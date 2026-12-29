import Theoretical.Foundations.FiniteTestFormula.EmitRows
import Theoretical.Foundations.FiniteTestFormula.EmitEdges
import Theoretical.Foundations.FiniteTestFormula.EmitTrace
import Paper.Foundations.FiniteTestLoops.ClockedPrinter

/-! # A timed algorithm for the graph-to-polynomial reduction -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem emit_threshold (real : Bool) (d : ℕ) (ε : ℚ) :
    Writes graphInput (fun G => formula real G d ε ((G.n:ℚ)/11)) :=
  (trace_score d graph_order).plus ((vertex_terms real d graph_order).plus (edge_terms d ε))

theorem formula_algorithm (real : Bool) :
    Transduces graphCode (fun G => expressionCode (fixedFormula real G)) :=
  emitted (emit_threshold real (if real then 22 else 11) 0)

end BoundaryDomains.Bounded
