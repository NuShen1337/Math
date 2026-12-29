import Statement.Inverse.Compiler.OccurrenceData
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # The undirected simple graph associated to a loop-free list of edges -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}

def undirected (E : V → V → Prop) (h : ∀ v, ¬E v v) : SimpleGraph V where
  Adj i j := E i j ∨ E j i
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun v e => e.elim (h v) (h v)⟩

end BoundaryDomains.Compiler
