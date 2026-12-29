import Statement.Foundations.FiniteTestTemplates.FourLaws
import Statement.Inverse.Programs.DivisionData

/-! # One private copy of the auxiliary registers per input test -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

abbrev Registers (V J U : Type) := Primary V ⊕ (Index V J × U)

def attach (q : J → Clause V) (j : Index V J) : Port ⊕ U → Registers V J U
  | .inl a => .inl (plug q j a)
  | .inr u => .inr (j,u)

def stacked (q : J → Clause V) (L : I → Expr (Port ⊕ U)) :
    Index V J × I → Expr (Registers V J U) :=
  fun x => Program.rename (attach q x.1) (L x.2)

def extra (X : Table (Option V) d) : Table (Primary V) d :=
  joined X (fun _ => 1)

def blocks (X : Table (Primary V) d) (Y : Index V J → Table U d) :
    Table (Registers V J U) d :=
  joined X (fun x => Y x.1 x.2)

def sheet (q : J → Clause V) (X : Table (Primary V) d) (Y : Index V J → Table U d)
    (j : Index V J) :=
  joined (X ∘ plug q j) (Y j)

end BoundaryDomains.Template
