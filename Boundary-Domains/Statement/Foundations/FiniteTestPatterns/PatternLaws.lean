import Statement.Foundations.FiniteTestAssembly.StencilFamily

/-! # Choosing one equation from a fixed finite list in each block -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W)

abbrev Switched (W I : Type) := W ⊕ Bool ⊕ I

def pin : Bool → ℚ
  | false => -1
  | true => 1

def gated : Bool ⊕ I → Expr (Switched W I)
  | .inl b => FiniteTest.difference (.var (.inr (.inl b))) (.const (pin b))
  | .inr i => .mul (.mul (.const (1/2))
      (.add (.const 1) (.var (.inr (.inr i))))) (Program.rename Sum.inl (L i))

def requested (c : J → Option I) : J → Expr V := fun j =>
  match c j with
  | none => .const 0
  | some i => Program.rename (q.wire j) (L i)

end BoundaryDomains.Template
