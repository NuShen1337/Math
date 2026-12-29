import Statement.Inverse.GraphScore.BillData

/-! # A data vertex of weight eleven and no edge to the trajectory -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable (L : J → Row V)

abbrev NamedSharp := Node L ⊕ J

abbrev Sharp (B : ℕ) := (Fin B × Light L) ⊕ (J × Axis)

def sharpName (B : ℕ) : Sharp L B → NamedSharp L
  | .inl (_,v) => .inl (occurrence L v)
  | .inr (j,_) => .inr j

def otherAxis (j : J) (i : Axis) : Node L := rail (some (Wsite L j)) i

def dataEdge (j : J) (a : Node L) : Prop :=
  a = Tnode L j ∨ ∃ i ≠ 0, a = otherAxis L j i

def sharpEdge : NamedSharp L → NamedSharp L → Prop
  | .inl a,.inl b => (setup L).control a b
  | .inl a,.inr j => dataEdge L j a
  | _,_ => False

def sharpGraph (B : ℕ) : Sharp L B → Sharp L B → Prop :=
  byOccurrence (sharpEdge L) (sharpName L B)

def quota [Fintype J] (B : ℕ) := B * amount L + Fintype.card J

end BoundaryDomains.Compiler
