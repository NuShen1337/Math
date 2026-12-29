import Statement.Foundations.FiniteTestTemplates.RenameRows

/-! # The fixed short rows of the four laws -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

abbrev Aux := Bundle (equations laws)
abbrev Tags := Fin (rows laws).length
abbrev FixedRows := Tags → Row (Port ⊕ Aux)

def Realizes (r : FixedRows) : Prop :=
  ∀ i, ∀ {m : ℕ} (X : Table (Port ⊕ Aux) m), (r i).value X = eval X (shorten laws i)

end BoundaryDomains.Template
