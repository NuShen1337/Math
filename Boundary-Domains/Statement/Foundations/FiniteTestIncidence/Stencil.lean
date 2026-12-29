import Statement.Foundations.FiniteTestTemplates.RenameRows

/-! # A nonempty family of copies of a fixed finite system -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

structure Stencil (V J W : Type) where
  first : J
  wire : J → W → V
  cover : ∀ v, ∃ j w, wire j w = v

abbrev batch (q : Stencil V J W) (r : I → Row W) : J × I → Row V :=
  fun x => renamed (r x.2) (q.wire x.1)

end BoundaryDomains.Template
