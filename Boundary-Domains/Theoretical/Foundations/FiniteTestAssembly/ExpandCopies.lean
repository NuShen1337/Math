import Theoretical.Foundations.FiniteTestAssembly.ExpandValue
import Statement.Foundations.FiniteTestAssembly.ExpansionData

/-! # Splitting the primary and private variables -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W)

theorem feasible_link {X : Table V d} {Y : J → Table U d}
    (hx : Feasible F X) (hy : ∀ j, Feasible F (Y j)) : Feasible F (linked X Y) := by
  rintro (v|⟨j,u⟩)
  · exact hx v
  · exact hy j u

theorem unlink (Z : Table (V ⊕ J × U) d) :
    ∃ X : Table V d, ∃ Y : J → Table U d, Z = linked X Y := by
  refine ⟨Z ∘ Sum.inl,fun j u => Z (.inr (j,u)),?_⟩
  funext v
  cases v <;> rfl

theorem short_sum [Fintype J] [Fintype I] (X : Table V d) (Y : J → Table (Links L) d) :
    numerator (sectionLaws q L) t (linked X Y) =
      ∑ j, numerator (shorten L) t (moduleAt q X Y j) := by
  rw [sectionLaws,input_price]
  simp only [widened,matching_ports]

end BoundaryDomains.Template
