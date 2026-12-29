import Statement.Foundations.FiniteTestTemplates.UnitBlock
import Theoretical.Inverse.Division.DivisionEval

/-! # Summing the fixed copies of the short presentation -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : J → Clause V) (X : Table (Primary V) d) (Y : Index V J → Table U d)

theorem restrict_sheet (j : Index V J) :
    blocks X Y ∘ attach q j = sheet q X Y j := by
  funext x
  cases x <;> rfl

theorem total_sheet [Fintype V] [Fintype J] [Fintype I] (L : I → Expr (Port ⊕ U)) :
    numerator (stacked q L) t (blocks X Y) = ∑ j, numerator L t (sheet q X Y j) := by
  unfold numerator
  rw [Fintype.sum_prod_type]
  simp only [stacked,eval_rename,restrict_sheet]

theorem available {F : Coeff} (h : Feasible F (blocks X Y)) :
    Feasible F X ∧ ∀ j, Feasible F (Y j) :=
  ⟨fun i => h (.inl i),fun j u => h (.inr (j,u))⟩

theorem feasible_blocks {F : Coeff} (hx : Feasible F X) (hy : ∀ j, Feasible F (Y j)) :
    Feasible F (blocks X Y) := by
  rintro (a|⟨j,b⟩)
  · exact hx a
  · exact hy j b

theorem split_blocks (Z : Table (Registers V J U) d) :
    ∃ X : Table (Primary V) d, ∃ Y : Index V J → Table U d, Z = blocks X Y := by
  refine ⟨Z ∘ Sum.inl,fun j u => Z (.inr (j,u)),?_⟩
  funext a
  cases a <;> rfl

end BoundaryDomains.Template
