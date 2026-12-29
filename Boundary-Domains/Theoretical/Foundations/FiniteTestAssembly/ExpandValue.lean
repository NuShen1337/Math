import Statement.Foundations.FiniteTestAssembly.StencilFamily
import Theoretical.Foundations.FiniteTestTemplates.RowRelabel

/-! # Substitution commutes with row values and projection to a single block -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W)

theorem batch_value {L : I → Expr W} {r : I → Row W}
    (h : ∀ i, ∀ {d : ℕ} (X : Table W d), (r i).value X = eval X (L i))
    (j : J × I) (X : Table V d) :
    (batch q r j).value X = eval X (family q L j) := by
  rw [batch,row_value,h,family,eval_rename]

theorem matching_ports (X : Table V d) (Y : J → Table U d) (j : J) :
    linked X Y ∘ (q.expand U).wire j = moduleAt q X Y j := by
  funext x
  cases x <;> rfl

theorem input_price [Fintype J] [Fintype I] (X : Table V d) :
    numerator (family q L) t X = ∑ j, numerator L t (X ∘ q.wire j) := by
  unfold numerator
  rw [Fintype.sum_prod_type]
  simp only [family,eval_rename]

end BoundaryDomains.Template
