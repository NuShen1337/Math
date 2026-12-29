import Statement.Foundations.FiniteTestTemplates.UnitBlock
import Theoretical.Inverse.Division.DivisionEval

/-! # The extra input gives the endpoint two -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem extra_feasible {X : Table (Option V) d} (hx : Feasible F X) :
    Feasible F (extra X) := by
  rintro (v|u)
  · exact hx v
  · exact feasible_identity F d u

theorem difference_iff (X : Table V d) (a b : Expr V) :
    eval X (FiniteTest.difference a b) = 0 ↔ eval X a = eval X b := by
  simp [FiniteTest.difference,eval,← sub_eq_add_neg,sub_eq_zero]

theorem signal_two (X : Table (Option V) d) :
    eval (extra X ∘ idle) (signal .total) = 1+1 := by
  let T := extra X ∘ idle
  have ht : T .total = 1 := rfl
  change eval T (signal .total) = _
  simp only [signal,eval,ht,Matrix.conjTranspose_one,smul_mul_assoc,one_mul,
    Rat.cast_div,Rat.cast_ofNat]
  rw [smul_add,← add_smul,← add_smul]
  conv_rhs => rw [← one_smul ℂ (1:Square d),← add_smul]
  congr 1
  norm_num

end BoundaryDomains.Template
