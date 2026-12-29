import Statement.Foundations.FiniteTest.TableTests
import Statement.Foundations.FiniteTest.FormulaTests

/-! # Uniform generation of matrix entries by index -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def Draws {A : Type} [Alphabet A] (f : A → ArrayExpr) : Prop :=
  Run Zero (fun p : (A × ℕ) × ℕ => f p.1.1 p.1.2 p.2)

end BoundaryDomains.FiniteTest
