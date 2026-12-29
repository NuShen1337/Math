import Statement.Foundations.FiniteTest.OrderQuery
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Matrix.Order

/-! # Elementary symmetric functions of a labeled real spectrum -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def elementary (x : V → ℝ) (s : Finset V) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ j ∈ t, x j

def without (x : Fin d → ℝ) (k : ℕ) : Fin d → ℂ :=
  fun j => ((k.factorial : ℝ) * elementary x (univ.erase j) k : ℝ)

end BoundaryDomains.FiniteTest
