import Statement.Inverse.SharedScore.GlobalData
import Statement.Inverse.Shortening.ShortData

/-! # Matrix solutions and explicit input budgets -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def HasModel (F : Coeff) (f : J → Expr V) (m : ℕ) : Prop :=
  ∃ X : Table V m, Feasible F X ∧ ∀ j, eval X (f j) = 0

def equationCost (e : Expr V) :=
  1 + 2 * (depth (multiplicity (terms e)) * (expand e).length) +
    ∑ i, (terms e i).2.length

def budget [Fintype J] (f : J → Expr V) := 1 + ∑ j, equationCost (f j)

def quotaBound (v b : ℕ) := 2^100 * (1 + b) * (2600 + 5*v + 600*b) + b

end BoundaryDomains.FiniteTest
