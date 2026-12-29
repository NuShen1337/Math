import Statement.Foundations.FiniteDecision.CircuitImages
import Statement.Foundations.FiniteDecision.Problems

/-! # Finite binary stacks for explicit polynomial-time reductions -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

def BinaryMachine {A B : Type} (u : A → List Bool) (v : B → List Bool) (f : A → B) : Prop :=
  ∃ M : Turing.TM2ComputableInPolyTime u v f,
    M.tm.k₀ ≠ M.tm.k₁ ∧ M.tm.σ = Option Bool ∧ ∀ i, M.tm.Γ i = Bool

end BoundaryDomains.FiniteTest
