import Statement.Foundations.LoopMachine.StackSteps

/-! # Polynomial bounds for whole families of stack computations -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type}

def Small (m n : A → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x, n x ≤ p.eval (m x)

/-- One fixed command and one time bound work for every input. -/
def Can (m : A → ℕ) (s t : A → Store) : Prop :=
  ∃ c : Command, ∃ p : Polynomial ℕ, ∀ x,
    ∃ k, k ≤ p.eval (m x) ∧ Runs c (s x) (t x) k

end BoundaryDomains.Bounded.Stack
