import Statement.Foundations.HomInput.NamedRelations
import Statement.Foundations.SourcePrograms.InterpreterInputs

/-! # The cited languages on bit matrices and named target vertices -/

noncomputable section
namespace BoundaryDomains.HomInput

open Effective Flips Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V W U : Type} {d n k : ℕ} {Y : Graph}

open Attained

def oddInput (k : ℕ) : Prop :=
  assignment (relation k) (fun a b : PairsOfFive => Disjoint a.val b.val)

def cycleInput (k : ℕ) : Prop :=
  assignment (relation k) (fun a b : Fin 5 => a+1 = b ∨ b+1 = a)

/-- RE-hardness to KG(5,2) for non-oracular homomorphisms.
Only the blank-input halting language is used here. -/
def OrdinaryOdd : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ ∀ c, programHalts c 0 ↔ oddInput (f c)

/-- Undecidability for C₅. A total natural-valued decider accepts on zero. -/
def OrdinaryCycle : Prop :=
  ¬∃ f : ℕ → ℕ, Computable f ∧ ∀ k, f k = 0 ↔ cycleInput k

end BoundaryDomains.HomInput
