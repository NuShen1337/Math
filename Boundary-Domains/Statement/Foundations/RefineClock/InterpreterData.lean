import Statement.Foundations.Busy.StepData

/-! # Effective universal interpreters with the same unary clock -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

open Nat.Partrec Encodable

abbrev Interpreter := ℕ → ℕ → Option ℕ

/-- Bounded evaluation is computable. Every partial recursive program has
a total specialization map on its input, preserving all returned values. -/
def Universal (M : Interpreter) : Prop :=
  Run Zero (fun p : ℕ × ℕ => encode (M p.1 p.2)) ∧
  ∀ c : Code, ∃ f : ℕ → ℕ, Run Zero f ∧
    ∀ i y, (∃ t, M (f i) t = some y) ↔ y ∈ c.eval i

def stopped (M : Interpreter) (e t : ℕ) : Prop :=
  ∃ j < t, M e j = some (t - (j+1)) ∧ ∀ i < j, ¬(M e i).isSome = true

def clockTime (M : Interpreter) (e : ℕ) : ℕ := sInf {t : ℕ | stopped M e t}

def clockBound (M : Interpreter) (k : ℕ) : ℕ :=
  max 1 ((Finset.range (2^k)).sup (clockTime M))

end BoundaryDomains.Effective
