import Statement.Foundations.Oracle.JumpData

/-! # Binary predicates indexed by their self-input programs -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

def accepts (c i y : ℕ) : Prop :=
  0 ∈ execute (Nat.pair c (Nat.pair i y))

def sentence (c : ℕ) : Prop := ∀ i : ℕ, 0 < i → ∃ y, accepts c i y

end BoundaryDomains.Effective
