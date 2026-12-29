import Statement.Foundations.FiniteDecision.InversionTape

/-! # Uniform indexing of the number of variables and clauses -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem tape_vars (a : Tape) : (readTape a).vars = a.1 := by
  rw [readTape]
  split <;> rfl

theorem tape_count (a : Tape) : (readTape a).count = if 0 < a.1 then a.2.1 else 0 := by
  unfold readTape
  split <;> rfl

theorem normalized (h : 0 < n) (i : ℕ) :
    clauseNumber (unpackClause h i) = normalizeClause n i := by
  unfold unpackClause normalizeClause
  split
  · rfl
  · split <;> rfl

theorem read_position (a : Tape) (i : ℕ) :
    readNumber (readTape a) i = if i < (readTape a).count then
      normalizeClause a.1 (item a.2.2 i) else 0 := by
  unfold readTape
  split
  · dsimp only [readNumber]
    split
    · exact normalized _ _
    · rfl
  · simp [readNumber]

end BoundaryDomains.FiniteTest
