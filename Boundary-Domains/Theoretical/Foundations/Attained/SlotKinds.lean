import Statement.Foundations.Attained.InstanceMap

/-! # Values and kinds of slot numbers -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem slot_split (x : Slot n) :
    (∃ i, x = tick i) ∨ (∃ i, x = mark i) ∨ ∃ i, x = test i := by
  obtain ⟨a,rfl⟩ := toLex.surjective x
  rcases a with i|b
  · exact .inl ⟨i,rfl⟩
  obtain ⟨c,rfl⟩ := toLex.surjective b
  rcases c with i|j
  · exact .inr (.inl ⟨i,rfl⟩)
  · exact .inr (.inr ⟨j,rfl⟩)

theorem tick_number (i : Fin (width n)) : (slotCode n (tick i)).val = i.val := by
  rfl

theorem mark_number (i : Fin n) : (slotCode n (mark i)).val = width n + i.val := by
  rfl

theorem test_number (i : Fin n) : (slotCode n (test i)).val = width n + (n+i.val) := by
  rfl

theorem same_tick (i : Fin (width n)) (j : Fin n) : tick i < mark j :=
  Sum.Lex.inl_lt_inr _ _

theorem same_test (i : Fin (width n)) (j : Fin n) : tick i < test j :=
  Sum.Lex.inl_lt_inr _ _

theorem mark_test (i j : Fin n) : mark i < test j :=
  Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ _)

end BoundaryDomains.Attained
