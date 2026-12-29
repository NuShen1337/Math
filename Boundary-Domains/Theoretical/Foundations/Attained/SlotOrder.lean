import Theoretical.Foundations.Attained.SlotKinds

/-! # The explicit numbering agrees with the lexicographic slot order -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem slot_mono (n : ℕ) : StrictMono (slotCode n) := by
  intro x y h
  rcases slot_split x with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩ <;>
    rcases slot_split y with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
  · change i < j
    exact Sum.Lex.inl_lt_inl_iff.mp h
  · rw [Fin.lt_def,tick_number,mark_number]
    omega
  · rw [Fin.lt_def,tick_number,test_number]
    omega
  · exact ((same_tick j i).not_gt h).elim
  · have hij : i < j := Sum.Lex.inl_lt_inl_iff.mp (Sum.Lex.inr_lt_inr_iff.mp h)
    rw [Fin.lt_def,mark_number,mark_number]
    omega
  · rw [Fin.lt_def,mark_number,test_number]
    omega
  · exact ((same_test j i).not_gt h).elim
  · exact ((mark_test j i).not_gt h).elim
  · have hij : i < j := Sum.Lex.inr_lt_inr_iff.mp (Sum.Lex.inr_lt_inr_iff.mp h)
    rw [Fin.lt_def,test_number,test_number]
    omega

end BoundaryDomains.Attained
