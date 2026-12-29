import Theoretical.Foundations.Attained.ClockPosition

/-! # Agreement of the compact equality tests with the output recognizer -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {T : Graph} {p r b : ℕ}

theorem Pattern.output (h : Pattern T p r b) (k : ℕ) (x : Word (Fin (length T.n))) :
    output T.G (x ∘ slotCode T.n) = response (compiled T p r b k) x := by
  apply Bool.eq_iff_iff.mpr
  change decide (∃ i, x ∘ slotCode T.n = start T.G i) = true ↔
    decide (accepts (length T.n) (0,0,T.n,0,b) (indexOf x)) = true
  simp only [decide_eq_true_eq,accepts,wires,Nat.mod_eq_of_lt (index_lt x),
    Nat.add_zero,Nat.zero_testBit,Bool.false_eq_true,false_or]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,i.isLt,(h.match_iff x i).mpr hi⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨⟨i,hi⟩,(h.match_iff x ⟨i,hi⟩).mp he⟩

end BoundaryDomains.Attained
