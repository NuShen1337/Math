import Statement.Foundations.Attained.ClockData
import Theoretical.Foundations.Attained.SlotKinds

/-! # Recognition of a positive clock arc by two integers -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem positive_code (x y : Slot n) :
    (rules n).pos x y ↔ forwardArc n (slotCode n x) (slotCode n y) := by
  constructor
  · rintro ⟨i,rfl,rfl⟩
    rw [forwardArc,mark_number,test_number]
    omega
  · rintro ⟨hl,hu,he⟩
    let i : Fin n := ⟨(slotCode n x).val - width n,by omega⟩
    refine ⟨i,(slotCode n).injective (Fin.ext ?_),(slotCode n).injective (Fin.ext ?_)⟩
    · rw [mark_number]
      dsimp [i]
      omega
    · rw [test_number]
      dsimp [i]
      omega

end BoundaryDomains.Attained
