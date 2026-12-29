import Statement.Foundations.Attained.PatternData
import Theoretical.Foundations.Attained.NegativeCode
import Theoretical.Foundations.Attained.SlotOrder
import Theoretical.Foundations.Alternation.ClockOrder

/-! # Both sign matrices of the compiled board -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {T : Graph} {p r b : ℕ}

theorem Pattern.positive (h : Pattern T p r b) (k : ℕ) (x y : Slot T.n) :
    (rules T.n).pos x y ↔
      (signed (compiled T p r b k)).pos (slotCode T.n x) (slotCode T.n y) := by
  have he := h.pos _ (slotCode T.n x).isLt _ (slotCode T.n y).isLt
  exact ⟨fun s => ⟨slot_mono _ (acyclic _ x y (.inl s)),he.mpr ((positive_code x y).mp s)⟩,
    fun s => (positive_code x y).mpr (he.mp s.2)⟩

theorem Pattern.negative (h : Pattern T p r b) (k : ℕ) (x y : Slot T.n) :
    (rules T.n).neg x y ↔
      (signed (compiled T p r b k)).neg (slotCode T.n x) (slotCode T.n y) := by
  have he := h.neg _ (slotCode T.n x).isLt _ (slotCode T.n y).isLt
  exact ⟨fun s => ⟨slot_mono _ (acyclic _ x y (.inr s)),he.mpr ((negative_code x y).mp s)⟩,
    fun s => (negative_code x y).mpr (he.mp s.2)⟩

end BoundaryDomains.Attained
