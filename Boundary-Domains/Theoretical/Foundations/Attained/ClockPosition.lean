import Theoretical.Foundations.Attained.ClockValue

/-! # Reading one reversed bit of the pattern matrix -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {T : Graph} {p r b : ℕ}

theorem Pattern.required (h : Pattern T p r b) (i : Fin T.n) (s : Slot T.n) :
    b.testBit (Nat.pair i.val (length T.n-1-(slotCode T.n s).val)) = start T.G i s := by
  apply Bool.eq_iff_iff.mpr
  have hl := (slotCode T.n s).isLt
  rw [h.rows i.val i.isLt _ (by omega),startBit,
    show length T.n-1-(length T.n-1-(slotCode T.n s).val) = (slotCode T.n s).val by omega,
    start_true]

theorem Pattern.match_iff (h : Pattern T p r b)
    (x : Word (Fin (length T.n))) (i : Fin T.n) :
    (∀ j < length T.n, (indexOf x).testBit j = b.testBit (Nat.pair i j)) ↔
      x ∘ slotCode T.n = start T.G i := by
  constructor
  · intro ha
    ext s
    have hl := (slotCode T.n s).isLt
    rw [← h.required i s,← ha _ (by omega)]
    exact (congrFun (read_index x) (slotCode T.n s)).symm
  · intro he j hj
    obtain ⟨s,hs⟩ := (slotCode T.n).surjective ⟨length T.n-1-j,by omega⟩
    have h₁ := h.required i s
    have h₂ := congrFun (read_index x) (slotCode T.n s)
    rw [← he] at h₁
    simp only [Function.comp_apply,digits,hs,
      show length T.n-1-(length T.n-1-j) = j by omega] at h₁ h₂
    exact h₂.trans h₁.symm

end BoundaryDomains.Attained
