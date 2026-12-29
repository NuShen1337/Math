import Statement.Foundations.Reader.ReaderData
import Theoretical.Foundations.Costs.SupportBasis

/-! # Binary events in a four-answer partition -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}

theorem Resolution.mul (h : Resolution K R) (i j : Answer) :
    R i * R j = if i = j then R i else 0 := by
  split
  · subst j
    exact (h.proj i).idem
  · exact h.orth _ _ (by assumption)

theorem Resolution.answer_right (h : Resolution K R) (i : Answer) : R i * K = R i := by
  rw [← h.full]
  rcases i with ⟨_|_,_|_⟩ <;> simp [total,Matrix.mul_add,h.mul]

theorem Resolution.answer_left (h : Resolution K R) (i : Answer) : K * R i = R i := by
  rw [← h.full]
  rcases i with ⟨_|_,_|_⟩ <;> simp [total,Matrix.add_mul,h.mul]

theorem Resolution.proj_total (h : Resolution K R) : IsProjection K := by
  constructor
  · rw [← h.full]
    simp only [total,conjTranspose_add,(h.proj _).hermitian]
  · conv_lhs => lhs; rw [← h.full]
    simp only [total,Matrix.add_mul,h.answer_right]
    exact h.full

theorem Resolution.partition (h : Resolution K R) (c : Cell) :
    event R c false + event R c true = K := by
  rw [← h.full]
  cases c <;> simp [total,event,position] <;> abel

theorem Resolution.event_left (h : Resolution K R) (c : Cell) (s : Bool) :
    K * event R c s = event R c s := by
  rw [event,Matrix.mul_add,h.answer_left,h.answer_left]

theorem Resolution.event_right (h : Resolution K R) (c : Cell) (s : Bool) :
    event R c s * K = event R c s := by
  rw [event,Matrix.add_mul,h.answer_right,h.answer_right]

theorem Resolution.event_proj (h : Resolution K R) (c : Cell) (s : Bool) :
    IsProjection (event R c s) := by
  constructor
  · rw [event,conjTranspose_add,(h.proj _).hermitian,(h.proj _).hermitian]
  · cases c <;> cases s <;> simp [event,position,Matrix.mul_add,Matrix.add_mul,h.mul]

theorem Resolution.exclusion (h : Resolution K R) (c : Cell) (s : Bool) :
    event R c s * event R c (!s) = 0 := by
  cases c <;> cases s <;> simp [event,position,Matrix.mul_add,Matrix.add_mul,h.mul]

theorem Resolution.selects (h : Resolution K R) (c : Cell) (s t : Bool) :
    event R c s * R (position c s t) = R (position c s t) := by
  cases c <;> cases s <;> cases t <;> simp [event,position,Matrix.add_mul,h.mul]

theorem Resolution.selects_right (h : Resolution K R) (c : Cell) (s t : Bool) :
    R (position c s t) * event R c s = R (position c s t) := by
  have e := congrArg Matrix.conjTranspose (h.selects c s t)
  rwa [conjTranspose_mul,(h.proj _).hermitian,(h.event_proj c s).hermitian] at e

end BoundaryDomains.Reader
