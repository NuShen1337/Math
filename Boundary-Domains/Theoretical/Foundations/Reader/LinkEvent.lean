import Theoretical.Foundations.Reader.CellEvent

/-! # Consistency follows from the individual disagreement edges -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}

theorem Links.events_zero (h : Links R c S e) (s : Bool) :
    event R c s * event S e (!s) = 0 := by
  simp only [event,Matrix.add_mul,Matrix.mul_add,h s,add_zero]

theorem Links.equal (h : Links R c S e) (hr : Resolution K R) (hs : Resolution K S)
    (s : Bool) : event R c s = event S e s := by
  have h1 := hr.partition c
  have h2 := hs.partition e
  have hp := hr.event_right c false
  have hq := hs.event_left e false
  have h0 : event R c false * event S e true = 0 := h.events_zero false
  have h3 : event R c true * event S e false = 0 := h.events_zero true
  rw [← h2,Matrix.mul_add,h0,add_zero] at hp
  rw [← h1,Matrix.add_mul,h3,add_zero] at hq
  have ha := hp.symm.trans hq
  cases s
  · exact ha
  · rw [ha] at h1
    exact add_left_cancel (h1.trans h2.symm)

theorem Links.sign_eq (h : Links R c S e) (hr : Resolution K R) (hs : Resolution K S) :
    sign R c = sign S e := by
  rw [sign,h.equal hr hs,h.equal hr hs]
  rfl

theorem link_of_equal (hr : Resolution K R) (hs : Resolution K S)
    (h : ∀ s, event R c s = event S e s) : Links R c S e := by
  intro s t u
  have hz : event R c s * event S e (!s) = 0 := by
    rw [h,hs.exclusion]
  calc
    _ = R (position c s t) * (event R c s * event S e (!s)) *
          S (position e (!s) u) := by
      rw [← Matrix.mul_assoc (R _),hr.selects_right,Matrix.mul_assoc,hs.selects]
    _ = 0 := by rw [hz,Matrix.mul_zero,Matrix.zero_mul]

end BoundaryDomains.Reader
