import Theoretical.Foundations.Reader.SignRules

/-! # Transport of the two axes through a sign change -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}

theorem flip_mul (s : Bool) (A B : Square d) : flip s A * B = flip s (A * B) := by
  cases s <;> simp [flip]

theorem mul_flip (s : Bool) (A B : Square d) : A * flip s B = flip s (A * B) := by
  cases s <;> simp [flip]

theorem flip_neg (s : Bool) (A : Square d) : flip s (-A) = flip (!s) A := by
  cases s <;> simp [flip]

theorem transport_event (h : Resolution K R) (hl : A*K = A) (hr : K*A = A)
    (he : A * sign R c = -(sign R c * A)) (s : Bool) :
    A * event R c s = event R c (!s) * A := by
  rw [h.event_eq,h.event_eq,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
    hl,hr,mul_flip,flip_mul,he,flip_neg]

theorem commute_event (h : Resolution K R) (hl : A*K = A) (hr : K*A = A)
    (he : A * sign R c = sign R c * A) (s : Bool) :
    A * event R c s = event R c s * A := by
  rw [h.event_eq,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,hl,hr,
    mul_flip,flip_mul,he]

theorem swap_axes (h : Resolution K R) (hl : A*K = A) (hr : K*A = A)
    (ha : A * sign R .fst = -(sign R .fst * A))
    (hb : A * sign R .snd = sign R .snd * A) (s t : Bool) :
    A * R (s,t) = R (!s,t) * A := by
  rw [h.answer_eq,h.answer_eq,← Matrix.mul_assoc,transport_event h hl hr ha,
    Matrix.mul_assoc,commute_event h hl hr hb,← Matrix.mul_assoc]

end BoundaryDomains.Reader
