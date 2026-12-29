import Theoretical.Foundations.Reader.CellEvent

/-! # The involutions and the two cell products -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}

theorem Resolution.sign_star (h : Resolution K R) (c : Cell) :
    (sign R c)ᴴ = sign R c := by
  rw [sign,conjTranspose_sub,(h.event_proj _ _).hermitian,(h.event_proj _ _).hermitian]

theorem Resolution.sign_left (h : Resolution K R) (c : Cell) :
    K * sign R c = sign R c := by
  rw [sign,Matrix.mul_sub,h.event_left,h.event_left]

theorem Resolution.sign_right (h : Resolution K R) (c : Cell) :
    sign R c * K = sign R c := by
  rw [sign,Matrix.sub_mul,h.event_right,h.event_right]

theorem Resolution.sign_square (h : Resolution K R) (c : Cell) :
    sign R c * sign R c = K := by
  have h0 : event R c false * event R c true = 0 := h.exclusion c false
  have h1 : event R c true * event R c false = 0 := h.exclusion c true
  rw [sign,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,(h.event_proj _ _).idem,
    (h.event_proj _ _).idem,h0,h1]
  simpa using h.partition c

theorem Resolution.event_eq (h : Resolution K R) (c : Cell) (s : Bool) :
    event R c s = (2:ℂ)⁻¹ • (K + flip s (sign R c)) := by
  rw [← h.partition c,sign]
  symm
  apply (inv_smul_eq_iff₀ (by norm_num : (2:ℂ) ≠ 0)).mpr
  rw [two_smul]
  cases s <;> simp [flip]
  abel

theorem Resolution.answer_eq (h : Resolution K R) (s t : Bool) :
    R (s,t) = event R .fst s * event R .snd t := by
  cases s <;> cases t <;> simp [event,position,Matrix.add_mul,Matrix.mul_add,h.mul]

theorem Resolution.pair_sign (h : Resolution K R) :
    sign R .fst * sign R .snd = sign R .pair := by
  simp [sign,event,position,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,h.mul]
  abel

theorem Resolution.sign_comm (h : Resolution K R) :
    sign R .snd * sign R .fst = sign R .fst * sign R .snd := by
  have he := congrArg Matrix.conjTranspose h.pair_sign
  rwa [conjTranspose_mul,h.sign_star,h.sign_star,h.sign_star,← h.pair_sign] at he

theorem odd_sign (R : Question d) : sign R .odd = -sign R .pair := by
  simp [sign,event,position]

theorem Resolution.first_third (h : Resolution K R) :
    sign R .fst * sign R .pair = sign R .snd := by
  rw [← h.pair_sign,← Matrix.mul_assoc,h.sign_square,h.sign_left]

theorem Resolution.second_third (h : Resolution K R) :
    sign R .snd * sign R .pair = sign R .fst := by
  rw [← h.pair_sign,← h.sign_comm,← Matrix.mul_assoc,h.sign_square,h.sign_left]

theorem Resolution.third_first (h : Resolution K R) :
    sign R .pair * sign R .fst = sign R .snd := by
  rw [← h.pair_sign,← h.sign_comm,Matrix.mul_assoc,h.sign_square,h.sign_right]

theorem Resolution.third_second (h : Resolution K R) :
    sign R .pair * sign R .snd = sign R .fst := by
  rw [← h.pair_sign,Matrix.mul_assoc,h.sign_square,h.sign_right]

end BoundaryDomains.Reader
