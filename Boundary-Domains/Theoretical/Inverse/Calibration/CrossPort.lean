import Theoretical.Inverse.Calibration.PathAssign
import Theoretical.Inverse.SharedReader.SignedOutputs

/-! # A graph test is exactly a two-coordinate equation -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L : Type} {F G : I → R} {b : ℝ}

variable [Algebra ℂ R]

theorem Between.swap_port (U P Q : R) (s : Bool) : port P Q U s = port Q P (star U) s := by
  rw [port,port,star_star,add_comm P Q,add_comm U]

theorem Between.port_row (h : Between P Q U) (hp : IsStarProjection P)
    (hq : IsStarProjection Q) (he : P*Q=0) (s : Bool) :
    Q * port P Q U s = (2:ℂ)⁻¹ • (Q + Free.signed s U) := by
  have hx := rev hp hq he
  have hv : Q*star U=0 := kill (sq hq) h.symm.tgt hx
  cases s <;> simp [port,Free.signed,mul_add,hx,sq hq,h.tgt,hv]

theorem Between.vanish (h : Between P Q U) (hp : IsStarProjection P)
    (hq : IsStarProjection Q) (he : P*Q=0) (s : Bool) (X : R) :
    port P Q U s * X = 0 ↔ Q*X = Free.signed (!s) U * (P*X) := by
  have hn : (2:ℂ)⁻¹ ≠ 0 := by norm_num
  constructor
  · intro hx
    have ha := congrArg (fun T => Q*T) hx
    change Q*(port P Q U s*X) = Q*0 at ha
    rw [← mul_assoc,h.port_row hp hq he,smul_mul_assoc,mul_zero,
      smul_eq_zero,or_iff_right hn,add_mul,signed_right] at ha
    rw [signed_right,← mul_assoc,h.src]
    cases s <;> simpa [Free.signed,eq_neg_iff_add_eq_zero,sub_eq_add_neg] using
      (eq_neg_of_add_eq_zero_left ha)
  · intro hx
    rw [signed_right,← mul_assoc,h.src] at hx
    have hb : star U * X = Free.signed (!s) (P*X) := by
      rw [← h.symm.src,mul_assoc,hx]
      cases s <;> simp [Free.signed,← mul_assoc,h.left]
    rw [port,smul_mul_assoc,add_mul,add_mul,signed_right,add_mul,hx,hb]
    apply (show ∀ Y : R, Y = 0 → (2:ℂ)⁻¹ • Y = 0 from fun Y e => by rw [e,smul_zero])
    cases s <;> simp only [Free.signed,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] <;> abel

end BoundaryDomains.Free
