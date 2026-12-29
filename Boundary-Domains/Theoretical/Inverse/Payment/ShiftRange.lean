import Theoretical.Inverse.Dimension.OrthogonalSum
import Statement.Inverse.Payment.PayData

/-! # Translating a projection by an isometry inside a fixed corner -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

theorem power_left (hz : star Z*Z=1) (n : ℕ) : star (Z^n)*Z^n=1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',star_mul,mul_assoc,← mul_assoc (star Z),hz,one_mul,ih]

theorem carry_left (hz : H*Z=Z*H) (hp : H*P=P) (n : ℕ) :
    H*(Z^n*P*star (Z^n))=Z^n*P*star (Z^n) := by
  rw [← mul_assoc,← mul_assoc,(show Commute H Z from hz).pow_right n |>.eq,
    mul_assoc (Z^n) H,hp]

theorem carry_rank (D : Scale R) (hz : star Z*Z=1) (hp : IsStarProjection P) (n : ℕ) :
    IsStarProjection (Z^n*P*star (Z^n)) ∧ D.tr (Z^n*P*star (Z^n)) = D.tr P := by
  constructor
  · refine ⟨?_,?_⟩
    · change Z^n*P*star (Z^n)*(Z^n*P*star (Z^n)) = _
      rw [mul_assoc (Z^n*P),← mul_assoc (star _),← mul_assoc (star _),power_left hz,
        one_mul,← mul_assoc,mul_assoc (Z^n) P P,sq hp]
    · change star (Z^n*P*star (Z^n)) = _
      rw [star_mul,star_star,star_mul,sa hp,mul_assoc]
  · rw [D.cyclic,← mul_assoc,power_left hz,one_mul]

end BoundaryDomains.Payment
