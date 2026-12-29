import Theoretical.Inverse.Payment.ShiftRange

/-! # Orthogonality of the first n translates -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

theorem carry_disjoint (hz : star Z*Z=1) (h : ∀ j ∈ (range n).erase 0, P*Z^j*P=0) {a b : ℕ}
    (hab : a < b) (hb : b < n) :
    Z^a*P*star (Z^a)*(Z^b*P*star (Z^b)) = 0 := by
  have hv := h (b-a) (mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩)
  have he : star (Z^a)*Z^b = Z^(b-a) := by
    have hg : Z^b = Z^a * Z^(b-a) := by rw [← pow_add,Nat.add_sub_of_le hab.le]
    rw [hg,← mul_assoc,power_left hz,one_mul]
  rw [← mul_assoc,← mul_assoc,mul_assoc (Z^a*P),he,mul_assoc (Z^a),mul_assoc (Z^a),
    hv,mul_zero,zero_mul]

theorem carry_family (D : Scale R) (hz : star Z*Z=1) (hp : IsStarProjection P)
    (h : ∀ j ∈ (range n).erase 0, P*Z^j*P=0) :
    Free.Family (fun i : Fin n => Z^i.val*P*star (Z^i.val)) := by
  refine ⟨fun i => (carry_rank D hz hp i.val).1,?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hl|hl
  · exact carry_disjoint hz h hl j.isLt
  · exact rev (carry_rank D hz hp _).1 (carry_rank D hz hp _).1
      (carry_disjoint hz h hl i.isLt)

end BoundaryDomains.Payment
