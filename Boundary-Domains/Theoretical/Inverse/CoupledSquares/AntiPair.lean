import Theoretical.Inverse.CoupledSquares.RowTransfer

/-! # Two routes through a square with opposite product signs -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Forms Reader Pauli
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}
variable {F : Coeff} {i j : Fin r} {q q' : Context r} {c e : Cell} {v : Label r}

theorem product_norm (ha : Symmetry 1 A) (hb : Symmetry 1 B) : ‖A*B‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (sign_norm hb)).trans
    (sign_norm ha))

theorem substitute {L : Square d} {x y w : ℝ}
    (hc : Symmetry 1 C) (hd : Symmetry 1 D) (hp : Symmetry 1 P)
    (ha : ‖A*B-P‖ ≤ x) (hb : ‖C*D-Q‖ ≤ y) (hm : ‖P*Q-L‖ ≤ w) :
    ‖A*B*(C*D)-L‖ ≤ x+y+w := by
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P*Q) _).trans (add_le_add
    ((mul_control (product_norm hc hd) (sign_norm hp)).trans (add_le_add ha hb)) hm)

theorem cancel_pair {L : Square d} {x y : ℝ} (ha : Symmetry 1 A) (hd : Symmetry 1 D)
    (h₁ : ‖A*B*(C*D)-(-L)‖ ≤ x) (h₂ : ‖A*C*(B*D)-L‖ ≤ y) :
    ‖B*C+C*B‖ ≤ x+y := by
  have hh : ‖A*B*(C*D)+A*C*(B*D)‖ ≤ x+y := by
    have he := (norm_add_le _ _).trans (add_le_add h₁ h₂)
    rwa [sub_neg_eq_add,show ∀ X Y : Square d, X+L+(Y-L) = X+Y from fun _ _ => by abel] at he
  let Z := A*B*(C*D)+A*C*(B*D)
  have hz : A*Z*D = B*C+C*B := by
    have h (E F : Square d) : A*(A*E*(F*D))*D = E*F := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc A A,ha.square,Matrix.one_mul,
        Matrix.mul_assoc E,Matrix.mul_assoc F,hd.square,Matrix.mul_one]
    unfold Z
    rw [Matrix.mul_add,Matrix.add_mul,h,h]
  rw [← hz]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (sign_norm hd)).trans
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (sign_norm ha)).trans hh)))

theorem flip_factors {L : Square d} {x y : ℝ}
    (ha : Symmetry 1 A) (hb : Symmetry 1 B) (hc : Symmetry 1 C) (hd : Symmetry 1 D)
    (h₁ : ‖A*C-C*A‖ ≤ x) (h₂ : ‖B*D-D*B‖ ≤ x) (hp : ‖A*C*(B*D)-L‖ ≤ y) :
    ‖C*A*(D*B)-L‖ ≤ x+x+y := by
  have h := (mul_control (A := A*C) (D := D*B) (product_norm hb hd)
    (product_norm hc ha)).trans (add_le_add h₁ h₂)
  rw [norm_sub_rev] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h hp)

end BoundaryDomains.Coupled
