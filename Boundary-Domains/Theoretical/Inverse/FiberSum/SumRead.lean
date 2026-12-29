import Theoretical.Inverse.FiberSum.FiberGram
import Theoretical.Foundations.Tables.Compactness
import Theoretical.Foundations.Tables.Optimality

/-! # Error on an original edge after summing and rounding -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem rounded_product {A B P Q : Square d} (hp : ‖A-P‖ ≤ x) (hq : ‖B-Q‖ ≤ x)
    (hA : ‖A‖ ≤ y) (hQ : IsProjection Q) (he : ‖A*B‖ ≤ z) :
    ‖P*Q‖ ≤ x + (z + x*y) := by
  have e₁ : ‖(P-A)*Q‖ ≤ x := by
    apply (norm_mul_le _ _).trans
    rw [norm_sub_rev]
    exact (mul_le_of_le_one_right (norm_nonneg _) hQ.norm_le_one).trans hp
  have e₂ : ‖A*(Q-B)‖ ≤ x*y := by
    apply (norm_mul_le _ _).trans
    rw [norm_sub_rev,mul_comm]
    exact mul_le_mul hq hA (norm_nonneg _) ((norm_nonneg _).trans hq)
  rw [show P*Q = (P-A)*Q + (A*B + A*(Q-B)) by rw [sub_mul,mul_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add e₁ ((norm_add_le _ _).trans (add_le_add he e₂)))

theorem sum_products [Fintype W] {P Q : Table W d} (hp : ∀ i, IsProjection (P i))
    (h : ∀ i j, ‖P i * Q j‖ ≤ z) {A B : Square d} (hb : IsProjection B)
    (he : ‖(∑ i, P i)-A‖ ≤ 2*(Fintype.card W:ℝ)^2*z)
    (hf : ‖(∑ j, Q j)-B‖ ≤ 2*(Fintype.card W:ℝ)^2*z) :
    ‖A*B‖ ≤ distortion W * z := by
  have ha : ‖∑ i, P i‖ ≤ (Fintype.card W:ℝ) := by
    have hs := (norm_sum_le univ P).trans (sum_le_sum fun i _ => (hp i).norm_le_one)
    simpa using hs
  have hh : ‖(∑ i, P i)*(∑ j, Q j)‖ ≤ (Fintype.card W:ℝ)^2*z := by
    rw [Finset.sum_mul,sq]
    simp_rw [Finset.mul_sum]
    exact grid_norm _ h
  exact (rounded_product he hf ha hb hh).trans_eq (by unfold distortion; ring)

end BoundaryDomains.Minimum
