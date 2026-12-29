import Statement.Bounds.EndpointTest.EdgeCosts
import Theoretical.Inverse.Programs.TraceThreshold

/-! # Nonnegativity of trace and a threshold on lost columns -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem lost_fraction (M : Square s) (hs : 0 < s) (η : ℝ) :
    η^2 * (1 - (((s - badCount M η : ℕ) : ℝ) / s)) ≤ hsSquare M := by
  have h : badCount M η ≤ s := by
    unfold badCount
    exact (card_filter_le _ _).trans (by simp)
  rw [Nat.cast_sub h,sub_div,div_self (by positivity),sub_sub_cancel]
  exact (hs_threshold M η hs).1

theorem pay_missing (hs : 0 < s) (M : Square s) (η : ℝ) (hx : 0 < x)
    (h : x * (((s - badCount M η : ℕ) : ℝ) / s) ≤ y) :
    η^2 * (x-y) / x ≤ hsSquare M := by
  apply le_trans _ (lost_fraction M hs η)
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg η)
  rw [div_le_iff₀ hx]
  linarith

end BoundaryDomains.Bounds.Capacity
