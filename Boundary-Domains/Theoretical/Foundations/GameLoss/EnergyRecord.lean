import Theoretical.Foundations.GameLoss.RowEnergy

/-! # Total correction cost for one question -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

open Bounds

variable {N K : Strategy m n d}

theorem Patched.row_cost (h : Patched L N z) (x : Fin m) :
    (∑ a, energy (N x a-answers L x a)) ≤ 8*n*z^2*d := by
  refine (sum_le_sum (s := univ) fun a _ => h.error x a).trans ?_
  rw [← mul_sum,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.row_bound x) (by positivity)

theorem Patched.term_nonneg (h : Patched L N z) (G : Arena m n)
    (x y : Fin m) (a b : Fin n) : 0 ≤ G.cost N x y a b := by
  rw [Arena.cost]
  split
  · rw [← pair_as_trace ((h.row x).proj a)]
    exact overlap_nonneg ((h.row x).proj a) ((h.row y).proj b)
  · exact le_rfl

end BoundaryDomains.Saturation
