import Theoretical.Foundations.GameLoss.CrossEntry

/-! # The aggregate cost of the rejected blocks of a question pair -/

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

theorem raw_cross (h : Fits F G.graph.Adj z L) (hr : Patched L N z)
    (hxy : x ≠ y) (ht : 0 < G.weight x y) :
    (∑ a, ∑ b, G.cost N x y a b) ≤ 51*(n:ℝ)^2*z^2*d := by
  have h₀ := sum_le_sum (s := univ) fun a _ =>
    sum_le_sum (s := univ) fun b _ => cross_entry h hr hxy ht a b
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₀
  refine h₀.trans ?_
  have hx := mul_le_mul_of_nonneg_left (hr.row_cost x) (Nat.cast_nonneg (α := ℝ) n)
  have hy := mul_le_mul_of_nonneg_left (hr.row_cost y) (Nat.cast_nonneg (α := ℝ) n)
  linarith

end BoundaryDomains.Saturation
