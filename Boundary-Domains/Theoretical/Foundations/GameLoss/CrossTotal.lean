import Theoretical.Foundations.GameLoss.CrossRows

/-! # Question count pays for the cross-term coefficient -/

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

theorem cross_total (h : Fits F G.graph.Adj z L) (hr : Patched L N z)
    (hxy : x ≠ y) (ht : 0 < G.weight x y) :
    (∑ a, ∑ b, G.cost N x y a b) ≤ 16*(volume m n*z)^2*d := by
  have hx : 2*(n:ℝ) ≤ volume m n := Arena.two_rows hxy
  have hc : 51*(n:ℝ)^2 ≤ 16*(volume m n)^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2*(n:ℝ)) hx 2]
  rw [mul_pow,← mul_assoc (16:ℝ)]
  exact (raw_cross h hr hxy ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
      (Nat.cast_nonneg d))

end BoundaryDomains.Saturation
