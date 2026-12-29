import Theoretical.Foundations.GameLoss.AnchorRow

/-! # The same quadratic estimate includes diagonal questions -/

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

theorem Arena.anchor_factor (G : Arena m n) : 27*(n:ℝ) ≤ 16*(volume m n)^2 := by
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast G.questions
  have hm : (n:ℝ)+1 ≤ volume m n := by
    unfold volume
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1) hm 2]

theorem anchor_loss (h : Fits F G.graph.Adj z L) (hr : Patched L N z) (hf : Filled N M K)
    (ht : 0 < G.weight x x) :
    (∑ a, ∑ b, G.cost M x x a b) ≤ missing L + 16*(volume m n*z)^2*d := by
  rw [mul_pow,← mul_assoc (16:ℝ)]
  refine (anchor_row h hr hf ht).trans (add_le_add (le_refl _) ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right G.anchor_factor (sq_nonneg _))
    (Nat.cast_nonneg _)

end BoundaryDomains.Saturation
