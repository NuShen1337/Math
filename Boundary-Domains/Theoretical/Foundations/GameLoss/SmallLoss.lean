import Theoretical.Foundations.GameLoss.TotalLoss

/-! # All finite orders at the same small window -/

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

theorem Arena.window (ht : G.sound ε) (hz : 0 ≤ z) (hs : 16*volume m n*z ≤ 1) :
    envelope F G.graph.Adj z ≤ ((m+1:ℕ):ℝ)-ε + 16*(volume m n*z)^2 := by
  refine envelope_le hz fun d hd L h => ?_
  obtain ⟨M,hM,hl⟩ := table_strategy h hd hz hs
  linarith [ht d hd M hM]

theorem Arena.uniform_half (ht : G.sound (1/2)) (hz : 0 ≤ z) (hs : 16*volume m n*z ≤ 1) :
    envelope F G.graph.Adj z ≤ ((m+1:ℕ):ℝ)-1/2+1/16 := by
  refine (Arena.window ht hz hs).trans (add_le_add (le_refl _) ?_)
  have hp := mul_nonneg (volume_pos m n).le hz
  have hu : 16*(volume m n*z) ≤ 1 := by rwa [← mul_assoc]
  nlinarith [mul_le_mul_of_nonneg_right hu hp]

end BoundaryDomains.Saturation
