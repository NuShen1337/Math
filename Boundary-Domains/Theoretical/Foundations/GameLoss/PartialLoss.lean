import Theoretical.Foundations.GameLoss.LossControl

/-! # The one-half soundness charge for partial answer rows -/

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

theorem Arena.partial_loss (hs : G.sound (1/2)) (hz : ∀ x, G.weight x x = 0)
    (hd : 0 < d) (hm : ∀ x, Clique (M x)) :
    (d:ℝ)/2 ≤ (∑ x, ((d:ℝ) - ∑ a, ((M x a).rank:ℝ))) +
      ∑ x, ∑ y, ∑ a, ∑ b, if G.rejects x y a b then (M x a*M y b).trace.re else 0 := by
  rw [show (d:ℝ)/2 = 1/2*(d:ℝ) by ring]
  exact Arena.partial_deficit hs hz hd hm

end BoundaryDomains.Saturation
