import Theoretical.Foundations.GameLoss.CrossTotal
import Theoretical.Foundations.GameLoss.CostComparison
import Theoretical.Foundations.GameLoss.VacancyBounds

/-! # The loss bound for a pair of distinct questions -/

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

theorem cross_loss (h : Fits F G.graph.Adj z L) (hr : Patched L N z) (hf : Filled N M K)
    (hxy : x ≠ y) (ht : 0 < G.weight x y) :
    (∑ a, ∑ b, G.cost M x y a b) ≤ missing L + 16*(volume m n*z)^2*d := by
  refine (hf.pair_le hr.row G x y).trans ?_
  rw [add_assoc,add_comm]
  exact add_le_add (hr.two_missing (h.proj none) hxy) (cross_total h hr hxy ht)

end BoundaryDomains.Saturation
