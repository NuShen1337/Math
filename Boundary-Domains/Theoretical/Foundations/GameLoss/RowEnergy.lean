import Theoretical.Foundations.GameLoss.PartialEnergy
import Theoretical.Foundations.GameRepair.GameRepair

/-! # A single repaired family with rank-sensitive Frobenius bounds -/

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

theorem repair_answers (h : Fits F G.graph.Adj z L) (hz : 0 ≤ z)
    (hs : 16*volume m n*z ≤ 1) : ∃ N, Patched L N z := by
  choose N hn hr he using fun x => correct_answer_row h hz hs x
  refine ⟨N,⟨hn,hr,?_⟩⟩
  intro x a
  refine (repaired_energy (P := answers L x a) (h.proj _) ((hn x).proj a)
    (hr x a) (he x a)).trans_eq ?_
  ring

theorem Patched.sum_ranks (h : Patched L N z) (x : Fin m) :
    totalRank (N x) = totalRank (answers L x) := by
  exact sum_congr rfl (fun a _ => h.ranks x a)

theorem Patched.row_bound (h : Patched L N z) (x : Fin m) :
    totalRank (N x) ≤ d := by
  rw [← (h.row x).rank_total]
  simpa using Matrix.rank_le_card_width (∑ a, N x a)

end BoundaryDomains.Saturation
