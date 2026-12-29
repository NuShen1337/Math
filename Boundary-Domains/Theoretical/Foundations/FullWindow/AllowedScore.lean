import Theoretical.Foundations.FullWindow.AllowedGraph

/-! # The added singleton increases the score by exactly one -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I : Type} {d m n b : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D P Q : Square d}

open Reader Bounds

variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n} {s : Fin m → Finset (Fin n)}

theorem Arena.pad_count (U : Table G.vertices d) : totalRank (G.padZeros U) = totalRank U := by
  have hi := sum_attach_eq_sum_dite G.vertices (fun u => (U u).rank)
  unfold totalRank
  rw [Finset.univ_eq_attach,hi]
  apply sum_congr rfl
  intro u _
  unfold Arena.padZeros
  split
  · rfl
  · exact rank_zero

theorem Arena.pad_score (U : Table G.vertices d) (hd : 0 < d) :
    score (anchored (G.padZeros U)) = 1 + score U := by
  rw [score,anchored_count,Arena.pad_count,Nat.cast_add,add_div,
    div_self (by positivity : (d:ℝ) ≠ 0)]
  rfl

end BoundaryDomains.Saturation
