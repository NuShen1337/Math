import Theoretical.Foundations.FullWindow.WideStrategy
import Paper.Foundations.Saturation.ReverseGame

/-! # The reverse game estimate throughout the open clique window -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I : Type} {d m n b : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D P Q : Square d}

open Reader Bounds

variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n} {s : Fin m → Finset (Fin n)}

theorem Arena.full_window (ht : G.sound ε) (hz : 0 ≤ z) (hs : ((n:ℝ)-1)*z < 1) :
    envelope F G.graph.Adj z ≤ ((m+1:ℕ):ℝ)-ε + (n:ℝ)^2*(4*n-3)^2*z^2 := by
  refine envelope_le hz fun d hd L h => ?_
  obtain ⟨M,hM,hl⟩ := table_strategy_full h hd hz hs
  linarith [ht d hd M hM]

theorem Arena.reverse_full_window (G : Arena m n) (hz : 0 ≤ z) (hs : ((n:ℝ)-1)*z < 1) :
    envelope F G.graph.Adj z ≤ ((m+1:ℕ):ℝ)-1+G.syncValue + (n:ℝ)^2*(4*n-3)^2*z^2 := by
  simpa only [sub_sub_eq_add_sub,add_sub_right_comm] using
    (Arena.full_window (F := F) G.sync_sound hz hs)

end BoundaryDomains.Saturation
