import Theoretical.Inverse.ArenaTransfer.CornerLoss
import Theoretical.Inverse.ArenaTransfer.GroupedSums
import Theoretical.Inverse.ArenaTransfer.CrossSums

/-! # Soundness for arbitrary matrix corners and all partial measurements -/

noncomputable section
namespace BoundaryDomains.Controller

open Matrix Finset Saturation Payment Reader Effective
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {m n d k : ℕ} {G : Arena m n} {H : Games} {f : ℕ → ℕ}

theorem expanded_sound (hs : separate G) (hl : G.sound (1/2)) :
    (expandedGame G).soundMatrix := by
  intro d P g hp hg
  rw [query_sums G g P.rank,cross_sum hs (fun i j => (g i * g j).trace.re)]
  exact partial_corner_bound hs hl hp hg

end BoundaryDomains.Controller
