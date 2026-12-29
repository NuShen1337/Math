import Theoretical.Foundations.GamePerfect.TracialLoss
import Theoretical.Foundations.GameLoss.PositiveLimit

/-! # Upper bounds from the tracial game value away from saturation -/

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

theorem Arena.reverse_game (G : Arena m n) :
    soft F G.graph.Adj ≤ ((m+1:ℕ):ℝ)-1+G.syncValue := by
  simpa only [sub_sub_eq_add_sub,add_sub_right_comm] using
    (Arena.limiting (F := F) G.sync_sound)

theorem Arena.reverse_window (G : Arena m n) (hz : 0 ≤ z) (hs : 16*volume m n*z ≤ 1) :
    envelope F G.graph.Adj z ≤ ((m+1:ℕ):ℝ)-1+G.syncValue+16*(volume m n*z)^2 := by
  simpa only [sub_sub_eq_add_sub,add_sub_right_comm] using
    (Arena.window (F := F) G.sync_sound hz hs)

end BoundaryDomains.Saturation
