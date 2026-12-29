import Theoretical.Inverse.ArenaTransfer.ContestPerfect
import Theoretical.Inverse.ArenaTransfer.ContestSound

/-! # Compiling the halting alternatives into the controller's two obligations -/

noncomputable section
namespace BoundaryDomains.Controller

open Matrix Finset Saturation Payment Reader Effective
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {m n d k : ℕ} {G : Arena m n} {H : Games} {f : ℕ → ℕ}

theorem contest_decides (e : ℕ) (hs : separate G)
    (hy : Halt e → G.perfect) (hn : ¬Halt e → G.sound (1/2)) :
    (expandContest G).Decides (decide (Halt e)) := by
  constructor
  · intro h
    exact expanded_sound hs (hn (of_decide_eq_false h))
  · intro h
    exact expanded_perfect (hy (of_decide_eq_true h))

end BoundaryDomains.Controller
