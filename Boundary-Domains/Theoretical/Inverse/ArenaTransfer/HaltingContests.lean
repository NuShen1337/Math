import Theoretical.Foundations.TwoPlayers.SeparateInput
import Theoretical.Inverse.ArenaTransfer.ContestAnswers
import Theoretical.Inverse.ArenaTransfer.ContestVerdict

/-! # A computable stream of games with verdicts for the selected programs -/

noncomputable section
namespace BoundaryDomains.Controller

open Matrix Finset Saturation Payment Reader Effective
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {m n d k : ℕ} {G : Arena m n} {H : Games} {f : ℕ → ℕ}

theorem halting_contests (h : MIPHalting) (hf : Run Zero f) :
    ∃ L : ℕ → Contest, ContestData L ∧ ∀ i, (L i).Decides (decide (Halt (f i))) := by
  obtain ⟨H,hH,hs⟩ := h.games
  refine ⟨contestSeries H f,contestData hH hf,fun i => ?_⟩
  obtain ⟨sep,hy,hn⟩ := hs (f i)
  exact contest_decides (f i) sep hy hn

end BoundaryDomains.Controller
