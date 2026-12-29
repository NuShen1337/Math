import Theoretical.Inverse.ArenaTransfer.ContestRun

/-! # Uniform transfer of effective game data along a computable sequence -/

noncomputable section
namespace BoundaryDomains.Controller

open Matrix Finset Saturation Payment Reader Effective
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {m n d k : ℕ} {G : Arena m n} {H : Games} {f : ℕ → ℕ}

theorem contestData (h : PrintedGames H) (hf : Run Zero f) :
    ContestData (contestSeries H f) := by
  exact ⟨(h.questions.comp hf).nmul (h.answers.comp hf),h.questions.comp hf,
    owner_run h (hf.comp Run.fst) Run.snd,
    cross_run h (hf.comp Run.fst) Run.snd.left Run.snd.right⟩

end BoundaryDomains.Controller
