import Theoretical.Foundations.TwoPlayers.SeparateInput
import Statement.Foundations.GameCoding.LiteratureGames
import Theoretical.Foundations.GameCoding.ComputeGameGraph
import Theoretical.Foundations.GameCoding.LabelOutputs
import Paper.Foundations.Saturation.HaltingAlternative

/-! # The effective halting family with explicit sizes and strict witnesses -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

variable {H : Games} {e i j a b : ℕ}

theorem PrintedGames.halting (h : PrintedGames H)
    (hy : ∀ e, Halt e → (H.arena e).perfect)
    (hn : ∀ e, ¬Halt e → (H.arena e).sound (1/2)) : Separated H.samples := by
  refine ⟨h.uniform,fun e => ?_⟩
  exact transfer_constant (number _ _) ((H.arena e).constant e (hy e) (hn e))

theorem MIPHalting.separated (h : MIPHalting) : ∃ F, Separated F := by
  obtain ⟨H,hH,he⟩ := h.games
  exact ⟨H.samples,hH.halting (fun e => (he e).2.1) (fun e => (he e).2.2)⟩

end BoundaryDomains.Effective
