import Theoretical.Foundations.GameAlgorithms.GameConversion
import Theoretical.Foundations.TwoPlayers.PlayerPrinting
import Theoretical.Foundations.TwoPlayers.PlayerLoss
import Theoretical.Foundations.TwoPlayers.HaltingStrategies
import Theoretical.Foundations.GameCoding.GameHypotheses

/-! # The vector-game theorem gives the separated tracial input -/

noncomputable section
namespace BoundaryDomains.Effective

open Finset Filter Topology
open scoped Classical ComplexOrder

open Saturation Reader Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {m n a b p q d e k : ℕ} {G : Arena m n} {A : Arena a p} {B : Arena b q}
  {t s : ℝ}

theorem MIPHalting.games (h : MIPHalting) :
    ∃ H : Games, PrintedGames H ∧ ∀ e, separate (H.arena e) ∧
      (Halt e → (H.arena e).perfect) ∧ (¬Halt e → (H.arena e).sound (1/2)) := by
  obtain ⟨H,hp,hH⟩ := h.vector_games execute_partrec
  refine ⟨H.separatePlayers,halting_from_vector_games _ hp.printed.separate_players
    (fun _ => separate_joined _) ?_ ?_⟩
  · intro e he
    obtain ⟨d,M,N,hm,hn,T,ht,hmc,hnc,hl⟩ := (hH e).1 he
    exact ⟨d,joinedPlayers M N,joined_measurement hm hn,T,ht,joined_consistent hmc hnc,
      joined_exact hl⟩
  · intro e he
    exact joined_soundness ((hH e).2 he)

end BoundaryDomains.Effective
