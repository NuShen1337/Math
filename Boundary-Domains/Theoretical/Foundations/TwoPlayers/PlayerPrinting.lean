import Theoretical.Foundations.TwoPlayers.PlayerCodes
import Theoretical.Foundations.GameCoding.ComputablePairs

/-! # Disjoint question labels require only computable arithmetic -/

noncomputable section
namespace BoundaryDomains.Effective

open Finset Filter Topology
open scoped Classical ComplexOrder

open Saturation Reader Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {m n a b p q d e k : ℕ} {G : Arena m n} {A : Arena a p} {B : Arena b q}
  {t s : ℝ}

theorem PrintedGames.joined_weight {H : Games} (h : PrintedGames H)
    {X : Type} [Alphabet X] {e i j : X → ℕ} (he : Run Zero e) (hi : Run Zero i)
    (hj : Run Zero j) :
    Run Zero (fun x => H.separatePlayers.weight (e x) (i x) (j x)) := by
  have hm := h.questions.comp he
  have ht := (hi.nlt hm).and ((hm.nle hj).and (hj.nlt (hm.nadd hm)))
  have hw := h.weight.comp (he.pair (hi.pair (hj.nsub hm)))
  exact (ht.ite hw (.const 0)).ext fun x => (H.joined_weight _ _ _).symm

theorem PrintedGames.joined_bad {H : Games} (h : PrintedGames H)
    {X : Type} [Alphabet X] {e i j u v : X → ℕ} (he : Run Zero e) (hi : Run Zero i)
    (hj : Run Zero j) (hu : Run Zero u) (hv : Run Zero v) :
    Computes Zero (fun x => H.separatePlayers.bad (e x) (i x) (j x) (u x) (v x)) := by
  have hm := h.questions.comp he
  have ht := (hi.nlt hm).and ((hm.nle hj).and (hj.nlt (hm.nadd hm)))
  have hb := h.bad.comp (he.pair (hi.pair ((hj.nsub hm).pair (hu.pair hv))))
  exact (ht.and hb).ext fun x => (H.joined_bad _ _ _ _ _).symm

theorem PrintedGames.separate_players {H : Games} (h : PrintedGames H) :
    PrintedGames H.separatePlayers := by
  exact ⟨h.questions.nadd h.questions,h.answers,h.joined_weight Run.fst Run.snd.left Run.snd.right,
    h.joined_bad Run.fst Run.snd.left Run.snd.right.left Run.snd.right.right.left Run.snd.right.right.right⟩

end BoundaryDomains.Effective
