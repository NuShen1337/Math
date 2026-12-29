import Theoretical.Inverse.ContestWords.MatchSlots

/-! # The price denominator and certificate slots are computed from game data -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ}
  {w w' : List Action}

open Payment Effective
variable {C : Contest} {L : ℕ → Contest}

theorem slots_run (h : ContestData L) : Run Zero (fun i => (L i).slots) := by
  have hc : Run Zero (fun i => (L i).game.cross.card) :=
    (before_run h Run.id (h.labels.nmul h.labels)).ext (fun _ => count_slots _)
  exact (h.labels.nadd hc).nadd hc

theorem slot_run (h : ContestData L) :
    Run Zero (fun z : ℕ × ℕ × ℕ => slot (L z.1) z.2.1 z.2.2) := by
  have hn : Run Zero (fun z : ℕ × ℕ × ℕ => (L z.1).labels) := h.labels.comp Run.fst
  exact hn.nadd (before_run h Run.fst (Run.snd.right.nadd (hn.nmul Run.snd.left)))

end BoundaryDomains.Counter
