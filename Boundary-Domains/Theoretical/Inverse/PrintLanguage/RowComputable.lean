import Statement.Inverse.CounterCode.GraphLetters
import Theoretical.Inverse.PrintLanguage.EdgeWords
import Theoretical.Foundations.EffectiveGraphs.EdgeRead

/-! # Computability of the complete graph word -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Effective

theorem graph_computable {L : ℕ → Graph} (hl : Run Zero L) :
    Computable (fun i => graphWord (L i)) := by
  have hn := hl.order
  have he : Computes Zero (fun z : ℕ × ℕ × ℕ => (L z.1).edge z.2.1 z.2.2) :=
    (hl.comp Run.fst).edge Run.snd.left Run.snd.right
  have hp := edge_words (p:=fun i => (L i).edge) hn he
  exact compute_compose (xs:=fun i => graphTests (L i))
    (spell_append (spell_append (compute_shifts hn.computable)
      (compute_squares hn.computable)) hp) hn.computable

end BoundaryDomains.Counter
