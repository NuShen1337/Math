import Theoretical.Inverse.PrintLanguage.RowComputable
import Theoretical.Inverse.GraphWords.GraphSpelling
import Theoretical.Inverse.PrintedWords.EffectiveDates

/-! # One fixed printer for a computable sequence of graphs -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Effective

theorem graph_printer {L : ℕ → Graph} (hl : Run Zero L) (hs : ∀ i, 0 < (L i).n) :
    ∃ p T, Run Zero T ∧ GraphPrint (printer p) T L := by
  obtain ⟨p,T,h⟩ := word_printer hl.order.computable (graph_computable hl)
  exact ⟨p,T,h.computable,graph_spelling h hs⟩

end BoundaryDomains.Counter
