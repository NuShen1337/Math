import Theoretical.Inverse.IndexedGraph.TranslatePrinter
import Theoretical.Inverse.GraphWords.GraphSpelling
import Theoretical.Inverse.PrintedWords.WordSchedule

/-! # From a universal program index to an actual graph tape -/

namespace BoundaryDomains.Counter

open Effective Controller

theorem graph_interpreter :
    ∃ P : Template, ∀ (e : ℕ) (L : ℕ → Graph), Prints e L → (∀ i, 0 < (L i).n) →
      ∃ T, GraphPrint (printer (P.atIndex e)) T L := by
  obtain ⟨P,hP⟩ := graph_template
  refine ⟨P,fun e L he hs => ?_⟩
  have hm := measure_body (W:=fun i => graphWord (L i)) (D:=fun i => (L i).n) (hP e L he)
  obtain ⟨S,hS⟩ := stream_of_run (W:=fun i => graphWord (L i))
    (D:=fun i => (L i).n) hm
  exact ⟨dates S,graph_spelling hS.typed hs⟩

end BoundaryDomains.Counter
