import Paper.Inverse.EffectiveProgram.GraphCompiler

/-! # The graph algorithm is fixed before the program index is supplied -/

namespace BoundaryDomains.CodeGraph

open Counter Controller Effective

theorem series_algorithm (siegel : Factor.SiegelFourSquares) :
    ∃ P : Template, ∀ (e : ℕ) (L : ℕ → Graph), Prints e L → (∀ i, 0 < (L i).n) →
      ∀ r : ℕ, let p := P.atIndex e
      let Z := seriesGraph p r
      Z.1.G.Connected ∧ Z.1.G.IsRegularOfDegree 3 ∧ r ≤ Z.1.G.girth ∧
        ∃ hh : KeepsPrinting p, Run Zero (timestamp p hh) ∧
          OneSeries Z.1.G Z.2 (discount p true) (timestamp p hh) L := by
  obtain ⟨P,hP⟩ := graph_interpreter
  refine ⟨P,fun e L he hs r => ?_⟩
  obtain ⟨T,ht⟩ := hP e L he hs
  exact printer_readings siegel ht r

end BoundaryDomains.CodeGraph
