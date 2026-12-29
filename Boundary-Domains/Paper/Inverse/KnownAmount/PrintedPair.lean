import Paper.Inverse.KnownAmount.PairValues
import Paper.Inverse.ContestSeries.HaltingDegree

/-! # A uniform output of the cubic graph and its integer shift -/

noncomputable section
namespace BoundaryDomains.CodeGraph

open Program Joint Counter Discount Effective
open scoped Classical

theorem pair_algorithm (siegel : Factor.SiegelFourSquares) (hm : MIPHalting) :
    ∃ P : Template, ∀ e : ℕ, ∃ u : ℝ, Price (listed e) u ∧ Liouville (4-u) ∧
      (∀ X, Reads X (4-u) ↔ Computes X (listed e)) ∧ ∀ r : ℕ,
      let Z := pairGraph P e r
      Z.1.G.Connected ∧ Z.1.G.IsRegularOfDegree 3 ∧ r ≤ Z.1.G.girth ∧
        (∀ d : ℕ, 0 < d → optimum .rational Z.1.G.Adj d 0 = Z.2) ∧
        strict .complex Z.1.G.Adj = Z.2+4-u ∧ soft .complex Z.1.G.Adj = Z.2+4 := by
  obtain ⟨P,hP⟩ := all_inputs siegel hm
  refine ⟨P,fun e => ?_⟩
  obtain ⟨u,_,hu,_,hA⟩ := hP e
  exact ⟨u,hu,reflected_liouville hu.liouville,reflected_degree hu,
    (tape (P.atIndex e) false).pair_values siegel hA hu.lower hu.upper⟩

end BoundaryDomains.CodeGraph
