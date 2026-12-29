import Paper.Inverse.EffectiveProgram.CodedGraphValues
import Statement.Inverse.EffectiveProgram.ApplyCompiler
import Paper.Inverse.EffectiveSharp.SharpOutput
import Paper.Inverse.EffectiveCubic.CubicAlgorithm
import Paper.Inverse.Assembly.Transfer

/-! # Correctness of the numbered graph algorithm -/

namespace BoundaryDomains.CodeGraph

open Compiler.SharpCode Program Factor

theorem Input.build_spec (siegel : SiegelFourSquares) (A : Input) :
    (∃ K ρ, Compiled A.expr A.diagram.G A.quota K ρ) ∧
    Readings A.diagram.G (A.quota - best .rational A.expr 0)
      (A.quota - best .complex A.expr 0) (A.quota - Program.limiting .complex A.expr) := by
  exact A.shorten_correct siegel A.diagram A.quota
    (budget_eq A.shorten.index (Equiv.refl _) A.shorten.table _)
    (output_optimum A.shorten.index (Equiv.refl _) A.shorten.table _)

theorem Input.cubic_values (siegel : SiegelFourSquares) (A : Input) (r : ℕ) :
    (A.cubic r).1.G.Connected ∧ (A.cubic r).1.G.IsRegularOfDegree 3 ∧
    r ≤ (A.cubic r).1.G.girth ∧
    Readings (A.cubic r).1.G ((A.cubic r).2 - best .rational A.expr 0)
      ((A.cubic r).2 - best .complex A.expr 0) ((A.cubic r).2 - Program.limiting .complex A.expr) := by
  obtain ⟨hc,hd,hg,⟨B,ρ,ht⟩,_⟩ := A.diagram.cubic_spec r
  have he := ht.readings (A.build_spec siegel).2
  refine ⟨hc,hd,hg,?_⟩
  simp only [Input.cubic, Nat.cast_add]
  exact ⟨he.arithmetic.trans (by ring),he.analytic.trans (by ring),he.limiting.trans (by ring)⟩

end BoundaryDomains.CodeGraph
