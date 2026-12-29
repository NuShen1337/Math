import Paper.Inverse.EffectiveOrder.NumericCompilation
import Statement.Inverse.EffectiveProgram.ProgramRows
import Statement.Inverse.EffectiveCubic.NumberedGraph

/-! # From a numbered short row graph to the original program -/

namespace BoundaryDomains.CodeGraph

open Program Factor Short Compiler

variable {V J : Type} [Fintype V] [Fintype J] [Encodable V] [Encodable J]
  [IndexOrder J]

theorem describe_correct (siegel : SiegelFourSquares) (f : J → Expr V)
    (S : J → Network V) (hS : S = equations f) (c : ∀ j, Encodable (S j).Aux)
    (D : Diagram) (q : ℕ)
    (hq : q = quota (describe S c).table (2^240))
    (he : ∀ F d z, optimum F D.G.Adj d z =
      optimum F (sharpGraph (describe S c).table (2^240)) d z) :
    (∃ K ρ, Compiled f D.G q K ρ) ∧
    Readings D.G (q - best .rational f 0) (q - best .complex f 0) (q - limiting .complex f) := by
  subst S q
  have ht : ∀ j, ∀ {d} (X : Table (Wires f) d),
      ((describe (equations f) c).table j).value X = eval X (Short.shorten f j) :=
    fun j _ X => numbered_row f j X
  exact ⟨⟨_,_,numbered_compiled siegel ht he⟩,numbered_values siegel ht he⟩

theorem Input.shorten_correct (siegel : SiegelFourSquares) (A : Input)
    (D : Diagram) (q : ℕ)
    (hq : q = Compiler.quota A.shorten.table (2^240))
    (he : ∀ F d z, optimum F D.G.Adj d z =
      optimum F (sharpGraph A.shorten.table (2^240)) d z) :
    (∃ K ρ, Compiled A.expr D.G q K ρ) ∧
    Readings D.G (q - best .rational A.expr 0) (q - best .complex A.expr 0)
      (q - Program.limiting .complex A.expr) := by
  let := byCode A.J
  let := Encodable.decidableEqOfEncodable A.V
  exact describe_correct siegel A.expr _ (circuits_eq A.expr)
    (fun j => rowCircuitCode (A.expr j)) D q hq he

end BoundaryDomains.CodeGraph
