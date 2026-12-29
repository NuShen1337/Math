import Statement.Foundations.FiniteDecision.InversionData
import Statement.Inverse.Shortening.EightData
import Statement.Foundations.EffectiveGraphs.GraphCombinators

/-! # The numbered output of the eleven-axis compiler -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open Effective

abbrev Rows (p : Inversion) :=
  Fin (rows (presentation p.clause)).length → Row (Wires (presentation p.clause))

/-- An output must have exactly the letters and edges printed by the two
combinatorial constructions. Vertex numbering may vary. -/
def Printed (p : Inversion) (T : Graph) : Prop :=
  ∃ r : Rows p, ∃ H : SimpleGraph (GlobalGraph r),
    ∃ e : GlobalGraph r ≃ Fin T.n,
      (∀ j, List.ofFn (r j).word = (rows (presentation p.clause))[j].letters) ∧
      (∀ x y, H.Adj x y ↔ globalEdge r x y ∨ globalEdge r y x) ∧ label H e = T

def vertexBound (u : ℕ) :=
  11 * quotaBound (u+1) (costBound u u)

def bitsBound (u : ℕ) :=
  vertexBound u + 1 + vertexBound u * vertexBound u

def hardLengths (p : Inversion) (T : Graph) : Prop :=
  (graphCode T).length ≤ bitsBound (inversionCode p).length

def hardScores (p : Inversion) (T : Graph) : Prop :=
  let t := (T.n : ℝ) / 11
  (∀ d, 0 < d →
    (t ≤ optimum .complex T.G.Adj d 0 ↔ yesInversion p ∧ 11 ∣ d) ∧
    (t ≤ optimum .real T.G.Adj d 0 ↔ yesInversion p ∧ 22 ∣ d)) ∧
  (¬yesInversion p → soft .complex T.G.Adj < t)

end BoundaryDomains.FiniteTest
