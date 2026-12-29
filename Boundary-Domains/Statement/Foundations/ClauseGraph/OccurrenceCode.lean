import Statement.Foundations.ClauseGraph.ClauseInstances
import Statement.Foundations.FiniteDecision.CompilationInputs
import Statement.Foundations.FiniteTest.OrderQuery

/-! # A sign, a length-delimited variable name, and the four fields of a graph query -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Effective FiniteTest

def literalWord (l : Literal) : List Bool := l.2 :: fieldCode l.1

def formulaCode (p : Formula) : List Bool :=
  unitCode p.rows ++ (List.ofFn p.entry).flatMap literalWord

abbrev Request := Graph × ℚ

def queryCode (z : ℚ) (q : Request) : List Bool :=
  unitCode 1 ++ (ratCode z ++ (ratCode q.2 ++ graphCode q.1))

def request (p : Formula) : Request := (graph p,p.rows)

def source : Problem := ⟨Formula,formulaCode,satisfiable⟩

def orderOne (F : Coeff) (z : ℚ) : Problem :=
  ⟨Request,queryCode z,fun q => (q.2:ℝ) ≤ optimum F q.1.G.Adj 1 z⟩

def capOne (F : Coeff) (z : ℚ) : Problem :=
  ⟨Request,queryCode z,fun q => (q.2:ℝ) ≤ capped F q.1.G.Adj 1 z⟩

end BoundaryDomains.ThreeCNF
