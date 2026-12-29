import Statement.Foundations.ClauseGraph.OccurrenceCode
import Statement.Foundations.EtrInput.BitRecords

/-! # Reading an occurrence by its offset in the list of literals -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Effective FiniteTest

def advance (w : List Bool) (i : ℕ) : ℕ :=
  EtrInput.afterField w (i+1)

def position (p : Formula) : ℕ → ℕ :=
  EtrInput.start literalWord (unitCode p.rows) (List.ofFn p.entry)

def probe (p : Formula) (j : ℕ) : Literal :=
  (EtrInput.wordAt (formulaCode p) (position p j + 1),
    (formulaCode p)[position p j]?.getD false)

def conflictAt (p : Formula) (i j : ℕ) : Prop :=
  i ≠ j ∧ (i/3 = j/3 ∨ (probe p i).1 = (probe p j).1 ∧
    (probe p i).2 ≠ (probe p j).2)

end BoundaryDomains.ThreeCNF
