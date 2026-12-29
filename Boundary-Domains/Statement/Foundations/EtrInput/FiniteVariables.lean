import Statement.Foundations.EtrInput.BinaryEquations
import Statement.Foundations.EtrInput.BinaryClauses

/-! # Finite variable sets in elementary equations and ETR-INV -/

noncomputable section
namespace BoundaryDomains.EtrInput

open FiniteTest hiding Test
open scoped Classical

/-- Only the names occurring in a formula are quantified. -/
def Arithmetic.names : Arithmetic → Finset Bits
  | .variableName i => {i}
  | .rational _ => ∅
  | .addition p q | .product p q => p.names ∪ q.names

def assign (S : Finset Bits) (z : ℝ) (x : ↥S → ℝ) (i : Bits) : ℝ :=
  if h : i ∈ S then x ⟨i,h⟩ else z

def finiteEquality (p q : Arithmetic) : Prop :=
  let S := p.names ∪ q.names
  ∃ x : ↥S → ℝ, p.eval (assign S 0 x) = q.eval (assign S 0 x)

def finiteRoot (p : Arithmetic) : Prop :=
  finiteEquality p (.rational 0)

def rowNames (p : Rows) : Finset Bits :=
  (p.flatMap fun r => [field r 0,field r 1,field r 2]).toFinset

def finiteInversion (p : Rows) : Prop :=
  ∃ x : ↥(rowNames p) → ℝ, (∀ i, 1/2 ≤ x i ∧ x i ≤ 2) ∧
    ∀ c ∈ p, Clause.holds (assign (rowNames p) 1 x) c

end BoundaryDomains.EtrInput
