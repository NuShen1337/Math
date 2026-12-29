import Statement.Foundations.FiniteTestLoops.LoopFrame

/-! # Numbering distinct objects in order of first appearance -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

def firstVisit (q : ℕ → ℕ → Prop) (i : ℕ) : Prop := ∀ j < i, ¬ q i j

def labelCount (q : ℕ → ℕ → Prop) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if firstVisit q i then 1 else 0

def labelAt (q : ℕ → ℕ → Prop) (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if firstVisit q i ∧ labelCount q i = k then i else 0

end BoundaryDomains.Bounded
