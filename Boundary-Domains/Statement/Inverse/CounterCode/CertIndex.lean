import Statement.Inverse.ArenaTransfer.ContestData

/-! # Counting earlier certificates by their two numerical coordinates -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

def crosses (C : Contest) (i j : ℕ) : Prop :=
  ∃ a ∈ C.game.cross, a.1.val=i ∧ a.2.val=j

def crossesBefore (C : Contest) (k : ℕ) :=
  ∑ i ∈ range C.labels, ∑ j ∈ range C.labels,
    if crosses C i j ∧ j+C.labels*i < k then 1 else 0

def slot (C : Contest) (i j : ℕ) := C.labels+crossesBefore C (j+C.labels*i)

def inside (C : Contest) (i j : ℕ) : Prop := i<j ∧ C.ownerAt i=C.ownerAt j

end BoundaryDomains.Counter
