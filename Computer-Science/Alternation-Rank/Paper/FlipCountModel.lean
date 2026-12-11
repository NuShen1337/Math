import Statement
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace NPOracle

def bitValue (b : Bool) : Nat := if b then 1 else 0

noncomputable def rising {k : Nat} (w : Fin (k + 1) → Bool) (i : Fin k) : Nat :=
  indicator (w i.castSucc = false ∧ w i.succ = true) 1

noncomputable def falling {k : Nat} (w : Fin (k + 1) → Bool) (i : Fin k) : Nat :=
  indicator (w i.castSucc = true ∧ w i.succ = false) 1

noncomputable def upCount {k : Nat} (w : Fin (k + 1) → Bool) : Nat := ∑ i, rising w i

noncomputable def downCount {k : Nat} (w : Fin (k + 1) → Bool) : Nat := ∑ i, falling w i

abbrev vertexWord {n k : Nat} (v : Fin (k + 1) → Transcript n) (i : Fin n) : Fin (k + 1) → Bool :=
  fun t => v t i

/-- The recursive upper bound on falling transitions at a vertex. Each sign
contributes separately when an edge has both signs. -/
noncomputable def downBudget {n : Nat} (G : SignedDAG n) (i : Fin n) : Nat :=
  ∑ j : Fin i.val,
    (indicator (G.pos i j) (downBudget G ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) +
      indicator (G.neg i j) (1 + downBudget G ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩))
termination_by i.val
decreasing_by all_goals exact j.isLt

end NPOracle
