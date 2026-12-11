import Theoretical.Machines.Core.QueryEquivalenceModel
import Mathlib.Data.Nat.Find

namespace NPOracle.QuantumQuery

variable {P : Type} [PartialOrder P] [OrderBot P]

/-- A strict chain starting at bottom with one change of output at each step. -/
def HasAlternatingPrefix (g : P → Bool) (x : P) (k : Nat) : Prop :=
  ∃ v : Fin (k + 1) → P, v 0 = ⊥ ∧ StrictMono v ∧
    (∀ j : Fin k, g (v j.castSucc) ≠ g (v j.succ)) ∧ v (Fin.last k) ≤ x

/-- The maximum number of output flips of a chain starting at bottom and bounded by x. -/
noncomputable def posetAlternationRank [Fintype P] (g : P → Bool) (x : P) : Nat := by
  classical
  exact Nat.findGreatest (HasAlternatingPrefix g x) (Fintype.card P)

/-- The greatest alternation rank anywhere in the poset. -/
noncomputable def posetAlternationDegree [Fintype P] (g : P → Bool) : Nat := by
  classical
  exact Nat.findGreatest (fun k => ∃ x, HasAlternatingPrefix g x k) (Fintype.card P)

/-- All Boolean predicates that are monotone on a poset. -/
def PosetMonotoneQuestion (P : Type) [PartialOrder P] :=
  {q : P → Bool // ∀ ⦃x y⦄, x ≤ y → q x = true → q y = true}

/-- The number of adjacent output flips along a chain, including chains with nonflipping steps. -/
noncomputable def posetChainFlips {k : Nat} (g : P → Bool) (v : Fin (k + 1) → P) : Nat :=
  ∑ j : Fin k, indicator (g (v j.castSucc) ≠ g (v j.succ)) 1

end NPOracle.QuantumQuery
