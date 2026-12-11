import Paper.TreeModel

namespace NPOracle.ExactFamilies

/-- True marks a negative edge from index i to its successor. -/
def path (n : Nat) (negative : Nat → Bool) : SignedDAG (n+1) where
  pos i j := j.val+1 = i.val ∧ negative j.val = false
  neg i j := j.val+1 = i.val ∧ negative j.val = true

def negatives (n : Nat) (negative : Nat → Bool) :=
  (Finset.univ.filter fun i : Fin n => negative i.val = true).card

end NPOracle.ExactFamilies
