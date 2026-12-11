import Statement
import Mathlib.Data.Finset.Card

namespace NPOracle

def blockConflict {n : Nat} (G : SignedDAG n) (a b : Block n) : Prop :=
  ¬ (BlocksBefore G a b ∨ BlocksBefore G b a)

def BlockIndependentSet {n : Nat} (G : SignedDAG n) (g : Transcript n → Bool)
    (H : System n) (s : Finset (Block n)) : Prop :=
  (∀ b ∈ s, LegalBlock G g H b) ∧
    ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ blockConflict G a b

def IsBlockConflictNumber {n : Nat} (G : SignedDAG n) (g : Transcript n → Bool)
    (H : System n) (k : Nat) : Prop :=
  (∃ s, BlockIndependentSet G g H s ∧ s.card = k) ∧
    ∀ s, BlockIndependentSet G g H s → s.card ≤ k

end NPOracle
