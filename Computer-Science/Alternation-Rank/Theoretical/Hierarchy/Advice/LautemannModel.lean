import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.Card

namespace NPOracle

def CoversByShifts {G : Type} [Mul G] (A : Finset G) (t : Nat) : Prop :=
  ∃ shifts : Fin t → G, ∀ g : G, ∃ j, g * shifts j ∈ A

end NPOracle
