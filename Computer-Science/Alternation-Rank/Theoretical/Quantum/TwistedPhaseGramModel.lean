import Theoretical.Quantum.PhaseGramModel
import Mathlib.Logic.Equiv.Fin.Rotate

open scoped BigOperators

namespace NPOracle.PhaseGram

variable {a : Nat}

abbrev previous (a : Nat) : Equiv.Perm (Fin (a + 1)) := (finRotate (a + 1)).symm

def boundaryTwist (m : Nat) (i : Fin (a + 1)) : Bool :=
  if i = 0 then decide (m % 2 = 1) else false

/-- Shift a phase word by one position, with one extra sign at the boundary
when the query budget is odd. -/
def twistedShift (m : Nat) (w : Fin (a + 1) → Bool) (i : Fin (a + 1)) : Bool :=
  Bool.xor (w (previous a i)) (boundaryTwist m i)

def twistedEdge (m : Nat) (w : Fin (a + 1) → Bool) (i : Fin (a + 1)) : Bool :=
  Bool.xor (twistedShift m w i) (w i)

noncomputable def twistedChanges (m : Nat) (w : Fin (a + 1) → Bool) : Nat :=
  ∑ i, if twistedEdge m w i then 1 else 0

noncomputable def twistedConjugate (m : Nat) (G : Fin (a + 1) → Fin (a + 1) → ℂ)
    (i j : Fin (a + 1)) : ℂ :=
  (↑(sign (boundaryTwist m i) * sign (boundaryTwist m j)) : ℂ) * G (previous a i) (previous a j)

/-- Average a Gram matrix over one full period of twisted conjugation. -/
noncomputable def twistedAverage (m : Nat) (G : Fin (a + 1) → Fin (a + 1) → ℂ)
    (i j : Fin (a + 1)) : ℂ :=
  (↑((a + 1 : ℕ)) : ℂ)⁻¹ * ∑ k : Fin (a + 1), (twistedConjugate m)^[k.val] G i j

end NPOracle.PhaseGram
