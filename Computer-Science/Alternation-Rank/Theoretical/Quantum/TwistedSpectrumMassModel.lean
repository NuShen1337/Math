import Theoretical.Quantum.TwistedPhaseFourierModel

namespace NPOracle.PhaseGram

/-- The frequency obtained by adding half of the cycle length. -/
def oppositeFrequency {a : Nat} (j : Fin (a + 1)) : Fin (a + 1) :=
  ⟨(j.val + (a + 1) / 2) % (a + 1), Nat.mod_lt _ (by omega)⟩

end NPOracle.PhaseGram
