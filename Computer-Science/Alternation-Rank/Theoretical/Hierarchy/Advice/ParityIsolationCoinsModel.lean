import Theoretical.Hierarchy.Advice.ParityIsolationBatchModel

namespace NPOracle.ParityIsolation

abbrev Coin (n : Nat) := Fin 9 × (Σ k : Fin (n + 3), Fin k.val × (Fin n ⊕ Unit))

def decodeCoinTape {n : Nat} (bits : Coin n → Bool) : BatchTape n :=
  fun j k row => (fun i => fieldBit (bits (j, ⟨k, row, .inl i⟩)), fieldBit (bits (j, ⟨k, row, .inr ()⟩)))

def encodeCoinTape {n : Nat} (tape : BatchTape n) : Coin n → Bool
  | (j, ⟨k, row, .inl i⟩) => boolBit ((tape j k row).1 i)
  | (j, ⟨k, row, .inr _⟩) => boolBit ((tape j k row).2)

end NPOracle.ParityIsolation
