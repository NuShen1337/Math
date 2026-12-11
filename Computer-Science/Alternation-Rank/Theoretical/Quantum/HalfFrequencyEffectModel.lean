import Theoretical.Quantum.TwistedSpectrumMassModel
import Theoretical.Quantum.HelstromEffectModel

open scoped BigOperators ComplexOrder

namespace NPOracle.PhaseGram

variable {a : Nat}

def halfFrequencySwap (a : Nat) : Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ :=
  Matrix.of fun i j => if j = oppositeFrequency i then 1 else 0

noncomputable def halfFrequencyOperator (spectrum : Fin (a + 1) → ℝ) :
    Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ :=
  Matrix.of fun i j => if j = oppositeFrequency i then
    (Real.sqrt (spectrum i * spectrum j) : ℂ) else 0

abbrev PositiveEffect (E : Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ) : Prop :=
  IsBinaryEffect E

end NPOracle.PhaseGram
