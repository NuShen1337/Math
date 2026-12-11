import Theoretical.Machines.Circuits.CircuitSATGeneratorTMModel

namespace NPOracle.CircuitSATGeneratorTM

/-- A raw rank instance whose local fields specify the circuit-based SAT
generators. Each history is tested by satisfiability of its generated query. -/
def RankLanguage (word : List Bool) : Prop :=
  ∃ I, ActualRankEncoding.readInstance word = some I ∧
    Respects I.signs.graph (generatedSystem I) ∧
    RankAtLeast I.signs.graph I.outputCircuit.eval (generatedSystem I) I.threshold

end NPOracle.CircuitSATGeneratorTM
