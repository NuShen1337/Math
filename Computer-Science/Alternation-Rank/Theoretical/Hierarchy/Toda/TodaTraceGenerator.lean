import Theoretical.Hierarchy.Toda.TodaOutputPort
import Theoretical.Hierarchy.Toda.TodaWitness
import Theoretical.Machines.Core.TraceGenerator

namespace NPOracle.TodaExistential.Timed

open BitEmit ThresholdEncoding

theorem Description.trace_generators (D : Description) (localGates : GateWriter D.matrixAt) :
    Computes (fun w => satCode (D.matrixAt w)) ∧ Computes (fun w => parityCode (D.matrixAt w)) := by
  obtain ⟨p, hp⟩ := D.output_polynomial
  have port : Computes (fun w => unary (D.matrixAt w).output.val) := by
    simp only [hp]
    exact unary_polynomial p
  exact trace_words D.matrixAt D.blocks.inputSize D.gates (fun w => D.blocks.input_eq w.length)
    D.gates_eval localGates port

/-- Given indexed access to individual gates, the finite transducers
write both raw query formats with their own polynomial clocks. -/
theorem WitnessProblem.trace_generators (P : WitnessProblem) (localGates : GateWriter P.predicate) :
    Computes P.satWord ∧ Computes P.countWord :=
  P.description.trace_generators localGates

theorem WitnessProblem.uniform_queries (P : WitnessProblem) (total : P.Total) (localGates : GateWriter P.predicate) :
    ∃ S C : SATQueryCertificate.Generator, ∀ w : List Bool,
      (CircuitSATGeneratorTM.SAT (S.generate w) ↔ P.language w) ∧
      TodaCountLift.exactCount (C.generate w) = P.count w := by
  obtain ⟨⟨S, hs⟩, ⟨C, hc⟩⟩ := P.trace_generators localGates
  exact ⟨S, C, fun w => by rw [hs, hc]; exact ⟨P.sat_exact total w, P.count_exact total w⟩⟩

end NPOracle.TodaExistential.Timed
