import Theoretical.Witness.UniformQuantumCircuit
import Theoretical.Machines.Core.RawClassicalLayerBisection

namespace NPOracle.OracleDiagonal

open QuantumQuery.GateCircuit QuantumOracleCircuit UniformQuantumCircuit StateTransition Turing
open Nat.Partrec (Code)

/-- The same Boolean oracle admits the clocked classical search and defeats
every resource-bounded circuit generator of the stated kind on unboundedly
many unary inputs. The classical answer rule uses the explicit mark verifier. -/
theorem relative_circuit_separation {G V C : Type} [Encodable G] [Encodable V]
    (library : Library G) (verifiers : VerifierLibrary V C) :
    ∃ O : Oracle,
      (∀ word : Word, ∃ c, Nonempty (EvalsToInTime (RawClassicalLayerBisection.step O)
        (initList RawClassicalLayerBisection.machine word) (some c) (RawClassicalLayerBisection.clock word.length)) ∧
        RawClassicalLayerBisection.step O c = none ∧
        ((ThresholdEncoding.readNat (c.stk .output) % 2) == 1) = RawClassicalLayerBisection.language O word) ∧
      (∀ generator : Code, TotalCircuitCode (V := V) library generator → PolynomialResources library verifiers generator →
        SublogRounds (V := V) library generator → ∀ floor, ∃ q ≥ floor,
          UniformQuantumCircuit.score library verifiers generator q O < 2 / 3) := by
  obtain ⟨O, failure⟩ := uniform_circuit_separation library verifiers
  exact ⟨O, RawClassicalLayerBisection.run O, failure⟩

theorem relative_one_batch_separation {G V C : Type} [Encodable G] [Encodable V]
    (library : Library G) (verifiers : VerifierLibrary V C) :
    ∃ O : Oracle, ∀ generator : Code, TotalCircuitCode (V := V) library generator →
      PolynomialResources library verifiers generator →
        (∀ q, ((circuitAt (V := V) library generator q).2).paidRounds ≤ 1) →
        ∀ floor, ∃ q ≥ floor, UniformQuantumCircuit.score library verifiers generator q O < 2 / 3 := by
  obtain ⟨O, failure⟩ := uniform_circuit_separation library verifiers
  exact ⟨O, fun generator total resources oneBatch =>
    failure generator total resources (one_paid_batch_sublog library generator oneBatch)⟩

end NPOracle.OracleDiagonal
