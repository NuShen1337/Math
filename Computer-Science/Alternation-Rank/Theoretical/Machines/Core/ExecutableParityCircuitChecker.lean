import Theoretical.Machines.Core.ExecutableParityCircuitCheckerModel
import Theoretical.Rank.ActualRankEncoding
import Theoretical.Hierarchy.Advice.BoundedFanInCompiler
import Theoretical.Machines.Core.ExecutableParityGateChecker

open scoped BigOperators

namespace NPOracle.BinaryResidue

open LocalArithmetization LocalArithmetization.BoundedFanInCompiler
  LocalArithmetization.CoordinateCircuit

theorem lower_circuit_parity {n : Nat} (C : BooleanCircuit n) :
    circuitParity (lowerCircuit C).toCircuit = circuitParity C := by
  unfold circuitParity
  rw [lower_circuit_accepting_count]

private theorem encoded_circuit_injective {n : Nat} :
    Function.Injective (ActualRankEncoding.encodeCircuit (n := n)) := by
  intro a b h
  have ha := ActualRankEncoding.readCircuit_encode a []
  have hb := ActualRankEncoding.readCircuit_encode b []
  simp only [List.append_nil] at ha hb
  rw [h, hb] at ha
  exact (congrArg Prod.fst (Option.some.inj ha)).symm

theorem original_circuit_oracle_challenge {w : Nat} (C : BooleanCircuit (0 + w)) (candidate : ParityCircuitOracle) :
    originalCircuitOracle C candidate (0 + w) (lowerCircuit C).toCircuit = candidate (0 + w) C := by
  simp [originalCircuitOracle]

theorem original_circuit_oracle_correct {w : Nat} (C : BooleanCircuit (0 + w)) (candidate : ParityCircuitOracle)
    (honest : ∀ n (Q : BooleanCircuit n), candidate n Q = circuitParity Q) :
    ∀ n (Q : BooleanCircuit n), originalCircuitOracle C candidate n Q = circuitParity Q := by
  intro n Q
  unfold originalCircuitOracle
  split
  next redirect =>
    rcases redirect with ⟨hn, hcode⟩
    subst n
    have hcir : Q = (lowerCircuit C).toCircuit := encoded_circuit_injective hcode
    rw [hcir, honest, lower_circuit_parity]
  next => exact honest n Q

/-- For an honest parity candidate, the checker for arbitrary Boolean
circuits accepts on every tape. -/
theorem check_parity_circuit_complete {w : Nat} (C : BooleanCircuit (0 + w)) (candidate : ParityCircuitOracle)
    (honest : ∀ n (Q : BooleanCircuit n), candidate n Q = circuitParity Q) (tape : CircuitCheckerTape C) :
    checkParityCircuit C candidate tape = true :=
  check_parity_gate_complete _ _ (original_circuit_oracle_correct C candidate honest) tape

/-- A candidate giving the wrong answer on the original input circuit has
acceptance probability at most one fourth. -/
theorem check_parity_circuit_sound {w : Nat} (C : BooleanCircuit (0 + w)) (candidate : ParityCircuitOracle)
    (herror : candidate (0 + w) C ≠ circuitParity C) :
    (∑ tape : CircuitCheckerTape C, uniformPrior _ tape *
      ((indicator (checkParityCircuit C candidate tape = true) 1 : Nat) : ℝ)) ≤ 1 / 4 := by
  refine check_parity_gate_sound (lowerCircuit C) (originalCircuitOracle C candidate) ?_
  rwa [original_circuit_oracle_challenge, lower_circuit_parity]

end NPOracle.BinaryResidue
