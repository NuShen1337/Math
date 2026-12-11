import Theoretical.Hierarchy.Advice.RawParityDecisionTapeModel
import Theoretical.Hierarchy.Advice.RawParityDecisionBounds

open scoped BigOperators

namespace NPOracle.BinaryResidue

open LocalArithmetization LocalArithmetization.BoundedFanInCompiler
  LocalArithmetization.CoordinateCircuit BinarySumCheckField

theorem word_parity_coin_count_bound (word : List Bool) :
    wordParityCoinCount word ≤ wordParityCoinCountBound word.length := by
  unfold wordParityCoinCount wordParityCoinCountBound
  cases hp : readParityCircuit word with
  | none => exact Nat.zero_le _
  | some q =>
    obtain ⟨harity, hnodes⟩ := read_arity_nodes_le hp
    let C := lowerCircuit (withNoFixedInputs q.2)
    have hgates : C.gateCount ≤ 3 * word.length :=
      (lower_circuit_gate_count _).trans (Nat.mul_le_mul_left 3 hnodes)
    have hrounds : gateCheckerRounds C ≤ 4 * word.length := by
      change q.1 + C.gateCount ≤ _
      omega
    have hdegree : degreeBound C.constraints ≤ 9 * word.length + 1 := by
      have hlocal := C.gate_constraint_degree_bound
      omega
    change gateCheckerRounds C * width (gateCheckerRounds C) (degreeBound C.constraints) ≤ _
    apply Nat.mul_le_mul hrounds
    unfold width
    apply Nat.size_le_size
    unfold target
    gcongr

theorem check_packed_word_parity_complete (word : List Bool) (candidate : List Bool → Bool)
    (honest : ∀ input, candidate input = wordCircuitParity input) (bits : Fin (wordParityCoinCount word) → Bool) :
    (checkPackedWordParityDecision word bits).eval candidate = true := by
  exact (check_word_parity_decision_eval word candidate _).trans (check_word_parity_circuit_complete word candidate honest _)

theorem check_packed_word_parity_sound (word : List Bool) (candidate : List Bool → Bool)
    (herror : candidate word ≠ wordCircuitParity word) :
    (∑ bits : Fin (wordParityCoinCount word) → Bool, uniformPrior _ bits *
      ((indicator ((checkPackedWordParityDecision word bits).eval candidate = true) 1 : Nat) : ℝ)) ≤ 1 / 4 := by
  let e : (Fin (wordParityCoinCount word) → Bool) ≃ WordCheckerTape word := wordCheckerTapeEquiv (readParityCircuit word)
  have hc : Fintype.card (Fin (wordParityCoinCount word) → Bool) = Fintype.card (WordCheckerTape word) :=
    Fintype.card_congr e
  have hs := check_word_parity_circuit_sound word candidate herror
  rw [← Equiv.sum_comp e] at hs
  simp only [uniformPrior, ← hc, checkPackedWordParityDecision, check_word_parity_decision_eval, e] at hs ⊢
  exact hs

end NPOracle.BinaryResidue
