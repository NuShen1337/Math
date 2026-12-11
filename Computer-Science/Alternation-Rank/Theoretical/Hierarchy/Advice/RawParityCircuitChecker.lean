import Theoretical.Hierarchy.Advice.RawParityCircuitCheckerModel
import Theoretical.Machines.Core.ExecutableParityCircuitChecker
import Theoretical.Witness.WitnessProbability

open scoped BigOperators

namespace NPOracle.BinaryResidue

open LocalArithmetization LocalArithmetization.CoordinateCircuit

@[simp] theorem read_parity_circuit_encode (q : CircuitQuery) :
    readParityCircuit (encodeParityCircuit q) = some q := by
  obtain ⟨n, circuit⟩ := q
  have h := ActualRankEncoding.readCircuit_encode circuit []
  simp only [List.append_nil] at h
  simp [readParityCircuit, encodeParityCircuit, h]

theorem encode_parity_circuit_of_read {word : List Bool} {q : CircuitQuery}
    (h : readParityCircuit word = some q) : encodeParityCircuit q = word := by
  unfold readParityCircuit at h
  cases hn : ThresholdEncoding.readUnary word with
  | none => simp [hn] at h
  | some parts =>
    obtain ⟨n, suffix⟩ := parts
    simp only [hn, bind, Option.bind_some] at h
    cases hc : ActualRankEncoding.readCircuit n suffix with
    | none => simp [hc] at h
    | some body =>
      obtain ⟨c, rest⟩ := body
      simp only [hc, Option.bind_some, Option.pure_def] at h
      split at h
      · cases h
        assumption
      · cases h

theorem encode_parity_circuit_injective : Function.Injective encodeParityCircuit := by
  intro p q h
  simpa only [read_parity_circuit_encode, Option.some.injEq] using congrArg readParityCircuit h

private theorem count_first_input (n : Nat) :
    (∑ v : Fin (n + 1) → Bool, indicator (v 0 = true) 1) = 2 ^ n := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [e, Fin.consEquiv, indicator]

/-- The old internal code loses the difference between one input and
two inputs even on the zero-gate projection to the first input. -/
theorem internal_circuit_code_collision :
    ∃ (one : BooleanCircuit 1) (two : BooleanCircuit 2),
      ActualRankEncoding.encodeCircuit one = ActualRankEncoding.encodeCircuit two ∧
      circuitParity one = true ∧ circuitParity two = false := by
  refine ⟨BooleanCircuit.projection 0, BooleanCircuit.projection 0, rfl, ?_, ?_⟩
  · change ((∑ v : Fin (0 + 1) → Bool, indicator (v 0 = true) 1) % 2 == 1) = true
    rw [count_first_input]
    decide
  · change ((∑ v : Fin (1 + 1) → Bool, indicator (v 0 = true) 1) % 2 == 1) = false
    rw [count_first_input]
    decide

private theorem encode_cast_circuit {n m : Nat} (h : n = m) (c : BooleanCircuit n) :
    encodeParityCircuit ⟨m, h ▸ c⟩ = encodeParityCircuit ⟨n, c⟩ := by
  subst m
  rfl

private theorem cast_circuit_parity {n m : Nat} (h : n = m) (c : BooleanCircuit n) :
    circuitParity (h ▸ c : BooleanCircuit m) = circuitParity c := by
  subst m
  rfl

private theorem typed_word_parity_oracle (candidate : List Bool → Bool)
    (honest : ∀ word, candidate word = wordCircuitParity word) (n : Nat) (c : BooleanCircuit n) :
    wordParityOracle candidate n c = circuitParity c := by
  rw [wordParityOracle, honest]
  simp [wordCircuitParity]

/-- The raw checker accepts on every tape when the candidate computes
the parity language, including on invalid inputs. -/
theorem check_word_parity_circuit_complete (word : List Bool) (candidate : List Bool → Bool)
    (honest : ∀ bits, candidate bits = wordCircuitParity bits) :
    ∀ tape : WordCheckerTape word, checkWordParityCircuit word candidate tape = true := by
  simp only [WordCheckerTape, checkWordParityCircuit]
  generalize hn : readParityCircuit word = parsed
  cases parsed with
  | none =>
    intro tape
    simp [checkParsedParityCircuit, honest word, wordCircuitParity, hn]
  | some q =>
    intro tape
    exact check_parity_circuit_complete (withNoFixedInputs q.2) (wordParityOracle candidate)
      (typed_word_parity_oracle candidate honest) tape

/-- The soundness hypothesis refers to the candidate answer on the exact
input word, with the arity prefix included. -/
theorem check_word_parity_circuit_sound (word : List Bool) (candidate : List Bool → Bool)
    (herror : candidate word ≠ wordCircuitParity word) :
    (∑ tape : WordCheckerTape word, uniformPrior _ tape *
      ((indicator (checkWordParityCircuit word candidate tape = true) 1 : Nat) : ℝ)) ≤ 1 / 4 := by
  classical
  simp only [WordCheckerTape, checkWordParityCircuit]
  generalize hp : readParityCircuit word = parsed
  cases parsed with
  | none =>
    have htrue : candidate word = true := by
      rw [wordCircuitParity, hp] at herror
      cases hc : candidate word <;> simp_all
    simp [checkParsedParityCircuit, htrue, indicator]
  | some q =>
    have hword := encode_parity_circuit_of_read hp
    have htyped : wordParityOracle candidate (0 + q.1) (withNoFixedInputs q.2) ≠ circuitParity (withNoFixedInputs q.2) := by
      rw [wordCircuitParity, hp] at herror
      rw [wordParityOracle, withNoFixedInputs, encode_cast_circuit, cast_circuit_parity, hword]
      exact herror
    exact check_parity_circuit_sound (withNoFixedInputs q.2) (wordParityOracle candidate) htyped

end NPOracle.BinaryResidue
