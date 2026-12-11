import Theoretical.Hierarchy.Advice.RawParityDecisionModel
import Theoretical.Hierarchy.Field.RawResidueProtocol

open scoped BigOperators

namespace NPOracle.BinaryResidue

open LocalArithmetization LocalArithmetization.BoundedFanInCompiler
  LocalArithmetization.CoordinateCircuit OracleDecision

private theorem encode_full_eq_iff {n m : Nat} (C : BooleanCircuit n) (D : BooleanCircuit m) :
    encodeParityCircuit ⟨n, C⟩ = encodeParityCircuit ⟨m, D⟩ ↔
      n = m ∧ ActualRankEncoding.encodeCircuit C = ActualRankEncoding.encodeCircuit D := by
  constructor
  · intro h
    have hSigma := encode_parity_circuit_injective h
    exact ⟨congrArg Sigma.fst hSigma, congrArg (fun q => ActualRankEncoding.encodeCircuit q.2) hSigma⟩
  · rintro ⟨h, hcode⟩
    subst m
    simp [encodeParityCircuit, hcode]

private theorem encode_without_fixed {n : Nat} (C : BooleanCircuit n) :
    encodeParityCircuit ⟨0 + n, withNoFixedInputs C⟩ = encodeParityCircuit ⟨n, C⟩ := by
  have hcast (m : Nat) (h : n = m) : encodeParityCircuit ⟨m, h ▸ C⟩ = encodeParityCircuit ⟨n, C⟩ := by
    subst m
    rfl
  exact hcast _ _

private theorem redirect_word_oracle (word : List Bool) (q : CircuitQuery) (hq : encodeParityCircuit q = word)
    (candidate : List Bool → Bool) :
    wordParityOracle (candidate ∘ redirectChallengeWord word
      (encodeParityCircuit ⟨_, (lowerCircuit (withNoFixedInputs q.2)).toCircuit⟩)) =
      originalCircuitOracle (withNoFixedInputs q.2) (wordParityOracle candidate) := by
  funext n C
  simp only [wordParityOracle, Function.comp_apply, redirectChallengeWord, originalCircuitOracle,
    encode_full_eq_iff, encode_without_fixed, hq]
  split <;> rfl

private theorem eval_optional_redirect (decision : Option (OracleDecision (List Bool) Bool))
    (redirect : List Bool → List Bool) (candidate : List Bool → Bool) :
    eval candidate ((decision.map (mapQueries redirect)).getD (.result false)) =
      (decision.map (fun tree => tree.eval (candidate ∘ redirect))).getD false := by
  cases decision <;> simp [Option.map, Option.getD, eval]

/-- Eval on the explicit raw oracle decision gives the checker bit on
every tape, for any raw candidate, even when the candidate is dishonest. -/
theorem check_word_parity_decision_eval (word : List Bool) (candidate : List Bool → Bool) :
    ∀ tape : WordCheckerTape word,
      (checkWordParityDecision word tape).eval candidate = checkWordParityCircuit word candidate tape := by
  simp only [WordCheckerTape, checkWordParityDecision, checkWordParityCircuit]
  generalize h : readParityCircuit word = parsed
  cases parsed with
  | none => intro _; rfl
  | some q =>
    intro tape
    have hword := encode_parity_circuit_of_read h
    simp only [checkParsedWordDecision, eval, eval_optional_redirect, checkParsedParityCircuit, checkParityCircuit,
      checkParityGateCircuit, gateCheckerClaim, original_circuit_oracle_challenge, wordParityOracle,
      encode_without_fixed, hword]
    let lowered := lowerCircuit (withNoFixedInputs q.2)
    let redirect := redirectChallengeWord word (encodeParityCircuit ⟨_, lowered.toCircuit⟩)
    have he := raw_constructed_decision_eval lowered.constraints (gateCheckerRounds lowered) (candidate ∘ redirect)
      [] tape (if candidate word then oneCoeffs _ else fun _ => 0)
    have horacle := redirect_word_oracle word q hword candidate
    change wordParityOracle (candidate ∘ redirect) = _ at horacle
    rw [horacle] at he
    exact congrArg (fun outcome => outcome.getD false) he

theorem check_word_parity_decision_first (word : List Bool) (candidate : List Bool → Bool)
    (tape : WordCheckerTape word) :
    ((checkWordParityDecision word tape).trace candidate).head? = some word := by
  revert tape
  simp only [WordCheckerTape, checkWordParityDecision]
  generalize readParityCircuit word = parsed
  cases parsed <;> intro _ <;> rfl

end NPOracle.BinaryResidue
