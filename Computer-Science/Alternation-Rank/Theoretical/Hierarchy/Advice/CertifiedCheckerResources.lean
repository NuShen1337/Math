import Theoretical.Hierarchy.Field.CoordinateCheckerResources
import Theoretical.Hierarchy.Field.BinarySumCheckField

namespace NPOracle.OracleDecision

theorem checked_transcript_length {Address Outcome Witness : Type}
    (verify : Address → Bool → Witness → Bool) (hstrong : NoConflictingAnswers verify)
    (tree : OracleDecision Address Outcome) (transcript : List (Bool × Witness)) {result : Outcome}
    (hchecked : checkTranscript verify tree transcript = some result) :
    transcript.length = (tree.trace (completedAnswer verify)).length := by
  induction tree generalizing transcript result with
  | result x =>
    cases transcript with
    | nil => rfl
    | cons p rest => cases hchecked
  | ask q next ih =>
    cases transcript with
    | nil => cases hchecked
    | cons p rest =>
      obtain ⟨bit, witness⟩ := p
      by_cases valid : verify q bit witness = true
      · have htail : checkTranscript verify (next bit) rest = some result := by
          simpa [checkTranscript, valid] using hchecked
        have ha := completed_answer_agrees verify hstrong valid
        simp only [List.length_cons, trace, ha, ih bit rest htail]
      · simp [checkTranscript, valid] at hchecked

end NPOracle.OracleDecision

namespace NPOracle.LocalArithmetization.CoordinateCircuit

open OracleDecision

variable {F W : Type} [Field F] [DecidableEq F] [Module (ZMod 2) F] {h : Nat}

/-- The certificates for an accepted path are exactly as numerous as its
actual circuit queries. Each queried circuit has a bounded raw encoding. -/
theorem certified_coordinate_path_resources (field : List F) (hfield : 0 < field.length)
    (code : F ≃ (Fin h → Bool)) (basis : Module.Basis (Fin h) (ZMod 2) F)
    (coords : Fin h → F →+ ZMod 2) (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3)
    (nodes : Fin (degreeBound cs + 1) → F)
    (verify : CircuitQuery → Bool → W → Bool) (hstrong : NoConflictingAnswers verify)
    (history : List F) (r : Nat) (tape : Fin r → F) (claim : F) (reply : Bool)
    (hcert : CertifiedOutput verify (checkerDecision field code basis coords cs nodes history tape claim) reply) :
    let tree := checkerDecision field code basis coords cs nodes history tape claim
    ∃ path, checkTranscript verify tree path = some reply ∧ path.length ≤ r * ((degreeBound cs + 1) * h) ∧
      ∀ q ∈ tree.trace (completedAnswer verify),
        (ActualRankEncoding.encodeCircuit q.2).length ≤ queryWordBound r cs.length h field.length := by
  obtain ⟨path, hpath⟩ := hcert
  dsimp only
  refine ⟨path, hpath, ?_, ?_⟩
  · rw [checked_transcript_length verify hstrong _ path hpath]
    exact checker_decision_query_bound field code basis coords cs nodes (completedAnswer verify) history r tape claim
  · exact checker_trace_query_word_bound field hfield code basis coords cs hlocal nodes (completedAnswer verify)
      r history tape claim

end NPOracle.LocalArithmetization.CoordinateCircuit
