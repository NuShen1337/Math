import Paper.DecisionModel

namespace NPOracle.OracleDecision

variable {Address Outcome Witness : Type}

/-- One conflicting pair of certificates suffices to refute this condition. -/
def NoConflictingAnswers (verify : Address → Bool → Witness → Bool) : Prop :=
  ∀ q yes no, verify q true yes = true → verify q false no = false

/-- Every accepted certificate determines the same answer whenever the
verifier has no conflicting answers. Use false at uncertified addresses. -/
noncomputable def completedAnswer (verify : Address → Bool → Witness → Bool) (q : Address) : Bool :=
  @decide (∃ witness, verify q true witness = true) (Classical.propDecidable _)

/-- Check answers in the order in which the adaptive computation asks them.
Missing, invalid, or extra certificates make the transcript invalid. -/
def checkTranscript (verify : Address → Bool → Witness → Bool) :
    OracleDecision Address Outcome → List (Bool × Witness) → Option Outcome
  | .result value, [] => some value
  | .result _, _ :: _ => none
  | .ask _ _, [] => none
  | .ask q next, (bit, cert) :: rest =>
      if verify q bit cert then checkTranscript verify (next bit) rest else none

def CertifiedOutput (verify : Address → Bool → Witness → Bool)
    (tree : OracleDecision Address Outcome) (value : Outcome) : Prop :=
  ∃ transcript, checkTranscript verify tree transcript = some value

end NPOracle.OracleDecision
