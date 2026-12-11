import Theoretical.Hierarchy.Advice.CertifiedOracleCheckerModel
import Theoretical.Witness.WitnessProbability

namespace NPOracle.OracleDecision

variable {Address Outcome Witness Tape : Type}

theorem completed_answer_agrees (verify : Address → Bool → Witness → Bool)
    (hstrong : NoConflictingAnswers verify) {q : Address} {b : Bool} {w : Witness}
    (hw : verify q b w = true) : completedAnswer verify q = b := by
  cases b with
  | false =>
    have hnone : ¬ ∃ cert, verify q true cert = true := by
      intro ⟨cert, hc⟩
      rw [hstrong q cert w hc] at hw
      cases hw
    simp [completedAnswer, hnone]
  | true => simp [completedAnswer, show ∃ cert, verify q true cert = true from ⟨w, hw⟩]

/-- A checked path gives the same outcome under every total program that
respects all of its verified answers. -/
theorem eval_eq_of_check_transcript (verify : Address → Bool → Witness → Bool)
    (answer : Address → Bool)
    (hagrees : ∀ q b w, verify q b w = true → answer q = b)
    (tree : OracleDecision Address Outcome) (transcript : List (Bool × Witness)) (value : Outcome)
    (hcheck : checkTranscript verify tree transcript = some value) : tree.eval answer = value := by
  induction tree generalizing transcript with
  | result out =>
    cases transcript with
    | nil => simpa [checkTranscript, eval] using hcheck
    | cons _ _ => simp [checkTranscript] at hcheck
  | ask q next ih =>
    rcases transcript with _ | ⟨⟨b, w⟩, rest⟩
    · simp [checkTranscript] at hcheck
    by_cases hok : verify q b w = true
    · rw [eval, hagrees q b w hok]
      exact ih b rest (by simpa [checkTranscript, hok] using hcheck)
    · simp [checkTranscript, hok] at hcheck

theorem certified_output_agrees (verify : Address → Bool → Witness → Bool)
    (hstrong : NoConflictingAnswers verify) (tree : OracleDecision Address Outcome) {value : Outcome}
    (hcheck : CertifiedOutput verify tree value) : tree.eval (completedAnswer verify) = value := by
  obtain ⟨transcript, htranscript⟩ := hcheck
  exact eval_eq_of_check_transcript verify (completedAnswer verify)
    (fun _ _ _ => completed_answer_agrees verify hstrong) tree transcript value htranscript

/-- If advice supplies a certificate for the true answer at every actual
query, the honest path has a verified transcript. -/
theorem certify_actual_path (verify : Address → Bool → Witness → Bool) (answer : Address → Bool)
    (tree : OracleDecision Address Outcome)
    (hcert : ∀ q ∈ tree.trace answer, ∃ w, verify q (answer q) w = true) :
    CertifiedOutput verify tree (tree.eval answer) := by
  induction tree with
  | result out => exact ⟨[], rfl⟩
  | ask q next ih =>
    obtain ⟨w, hw⟩ := hcert q (by simp [trace])
    obtain ⟨rest, hrest⟩ := ih (answer q) (fun p hp => hcert p (by simp [trace, hp]))
    exact ⟨(answer q, w) :: rest, by simpa [checkTranscript, eval, hw] using hrest⟩

/-- Incomplete advice can remove accepting paths from the simulation.
Its certified acceptance probability is bounded by the one fixed total
completion's acceptance probability, even for adaptive queries. -/
theorem certified_check_sound [Fintype Tape] (verify : Address → Bool → Witness → Bool)
    (hstrong : NoConflictingAnswers verify) (check : Tape → OracleDecision Address Bool)
    (errors : Nat)
    (hcount : eventCount Tape (fun tape => (check tape).eval (completedAnswer verify) = true) ≤ errors) :
    eventCount Tape (fun tape => CertifiedOutput verify (check tape) true) ≤ errors :=
  (eventCount_mono (fun _ h => certified_output_agrees verify hstrong _ h)).trans hcount

/-- With a certificate at each true query answer, checked acceptance is exact. -/
theorem certified_check_complete [Fintype Tape] (verify : Address → Bool → Witness → Bool)
    (answer : Address → Bool)
    (hgood : ∀ q b, (∃ w, verify q b w = true) ↔ b = answer q)
    (check : Tape → OracleDecision Address Bool) :
    eventCount Tape (fun tape => CertifiedOutput verify (check tape) true) =
      eventCount Tape (fun tape => (check tape).eval answer = true) := by
  apply le_antisymm
  · apply eventCount_mono
    intro tape h
    obtain ⟨transcript, htranscript⟩ := h
    exact eval_eq_of_check_transcript verify answer
      (fun q b w hw => ((hgood q b).mp ⟨w, hw⟩).symm) _ transcript true htranscript
  · apply eventCount_mono
    intro tape h
    simpa only [h] using certify_actual_path verify answer (check tape)
      (fun q _ => (hgood q (answer q)).mpr rfl)

/-- A wrong certified initial answer is retained by the total completion.
The checker's arbitrary-candidate error bound therefore carries over to
all accepted certificate transcripts under this advice. -/
theorem wrong_certified_answer_bound [Fintype Tape]
    (verify : Address → Bool → Witness → Bool) (hstrong : NoConflictingAnswers verify)
    (check : Bool → Tape → OracleDecision Address Bool) (truth guess : Bool)
    (target : Address) (errors : Nat)
    (hsound : ∀ (candidate : Address → Bool), candidate target ≠ truth →
      eventCount Tape (fun tape => (check (candidate target) tape).eval candidate = true) ≤ errors)
    (hwrong : guess ≠ truth) (hguess : ∃ witness, verify target guess witness = true) :
    eventCount Tape (fun tape => CertifiedOutput verify (check guess tape) true) ≤ errors := by
  obtain ⟨w, hw⟩ := hguess
  have htarget := completed_answer_agrees verify hstrong hw
  apply certified_check_sound verify hstrong
  simpa [htarget] using hsound (completedAnswer verify) (htarget.trans_ne hwrong)

end NPOracle.OracleDecision
