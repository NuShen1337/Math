import Theoretical.Machines.SAT.PaddedSATWitnessPrefix
import Theoretical.Machines.SAT.SATWitnessMalformed
import Theoretical.Machines.SAT.RawSATBatch

namespace NPOracle.PaddedSATWitnessTM

open Turing StateTransition ThresholdEncoding SATQueryCertificate

noncomputable section

private theorem verifier_injective : Function.Injective verifier.slot := by
  intro k j h
  exact Sum.inr.inj h

private theorem prepare_injective : Function.Injective SATWitnessVerificationTM.prepare.slot := by
  intro k j h
  cases h
  rfl

private def loaded (word candidate tail : List Bool) : Work := ⟨word, tail, [], [], candidate⟩

private theorem launch (word candidate tail : List Bool) :
    machine.step (ready .launch (loaded word candidate tail)) =
      some (StackPhaseLink.image verifier (tapes (loaded word candidate tail)) (SATWitnessVerificationTM.start word candidate)) := by
  let work := tapes (loaded word candidate tail)
  have layout : StackPhaseLink.place verifier work (SATWitnessVerificationTM.start word candidate).stk = work := by
    apply StackPhaseLink.place_agrees verifier verifier_injective
    · intro k
      cases k with
      | prepare k =>
        have inner := StackPhaseLink.place_here SATWitnessVerificationTM.prepare prepare_injective
          SATWitnessVerificationTM.empty (SATWitnessPreparationTM.start word candidate).stk k
        cases k <;> exact inner.symm
      | evaluate k =>
        have inner := StackPhaseLink.place_other SATWitnessVerificationTM.prepare SATWitnessVerificationTM.empty
          (SATWitnessPreparationTM.start word candidate).stk (.evaluate k) (by rintro ⟨j, h⟩; cases h)
        exact inner.symm
    · exact fun _ _ => rfl
  change some (⟨some (.inr SATWitnessVerificationTM.machine.main), .inr SATWitnessVerificationTM.machine.initialState, work⟩ : Cfg) = _
  unfold StackPhaseLink.image
  rw [layout]
  rfl

private theorem run_selected {word body : List Bool} {n : Nat} (arity : readUnary word = some (n, body))
    (padded : List Bool) (fits : n ≤ padded.length) (c : SATWitnessVerificationTM.Cfg) (halt : c.l = none)
    (run : Nonempty (EvalsToInTime SATWitnessVerificationTM.machine.step
      (SATWitnessVerificationTM.start word (padded.take n)) (some c) (SATWitnessVerificationTM.timeBound word.length))) :
    ∃ finish, RunsIn (start word padded) finish (timeBound word.length) ∧ finish.l = none ∧
      finish.stk results = c.stk (.evaluate .results) := by
  let work := tapes (loaded word (padded.take n) (padded.drop n))
  let finish : Cfg := ⟨none, verifier.save c.var, StackPhaseLink.place verifier work c.stk⟩
  have stop : machine.step (StackPhaseLink.image verifier work c) = some finish := by
    unfold StackPhaseLink.image
    rw [halt]
    rfl
  have prep := run_prefix arity padded fits
  have evaluation : RunsIn (StackPhaseLink.image verifier work (SATWitnessVerificationTM.start word (padded.take n)))
      (StackPhaseLink.image verifier work c) (SATWitnessVerificationTM.timeBound word.length) :=
    StackPhaseLink.embed_run verifier verifier_injective (fun _ => rfl) work
      SATWitnessVerificationTM.instructions instructions (fun _ => rfl) run
  have full := follow (follow (follow prep (one (launch word (padded.take n) (padded.drop n)))) evaluation) (one stop)
  have size := readUnary_length arity
  refine ⟨finish, widen full (by unfold timeBound; omega), rfl, ?_⟩
  exact StackPhaseLink.place_here verifier verifier_injective work c.stk (.evaluate .results)

private theorem trimmed_width {width : Nat} {q : Query} (a : Transcript width) (fits : q.width ≤ width) :
    assignment q ((List.ofFn a).take q.width) = fun i => a (i.castLE fits) := by
  funext i
  have h : i.val < ((List.ofFn a).take q.width).length := by simp [Nat.min_eq_left fits]
  simp only [assignment, List.getElem?_eq_getElem h, List.getElem_take, List.getElem_ofFn, Option.getD_some]
  exact congrArg a (Fin.ext rfl)

/-- A finite two-input SAT verifier evaluates the padded circuit from the
original raw query and the full fixed-width assignment. Invalid raw SAT
codes return false, and no external preprocessing of the witness is needed. -/
theorem run_padded (word : List Bool) {width : Nat} (fits : word.length ≤ width) (a : Transcript width) :
    ∃ c, RunsIn (start word (List.ofFn a)) c (timeBound word.length) ∧ c.l = none ∧
      (c.stk results).headD false = (RawSATBatch.paddedCircuit width word).eval a := by
  cases parsed : read word with
  | none =>
    have value : (RawSATBatch.paddedCircuit width word).eval a = false := by simp [RawSATBatch.paddedCircuit, parsed]
    rw [value]
    cases arity : readUnary word with
    | none =>
      obtain ⟨c, run, halt, result⟩ := run_missing_width word (List.ofFn a) arity
      exact ⟨c, widen run (by unfold timeBound; omega), halt, by rw [result]; rfl⟩
    | some head =>
      obtain ⟨n, body⟩ := head
      have nfits : n ≤ (List.ofFn a).length := by
        have size := readUnary_length arity
        simp only [List.length_ofFn]
        omega
      obtain ⟨c, run, halt, result⟩ := SATWitnessVerificationTM.run_invalid_query word ((List.ofFn a).take n) parsed
      obtain ⟨endCfg, timed, stop, output⟩ := run_selected arity (List.ofFn a) nfits c halt run
      exact ⟨endCfg, timed, stop, by rw [output, result]; rfl⟩
  | some q =>
    have arity : readUnary word = some (q.width, encodeFormula q.formula) := by
      rw [read_exact parsed, SATQueryCertificate.encode, readUnary_encode]
    have wide : q.width ≤ width := by have size := readUnary_length arity; omega
    have nfits : q.width ≤ (List.ofFn a).length := by simpa only [List.length_ofFn] using wide
    have length : ((List.ofFn a).take q.width).length = q.width := by simp [Nat.min_eq_left wide]
    obtain ⟨c, run, halt, result⟩ := SATWitnessVerificationTM.run_witness_value parsed ((List.ofFn a).take q.width) length
    obtain ⟨endCfg, timed, stop, output⟩ := run_selected arity (List.ofFn a) nfits c halt run
    refine ⟨endCfg, timed, stop, ?_⟩
    rw [output, result, trimmed_width a wide]
    simp [RawSATBatch.paddedCircuit, parsed, wide, BooleanCircuit.eval_ofFormula, UnboundedFormula.rename_inputs_eval]

end

end NPOracle.PaddedSATWitnessTM
