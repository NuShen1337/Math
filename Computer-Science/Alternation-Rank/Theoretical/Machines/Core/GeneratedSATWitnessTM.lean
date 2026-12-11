import Theoretical.Machines.Core.GeneratedSATWitnessTMModel
import Theoretical.Machines.SAT.PaddedSATWitnessTM
import Theoretical.Machines.Core.RawAdaptiveSATCover

namespace NPOracle.GeneratedSATWitnessTM

open Turing StateTransition SATQueryCertificate Polynomial

noncomputable section

private abbrev RunsIn (G : Generator) (a b : Cfg G) (n : Nat) :=
  Nonempty (EvalsToInTime (machine G).step a (some b) n)

private theorem one (G : Generator) {a b : Cfg G} (h : (machine G).step a = some b) : RunsIn G a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow (G : Generator) {a b c : Cfg G} {m n : Nat} (h : RunsIn G a b m) (g : RunsIn G b c n) :
    RunsIn G a c (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine G).step m n a b (some c) h g⟩

private theorem generate_injective (G : Generator) : Function.Injective (generatePhase G).slot := by
  intro i j h
  exact Sum.inl.inj h

private theorem verify_other (G : Generator) (k : PaddedSATWitnessTM.Stack) (h : k ≠ PaddedSATWitnessTM.query) :
    verifySlot G k = .inr k := by
  cases k with
  | inl _ => rfl
  | inr k => cases k with
    | prepare k => cases k <;> first | rfl | exact False.elim (h rfl)
    | evaluate _ => rfl

private theorem verify_injective (G : Generator) : Function.Injective (verifyPhase G).slot := by
  intro i j equal
  change verifySlot G i = verifySlot G j at equal
  by_cases hi : i = PaddedSATWitnessTM.query
  · subst i
    by_contra hj
    rw [verify_other G j (Ne.symm hj)] at equal
    cases equal
  · rw [verify_other G i hi] at equal
    by_cases hj : j = PaddedSATWitnessTM.query
    · subst j
      cases equal
    · rw [verify_other G j hj] at equal
      exact Sum.inr.inj equal

private def output (G : Generator) (word : List Bool) : G.machine.Cfg :=
  haltList G.machine (cast (congrArg List G.outputBool.symm) word)

private def afterGenerator (G : Generator) (word witness : List Bool) : Tapes G :=
  StackPhaseLink.place (generatePhase G) (paddedTape G witness) (output G word).stk

private theorem witness_start (G : Generator) (word witness : List Bool) :
    (machine G).step (StackPhaseLink.image (generatePhase G) (paddedTape G witness) (output G word)) =
      some (StackPhaseLink.image (verifyPhase G) (afterGenerator G word witness) (PaddedSATWitnessTM.start word witness)) := by
  let work := afterGenerator G word witness
  have agreement : StackPhaseLink.place (verifyPhase G) work (PaddedSATWitnessTM.start word witness).stk = work := by
    apply StackPhaseLink.place_agrees (verifyPhase G) (verify_injective G)
    · intro k
      by_cases raw : k = PaddedSATWitnessTM.query
      · subst k
        have source := StackPhaseLink.place_here (generatePhase G) (generate_injective G)
          (paddedTape G witness) (output G word).stk G.machine.k₁
        have read : (output G word).stk G.machine.k₁ = cast (congrArg List G.outputBool.symm) word := by simp [output, haltList]
        exact source.trans read
      · have outside : ¬ ∃ k', (generatePhase G).slot k' = (verifyPhase G).slot k := by
          change ¬ ∃ k', Sum.inl k' = verifySlot G k
          rw [verify_other G k raw]
          rintro ⟨j, impossible⟩
          cases impossible
        have old := StackPhaseLink.place_other (generatePhase G) (paddedTape G witness) (output G word).stk _ outside
        refine old.trans ?_
        cases k with
        | inl k => cases k <;> rfl
        | inr k => cases k with
          | prepare k => cases k <;> first | rfl | exact False.elim (raw rfl)
          | evaluate _ => rfl
    · exact fun _ _ => rfl
  unfold StackPhaseLink.image
  rw [agreement]
  rfl

private theorem fits_clock (G : Generator) (program history : List Bool) :
    G.clock.eval (frame program history).length + 1 + PaddedSATWitnessTM.timeBound (G.query program history).length + 1 ≤
      (clock G).eval (frame program history).length := by
  have size := generated_query_length G program history
  have square : (3 * (G.query program history).length + 5) ^ 2 ≤
      (3 * G.queryClock.eval (frame program history).length + 5) ^ 2 := by gcongr
  simp only [clock, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
  unfold PaddedSATWitnessTM.timeBound SATWitnessVerificationTM.timeBound checkClock
  omega

/-- The uniform generator writes the actual raw query onto the verifier's
source stack. The padded witness sits on its own stack throughout generation. -/
theorem run_generated_witness (G : Generator) (program history : List Bool) {width : Nat}
    (fits : (G.query program history).length ≤ width) (a : Transcript width) :
    ∃ c, RunsIn G (start G (frame program history) (List.ofFn a)) c ((clock G).eval (frame program history).length) ∧
      c.l = none ∧ (c.stk (.inr PaddedSATWitnessTM.results)).headD false =
        (RawSATBatch.paddedCircuit width (G.query program history)).eval a := by
  let word := G.query program history
  let witness := List.ofFn a
  let work := afterGenerator G word witness
  obtain ⟨c, checked, halted, result⟩ := PaddedSATWitnessTM.run_padded word fits a
  have generator := StackPhaseLink.embed_run (generatePhase G) (generate_injective G) (fun _ => rfl)
    (paddedTape G witness) G.machine.m (instructions G) (fun _ => rfl) (G.runs (frame program history))
  have check := StackPhaseLink.embed_run (verifyPhase G) (verify_injective G) (fun _ => rfl) work
    PaddedSATWitnessTM.instructions (instructions G) (fun _ => rfl) checked
  let finish : Cfg G := ⟨none, (verifyPhase G).save c.var, StackPhaseLink.place (verifyPhase G) work c.stk⟩
  have last : (machine G).step (StackPhaseLink.image (verifyPhase G) work c) = some finish := by
    unfold StackPhaseLink.image
    rw [halted]
    rfl
  obtain ⟨run⟩ := follow G (follow G (follow G generator (one G (witness_start G word witness))) check) (one G last)
  refine ⟨finish, ⟨⟨run.toEvalsTo, run.steps_le_m.trans (fits_clock G program history)⟩⟩, rfl, ?_⟩
  have tape := StackPhaseLink.place_here (verifyPhase G) (verify_injective G) work c.stk PaddedSATWitnessTM.results
  change (StackPhaseLink.place (verifyPhase G) work c.stk (.inr PaddedSATWitnessTM.results)).headD false = _
  rw [show StackPhaseLink.place (verifyPhase G) work c.stk (.inr PaddedSATWitnessTM.results) = c.stk PaddedSATWitnessTM.results from tape]
  exact result

end

end NPOracle.GeneratedSATWitnessTM
