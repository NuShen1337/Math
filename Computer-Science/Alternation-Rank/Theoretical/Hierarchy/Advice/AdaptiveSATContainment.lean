import Theoretical.Machines.BitOracle.BitOracleReplayTM
import Theoretical.Hierarchy.Advice.ThreeBlockTime
import Theoretical.Witness.WitnessProbability

namespace NPOracle.BitOracleReplay

open Turing StateTransition BitOracleTime AdaptiveSATBlocks SATQueryCertificate ThreeBlockTime
open BitOracleReplayTM (generator generate)

noncomputable section

private def tapeEquiv (n : Nat) : Tape n ≃ (Fin n → Bool) :=
  Equiv.arrowCongr (Equiv.refl _) (coinCode.symm.trans finTwoEquiv)

private theorem count {n : Nat} (bad : (Fin n → Bool) → Prop) :
    eventCount (Tape n) (fun tape => bad (tapeEquiv n tape)) = eventCount _ bad := by
  rw [eventCount_card,eventCount_card,Nat.card_congr ((tapeEquiv n).subtypeEquivOfSubtype (p := bad))]

variable (M : Machine) (coins time : Polynomial Nat) (word : List Bool)

private abbrev layout := uniformLayout (generator M false) coins time word.length

private def readout : Output (layout M coins time word) :=
  fun tape a => report M (replay M (frame word (tapeWord tape)) (List.ofFn a))

private theorem readout_computed (tape : Tape (coins.eval word.length)) (a : Transcript (time.eval word.length)) :
    (generator M true).generate (frame (frame word (tapeWord tape)) (List.ofFn a)) =
      [readout M coins time word tape a] :=
  generate M true _ _

private theorem canonical (tape : Tape (coins.eval word.length)) :
    let query := uniformQuery (generator M false) coins time word
    (fun i past => CircuitSATGeneratorTM.SAT (query tape i past)) =
      system M CircuitSATGeneratorTM.SAT (frame word (tapeWord tape)) (time.eval word.length) := by
  funext i past
  change CircuitSATGeneratorTM.SAT ((generator M false).generate
    (frame (frame word (tapeWord tape)) (List.ofFn past))) = _
  rw [generate]
  rfl

/-- No extra error is introduced on any random tape. The query schedule
uses the original time bound, including clock ticks with no oracle call. -/
theorem compile_output (tape : Tape (coins.eval word.length)) (b : Bool) (c : M.base.Cfg)
    (ran : Nonempty (EvalsToInTime (M.step RawSATBatch.answerBit)
      (initial M (frame word (tapeWord tape))) (some c) (time.eval word.length)))
    (halt : c.l = none) (out : (c.stk M.base.k₁).map M.outputAlphabet = [b]) :
    let query := uniformQuery (generator M false) coins time word
    let a := run (fun i past => CircuitSATGeneratorTM.SAT (query tape i past))
    (generator M true).generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [b] := by
  dsimp only
  rw [canonical M coins time word tape, generate]
  have exactRun := replay_run M CircuitSATGeneratorTM.SAT (frame word (tapeWord tape))
    (time.eval word.length) c ran halt
  refine (congrArg (BitOracleReplayTM.result M true) exactRun).trans ?_
  simp [BitOracleReplayTM.result,report,out]

/-- Compile one actual SAT-oracle machine into the two timed generators.
The only clock hypothesis concerns genuine SAT runs. On arbitrary answer
histories the two generated machines have their own proved time bounds. -/
theorem compile_adaptive (language : List Bool → Prop) (h : BPPWithSAT language) :
    GeneratedAdaptiveSAT (characteristic language) := by
  obtain ⟨A,random,steps,alg⟩ := h
  refine ⟨generator A false,generator A true,random,steps,fun w => ?_⟩
  obtain ⟨output,exec,error⟩ := alg w
  refine ⟨readout A random steps w,readout_computed A random steps w,?_⟩
  let n := random.eval w.length
  let q := uniformQuery (generator A false) random steps w
  have exactOutput (tape : Tape n) :
      readout A random steps w tape (run (fun i past => CircuitSATGeneratorTM.SAT (q tape i past))) =
        output (tapeEquiv n tape) := by
    obtain ⟨c,ran,halt,out⟩ := exec (tapeEquiv n tape)
    have step := compile_output A random steps w tape (output (tapeEquiv n tape)) c ran halt out
    have eq := (readout_computed A random steps w tape
      (run (fun i past => CircuitSATGeneratorTM.SAT (q tape i past)))).symm.trans step
    exact (List.cons.inj eq).1
  let bad := fun tape => output tape ≠ characteristic language w
  have same : (fun tape : Tape n => readout A random steps w tape
      (run (fun i past => CircuitSATGeneratorTM.SAT (q tape i past))) ≠ characteristic language w) =
      fun tape => bad (tapeEquiv n tape) := by
    funext tape
    exact congrArg (fun b => b ≠ characteristic language w) (exactOutput tape)
  change 3 * eventCount (Tape n) (fun tape => readout A random steps w tape
    (run (fun i past => CircuitSATGeneratorTM.SAT (q tape i past))) ≠ characteristic language w) ≤
      Fintype.card (Tape n)
  have eq := (congrArg (eventCount (Tape n)) same).trans (count bad)
  exact (congrArg (3 * ·) eq).le.trans (error.trans (Fintype.card_congr (tapeEquiv n)).ge)

/-- Relativized three-block containment for arbitrary polynomial-time
adaptive SAT machines with a polynomial random tape. -/
theorem adaptive_containment (language : List Bool → Prop) (h : BPPWithSAT language) :
    Defines true (characteristic language) ∧ Defines false (characteristic language) :=
  generated_containment _ (compile_adaptive language h)

theorem batch_containment (language : List Bool → Prop) (h : RawSATBatch.BPPWithSATBatch language) :
    Defines true (characteristic language) ∧ Defines false (characteristic language) :=
  adaptive_containment language (batch_inclusion language h)

end

end NPOracle.BitOracleReplay
