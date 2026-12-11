import Theoretical.Hierarchy.Advice.BatchReplayFinish
import Theoretical.Hierarchy.Toda.TodaPortWriter
import Theoretical.Hierarchy.Toda.TodaFourPorts

namespace NPOracle.TodaExistential.Timed.Ports

open BitOracleTime BitOracleReplay BitEmit Turing

variable (V : ThreeBlockTime.Verifier)

private def plain : Machine where
  base := machine V
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.cast V.output
  queryStack := none
  queryAlphabet := Equiv.refl Bool
  calls _ := false
  resume _ _ := .halt

private theorem plain_step :
    (plain V).step (fun _ => false) = (machine V).step := by
  funext c
  obtain ⟨l,r,w⟩ := c
  cases l <;> rfl

variable {X : Type} {s w a b c : X → List Bool} {f : X → Bool}

/-- Replay on a clock of known length. Only the written inputs need
satisfy the preconditions of the verifier. The generator itself is total. -/
theorem test_writer (p : Polynomial Nat) (hw : Writes s w) (ha : Writes s a)
    (hb : Writes s b) (hc : Writes s c)
    (run : ∀ x, V.runs p (w x) (a x) (b x) (c x) (f x)) : Tests s f := by
  have input := (packet_writer hw).append
    ((packet_writer ha).append ((packet_writer hb).append (packet_writer hc)))
  have time := (((((hw.length.add ha.length).add hb.length).add hc.length).add
    (Counts.constant s 4)).add (hw.length.eval p)).add (Counts.constant s 1)
  refine (Batch.result_writer (plain V) input (Batch.false_writer time) true).eq fun x => ?_
  obtain ⟨d,path,halt,out⟩ := simulate V (run x)

  let u := pack (w x) (a x) (b x) (c x)
  let k := (w x).length + (a x).length + (b x).length + (c x).length + 4 + p.eval (w x).length + 1
  have path' : Nonempty (StateTransition.EvalsToInTime ((plain V).step (fun _ => false))
      (initList (machine V) u) (some d) k) := by
    rw [plain_step]
    exact path
  obtain ⟨qs,⟨n,le,log⟩⟩ := TraceWithin.of_run (plain V).queryAt path'
  have hi : initial (plain V) u = initList (machine V) u := by
    change initList (machine V) (u.map id) = _
    rw [List.map_id]
  have h := Batch.reaches (plain V) (w := u) log halt (k := k) (i := 0) le hi
  have bits (i : Nat) : Batch.streamAnswers (plain V) u (fun _ => false) i =
      List.replicate i false := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Batch.streamAnswers,ih,List.replicate_succ']
  unfold Batch.atTime at h
  rw [bits] at h
  change [report (plain V) (replay (plain V) u (List.replicate k false))] = [f x]
  rw [h]
  change [((d.stk (machine V).k₁).map (Equiv.cast V.output)).head?.getD false] = _
  rw [out]
  change [Equiv.cast V.output (cast V.output.symm (f x))] = _
  simp

end NPOracle.TodaExistential.Timed.Ports
