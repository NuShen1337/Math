import Theoretical.Machines.SAT.SATClaimStepTMModel
import Theoretical.Machines.SAT.SATWitnessOccurrenceTM
import Theoretical.Machines.SAT.SATTraceCursorTM

namespace NPOracle.SATClaimStepTM

open Turing StateTransition SATQueryCertificate

noncomputable section

private abbrev RunsIn (G : Generator) (a b : Cfg G) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime (machine G).step a (some b) n)

private theorem one (G : Generator) {a b : Cfg G} (h : (machine G).step a = some b) : RunsIn G a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow (G : Generator) {a b c : Cfg G} {m n : Nat} (h : RunsIn G a b m) (g : RunsIn G b c n) :
    RunsIn G a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine G).step m n a b (some c) first next⟩

private theorem cursor_inj (G : Generator) : Function.Injective (cursorPhase G).slot := by
  intro i j e
  change cursorSlot G i = cursorSlot G j at e
  cases i <;> cases j <;> first | rfl | cases e

private theorem check_inj (G : Generator) : Function.Injective (checkPhase G).slot :=
  fun _ _ => Sum.inl.inj

abbrev wordCode (G : Generator) (word : List Bool) : List (G.machine.Γ G.machine.k₀) :=
  cast (congrArg List G.inputBool.symm) word

def ports (G : Generator) (word tape prior candidate : List Bool) : SATWitnessOccurrenceTM.Tapes G
  | .inl (.inl (.inl k)) => (initList G.machine (wordCode G word)).stk k
  | .inl (.inl (.inr (.inl .witness))) => candidate
  | .inr (.inl .right) => tape
  | .inr (.inr _) => prior
  | _ => []

theorem occurrence_tapes (G : Generator) (word tape prior candidate : List Bool) :
    (SATWitnessOccurrenceTM.start G word tape prior candidate).stk = ports G word tape prior candidate := by
  apply StackPhaseLink.place_agrees _ (SATWitnessOccurrenceTM.frame_inj G)
  · intro k
    have get (j : BitPairFrameTM.Stack) : (SATNestedFrameTM.start word tape prior).stk (.inl j) =
        (BitPairFrameTM.start word tape).stk j :=
      StackPhaseLink.place_here SATNestedFrameTM.inner (fun _ _ e => Sum.inl.inj e) _ _ j
    cases k with
    | inl j =>
      rw [get]
      cases j with
      | left => exact BitMachineCompose.init_at G.machine (wordCode G word)
      | _ => rfl
    | inr u =>
      have saved : (SATNestedFrameTM.start word tape prior).stk (.inr u) = prior :=
        StackPhaseLink.place_other SATNestedFrameTM.inner (SATNestedFrameTM.kept prior)
          (BitPairFrameTM.start word tape).stk _ (by rintro ⟨j, e⟩; cases e)
      rw [saved]
      rfl
  · intro k outside
    cases k with
    | inl k =>
      cases k with
      | inr u => rfl
      | inl k =>
        cases k with
        | inl j =>
          have ne : j ≠ G.machine.k₀ := by
            rintro rfl
            exact outside ⟨.inl .left, rfl⟩
          exact BitMachineCompose.init_else G.machine (wordCode G word) ne
        | inr k =>
          cases k with
          | inl k => cases k <;> rfl
          | inr _ => rfl
    | inr k =>
      cases k with
      | inl j =>
        cases j with
        | right => exact False.elim (outside ⟨.inl .right, rfl⟩)
        | _ => rfl
      | inr u => exact False.elim (outside ⟨.inr u, rfl⟩)

/-- Locations shared by the cursor and the raw verifier are the two
output tapes of the cursor. The other verifier tapes keep their input. -/
def bank (G : Generator) (word tape trace witnesses rev prior candidate : List Bool) (width : Nat) : Tapes G
  | .inl k => ports G word tape prior candidate k
  | .inr (.inl .trace) => trace
  | .inr (.inl .witnesses) => witnesses
  | .inr (.inl .before) => rev
  | .inr (.inl .width) => List.replicate width ()
  | _ => []

private theorem cursor_outside (G : Generator) (word tape trace witnesses rev prior candidate : List Bool) (width : Nat)
    (k : Stack G) (outside : ¬ ∃ j, (cursorPhase G).slot j = k) :
    bank G word tape trace witnesses rev prior candidate width k = work G word tape k := by
  cases k with
  | inl k =>
    change ports G word tape prior candidate k = (SATWitnessOccurrenceTM.start G word tape [] []).stk k
    rw [occurrence_tapes]
    cases k with
    | inr k =>
      cases k with
      | inl k => cases k <;> rfl
      | inr u => exact False.elim (outside ⟨.history, rfl⟩)
    | inl k =>
      cases k with
      | inr u => rfl
      | inl k =>
        cases k with
        | inl _ => rfl
        | inr k =>
          cases k with
          | inr u => rfl
          | inl k =>
            cases k <;> first | rfl | exact False.elim (outside ⟨.candidate, rfl⟩)
  | inr k =>
    cases k with
    | inr _ => rfl
    | inl k =>
      cases k with
      | trace => exact False.elim (outside ⟨.trace, rfl⟩)
      | witnesses => exact False.elim (outside ⟨.witnesses, rfl⟩)
      | before => exact False.elim (outside ⟨.before, rfl⟩)
      | width => exact False.elim (outside ⟨.width, rfl⟩)
      | _ => rfl

theorem start_tapes (G : Generator) (word tape trace witnesses prior : List Bool) (width : Nat) :
    (start G word tape trace witnesses prior width).stk =
      bank G word tape trace witnesses prior.reverse [] [] width := by
  apply StackPhaseLink.place_agrees _ (cursor_inj G)
  · intro k
    cases k <;> rfl
  · exact cursor_outside G word tape trace witnesses prior.reverse [] [] width

private def checked (G : Generator) (trace witnesses rev : List Bool) (width : Nat)
    (claim value : Bool) : Tapes G
  | .inl (.inl (.inr _)) => [value]
  | .inr (.inl .trace) => trace
  | .inr (.inl .witnesses) => witnesses
  | .inr (.inl .before) => rev
  | .inr (.inl .width) => List.replicate width ()
  | .inr (.inr _) => [claim]
  | _ => []

private theorem enter_check (G : Generator) (word tape trace witnesses before bits : List Bool) (claim : Bool) :
    let keep := checked G trace witnesses (claim :: before.reverse) bits.length claim false
    (machine G).step (StackPhaseLink.image (cursorPhase G) (work G word tape)
      (SATTraceCursorTM.final claim trace witnesses before bits)) =
      some (StackPhaseLink.image (checkPhase G) keep (SATWitnessOccurrenceTM.start G word tape before bits)) := by
  let rev := claim :: before.reverse
  let keep := checked G trace witnesses rev bits.length claim false
  let old := bank G word tape trace witnesses rev before bits bits.length
  have cursor : StackPhaseLink.place (cursorPhase G) (work G word tape)
      (SATTraceCursorTM.final claim trace witnesses before bits).stk = old := by
    apply StackPhaseLink.place_agrees _ (cursor_inj G)
    · intro k
      cases k <;> rfl
    · exact cursor_outside G word tape trace witnesses rev before bits bits.length
  have check : StackPhaseLink.place (checkPhase G) keep (SATWitnessOccurrenceTM.start G word tape before bits).stk =
      Function.update old (savedClaim G) [claim] := by
    rw [occurrence_tapes]
    apply StackPhaseLink.place_agrees _ (check_inj G)
    · intro k
      rw [Function.update_of_ne (show (checkPhase G).slot k ≠ savedClaim G from Sum.inl_ne_inr)]
      rfl
    · intro k outside
      rcases k with (k | (k | u))
      · exact False.elim (outside ⟨k, rfl⟩)
      · rw [Function.update_of_ne (by intro e; cases e)]
        cases k <;> rfl
      · exact Function.update_self _ _ _
  change TM2.step (instructions G) (StackPhaseLink.image (cursorPhase G) (work G word tape)
    (SATTraceCursorTM.final claim trace witnesses before bits)) =
    some (StackPhaseLink.image (checkPhase G) keep (SATWitnessOccurrenceTM.start G word tape before bits))
  unfold StackPhaseLink.image
  rw [cursor, check]
  rfl

private theorem finish_check (G : Generator) (trace witnesses before bits : List Bool) (claim value : Bool) :
    let keep := checked G trace witnesses (claim :: before.reverse) bits.length claim false
    (machine G).step (StackPhaseLink.image (checkPhase G) keep (SATWitnessOccurrenceTM.final G value)) =
      some (final G trace witnesses (before ++ [claim]) bits.length (claim && !value)) := by
  let rev := claim :: before.reverse
  let keep := checked G trace witnesses rev bits.length claim false
  let last := checked G trace witnesses rev bits.length claim value
  have placed : StackPhaseLink.place (checkPhase G) keep (SATWitnessOccurrenceTM.final G value).stk = last := by
    apply StackPhaseLink.place_agrees _ (check_inj G)
    · intro k
      rcases k with ((k | u) | k) <;> rfl
    · intro k outside
      rcases k with (k | (k | u))
      · exact False.elim (outside ⟨k, rfl⟩)
      · cases k <;> rfl
      · rfl
  have tapes : Function.update (Function.update (Function.update last (answerTape G) []) (savedClaim G) [])
      (answerTape G) [claim && !value] = endTapes G trace witnesses (before ++ [claim]) bits.length (claim && !value) := by
    funext j
    rcases j with (((k | u) | k) | (k | u))
    · rw [Function.update_of_ne (by intro e; cases e), Function.update_of_ne Sum.inl_ne_inr,
        Function.update_of_ne (by intro e; cases e)]
      rfl
    · exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by intro e; cases e), Function.update_of_ne Sum.inl_ne_inr,
        Function.update_of_ne (by intro e; cases e)]
      rfl
    · rw [Function.update_of_ne Sum.inr_ne_inl, Function.update_of_ne (by intro e; cases e),
        Function.update_of_ne Sum.inr_ne_inl]
      cases k <;> first | rfl | simp [last, checked, rev, endTapes]
    · rw [Function.update_of_ne Sum.inr_ne_inl]
      exact Function.update_self _ _ _
  change TM2.step (instructions G) (StackPhaseLink.image (checkPhase G) keep (SATWitnessOccurrenceTM.final G value)) =
    some (final G trace witnesses (before ++ [claim]) bits.length (claim && !value))
  unfold StackPhaseLink.image
  rw [placed]
  exact congrArg (fun t => some (⟨none, .inr (.inr false), t⟩ : Cfg G)) tapes

/-- One uniform controller reads the next claim and its witness, checks
the generated query using the old history, and returns a failed YES bit.
Its surviving stacks contain the next prefix and both unread suffixes. -/
theorem run_claim (G : Generator) (word tape traceTail witnessTail before : List Bool) (claim : Bool)
    {width : Nat} (a : Transcript width) (fits : (G.query (frame word tape) before).length ≤ width) :
    RunsIn G (start G word tape (claim :: traceTail) (List.ofFn a ++ witnessTail) before width)
      (final G traceTail witnessTail (before ++ [claim]) width
        (claim && !((RawSATBatch.paddedCircuit width (G.query (frame word tape) before)).eval a)))
      (timeBound G word.length tape.length before.length width) := by
  let value := (RawSATBatch.paddedCircuit width (G.query (frame word tape) before)).eval a
  let bits := List.ofFn a
  let keep := checked G traceTail witnessTail (claim :: before.reverse) bits.length claim false
  have front := StackPhaseLink.embed_run (cursorPhase G) (cursor_inj G) (fun _ => rfl) (work G word tape)
    SATTraceCursorTM.instructions (instructions G) (fun _ => rfl)
    (SATTraceCursorTM.run_next claim traceTail witnessTail before bits)
  have verify := StackPhaseLink.embed_run (checkPhase G) (check_inj G) (fun _ => rfl) keep
    (SATWitnessOccurrenceTM.instructions G) (instructions G) (fun _ => rfl)
    (SATWitnessOccurrenceTM.run_occurrence G word tape before fits a)
  have full := follow G (follow G (follow G front
    (one G (enter_check G word tape traceTail witnessTail before bits claim))) verify)
    (one G (finish_check G traceTail witnessTail before bits claim value))
  have size : bits.length = width := List.length_ofFn
  rw [size] at full
  have clock : SATTraceCursorTM.timeBound before.length width + 1 +
      SATWitnessOccurrenceTM.timeBound G word.length tape.length before.length width + 1 =
      timeBound G word.length tape.length before.length width := by unfold timeBound; omega
  rw [clock] at full
  exact full

end

end NPOracle.SATClaimStepTM
