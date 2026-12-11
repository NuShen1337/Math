import Theoretical.Machines.SAT.SATWitnessOccurrenceTMModel
import Theoretical.Machines.SAT.SATNestedFrameTM
import Theoretical.Machines.Core.GeneratedSATWitnessCall
import Theoretical.Machines.BitOracle.BitMachineComposeBridge

namespace NPOracle.SATWitnessOccurrenceTM

open Turing StateTransition SATQueryCertificate ThresholdEncoding

noncomputable section

private abbrev RunsIn (G : Generator) (a b : Cfg G) (n : Nat) : Prop := Nonempty (EvalsToInTime (machine G).step a (some b) n)

private theorem one (G : Generator) {a b : Cfg G} (h : (machine G).step a = some b) : RunsIn G a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow (G : Generator) {a b c : Cfg G} {m n : Nat} (h : RunsIn G a b m) (g : RunsIn G b c n) :
    RunsIn G a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine G).step m n a b (some c) first next⟩

private theorem frame_other (G : Generator) (k : SATNestedFrameTM.Stack) (h : k ≠ .inl .left) : frameSlot G k = .inr k := by
  cases k with
  | inl k => cases k <;> first | rfl | exact False.elim (h rfl)
  | inr _ => rfl

theorem frame_inj (G : Generator) : Function.Injective (framePhase G).slot := by
  intro i j e
  change frameSlot G i = frameSlot G j at e
  by_cases hi : i = .inl .left
  · subst i
    by_contra hj
    rw [frame_other G j (Ne.symm hj)] at e
    cases e
  · rw [frame_other G i hi] at e
    by_cases hj : j = .inl .left
    · subst j
      cases e
    · rw [frame_other G j hj] at e
      exact Sum.inr.inj e

private theorem call_inj (G : Generator) : Function.Injective (callPhase G).slot := fun _ _ => Sum.inl.inj

private def saved (G : Generator) (code witness : List Bool) : Tapes G :=
  StackPhaseLink.place (framePhase G) (candidate G witness) (SATNestedFrameTM.final code).stk

private abbrev asInput (G : Generator) (code : List Bool) : List (G.machine.Γ G.machine.k₀) :=
  cast (congrArg List G.inputBool.symm) code

private theorem entrance (G : Generator) (code witness : List Bool) (k : GeneratedSATWitnessCall.Stack G) :
    (GeneratedSATWitnessCall.start G code witness).stk k =
      match k with
      | .inl (.inl r) => (initList G.machine (asInput G code)).stk r
      | .inl (.inr (.inl .witness)) => witness
      | _ => [] := by
  let input := GeneratedSATWitnessTM.start G code witness
  change StackPhaseLink.place (GeneratedSATWitnessCall.verifyPhase G) (GeneratedSATWitnessCall.blank G) input.stk k = _
  cases k with
  | inr u =>
    exact StackPhaseLink.place_other (GeneratedSATWitnessCall.verifyPhase G) _ _ _
      (by rintro ⟨j,e⟩; change Sum.inl j = Sum.inr u at e; cases e)
  | inl k =>
    have tape := StackPhaseLink.place_here (GeneratedSATWitnessCall.verifyPhase G) (fun _ _ e => Sum.inl.inj e)
      (GeneratedSATWitnessCall.blank G) input.stk k
    change StackPhaseLink.place (GeneratedSATWitnessCall.verifyPhase G) (GeneratedSATWitnessCall.blank G) input.stk (.inl k) = _ at tape
    rw [tape]
    cases k with
    | inl k =>
      exact StackPhaseLink.place_here (GeneratedSATWitnessTM.generatePhase G) (fun _ _ e => Sum.inl.inj e)
        (GeneratedSATWitnessTM.paddedTape G witness) (initList G.machine (asInput G code)).stk k
    | inr k =>
      have outside := StackPhaseLink.place_other (GeneratedSATWitnessTM.generatePhase G)
        (GeneratedSATWitnessTM.paddedTape G witness) (initList G.machine (asInput G code)).stk (.inr k)
        (by rintro ⟨j,e⟩; cases e)
      cases k with
      | inl k => cases k <;> exact outside
      | inr _ => exact outside

private theorem enter_call (G : Generator) (code witness : List Bool) :
    (machine G).step (StackPhaseLink.image (framePhase G) (candidate G witness) (SATNestedFrameTM.final code)) =
      some (StackPhaseLink.image (callPhase G) (saved G code witness) (GeneratedSATWitnessCall.start G code witness)) := by
  let work := saved G code witness
  have input : work (.inl (generatorInput G)) = asInput G code :=
    StackPhaseLink.place_here (framePhase G) (frame_inj G) (candidate G witness) (SATNestedFrameTM.final code).stk (.inl .left)
  have other {k : GeneratedSATWitnessCall.Stack G} (h : k ≠ generatorInput G) :
      work (.inl k) = candidate G witness (.inl k) := by
    apply StackPhaseLink.place_other
    rintro ⟨p, e⟩
    change frameSlot G p = Sum.inl k at e
    by_cases left : p = .inl .left
    · subst p
      exact h (Sum.inl.inj e).symm
    · rw [frame_other G p left] at e
      cases e
  have tapes : StackPhaseLink.place (callPhase G) work (GeneratedSATWitnessCall.start G code witness).stk = work := by
    apply StackPhaseLink.place_agrees (callPhase G) (call_inj G)
    · intro k
      change work (.inl k) = (GeneratedSATWitnessCall.start G code witness).stk k
      rw [entrance]
      cases k with
      | inr k => exact other (by intro e; cases e)
      | inl k => cases k with
        | inl r =>
          by_cases h : r = G.machine.k₀
          · subst r
            exact input.trans (BitMachineCompose.init_at G.machine (asInput G code)).symm
          · rw [other (by intro e; exact h (Sum.inl.inj (Sum.inl.inj e)))]
            change [] = (initList G.machine (asInput G code)).stk r
            exact (BitMachineCompose.init_else G.machine (asInput G code) h).symm
        | inr k =>
          have distinct : (Sum.inl (Sum.inr k) : GeneratedSATWitnessCall.Stack G) ≠ generatorInput G := by
            intro eq
            have invalid := Sum.inl.inj eq
            cases invalid
          have t := other distinct
          cases k with
          | inl k => cases k <;> exact t
          | inr _ => exact t
    · exact fun _ _ => rfl
  unfold StackPhaseLink.image
  rw [tapes]
  rfl

private theorem finish_call (G : Generator) (code witness : List Bool) (value : Bool) :
    (machine G).step (StackPhaseLink.image (callPhase G) (saved G code witness) (GeneratedSATWitnessCall.final G value)) =
      some (final G value) := by
  have tapes : StackPhaseLink.place (callPhase G) (saved G code witness) (GeneratedSATWitnessCall.final G value).stk =
      (final G value).stk := by
    apply StackPhaseLink.place_agrees (callPhase G) (call_inj G)
    · intro k
      cases k <;> rfl
    · intro k outside
      cases k with
      | inl k => exact False.elim (outside ⟨k, rfl⟩)
      | inr k =>
        have here (q : SATNestedFrameTM.Stack) := (StackPhaseLink.place_here (framePhase G) (frame_inj G)
          (candidate G witness) (SATNestedFrameTM.final code).stk q).symm
        cases k with
        | inl k =>
          cases k with
          | left =>
            have absent : ¬∃ p : SATNestedFrameTM.Stack, (framePhase G).slot p = .inr (.inl .left) := by
              rintro ⟨p, e⟩
              by_cases hp : p = .inl .left
              · subst p
                cases e
              · change frameSlot G p = .inr (.inl .left) at e
                rw [frame_other G p hp] at e
                exact hp (Sum.inr.inj e)
            exact (StackPhaseLink.place_other (framePhase G) (candidate G witness) (SATNestedFrameTM.final code).stk _ absent).symm
          | right => exact here (.inl .right)
          | leftReverse => exact here (.inl .leftReverse)
          | rightReverse => exact here (.inl .rightReverse)
          | width => exact here (.inl .width)
          | output => exact here (.inl .output)
        | inr k => exact here (.inr k)
  change some (⟨none, .inr (.inr false),
    StackPhaseLink.place (callPhase G) (saved G code witness) (GeneratedSATWitnessCall.final G value).stk⟩ : Cfg G) = _
  rw [tapes]
  rfl

/-- Assemble both raw SAT query frames, generate the query, verify the
supplied witness, and return the matrix bit on a clean finite machine. -/
theorem run_occurrence (G : Generator) (word tape history : List Bool) {width : Nat}
    (fits : (G.query (frame word tape) history).length ≤ width) (a : Transcript width) :
    RunsIn G (start G word tape history (List.ofFn a))
      (final G ((RawSATBatch.paddedCircuit width (G.query (frame word tape) history)).eval a))
      (timeBound G word.length tape.length history.length width) := by
  let code := frame (frame word tape) history
  let witness := List.ofFn a
  let value := (RawSATBatch.paddedCircuit width (G.query (frame word tape) history)).eval a
  have front := StackPhaseLink.embed_run (framePhase G) (frame_inj G) (fun _ => rfl) (candidate G witness)
    SATNestedFrameTM.instructions (instructions G) (fun _ => rfl) (SATNestedFrameTM.run_nested_frame word tape history)
  have check := StackPhaseLink.embed_run (callPhase G) (call_inj G) (fun _ => rfl) (saved G code witness)
    (GeneratedSATWitnessCall.instructions G) (instructions G) (fun _ => rfl)
    (GeneratedSATWitnessCall.run_call G (frame word tape) history fits a)
  have full := follow G (follow G (follow G front (one G (enter_call G code witness))) check)
    (one G (finish_call G code witness value))
  have size : (frame (frame word tape) history).length = 4 * word.length + 2 * tape.length + history.length + 3 := by
    simp only [frame, List.length_append, unary_length]
    omega
  have clock : SATNestedFrameTM.timeBound word.length tape.length history.length + 1 +
      GeneratedSATWitnessCall.timeBound G (frame (frame word tape) history).length width + 1 =
        timeBound G word.length tape.length history.length width := by
    rw [size]
    unfold timeBound
    omega
  rw [clock] at full
  exact full

end

end NPOracle.SATWitnessOccurrenceTM
