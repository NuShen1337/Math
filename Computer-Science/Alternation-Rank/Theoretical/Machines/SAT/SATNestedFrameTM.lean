import Theoretical.Machines.SAT.SATNestedFrameTMModel
import Theoretical.Machines.BitOracle.BitPairFrameTM
import Theoretical.Machines.Core.ThresholdEncoding

namespace NPOracle.SATNestedFrameTM

open Turing StateTransition SATQueryCertificate ThresholdEncoding

private abbrev RunsIn (a b : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime machine.step a (some b) n)

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (g : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) first next⟩

private theorem inner_inj : Function.Injective inner.slot := fun _ _ => Sum.inl.inj

private theorem outer_inj : Function.Injective outer.slot := by
  intro i j h
  cases i <;> cases j <;> first | rfl | cases h

private noncomputable def saved (program history : List Bool) : Tapes :=
  StackPhaseLink.place inner (kept history) (BitPairFrameTM.final program).stk

private theorem handoff (program history : List Bool) :
    machine.step (StackPhaseLink.image inner (kept history) (BitPairFrameTM.final program)) =
      some (StackPhaseLink.image outer (saved program history) (BitPairFrameTM.start program history)) := by
  have stored : ∀ k : BitPairFrameTM.Stack,
      saved program history (.inl k) = (BitPairFrameTM.final program).stk k :=
    StackPhaseLink.place_here inner inner_inj (kept history) (BitPairFrameTM.final program).stk
  have right : saved program history (.inr ()) = history :=
    StackPhaseLink.place_other inner (kept history) (BitPairFrameTM.final program).stk _ (by rintro ⟨k,e⟩; cases e)
  have tapes : StackPhaseLink.place outer (saved program history) (BitPairFrameTM.start program history).stk =
      saved program history := by
    apply StackPhaseLink.place_agrees outer outer_inj
    · intro k
      cases k with
      | left => exact stored .output
      | right => exact right
      | output => exact stored .left
      | leftReverse => exact stored .leftReverse
      | rightReverse => exact stored .rightReverse
      | width => exact stored .width
    · exact fun _ _ => rfl
  unfold StackPhaseLink.image
  rw [tapes]
  rfl

private theorem return_frame (program history code : List Bool) :
    machine.step (StackPhaseLink.image outer (saved program history) (BitPairFrameTM.final code)) = some (final code) := by
  have tapes : StackPhaseLink.place outer (saved program history) (BitPairFrameTM.final code).stk = finalTapes code := by
    apply StackPhaseLink.place_agrees outer outer_inj
    · intro k
      cases k <;> rfl
    · intro k outside
      cases k with
      | inl k =>
        cases k with
        | right => exact (StackPhaseLink.place_here inner inner_inj (kept history) (BitPairFrameTM.final program).stk .right).symm
        | left => exact False.elim (outside ⟨.output, rfl⟩)
        | leftReverse => exact False.elim (outside ⟨.leftReverse, rfl⟩)
        | rightReverse => exact False.elim (outside ⟨.rightReverse, rfl⟩)
        | width => exact False.elim (outside ⟨.width, rfl⟩)
        | output => exact False.elim (outside ⟨.left, rfl⟩)
      | inr u => exact False.elim (outside ⟨.right, by cases u; rfl⟩)
  change some (⟨none, .inr none,
    StackPhaseLink.place outer (saved program history) (BitPairFrameTM.final code).stk⟩ : Cfg) = _
  rw [tapes]
  rfl

/-- Build the exact input that the adaptive query generator receives. The
inner frame is reused on its physical output stack as the outer program. -/
theorem run_nested_frame (word tape history : List Bool) :
    RunsIn (start word tape history) (final (frame (frame word tape) history))
      (timeBound word.length tape.length history.length) := by
  let program := frame word tape
  have first := StackPhaseLink.embed_run inner inner_inj (fun _ => rfl) (kept history)
    BitPairFrameTM.instructions instructions (fun _ => rfl) (BitPairFrameTM.run_frame word tape)
  have second := StackPhaseLink.embed_run outer outer_inj (fun _ => rfl) (saved program history)
    BitPairFrameTM.instructions instructions (fun _ => rfl) (BitPairFrameTM.run_frame program history)
  have steps := follow (follow (follow first (one (handoff program history))) second)
    (one (return_frame program history (frame program history)))
  have count : BitPairFrameTM.timeBound word.length tape.length + 1 + BitPairFrameTM.timeBound program.length history.length + 1 =
      timeBound word.length tape.length history.length := by
    simp only [program, frame, List.length_append, unary_length, timeBound, BitPairFrameTM.timeBound]
    omega
  rw [count] at steps
  exact steps

end NPOracle.SATNestedFrameTM
