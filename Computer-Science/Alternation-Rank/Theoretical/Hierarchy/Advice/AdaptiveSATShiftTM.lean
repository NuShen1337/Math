import Theoretical.Hierarchy.Advice.AdaptiveSATShiftTMModel
import Theoretical.Hierarchy.Advice.AdaptiveSATRowSelect
import Theoretical.Hierarchy.Advice.AdaptiveTapeXorTM

namespace NPOracle.AdaptiveSATShiftTM

open Turing StateTransition AdaptiveSATBlocks

theorem packed_read (s : Layout) (bits : Transcript s.tapeSize) : packed s (readTapes s bits) = List.ofFn bits := by
  unfold packed
  congr 1
  funext i
  simp [readTapes, readTable]
  exact congrArg bits (finProdFinEquiv.apply_symm_apply i)

theorem packed_product (s : Layout) (a b : AdaptiveSATBlocks.Tapes s) :
    packed s (a * b) = List.zipWith xor (packed s a) (packed s b) := by
  unfold packed
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_zipWith, List.getElem_ofFn]
    exact AdaptiveTapeXorTM.encode_product _ _

private abbrev RunsIn (a b : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime machine.step a (some b) n)

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩
private theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (g : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) first next⟩

private theorem row_inj : Function.Injective rowPhase.slot := fun _ _ => Sum.inl.inj
private theorem xor_inj : Function.Injective xorPhase.slot := by
  intro i j h
  cases i <;> cases j <;> first | rfl | cases h

private noncomputable def saved (random : List Bool) (c : AdaptiveSATRowSelect.Cfg) : Tapes :=
  StackPhaseLink.place rowPhase (source random) c.stk

private theorem handoff (random shifted : List Bool) (c : AdaptiveSATRowSelect.Cfg) (stop : c.l = none)
    (out : c.stk (.inr .output) = shifted) :
    machine.step (StackPhaseLink.image rowPhase (source random) c) =
      some (StackPhaseLink.image xorPhase (saved random c) (AdaptiveTapeXorTM.config (some .xorBits) random shifted [] [])) := by
  let work := saved random c
  have agreement : StackPhaseLink.place xorPhase work (AdaptiveTapeXorTM.config (some .xorBits) random shifted [] []).stk = work := by
    apply StackPhaseLink.place_agrees xorPhase xor_inj
    · intro k
      have outside {u : Aux} : ¬ (∃ k, rowPhase.slot k = Sum.inr u) := by rintro ⟨i,e⟩; cases e
      cases k with
      | tape => exact StackPhaseLink.place_other rowPhase (source random) c.stk _ outside
      | translate => exact (StackPhaseLink.place_here rowPhase row_inj (source random) c.stk _).trans out
      | reversed => exact StackPhaseLink.place_other rowPhase (source random) c.stk _ outside
      | output => exact StackPhaseLink.place_other rowPhase (source random) c.stk _ outside
    · exact fun _ _ => rfl
  unfold StackPhaseLink.image
  rw [stop, agreement]
  rfl

/-- The translated random tape is computed by one finite machine. The
mask drives row selection, and that same output tape feeds the XOR phase. -/
theorem run_shifted_random (s : Layout) (mask : Transcript s.shifts) (table : Transcript s.firstSize)
    (random : Transcript s.tapeSize) :
    let j := (selected mask).getD ⟨0, Nat.zero_lt_succ _⟩
    ∃ c, Nonempty (EvalsToInTime machine.step (start (List.ofFn mask) (List.ofFn table) (List.ofFn random) s.tapeSize)
      (some c) (timeBound s.shifts s.tapeSize)) ∧
      c.l = none ∧ c.stk (.inr .output) = packed s (readTapes s random * readShifts s table j) := by
  let j := (selected mask).getD ⟨0, Nat.zero_lt_succ _⟩
  let shift := List.ofFn (readTable table j)
  let original := List.ofFn random
  obtain ⟨c, rows, stop, out⟩ := AdaptiveSATRowSelect.run_selected_row mask table
  have runRows := StackPhaseLink.embed_run rowPhase row_inj (fun _ => rfl) (source original)
    AdaptiveSATRowSelect.instructions instructions (fun _ => rfl) rows
  let work := saved original c
  have same : original.length = shift.length := by simp [original, shift]
  let outBits := List.zipWith xor original shift
  let endXor := AdaptiveTapeXorTM.config none [] [] [] outBits
  have runXor := StackPhaseLink.embed_run xorPhase xor_inj (fun _ => rfl) work
    AdaptiveTapeXorTM.instructions instructions (fun _ => rfl) (AdaptiveTapeXorTM.run_xor original shift same)
  let finish : Cfg := ⟨none, xorPhase.save endXor.var, StackPhaseLink.place xorPhase work endXor.stk⟩
  have close : machine.step (StackPhaseLink.image xorPhase work endXor) = some finish := by rfl
  have run := follow (follow (follow runRows (one (handoff original shift c stop out))) runXor) (one close)
  refine ⟨finish, ?_, rfl, ?_⟩
  · have clock : AdaptiveSATRowSelect.timeBound s.shifts s.tapeSize + 1 + 2 * (original.length + 1) + 1 =
        timeBound s.shifts s.tapeSize := by unfold timeBound; simp only [original, List.length_ofFn]; omega
    rw [clock] at run
    exact run
  · have result : finish.stk (.inr .output) = outBits :=
      StackPhaseLink.place_here xorPhase xor_inj work endXor.stk .output
    rw [result, packed_product]
    simp only [readShifts, packed_read, outBits, original, shift]
    rfl

end NPOracle.AdaptiveSATShiftTM
