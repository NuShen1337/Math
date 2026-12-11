import Theoretical.Machines.BitOracle.BitPairFrameTMModel

namespace NPOracle.BitPairFrameTM

open Turing StateTransition SATQueryCertificate ThresholdEncoding

abbrev RunsIn (a b : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime machine.step a (some b) n)

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩
private theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (g : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) first next⟩

local macro "frame_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, config, jump, Function.update] <;>
    congr 2 <;> funext k <;> cases k <;> rfl)

private theorem left_bit (b : Bool) (t : Tapes) :
    machine.step (config (some .readLeft) { t with left := b :: t.left }) =
      some (config (some .readLeft) { t with leftReverse := b :: t.leftReverse, width := () :: t.width }) := by frame_step

private theorem left_end (t : Tapes) :
    machine.step (config (some .readLeft) { t with left := [] }) = some (config (some .readRight) { t with left := [] }) := by frame_step

private theorem left_run (bits : List Bool) (t : Tapes) (count : Nat) :
    RunsIn (config (some .readLeft) { t with left := bits, width := List.replicate count () })
      (config (some .readRight) { t with
        left := []
        leftReverse := bits.reverse ++ t.leftReverse
        width := List.replicate (bits.length + count) () }) (bits.length + 1) := by
  induction bits generalizing t count with
  | nil =>
    simpa only [List.length_nil, Nat.zero_add, List.reverse_nil, List.nil_append] using
      (one (left_end { t with width := List.replicate count () }))
  | cons b bits ih =>
    have first := one (left_bit b { t with left := bits, width := List.replicate count () })
    have joined := follow first (ih { t with leftReverse := b :: t.leftReverse } (count + 1))
    have countEq : bits.length + (count + 1) = (bits.length + 1) + count := by omega
    simpa only [List.replicate_succ, List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (bits.length + 1), countEq] using joined

private theorem right_bit (b : Bool) (t : Tapes) :
    machine.step (config (some .readRight) { t with right := b :: t.right }) =
      some (config (some .readRight) { t with rightReverse := b :: t.rightReverse }) := by frame_step

private theorem right_end (t : Tapes) :
    machine.step (config (some .readRight) { t with right := [] }) =
      some (config (some .restoreRight) { t with right := [] }) := by frame_step

private theorem right_run (bits : List Bool) (t : Tapes) :
    RunsIn (config (some .readRight) { t with right := bits })
      (config (some .restoreRight) { t with right := [], rightReverse := bits.reverse ++ t.rightReverse }) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (right_end t)
  | cons b bits ih =>
    have joined := follow (one (right_bit b { t with right := bits })) (ih { t with rightReverse := b :: t.rightReverse })
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (bits.length + 1)] using joined

private theorem restore_right_bit (b : Bool) (t : Tapes) :
    machine.step (config (some .restoreRight) { t with rightReverse := b :: t.rightReverse }) =
      some (config (some .restoreRight) { t with output := b :: t.output }) := by frame_step

private theorem restore_right_end (t : Tapes) :
    machine.step (config (some .restoreRight) { t with rightReverse := [] }) =
      some (config (some .restoreLeft) { t with rightReverse := [] }) := by frame_step

private theorem restore_right (bits : List Bool) (t : Tapes) :
    RunsIn (config (some .restoreRight) { t with rightReverse := bits })
      (config (some .restoreLeft) { t with rightReverse := [], output := bits.reverse ++ t.output }) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (restore_right_end t)
  | cons b bits ih =>
    have joined := follow (one (restore_right_bit b { t with rightReverse := bits })) (ih { t with output := b :: t.output })
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (bits.length + 1)] using joined

private theorem restore_left_bit (b : Bool) (t : Tapes) :
    machine.step (config (some .restoreLeft) { t with leftReverse := b :: t.leftReverse }) =
      some (config (some .restoreLeft) { t with output := b :: t.output }) := by frame_step

private theorem restore_left_end (t : Tapes) :
    machine.step (config (some .restoreLeft) { t with leftReverse := [] }) =
      some (config (some .header) { t with leftReverse := [], output := false :: t.output }) := by frame_step

private theorem restore_left (bits : List Bool) (t : Tapes) :
    RunsIn (config (some .restoreLeft) { t with leftReverse := bits })
      (config (some .header) { t with leftReverse := [], output := false :: (bits.reverse ++ t.output) }) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (restore_left_end t)
  | cons b bits ih =>
    have joined := follow (one (restore_left_bit b { t with leftReverse := bits })) (ih { t with output := b :: t.output })
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (bits.length + 1)] using joined

private theorem header_bit (t : Tapes) :
    machine.step (config (some .header) { t with width := () :: t.width }) =
      some (config (some .header) { t with output := true :: t.output }) := by frame_step

private theorem header_end (t : Tapes) :
    machine.step (config (some .header) { t with width := [] }) = some (config none { t with width := [] }) := by frame_step

private theorem build_header (n : Nat) (t : Tapes) :
    RunsIn (config (some .header) { t with width := List.replicate n () })
      (config none { t with width := [], output := List.replicate n true ++ t.output }) (n + 1) := by
  induction n generalizing t with
  | zero => exact one (header_end t)
  | succ n ih =>
    have rest := ih { t with output := true :: t.output }
    have bitsEq : List.replicate n true ++ true :: t.output = List.replicate (n + 1) true ++ t.output := by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
    rw [bitsEq] at rest
    simpa only [List.replicate_succ, Nat.add_comm 1 (n + 1)] using
      follow (one (header_bit { t with width := List.replicate n () })) rest

/-- A raw pair of tapes is converted to the SAT generator's actual frame.
The returned configuration holds the frame on its sole nonempty tape. -/
theorem run_frame (left right : List Bool) :
    RunsIn (start left right) (final (frame left right)) (timeBound left.length right.length) := by
  have first := left_run left { right := right } 0
  have second := right_run right { leftReverse := left.reverse, width := List.replicate left.length () }
  have third := restore_right right.reverse { leftReverse := left.reverse, width := List.replicate left.length () }
  have fourth := restore_left left.reverse { width := List.replicate left.length (), output := right }
  have last := build_header left.length { output := false :: (left ++ right) }
  simp only [Nat.add_zero, List.replicate_zero, List.append_nil, List.reverse_reverse, List.length_reverse] at first second third fourth
  have all := follow (follow (follow (follow first second) third) fourth) last
  have clock : left.length + 1 + (right.length + 1) + (right.length + 1) + (left.length + 1) + (left.length + 1) =
      timeBound left.length right.length := by unfold timeBound; omega
  simpa only [clock, start, final, frame, unary, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using all

end NPOracle.BitPairFrameTM
