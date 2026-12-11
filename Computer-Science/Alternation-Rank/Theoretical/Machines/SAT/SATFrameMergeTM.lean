import Theoretical.Machines.SAT.SATFrameMergeTMModel
import Theoretical.Machines.Core.ThresholdEncoding
import Theoretical.Machines.BitOracle.BitMachineComposeBridge

namespace NPOracle.SATFrameMergeTM

open Turing StateTransition ThresholdEncoding

abbrev Runs (a b : Cfg) (time : Nat) : Prop :=
  Nonempty (EvalsToInTime machine.step a (some b) time)

private theorem one {a b : Cfg} (h : machine.step a = some b) : Runs a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow {a b c : Cfg} {p q : Nat} (first : Runs a b p) (second : Runs b c q) : Runs a c (p + q) := by
  obtain ⟨first⟩ := first
  obtain ⟨second⟩ := second
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step p q _ _ _ first second⟩

private theorem widen {a b : Cfg} {p q : Nat} (h : Runs a b p) (bound : p ≤ q) : Runs a b q := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans bound⟩⟩

local macro "merge_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, config, pop, pushBit, jump, clearHalt,
    Function.update] <;> congr 2 <;> funext k <;> cases k <;> rfl)

private theorem ready_step (bit : Bool) (t : Tapes) :
    machine.step (config (some .frame) {t with input := bit :: t.input}) =
      some (config (some .header) {t with input := bit :: t.input}) := by merge_step

private theorem no_frame (t : Tapes) :
    machine.step (config (some .frame) {t with input := []}) =
      some (config (some .restore) {t with input := []}) := by merge_step

private theorem header_mark (t : Tapes) :
    machine.step (config (some .header) {t with input := true :: t.input}) =
      some (config (some .header) {t with remaining := true :: t.remaining}) := by merge_step

private theorem header_done (t : Tapes) :
    machine.step (config (some .header) {t with input := false :: t.input}) = some (config (some .word) t) := by merge_step

private theorem next_word (t : Tapes) :
    machine.step (config (some .word) {t with remaining := true :: t.remaining}) =
      some (config (some .length) t) := by merge_step

private theorem end_batch (t : Tapes) :
    machine.step (config (some .word) {t with remaining := []}) =
      some (config (some .frame) {t with remaining := []}) := by merge_step

private theorem length_mark (t : Tapes) :
    machine.step (config (some .length) {t with input := true :: t.input}) =
      some (config (some .length) {t with length := true :: t.length, reversed := true :: t.reversed}) := by merge_step

private theorem length_done (t : Tapes) :
    machine.step (config (some .length) {t with input := false :: t.input}) =
      some (config (some .payload) {t with reversed := false :: t.reversed, count := true :: t.count}) := by merge_step

private theorem payload_bit (bit : Bool) (t : Tapes) :
    machine.step (config (some .payload) {t with input := bit :: t.input, length := true :: t.length}) =
      some (config (some .payload) {t with reversed := bit :: t.reversed}) := by merge_step

private theorem payload_done (t : Tapes) :
    machine.step (config (some .payload) {t with length := []}) =
      some (config (some .word) {t with length := []}) := by merge_step

private theorem restore_bit (bit : Bool) (t : Tapes) :
    machine.step (config (some .restore) {t with reversed := bit :: t.reversed}) =
      some (config (some .restore) {t with output := bit :: t.output}) := by merge_step

private theorem restore_done (t : Tapes) :
    machine.step (config (some .restore) {t with reversed := []}) =
      some (config (some .count) {t with reversed := [], output := false :: t.output}) := by merge_step

private theorem count_bit (t : Tapes) :
    machine.step (config (some .count) {t with count := true :: t.count}) =
      some (config (some .count) {t with output := true :: t.output}) := by merge_step

private theorem count_done (t : Tapes) :
    machine.step (config (some .count) {t with count := []}) = some (config none {t with count := []}) := by merge_step

private theorem markers (n : Nat) (rest : List Bool) :
    List.replicate n true ++ true :: rest = true :: (List.replicate n true ++ rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

private theorem read_header (n : Nat) (t : Tapes) :
    Runs (config (some .header) {t with input := unary n ++ t.input})
      (config (some .word) {t with remaining := List.replicate n true ++ t.remaining}) (n + 1) := by
  induction n generalizing t with
  | zero => exact one (header_done t)
  | succ n ih =>
    have run := follow (one (header_mark {t with input := unary n ++ t.input})) (ih {t with remaining := true :: t.remaining})
    simpa only [unary, List.replicate_succ, List.cons_append, List.append_assoc, markers, Nat.add_comm 1 (n + 1)] using run

private theorem read_length (n : Nat) (t : Tapes) :
    Runs (config (some .length) {t with input := unary n ++ t.input})
      (config (some .payload) {t with
        length := List.replicate n true ++ t.length
        reversed := false :: (List.replicate n true ++ t.reversed)
        count := true :: t.count}) (n + 1) := by
  induction n generalizing t with
  | zero => exact one (length_done t)
  | succ n ih =>
    have run := follow (one (length_mark {t with input := unary n ++ t.input}))
      (ih {t with length := true :: t.length, reversed := true :: t.reversed})
    simpa only [unary, List.replicate_succ, List.cons_append, List.append_assoc, markers, Nat.add_comm 1 (n + 1)] using run

private theorem read_payload (word : List Bool) (t : Tapes) :
    Runs (config (some .payload) {t with input := word ++ t.input, length := List.replicate word.length true})
      (config (some .word) {t with length := [], reversed := word.reverse ++ t.reversed}) (word.length + 1) := by
  induction word generalizing t with
  | nil => exact one (payload_done t)
  | cons bit word ih =>
    have run := follow (one (payload_bit bit {t with input := word ++ t.input, length := List.replicate word.length true}))
      (ih {t with reversed := bit :: t.reversed})
    simpa only [List.cons_append, List.length_cons, List.replicate_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.nil_append, Nat.add_comm 1 (word.length + 1)] using run

private theorem reversed_unary (n : Nat) : (unary n).reverse = false :: List.replicate n true := by
  simp [unary, List.reverse_append, List.reverse_replicate]

private theorem read_record (word tail remaining scratch count output : List Bool) :
    Runs (config (some .word) {
        input := unary word.length ++ word ++ tail, remaining := true :: remaining,
        reversed := scratch, count := count, output := output })
      (config (some .word) {
        input := tail, remaining := remaining, reversed := (unary word.length ++ word).reverse ++ scratch,
        count := true :: count, output := output }) (2 * word.length + 3) := by
  let t : Tapes := {input := tail, remaining := remaining, reversed := scratch, count := count, output := output}
  have start := one (next_word {t with input := unary word.length ++ (word ++ tail)})
  have length := read_length word.length {t with input := word ++ tail}
  have payload := read_payload word {t with
      reversed := false :: (List.replicate word.length true ++ scratch), count := true :: count}
  simp only [t, List.append_nil] at start length payload
  have executed := follow (follow start length) payload
  have time : 1 + (word.length + 1) + (word.length + 1) = 2 * word.length + 3 := by omega
  rw [time] at executed
  simpa only [List.append_assoc, List.reverse_append, reversed_unary, List.cons_append] using executed

private def recordsClock : List (List Bool) → Nat
  | [] => 0
  | word :: words => 2 * word.length + 3 + recordsClock words

private theorem read_records (words : List (List Bool)) (tail scratch count output : List Bool) :
    Runs (config (some .word) {
        input := body words ++ tail, remaining := List.replicate words.length true,
        reversed := scratch, count := count, output := output })
      (config (some .word) {
        input := tail, reversed := (body words).reverse ++ scratch,
        count := List.replicate words.length true ++ count, output := output }) (recordsClock words) := by
  induction words generalizing scratch count with
  | nil => exact ⟨⟨⟨0, rfl⟩, le_rfl⟩⟩
  | cons word words ih =>
    have parsed := read_record word (body words ++ tail) (List.replicate words.length true) scratch count output
    have run := follow parsed (ih ((unary word.length ++ word).reverse ++ scratch) (true :: count))
    have bodies : body (word :: words) = (unary word.length ++ word) ++ body words := rfl
    simpa only [recordsClock, bodies, List.length_cons, List.replicate_succ, List.append_assoc,
      List.reverse_append, List.cons_append, markers] using run

private theorem read_frame (words : List (List Bool)) (tail scratch count output : List Bool) :
    Runs (config (some .frame) {
        input := RawSATBatch.frameWords words ++ tail, reversed := scratch, count := count, output := output })
      (config (some .frame) {
        input := tail, reversed := (body words).reverse ++ scratch,
        count := List.replicate words.length true ++ count, output := output })
      (words.length + recordsClock words + 3) := by
  let t : Tapes := {input := body words ++ tail, reversed := scratch, count := count, output := output}
  have start : machine.step (config (some .frame) {t with input := unary words.length ++ t.input}) =
      some (config (some .header) {t with input := unary words.length ++ t.input}) := by
    cases n : words.length with
    | zero => exact ready_step false t
    | succ k =>
      simpa only [unary, List.replicate_succ, List.cons_append, List.append_assoc] using
        ready_step true {t with input := unary k ++ t.input}
  have parsed := read_header words.length t
  have bodyRun := read_records words tail scratch count output
  have last := end_batch {
    input := tail, reversed := (body words).reverse ++ scratch,
    count := List.replicate words.length true ++ count, output := output }
  simp only [t, List.append_nil] at start parsed
  have run := follow (follow (follow (one start) parsed) bodyRun) (one last)
  have time : 1 + (words.length + 1) + recordsClock words + 1 = words.length + recordsClock words + 3 := by omega
  rw [time] at run
  simpa only [RawSATBatch.frameWords, body, List.append_assoc] using run

private def batchesClock : List (List (List Bool)) → Nat
  | [] => 0
  | words :: batches => words.length + recordsClock words + 3 + batchesClock batches

private theorem read_frames (batches : List (List (List Bool))) (scratch count : List Bool) :
    Runs (config (some .frame) {input := input batches, reversed := scratch, count := count})
      (config (some .frame) {
        reversed := (body batches.flatten).reverse ++ scratch,
        count := List.replicate batches.flatten.length true ++ count }) (batchesClock batches) := by
  induction batches generalizing scratch count with
  | nil => exact ⟨⟨⟨0, rfl⟩, le_rfl⟩⟩
  | cons words batches ih =>
    have a := read_frame words (input batches) scratch count []
    have b := ih ((body words).reverse ++ scratch) (List.replicate words.length true ++ count)
    have combined := follow a b
    have flattenBody : body (words ++ batches.flatten) = body words ++ body batches.flatten := by simp [body]
    simpa only [batchesClock, input, List.flatMap_cons, List.flatten_cons, List.length_append, Nat.add_comm words.length,
      flattenBody, List.reverse_append, List.replicate_add, List.append_assoc] using combined

private theorem run_restore (scratch : List Bool) (t : Tapes) :
    Runs (config (some .restore) {t with reversed := scratch})
      (config (some .count) {t with reversed := [], output := false :: (scratch.reverse ++ t.output)})
      (scratch.length + 1) := by
  induction scratch generalizing t with
  | nil => exact one (restore_done t)
  | cons bit scratch ih =>
    have run := follow (one (restore_bit bit {t with reversed := scratch})) (ih {t with output := bit :: t.output})
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (scratch.length + 1)] using run

private theorem run_count (n : Nat) (t : Tapes) :
    Runs (config (some .count) {t with count := List.replicate n true})
      (config none {t with count := [], output := List.replicate n true ++ t.output}) (n + 1) := by
  induction n generalizing t with
  | zero => exact one (count_done t)
  | succ n ih =>
    have run := follow (one (count_bit {t with count := List.replicate n true})) (ih {t with output := true :: t.output})
    simpa only [markers, List.replicate_succ, List.cons_append, Nat.add_comm 1 (n + 1)] using run

private theorem parse_bound (batches : List (List (List Bool))) : batchesClock batches ≤ 3 * (input batches).length := by
  have each (words : List (List Bool)) : recordsClock words ≤ 2 * (body words).length + words.length := by
    induction words with
    | nil => decide
    | cons word words ih =>
      have form : body (word :: words) = (unary word.length ++ word) ++ body words := rfl
      simp only [form, recordsClock, List.length_append, unary_length, List.length_cons]
      omega
  induction batches with
  | nil => decide
  | cons words batches ih =>
    have bound := each words
    have form : (RawSATBatch.frameWords words).length = words.length + 1 + (body words).length := by
      simp [RawSATBatch.frameWords, body, unary_length]
    simp only [batchesClock, input, List.flatMap_cons, List.length_append, form]
    change batchesClock batches ≤ 3 * (batches.flatMap RawSATBatch.frameWords).length at ih
    omega

private theorem payload_bound (batches : List (List (List Bool))) :
    (body batches.flatten).length + batches.flatten.length ≤ (input batches).length := by
  induction batches with
  | nil => decide
  | cons words batches ih =>
    have flattened : body (words ++ batches.flatten) = body words ++ body batches.flatten := by simp [body]
    simp only [input, List.flatMap_cons, List.flatten_cons, flattened, List.length_append, RawSATBatch.frameWords, unary_length]
    change (body batches.flatten).length + batches.flatten.length ≤ (batches.flatMap RawSATBatch.frameWords).length at ih
    change _ ≤ words.length + 1 + (body words).length + _
    omega

/-- On consecutive complete input frames, the real one-pass merge
machine returns a single frame with exactly the original query order. -/
theorem merge_frames_clock (batches : List (List (List Bool))) :
    Nonempty (TM2OutputsInTime machine (input batches) (some (RawSATBatch.frameWords batches.flatten))
      (4 * (input batches).length + 3)) := by
  let words := batches.flatten
  let count := List.replicate words.length true
  let scratch := (body words).reverse
  have read := read_frames batches [] []
  have second := one (no_frame {reversed := scratch, count := count})
  have restore := run_restore scratch {count := count}
  have write := run_count words.length {output := false :: body words}
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, scratch] at read restore
  have run := follow (follow (follow read second) restore) write
  have time : batchesClock batches + 1 + ((body words).length + 1) + (words.length + 1) ≤
      4 * (input batches).length + 3 := by
    have p := parse_bound batches
    have q := payload_bound batches
    change (body words).length + words.length ≤ _ at q
    omega
  have first : initList machine (input batches) = config (some .frame) {input := input batches} := by
    refine congrArg (TM2.Cfg.mk (some Label.frame) (none : Option Bool)) ?_
    funext k; cases k <;> rfl
  have last : haltList machine (RawSATBatch.frameWords words) =
      config none {output := List.replicate words.length true ++ false :: body words} := by
    refine congrArg (TM2.Cfg.mk (none : Option Label) (none : Option Bool)) ?_
    funext k
    cases k <;> try rfl
    exact (BitMachineCompose.halt_at machine (RawSATBatch.frameWords words)).trans
      (by
        simp only [RawSATBatch.frameWords, body, unary, List.append_assoc, List.singleton_append]
        rfl)
  change Runs (initList machine (input batches)) (haltList machine (RawSATBatch.frameWords words)) _
  rw [first, last]
  exact widen run time

end NPOracle.SATFrameMergeTM
