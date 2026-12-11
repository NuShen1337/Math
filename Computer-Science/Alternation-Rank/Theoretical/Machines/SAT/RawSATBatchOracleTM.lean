import Theoretical.Machines.SAT.RawSATBatchOracleTMModel
import Theoretical.Machines.SAT.RawSATBatch

namespace NPOracle.RawSATBatchOracleTM

open Turing StateTransition ThresholdEncoding

private theorem one {oracle : List Bool → Bool} {a b : Cfg} (h : machine.step oracle a = some b) : RunsIn oracle a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {oracle : List Bool → Bool} {a b c : Cfg} {m n : Nat}
    (first : RunsIn oracle a b m) (next : RunsIn oracle b c n) : RunsIn oracle a c (m + n) := by
  obtain ⟨first⟩ := first
  obtain ⟨next⟩ := next
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine.step oracle) m n a b (some c) first next⟩

private theorem widen {oracle : List Bool → Bool} {a b : Cfg} {m n : Nat} (run : RunsIn oracle a b m) (h : m ≤ n) : RunsIn oracle a b n := by
  obtain ⟨run⟩ := run
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans h⟩⟩

local macro "frame_step" : tactic =>
  `(tactic| simp [machine, BitOracleTime.Machine.step, base, FinTM2.step, TM2.step, TM2.stepAux, instructions,
    readUnaryInto, pop, jump, config, Function.update, Equiv.coe_refl, List.map_id] <;> congr 2 <;> funext k <;> cases k <;> rfl)

theorem header_true (oracle : List Bool → Bool) (T : Tapes) (source : List Bool) :
    machine.step oracle (config (some .header) {T with source := true :: source}) =
      some (config (some .header) {T with source := source, remaining := true :: T.remaining}) := by frame_step

theorem header_done (oracle : List Bool → Bool) (T : Tapes) (source : List Bool) :
    machine.step oracle (config (some .header) {T with source := false :: source}) =
      some (config (some .next) {T with source := source}) := by frame_step

theorem length_true (oracle : List Bool → Bool) (T : Tapes) (source : List Bool) :
    machine.step oracle (config (some .length) {T with source := true :: source}) =
      some (config (some .length) {T with source := source, length := true :: T.length}) := by frame_step

theorem length_done (oracle : List Bool → Bool) (T : Tapes) (source : List Bool) :
    machine.step oracle (config (some .length) {T with source := false :: source}) =
      some (config (some .extract) {T with source := source}) := by frame_step

theorem next_query (oracle : List Bool → Bool) (T : Tapes) (remaining : List Bool) :
    machine.step oracle (config (some .next) {T with remaining := true :: remaining}) =
      some (config (some .length) {T with remaining := remaining}) := by frame_step

theorem next_reply (oracle : List Bool → Bool) (T : Tapes) :
    machine.step oracle (config (some .next) {T with remaining := [], source := []}) =
      some (config (some .reverseReplies) {T with remaining := [], source := []}) := by frame_step

theorem extract_bit (oracle : List Bool → Bool) (T : Tapes) (bit : Bool) (source length : List Bool) :
    machine.step oracle (config (some .extract) {T with source := bit :: source, length := true :: length}) =
      some (config (some .extract) {T with source := source, length := length, scratch := bit :: T.scratch}) := by frame_step

theorem extract_done (oracle : List Bool → Bool) (T : Tapes) :
    machine.step oracle (config (some .extract) {T with length := []}) =
      some (config (some .restore) {T with length := []}) := by frame_step

theorem restore_bit (oracle : List Bool → Bool) (T : Tapes) (bit : Bool) (scratch : List Bool) :
    machine.step oracle (config (some .restore) {T with scratch := bit :: scratch}) =
      some (config (some .restore) {T with scratch := scratch, query := bit :: T.query}) := by frame_step

theorem restore_done (oracle : List Bool → Bool) (T : Tapes) :
    machine.step oracle (config (some .restore) {T with scratch := []}) =
      some (config (some .ask) {T with scratch := []}) := by frame_step

theorem query_step (oracle : List Bool → Bool) (T : Tapes) :
    machine.step oracle (config (some .ask) T) = some (config (some .clearQuery) {T with replies := oracle T.query :: T.replies}) := by
  simp [machine, BitOracleTime.Machine.step, base, TM2.stepAux, jump, config]
  congr 2
  funext k
  cases k <;> try rfl
  change oracle (T.query.map id) :: T.replies = oracle T.query :: T.replies
  exact congrArg (fun bits => oracle bits :: T.replies) (List.map_id T.query)

theorem clear_bit (oracle : List Bool → Bool) (T : Tapes) (bit : Bool) (query : List Bool) :
    machine.step oracle (config (some .clearQuery) {T with query := bit :: query}) =
      some (config (some .clearQuery) {T with query := query}) := by frame_step

theorem clear_done (oracle : List Bool → Bool) (T : Tapes) :
    machine.step oracle (config (some .clearQuery) {T with query := []}) =
      some (config (some .next) {T with query := []}) := by frame_step

theorem replies_bit (oracle : List Bool → Bool) (T : Tapes) (bit : Bool) (replies : List Bool) :
    machine.step oracle (config (some .reverseReplies) {T with replies := bit :: replies}) =
      some (config (some .reverseReplies) {T with replies := replies, answer := bit :: T.answer}) := by frame_step

theorem replies_done (oracle : List Bool → Bool) (T : Tapes) :
    machine.step oracle (config (some .reverseReplies) {T with replies := []}) = some (config none {T with replies := []}) := by
  frame_step

private theorem push_markers (n : Nat) (rest : List Bool) :
    List.replicate n true ++ true :: rest = true :: (List.replicate n true ++ rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

theorem run_header (oracle : List Bool → Bool) (n : Nat) (suffix : List Bool) (T : Tapes) :
    RunsIn oracle (config (some .header) {T with source := unary n ++ suffix})
      (config (some .next) {T with source := suffix, remaining := List.replicate n true ++ T.remaining}) (n + 1) := by
  induction n generalizing T with
  | zero => simpa only [unary, List.replicate_zero, List.nil_append, List.singleton_append] using one (header_done oracle T suffix)
  | succ n ih =>
    have r := thenRun (one (header_true oracle T (unary n ++ suffix))) (ih {T with remaining := true :: T.remaining})
    simpa only [push_markers, unary, List.replicate_succ, List.cons_append, List.append_assoc, Nat.add_comm 1 (n + 1)] using r

theorem run_length (oracle : List Bool → Bool) (n : Nat) (suffix : List Bool) (T : Tapes) :
    RunsIn oracle (config (some .length) {T with source := unary n ++ suffix})
      (config (some .extract) {T with source := suffix, length := List.replicate n true ++ T.length}) (n + 1) := by
  induction n generalizing T with
  | zero => simpa only [unary, List.replicate_zero, List.nil_append, List.singleton_append] using one (length_done oracle T suffix)
  | succ n ih =>
    have r := thenRun (one (length_true oracle T (unary n ++ suffix))) (ih {T with length := true :: T.length})
    simpa only [push_markers, unary, List.replicate_succ, List.cons_append, List.append_assoc, Nat.add_comm 1 (n + 1)] using r

private theorem run_extract (oracle : List Bool → Bool) (word suffix : List Bool) (T : Tapes) :
    RunsIn oracle (config (some .extract) {T with source := word ++ suffix, length := List.replicate word.length true})
      (config (some .restore) {T with source := suffix, length := [], scratch := word.reverse ++ T.scratch}) (word.length + 1) := by
  induction word generalizing T with
  | nil => exact one (extract_done oracle {T with source := suffix})
  | cons bit rest ih =>
    have r := thenRun (one (extract_bit oracle T bit (rest ++ suffix) (List.replicate rest.length true)))
      (ih {T with scratch := bit :: T.scratch})
    simpa only [List.replicate_succ, List.length_cons, List.cons_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.nil_append, Nat.add_comm 1 (rest.length + 1)] using r

private theorem run_restore (oracle : List Bool → Bool) (scratch : List Bool) (T : Tapes) :
    RunsIn oracle (config (some .restore) {T with scratch := scratch})
      (config (some .ask) {T with scratch := [], query := scratch.reverse ++ T.query}) (scratch.length + 1) := by
  induction scratch generalizing T with
  | nil => exact one (restore_done oracle T)
  | cons bit rest ih =>
    have r := thenRun (one (restore_bit oracle T bit rest)) (ih {T with query := bit :: T.query})
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.nil_append, Nat.add_comm 1 (rest.length + 1)] using r

private theorem run_clear (oracle : List Bool → Bool) (query : List Bool) (T : Tapes) :
    RunsIn oracle (config (some .clearQuery) {T with query := query})
      (config (some .next) {T with query := []}) (query.length + 1) := by
  induction query with
  | nil => exact one (clear_done oracle T)
  | cons bit rest ih => exact widen (thenRun (one (clear_bit oracle T bit rest)) ih) (by simp only [List.length_cons]; omega)

private theorem run_reverse_replies (oracle : List Bool → Bool) (replies : List Bool) (T : Tapes) :
    RunsIn oracle (config (some .reverseReplies) {T with replies := replies})
      (config none {T with replies := [], answer := replies.reverse ++ T.answer}) (replies.length + 1) := by
  induction replies generalizing T with
  | nil => exact one (replies_done oracle T)
  | cons bit rest ih =>
    have r := thenRun (one (replies_bit oracle T bit rest)) (ih {T with answer := bit :: T.answer})
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.nil_append, Nat.add_comm 1 (rest.length + 1)] using r

theorem run_word (oracle : List Bool → Bool) (word suffix remaining replies : List Bool) :
    RunsIn oracle (config (some .next) {source := unary word.length ++ (word ++ suffix), remaining := true :: remaining, replies := replies})
      (config (some .next) {source := suffix, remaining := remaining, replies := oracle word :: replies}) (4 * word.length + 6) := by
  let T : Tapes := {source := suffix, remaining := remaining, replies := replies}
  have first := one (next_query oracle {T with source := unary word.length ++ (word ++ suffix)} remaining)
  have parsed := run_length oracle word.length (word ++ suffix) T
  have took := run_extract oracle word suffix T
  have restored := run_restore oracle word.reverse T
  simp only [T, List.append_nil, List.reverse_reverse, List.length_reverse] at parsed took restored first
  have issued := one (query_step oracle {T with query := word})
  have emptied := run_clear oracle word {T with replies := oracle word :: replies}
  have run := thenRun (thenRun (thenRun (thenRun (thenRun first parsed) took) restored) issued) emptied
  exact widen run (by omega)

private theorem run_words (oracle : List Bool → Bool) (words : List (List Bool)) (replies : List Bool) :
    RunsIn oracle (config (some .next) {
        source := words.flatMap (fun w => unary w.length ++ w)
        remaining := List.replicate words.length true
        replies := replies })
      (config (some .next) {replies := (words.map oracle).reverse ++ replies}) (blockClock words) := by
  induction words generalizing replies with
  | nil => exact ⟨⟨⟨0, rfl⟩, le_rfl⟩⟩
  | cons word rest ih =>
    have run := thenRun (run_word oracle word (rest.flatMap fun w => unary w.length ++ w) (List.replicate rest.length true) replies)
      (ih (oracle word :: replies))
    simpa only [blockClock, List.flatMap_cons, List.append_assoc, List.length_cons, List.replicate_succ,
      List.map_cons, List.reverse_cons, List.singleton_append, List.nil_append] using run

theorem input_config (input : List Bool) : initList base input = config (some .header) {source := input} := by
  unfold initList base config
  congr
  funext k
  cases k <;> rfl

theorem output_config (answer : List Bool) : haltList base answer = config none {answer := answer} := by
  unfold haltList base config
  congr
  funext k
  cases k <;> rfl

/-- A single finite oracle TM₂ parses the raw complete frame, issues the
queries on its dedicated tape, and returns the replies in occurrence order.
All other work tapes are empty at the final configuration. -/
theorem frame_oracle_clock (oracle : List Bool → Bool) (words : List (List Bool)) :
    RunsIn oracle (initList base (RawSATBatch.frameWords words)) (haltList base (words.map oracle)) (frameClock words) := by
  have first := run_header oracle words.length (words.flatMap fun w => unary w.length ++ w) {}
  have middle := run_words oracle words []
  have after := one (next_reply oracle {replies := (words.map oracle).reverse})
  have reverse := run_reverse_replies oracle (words.map oracle).reverse {}
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, List.length_map] at first middle reverse
  have run := thenRun (thenRun (thenRun first middle) after) reverse
  rw [input_config]
  exact (output_config (words.map oracle)).symm ▸ run

theorem frame_oracle_clock_le (words : List (List Bool)) (cap : Nat) (h : ∀ word ∈ words, word.length ≤ cap) :
    frameClock words ≤ 3 + words.length * (4 * cap + 8) := by
  have inner (ws : List (List Bool)) (hws : ∀ word ∈ ws, word.length ≤ cap) : blockClock ws ≤ ws.length * (4 * cap + 6) := by
    induction ws with
    | nil => simp [blockClock]
    | cons w ws ih =>
      have hp := hws w List.mem_cons_self
      have ht := ih (fun y hy => hws y (List.mem_cons_of_mem _ hy))
      calc
        _ ≤ (4 * cap + 6) + ws.length * (4 * cap + 6) := Nat.add_le_add (by omega) ht
        _ = _ := by simp only [List.length_cons, Nat.succ_mul, Nat.add_comm]
  have bound := inner words h
  calc
    _ ≤ 3 + 2 * words.length + words.length * (4 * cap + 6) := by unfold frameClock; omega
    _ = _ := by ring

/-- The output of the certified first phase is already the source tape
of a single actual SAT-oracle machine, with no list preprocessing. -/
theorem timed_simulator_frame_oracle {coins slots : Nat} (sim : RawSATBatch.TimedSimulator coins slots)
    (word : List Bool) (tape : Fin coins → Bool) :
    RunsIn RawSATBatch.answerBit
      (initList base (sim.before.generate (RawSATBatch.beforeInput word tape)))
      (haltList base (List.ofFn fun i => RawSATBatch.answerBit (sim.simulator.query word tape i)))
      (3 + slots * (4 * sim.queryLength.eval word.length + 8)) := by
  let words := List.ofFn (sim.simulator.query word tape)
  have fits (w : List Bool) (hw : w ∈ words) : w.length ≤ sim.queryLength.eval word.length := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact sim.queriesBounded word tape i
  have budget := frame_oracle_clock_le words _ fits
  have run := frame_oracle_clock RawSATBatch.answerBit words
  rw [sim.generate]
  have answers : words.map RawSATBatch.answerBit = List.ofFn (fun i => RawSATBatch.answerBit (sim.simulator.query word tape i)) := by
    dsimp only [words]
    rw [List.map_ofFn]
    rfl
  have limited : RunsIn RawSATBatch.answerBit (initList base (RawSATBatch.frameWords words))
      (haltList base (words.map RawSATBatch.answerBit)) (3 + slots * (4 * sim.queryLength.eval word.length + 8)) :=
    widen run (by simpa only [words, List.length_ofFn] using budget)
  exact answers ▸ limited

end NPOracle.RawSATBatchOracleTM
