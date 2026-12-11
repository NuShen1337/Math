import Theoretical.Machines.SAT.RawSATFramedTransportModel
import Theoretical.Machines.Core.UnaryParserTM
import Theoretical.Machines.SAT.SATFramePayloadTM
import Theoretical.Machines.SAT.RawSATBatch

namespace NPOracle.RawSATFramedTransport

open StateTransition ThresholdEncoding Turing

private abbrev RunsIn (oracle : List Bool → Bool) (a b : State) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime (step oracle) a (some b) n)

private theorem one {oracle : List Bool → Bool} {a b : State} (h : step oracle a = some b) :
    RunsIn oracle a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {oracle : List Bool → Bool} {a b c : State} {p q : Nat}
    (first : RunsIn oracle a b p) (next : RunsIn oracle b c q) : RunsIn oracle a c (p + q) := by
  obtain ⟨st⟩ := first
  obtain ⟨en⟩ := next
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (step oracle) p q _ _ _ st en⟩

private theorem run_unary_prefix (count : Nat) (source : List Bool) :
    Nonempty (EvalsToInTime unaryParserTM.step (unaryParserConfig (some ()) none (unary count ++ source) [])
      (some (unaryParserConfig none (some false) source (List.replicate count true))) (count + 2)) := by
  have hread := readUnary_encode (n := count) (suffix := source)
  obtain ⟨hparse, hlen⟩ := unary_parser_work (unary count ++ source)
  obtain ⟨run⟩ := unary_parser_run (unary count ++ source) 0 none
  have hfinal : unaryParserFinal (unary count ++ source) 0 =
      unaryParserConfig none (some false) source (List.replicate count true) := by
    simp only [unaryParserFinal, hread, Nat.zero_add]
  rw [hfinal] at run
  simp only [hparse, hread, Option.map_some, Option.getD_some, List.length_append, unary_length] at hlen
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans (by omega)⟩⟩

private theorem run_header (oracle : List Bool → Bool) (count : Nat) (source : List Bool) :
    RunsIn oracle (start (unary count ++ source)) (.ready (List.replicate count true) source []) (count + 2 + 1) := by
  have parser := map_timed_run (g := step oracle) State.header
    (fun _ _ h => by simp only [step, h]) (run_unary_prefix count source)
  exact thenRun parser (one rfl)

private theorem run_block (oracle : List Bool → Bool) (word source count replies : List Bool) :
    RunsIn oracle (.ready (true :: count) (unary word.length ++ (word ++ source)) replies)
      (.ready count source (oracle word :: replies)) (5 * word.length + 11) := by
  let payload := word ++ source
  let parserStart := unaryParserConfig (some ()) none (unary word.length ++ payload) []
  let parserFinish := unaryParserConfig none (some false) payload (List.replicate word.length true)
  let takeStart := SATFramePayloadTM.config (some .take) payload (List.replicate word.length true) [] []
  let takeFinish := SATFramePayloadTM.final source word
  have beginRun : RunsIn oracle (.ready (true :: count) (unary word.length ++ payload) replies)
      (.length count replies parserStart) 1 := one rfl
  have lengthRun : RunsIn oracle (.length count replies parserStart) (.length count replies parserFinish) (word.length + 2) :=
    map_timed_run (g := step oracle) (State.length count replies) (fun _ _ h => by simp only [step, h])
      (run_unary_prefix word.length payload)
  have moveToPayload : RunsIn oracle (.length count replies parserFinish) (.payload count replies takeStart) 1 := one rfl
  have payloadRun : RunsIn oracle (.payload count replies takeStart) (.payload count replies takeFinish) (2 * (word.length + 1)) :=
    map_timed_run (g := step oracle) (State.payload count replies) (fun _ _ h => by simp only [step, h])
      (SATFramePayloadTM.run_payload word source)
  have moveToQuery : RunsIn oracle (.payload count replies takeFinish) (.sending count source replies (QueryTapeDispatch.start word)) 1 := one rfl
  have queryRun : RunsIn oracle (.sending count source replies (QueryTapeDispatch.start word))
      (.sending count source replies (.answered (oracle word))) (2 * (word.length + 1) + 1) := by
    refine map_timed_run (State.sending count source replies) (fun a b h => ?_) (QueryTapeDispatch.dispatch_word_clock oracle word)
    cases a with
    | answered _ => cases h
    | copying _ => exact congrArg (Option.map (State.sending count source replies)) h
  have recordReply : RunsIn oracle (.sending count source replies (.answered (oracle word)))
      (.ready count source (oracle word :: replies)) 1 := one rfl
  have run := thenRun (thenRun (thenRun (thenRun (thenRun (thenRun beginRun lengthRun) moveToPayload)
    payloadRun) moveToQuery) queryRun) recordReply
  rwa [show 1 + (word.length + 2) + 1 + 2 * (word.length + 1) + 1 + (2 * (word.length + 1) + 1) + 1 =
    5 * word.length + 11 by omega] at run

private theorem run_blocks (oracle : List Bool → Bool) (words : List (List Bool)) (replies : List Bool) :
    RunsIn oracle (.ready (List.replicate words.length true) (blocks words) replies)
      (.ready [] [] ((words.map oracle).reverse ++ replies)) (blockClock words) := by
  induction words generalizing replies with
  | nil => exact ⟨⟨⟨0, rfl⟩, le_rfl⟩⟩
  | cons word words ih =>
    have run := thenRun (run_block oracle word (blocks words) (List.replicate words.length true) replies)
      (ih (oracle word :: replies))
    simpa only [blocks, List.flatMap_cons, List.append_assoc, List.length_cons, List.replicate_succ, List.map_cons,
      List.reverse_cons, List.singleton_append, List.nil_append, blockClock] using run

private theorem run_reply_restore (oracle : List Bool → Bool) (replies : List Bool) :
    RunsIn oracle (.ready [] [] replies) (.done replies.reverse) (1 + (replies.length + 1) + 1) := by
  let initial := SATFramePayloadTM.config (some .restore) [] [] replies []
  let finished := SATFramePayloadTM.final [] replies.reverse
  have run : RunsIn oracle (.restore initial) (.restore finished) (replies.length + 1) := by
    simpa only [initial, finished, List.append_nil] using map_timed_run (g := step oracle) State.restore
      (fun _ _ h => by simp only [step, h]) (SATFramePayloadTM.run_restore [] replies [])
  exact thenRun (thenRun (one rfl) run) (one rfl)

/-- Starting from the actual framed bit string, run a linear-time
dispatcher and receive exactly one reply for each listed occurrence. -/
theorem run_frame (oracle : List Bool → Bool) (words : List (List Bool)) :
    RunsIn oracle (start (RawSATBatch.frameWords words)) (.done (words.map oracle)) (clock words) := by
  have header := run_header oracle words.length (blocks words)
  have batch : RunsIn oracle (.ready (List.replicate words.length true) (blocks words) [])
      (.ready [] [] (words.map oracle).reverse) (blockClock words) := by
    simpa only [List.append_nil] using run_blocks oracle words []
  have finish : RunsIn oracle (.ready [] [] (words.map oracle).reverse) (.done (words.map oracle))
      (1 + (words.length + 1) + 1) := by
    simpa only [List.reverse_reverse, List.length_reverse, List.length_map] using
      run_reply_restore oracle (words.map oracle).reverse
  simpa only [clock, RawSATBatch.frameWords, blocks, Nat.add_assoc] using thenRun (thenRun header batch) finish

theorem frame_clock_le (words : List (List Bool)) (limit : Nat) (h : ∀ word ∈ words, word.length ≤ limit) :
    clock words ≤ 6 + words.length * (5 * limit + 13) := by
  have subclock (qs : List (List Bool)) (hs : ∀ q ∈ qs, q.length ≤ limit) : blockClock qs ≤ qs.length * (5 * limit + 11) := by
    induction qs with
    | nil => simp [blockClock]
    | cons q qs ih =>
      have hq := hs q List.mem_cons_self
      have hrest := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
      calc
        blockClock (q :: qs) = (5 * q.length + 11) + blockClock qs := rfl
        _ ≤ (5 * limit + 11) + qs.length * (5 * limit + 11) := Nat.add_le_add (by omega) hrest
        _ = (q :: qs).length * (5 * limit + 11) := by simp only [List.length_cons, Nat.succ_mul, Nat.add_comm]
  have hc := subclock words h
  calc
    clock words ≤ 6 + 2 * words.length + words.length * (5 * limit + 11) := by unfold clock; omega
    _ = 6 + words.length * (5 * limit + 13) := by ring

/-- The timed simulator's actual generated byte string is sufficient for
the SAT dispatch stage. No prior list of separately stored words is needed. -/
theorem timed_simulator_framed_transport {coins slots : Nat} (sim : RawSATBatch.TimedSimulator coins slots)
    (word : List Bool) (tape : Fin coins → Bool) :
    RunsIn RawSATBatch.answerBit (start (sim.before.generate (RawSATBatch.beforeInput word tape)))
      (.done (List.ofFn fun i => RawSATBatch.answerBit (sim.simulator.query word tape i)))
      (6 + slots * (5 * sim.queryLength.eval word.length + 13)) := by
  let queries := List.ofFn (sim.simulator.query word tape)
  have hqueries : ∀ q ∈ queries, q.length ≤ sim.queryLength.eval word.length := by
    intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact sim.queriesBounded word tape i
  have bound := frame_clock_le queries _ hqueries
  rw [sim.generate]
  obtain ⟨run⟩ := run_frame RawSATBatch.answerBit queries
  simp only [queries, List.map_ofFn, Function.comp_def] at run
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans (by simpa only [queries, List.length_ofFn] using bound)⟩⟩

end NPOracle.RawSATFramedTransport
