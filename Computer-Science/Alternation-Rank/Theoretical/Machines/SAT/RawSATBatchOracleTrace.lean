import Theoretical.Machines.SAT.RawSATBatchOracleTM
import Theoretical.Machines.SAT.RawSATBatchOracleTraceModel
import Theoretical.Machines.BitOracle.BitOracleTrace

namespace NPOracle.RawSATBatchOracleTM

open Turing ThresholdEncoding BitOracleTime

private theorem quiet {oracle : List Bool → Bool} {l : Label} {t : Tapes} {next : Cfg}
    (notAsk : l ≠ .ask) (h : machine.step oracle (config (some l) t) = some next) :
    TracesIn oracle (config (some l) t) next 1 [] := by
  have noQuery : machine.queryAt (config (some l) t) = none := by
    change (if decide (l = Label.ask) then _ else _) = _
    simp [notAsk]
  simpa only [noQuery, Option.toList_none] using trace_single (ask := machine.queryAt) h

private theorem ask_query (oracle : List Bool → Bool) (t : Tapes) :
    TracesIn oracle (config (some .ask) t)
      (config (some .clearQuery) {t with replies := oracle t.query :: t.replies}) 1 [t.query] := by
  have query : machine.queryAt (config (some .ask) t) = some t.query := by
    exact congrArg some (List.map_id t.query)
  simpa only [query, Option.toList_some] using trace_single (ask := machine.queryAt) (query_step oracle t)

private theorem markers_succ (n : Nat) (rest : List Bool) :
    List.replicate n true ++ true :: rest = true :: (List.replicate n true ++ rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

private theorem header_trace (oracle : List Bool → Bool) (n : Nat) (suffix : List Bool) (t : Tapes) :
    TracesIn oracle (config (some .header) {t with source := unary n ++ suffix})
      (config (some .next) {t with source := suffix, remaining := List.replicate n true ++ t.remaining}) (n + 1) [] := by
  induction n generalizing t with
  | zero =>
    simpa only [unary, List.replicate_zero, List.nil_append, List.singleton_append] using
      quiet (by decide) (header_done oracle t suffix)
  | succ n ih =>
    have r := (quiet (by decide) (header_true oracle t (unary n ++ suffix))).follow (ih {t with remaining := true :: t.remaining})
    simpa only [markers_succ, unary, List.replicate_succ, List.cons_append, List.append_assoc,
      List.nil_append, Nat.add_comm 1 (n + 1)] using r

private theorem length_trace (oracle : List Bool → Bool) (n : Nat) (suffix : List Bool) (t : Tapes) :
    TracesIn oracle (config (some .length) {t with source := unary n ++ suffix})
      (config (some .extract) {t with source := suffix, length := List.replicate n true ++ t.length}) (n + 1) [] := by
  induction n generalizing t with
  | zero =>
    simpa only [unary, List.replicate_zero, List.nil_append, List.singleton_append] using
      quiet (by decide) (length_done oracle t suffix)
  | succ n ih =>
    have r := (quiet (by decide) (length_true oracle t (unary n ++ suffix))).follow (ih {t with length := true :: t.length})
    simpa only [markers_succ, unary, List.replicate_succ, List.cons_append, List.append_assoc,
      List.nil_append, Nat.add_comm 1 (n + 1)] using r

private theorem extract_trace (oracle : List Bool → Bool) (word suffix : List Bool) (t : Tapes) :
    TracesIn oracle (config (some .extract) {t with source := word ++ suffix, length := List.replicate word.length true})
      (config (some .restore) {t with source := suffix, length := [], scratch := word.reverse ++ t.scratch})
      (word.length + 1) [] := by
  induction word generalizing t with
  | nil => exact quiet (by decide) (extract_done oracle {t with source := suffix})
  | cons bit rest ih =>
    have h := quiet (by decide) (extract_bit oracle t bit (rest ++ suffix) (List.replicate rest.length true))
    have r := h.follow (ih {t with scratch := bit :: t.scratch})
    simpa only [List.replicate_succ, List.length_cons, List.cons_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.nil_append, Nat.add_comm 1 (rest.length + 1)] using r

private theorem restore_trace (oracle : List Bool → Bool) (scratch : List Bool) (t : Tapes) :
    TracesIn oracle (config (some .restore) {t with scratch := scratch})
      (config (some .ask) {t with scratch := [], query := scratch.reverse ++ t.query}) (scratch.length + 1) [] := by
  induction scratch generalizing t with
  | nil => exact quiet (by decide) (restore_done oracle t)
  | cons bit rest ih =>
    have r := (quiet (by decide) (restore_bit oracle t bit rest)).follow (ih {t with query := bit :: t.query})
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.nil_append, Nat.add_comm 1 (rest.length + 1)] using r

private theorem clear_trace (oracle : List Bool → Bool) (query : List Bool) (t : Tapes) :
    TracesIn oracle (config (some .clearQuery) {t with query := query})
      (config (some .next) {t with query := []}) (query.length + 1) [] := by
  induction query with
  | nil => exact quiet (by decide) (clear_done oracle t)
  | cons bit rest ih =>
    exact ((quiet (by decide) (clear_bit oracle t bit rest)).follow ih).widen
      (by simp only [List.length_cons]; omega)

private theorem reverse_trace (oracle : List Bool → Bool) (replies : List Bool) (t : Tapes) :
    TracesIn oracle (config (some .reverseReplies) {t with replies := replies})
      (config none {t with replies := [], answer := replies.reverse ++ t.answer}) (replies.length + 1) [] := by
  induction replies generalizing t with
  | nil => exact quiet (by decide) (replies_done oracle t)
  | cons bit rest ih =>
    have r := (quiet (by decide) (replies_bit oracle t bit rest)).follow (ih {t with answer := bit :: t.answer})
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.nil_append, Nat.add_comm 1 (rest.length + 1)] using r

private theorem word_trace (oracle : List Bool → Bool) (word suffix remaining replies : List Bool) :
    TracesIn oracle (config (some .next) {source := unary word.length ++ (word ++ suffix), remaining := true :: remaining, replies := replies})
      (config (some .next) {source := suffix, remaining := remaining, replies := oracle word :: replies})
      (4 * word.length + 6) [word] := by
  let t : Tapes := {source := suffix, remaining := remaining, replies := replies}
  have first := quiet (by decide) (next_query oracle {t with source := unary word.length ++ (word ++ suffix)} remaining)
  have parsed := length_trace oracle word.length (word ++ suffix) t
  have took := extract_trace oracle word suffix t
  have restored := restore_trace oracle word.reverse t
  simp only [t, List.append_nil, List.reverse_reverse, List.length_reverse] at parsed took restored first
  have issued := ask_query oracle {t with query := word}
  have emptied := clear_trace oracle word {t with replies := oracle word :: replies}
  have run := ((((first.follow parsed).follow took).follow restored).follow issued).follow emptied
  exact run.widen (by omega)

private theorem batch_trace (oracle : List Bool → Bool) (words : List (List Bool)) (replies : List Bool) :
    TracesIn oracle (config (some .next) {
        source := words.flatMap (fun w => unary w.length ++ w)
        remaining := List.replicate words.length true
        replies := replies })
      (config (some .next) {replies := (words.map oracle).reverse ++ replies}) (blockClock words) words := by
  induction words generalizing replies with
  | nil => exact ⟨0, le_rfl, .refl _⟩
  | cons word rest ih =>
    have run := (word_trace oracle word (rest.flatMap fun w => unary w.length ++ w) (List.replicate rest.length true) replies).follow
      (ih (oracle word :: replies))
    simpa only [blockClock, List.flatMap_cons, List.append_assoc, List.length_cons, List.replicate_succ,
      List.map_cons, List.reverse_cons, List.singleton_append, List.nil_append] using run

/-- Running the actual oracle instructions yields exactly the frame's
ordered list of queries, under every Boolean oracle. -/
theorem frame_oracle_trace (oracle : List Bool → Bool) (words : List (List Bool)) :
    TracesIn oracle (initList base (RawSATBatch.frameWords words)) (haltList base (words.map oracle))
      (frameClock words) words := by
  have first := header_trace oracle words.length (words.flatMap fun w => unary w.length ++ w) {}
  have middle := batch_trace oracle words []
  have after := quiet (by decide) (next_reply oracle {replies := (words.map oracle).reverse})
  have reverse := reverse_trace oracle (words.map oracle).reverse {}
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, List.length_map] at first middle reverse
  have run := ((first.follow middle).follow after).follow reverse
  rw [input_config]
  have exactRun : TracesIn oracle (config (some .header) {source := RawSATBatch.frameWords words})
      (config none {answer := words.map oracle}) (frameClock words) words := by
    simpa only [TracesIn, RawSATBatch.frameWords, frameClock, List.nil_append, List.append_nil] using run
  exact (output_config (words.map oracle)).symm ▸ exactRun

end NPOracle.RawSATBatchOracleTM
