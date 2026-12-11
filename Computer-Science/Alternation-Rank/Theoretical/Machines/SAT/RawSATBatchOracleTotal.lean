import Theoretical.Machines.SAT.RawSATBatchOracleTotalModel
import Theoretical.Machines.SAT.RawSATFrameEncoding

namespace NPOracle.RawSATBatchOracleTM

open Turing StateTransition ThresholdEncoding RawSATBatch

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

private def RejectedIn (oracle : List Bool → Bool) (a : Cfg) (n : Nat) : Prop :=
  ∃ fin : Cfg, RunsIn oracle a fin n ∧ fin.l = none ∧ (fin.stk .answer) = []

private theorem after_reject {oracle : List Bool → Bool} {a b : Cfg} {m n : Nat}
    (first : RunsIn oracle a b m) (failure : RejectedIn oracle b n) : RejectedIn oracle a (m + n) := by
  obtain ⟨fin, tail, halt, out⟩ := failure
  exact ⟨fin, thenRun first tail, halt, out⟩

private theorem widen_reject {oracle : List Bool → Bool} {a : Cfg} {m n : Nat} (run : RejectedIn oracle a m) (h : m ≤ n) :
    RejectedIn oracle a n := by
  obtain ⟨fin, steps, halt, out⟩ := run
  exact ⟨fin, widen steps h, halt, out⟩

local macro "reject_step" : tactic =>
  `(tactic| simp [machine, BitOracleTime.Machine.step, base, FinTM2.step, TM2.step, TM2.stepAux, instructions,
    readUnaryInto, pop, jump, config, Function.update] <;> congr 2 <;> funext k <;> cases k <;> rfl)

private theorem header_empty (oracle : List Bool → Bool) (T : Tapes) :
    machine.step oracle (config (some .header) {T with source := []}) = some (config none {T with source := []}) := by reject_step

private theorem length_empty (oracle : List Bool → Bool) (T : Tapes) :
    machine.step oracle (config (some .length) {T with source := []}) = some (config none {T with source := []}) := by reject_step

private theorem incomplete_word (oracle : List Bool → Bool) (T : Tapes) (marks : List Bool) :
    machine.step oracle (config (some .extract) {T with source := [], length := true :: marks}) =
      some (config none {T with source := [], length := marks}) := by reject_step

private theorem extra_source (oracle : List Bool → Bool) (T : Tapes) (b : Bool) (rest : List Bool) :
    machine.step oracle (config (some .next) {T with source := b :: rest, remaining := []}) =
      some ⟨none, some b, (config none {T with source := b :: rest, remaining := []}).stk⟩ := by reject_step

private theorem unterminated {bits : List Bool} (h : readUnary bits = none) : bits = List.replicate bits.length true := by
  induction bits with
  | nil => rfl
  | cons bit rest ih =>
    cases bit
    · cases h
    · have hr : readUnary rest = none := by cases hx : readUnary rest <;> simp [readUnary, hx] at h ⊢
      simp only [List.length_cons, List.replicate_succ]
      exact congrArg (true :: ·) (ih hr)

private theorem reject_header (oracle : List Bool → Bool) (n : Nat) (T : Tapes) (ha : T.answer = []) :
    RejectedIn oracle (config (some .header) {T with source := List.replicate n true}) (n + 1) := by
  induction n generalizing T with
  | zero => exact ⟨config none {T with source := []}, one (header_empty oracle T), rfl, ha⟩
  | succ n ih =>
    have run := after_reject (one (header_true oracle T (List.replicate n true))) (ih {T with remaining := true :: T.remaining} ha)
    simpa only [List.replicate_succ, Nat.add_comm 1 (n + 1)] using run

private theorem reject_length (oracle : List Bool → Bool) (n : Nat) (T : Tapes) (ha : T.answer = []) :
    RejectedIn oracle (config (some .length) {T with source := List.replicate n true}) (n + 1) := by
  induction n generalizing T with
  | zero => exact ⟨config none {T with source := []}, one (length_empty oracle T), rfl, ha⟩
  | succ n ih =>
    have run := after_reject (one (length_true oracle T (List.replicate n true))) (ih {T with length := true :: T.length} ha)
    simpa only [List.replicate_succ, Nat.add_comm 1 (n + 1)] using run

private theorem extract_prefix (oracle : List Bool → Bool) (word marks : List Bool) (T : Tapes) :
    RunsIn oracle (config (some .extract) {T with source := word, length := List.replicate word.length true ++ marks})
      (config (some .extract) {T with source := [], length := marks, scratch := word.reverse ++ T.scratch}) word.length := by
  induction word generalizing T with
  | nil => exact ⟨⟨⟨0, rfl⟩, le_rfl⟩⟩
  | cons bit rest ih =>
    have run := thenRun (one (extract_bit oracle T bit rest (List.replicate rest.length true ++ marks)))
      (ih {T with scratch := bit :: T.scratch})
    simpa only [List.length_cons, List.replicate_succ, List.cons_append, List.reverse_cons,
      List.append_assoc, List.singleton_append, List.nil_append, Nat.add_comm 1 rest.length] using run

private theorem reject_words (oracle : List Bool → Bool) (count : Nat) (source replies : List Bool)
    (invalid : readWordBlocks count source = none) :
    RejectedIn oracle (config (some .next) {source := source, remaining := List.replicate count true, replies := replies})
      (2 * source.length + 4 * count + 2) := by
  induction count generalizing source replies with
  | zero =>
    cases source with
    | nil => cases invalid
    | cons bit tail =>
      let T : Tapes := {replies := replies}
      have step := one (extra_source oracle T bit tail)
      exact ⟨_, widen step (by omega), rfl, rfl⟩
  | succ count ih =>
    let T : Tapes := {source := source, remaining := List.replicate count true, replies := replies}
    have first := one (next_query oracle T (List.replicate count true))
    cases hr : readUnary source with
    | none =>
      have hrep := unterminated hr
      have failure := reject_length oracle source.length T (by rfl)
      have hnext : RejectedIn oracle (config (some .length) T) (source.length + 1) := by
        simpa only [T, ← hrep] using failure
      exact widen_reject (after_reject first hnext) (by omega)
    | some parsed =>
      obtain ⟨width, suffix⟩ := parsed
      have hraw := readUnary_prefix hr
      have total := congrArg List.length hraw
      simp only [List.length_append, unary_length] at total
      by_cases fits : width ≤ suffix.length
      · let word := suffix.take width
        let tail := suffix.drop width
        have hl : word.length = width := by simp only [word, List.length_take, Nat.min_eq_left fits]
        have hsuffix : word ++ tail = suffix := List.take_append_drop width suffix
        have remainder_invalid : readWordBlocks count tail = none := by
          cases e : readWordBlocks count tail with
          | none => rfl
          | some ws =>
            have hc : readWordBlocks (count + 1) source = some (word :: ws) := by
              simp [readWordBlocks, hr, fits, show suffix.drop width = tail from rfl, e, word]
            rw [hc] at invalid
            cases invalid
        have dispatch := run_word oracle word tail (List.replicate count true) replies
        have body : unary word.length ++ (word ++ tail) = source := by rw [hl, hsuffix, hraw]
        rw [body] at dispatch
        have rest := ih tail (oracle word :: replies) remainder_invalid
        have full := after_reject dispatch rest
        have hlen : tail.length = suffix.length - width := List.length_drop
        exact widen_reject full (by rw [hl, hlen]; omega)
      · let more := List.replicate (width - suffix.length - 1) true
        have count_split : List.replicate width true = List.replicate suffix.length true ++ true :: more := by
          have hw : width = suffix.length + (width - suffix.length - 1 + 1) := by omega
          conv_lhs => rw [hw, List.replicate_add, List.replicate_succ]
        have length_run := run_length oracle width suffix T
        have prep : RunsIn oracle (config (some .length) T)
            (config (some .extract) {T with source := suffix, length := List.replicate width true}) (width + 1) := by
          simpa only [T, ← hraw, List.append_nil] using length_run
        have take_run := extract_prefix oracle suffix (true :: more) T
        rw [← count_split] at take_run
        simp only [T, List.append_nil] at take_run
        have stop := one (incomplete_word oracle {T with scratch := suffix.reverse} more)
        have beyond := thenRun (thenRun (thenRun first prep) take_run) stop
        exact ⟨_, widen beyond (by omega), rfl, rfl⟩

private theorem reject_frame (oracle : List Bool → Bool) (input : List Bool) (invalid : readFrameWords input = none) :
    RejectedIn oracle (initList base input) (totalClock.eval input.length) := by
  rw [input_config]
  cases hr : readUnary input with
  | none =>
    have run := reject_header oracle input.length {} (by rfl)
    have hinput := unterminated hr
    have fits : input.length + 1 ≤ totalClock.eval input.length := by unfold totalClock; simp; omega
    exact widen_reject (by simpa only [← hinput] using run) fits
  | some pair =>
    obtain ⟨count, tail⟩ := pair
    have raw := readUnary_prefix hr
    have total := congrArg List.length raw
    simp only [List.length_append, unary_length] at total
    have invalid_words : readWordBlocks count tail = none := by simpa [readFrameWords, hr] using invalid
    have head := run_header oracle count tail {}
    simp only [List.append_nil, ← raw] at head
    have run := after_reject head (reject_words oracle count tail [] invalid_words)
    apply widen_reject run
    unfold totalClock
    simp
    omega

/-- On every raw bit string, the actual SAT dispatcher either parses its
canonical complete frame or halts with empty output. The clock includes
trailing data, missing delimiters, and truncated payloads. -/
theorem frame_oracle_total (language : List Bool → Prop) :
    BitOracleTime.ComputesIn machine language totalClock (frameOutput (BitOracleTime.characteristic language)) := by
  let oracle := BitOracleTime.characteristic language
  intro input
  change ∃ fin : Cfg, RunsIn oracle (initList base (input.map id)) fin (totalClock.eval input.length) ∧
    fin.l = none ∧ (fin.stk .answer).map id = frameOutput oracle input
  have origin : initList base (input.map id) = initList base input := congrArg (fun bits : List Bool => initList base bits) (List.map_id input)
  cases h : readFrameWords input with
  | none =>
    obtain ⟨fin, run, halt, out⟩ := reject_frame oracle input h
    have empty : frameOutput oracle input = [] := by simp [frameOutput, h]
    exact ⟨fin, origin.symm ▸ run, halt, (List.map_id _).trans (out.trans empty.symm)⟩
  | some words =>
    have hi := read_frame_exact h
    have ho : frameOutput oracle input = words.map oracle := by simp [frameOutput, h]
    have bound := frame_oracle_clock_raw_bits words
    rw [← hi] at bound
    have fits : frameClock words ≤ totalClock.eval input.length := by
      unfold totalClock
      simp
      omega
    have run := frame_oracle_clock oracle words
    have here : RunsIn oracle (initList base input) (haltList base (words.map oracle)) (totalClock.eval input.length) :=
      widen (hi.symm ▸ run) fits
    have actualOut : ((haltList base (words.map oracle)).stk .answer) = words.map oracle :=
      congrArg (fun (cfg : Cfg) => cfg.stk .answer) (output_config (words.map oracle))
    exact ⟨haltList base (words.map oracle), origin.symm ▸ here, rfl, (List.map_id _).trans (actualOut.trans ho.symm)⟩

end NPOracle.RawSATBatchOracleTM
