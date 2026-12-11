import Theoretical.Rank.RankHeaderTMModel
import Theoretical.Rank.EncodingConsumption

namespace NPOracle.RankHeaderTM

open Turing StateTransition
open ThresholdEncoding (readUnary unary)

private abbrev RunsIn (a b : Cfg) (bound : Nat) : Prop :=
  Nonempty (EvalsToInTime machine.step a (some b) bound)

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {a b c : Cfg} {p q : Nat} (h : RunsIn a b p) (j : RunsIn b c q) :
    RunsIn a c (p + q) := by
  obtain ⟨h⟩ := h
  obtain ⟨j⟩ := j
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step p q a b (some c) h j⟩

private theorem widen {a b : Cfg} {p q : Nat} (h : RunsIn a b p) (hp : p ≤ q) : RunsIn a b q := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans hp⟩⟩

private def addQueries (s : Stacks) (k : Nat) : Stacks :=
  { s with
    width := List.replicate k () ++ s.width
    positiveRows := List.replicate k () ++ s.positiveRows
    negativeRows := List.replicate k () ++ s.negativeRows }

private def rows (negative : Bool) (count : List Unit) (s : Stacks) : Stacks :=
  if negative then { s with negativeRows := count } else { s with positiveRows := count }

local macro "header_step" : tactic =>
  `(tactic| simp [machine, config, ready, instructions, scanRow, reject, jump, clear, rows, addQueries,
     FinTM2.step, TM2.step, TM2.stepAux, Function.update] <;>
     congr <;> funext k <;> cases k <;> rfl)

private theorem query_bit (s : Stacks) :
    machine.step (ready .queries { s with source := true :: s.source }) =
      some (ready .queries (addQueries s 1)) := by header_step

private theorem query_end (s : Stacks) :
    machine.step (ready .queries { s with source := false :: s.source }) =
      some (ready (.row false) s) := by header_step

private theorem query_reject (s : Stacks) :
    machine.step (ready .queries { s with source := [] }) =
      some (config none clear { s with source := [] }) := by header_step

private theorem row_step (s : Stacks) (negative : Bool) (count : List Unit) :
    machine.step (ready (.row negative) (rows negative (() :: count) s)) =
      some (ready (.column negative) (rows negative count s)) := by
  cases negative <;> header_step

private theorem row_end (s : Stacks) (negative : Bool) :
    machine.step (ready (.row negative) (rows negative [] s)) =
      some (ready (if negative then .reverse else .row true) (rows negative [] s)) := by
  cases negative <;> header_step

private theorem column_bit (s : Stacks) (negative bit : Bool) :
    machine.step (ready (.column negative) { s with source := bit :: s.source, width := () :: s.width }) =
      some (ready (.column negative) { s with scratch := () :: s.scratch, reversed := bit :: s.reversed }) := by
  cases bit <;> header_step

private theorem column_end (s : Stacks) (negative : Bool) :
    machine.step (ready (.column negative) { s with width := [] }) =
      some (ready (.restore negative) { s with width := [] }) := by header_step

private theorem column_reject (s : Stacks) (negative : Bool) :
    machine.step (ready (.column negative) { s with source := [], width := () :: s.width }) =
      some (config none clear { s with source := [] }) := by header_step

private theorem restore_bit (s : Stacks) (negative : Bool) :
    machine.step (ready (.restore negative) { s with scratch := () :: s.scratch }) =
      some (ready (.restore negative) { s with width := () :: s.width }) := by header_step

private theorem restore_end (s : Stacks) (negative : Bool) :
    machine.step (ready (.restore negative) { s with scratch := [] }) =
      some (ready (.row negative) { s with scratch := [] }) := by header_step

private theorem reverse_bit (s : Stacks) (bit : Bool) :
    machine.step (ready .reverse { s with reversed := bit :: s.reversed }) =
      some (ready .reverse { s with signs := bit :: s.signs }) := by header_step

private theorem reverse_end (s : Stacks) :
    machine.step (ready .reverse { s with reversed := [] }) =
      some (config none { clear with accepted := true } { s with reversed := [] }) := by header_step

private theorem query_prefix (s : Stacks) (n : Nat) :
    RunsIn (ready .queries { s with source := List.replicate n true ++ s.source })
      (ready .queries (addQueries s n)) n := by
  induction n generalizing s with
  | zero => exact ⟨EvalsToInTime.refl machine.step _⟩
  | succ n ih =>
    have h := thenRun (one (query_bit { s with source := List.replicate n true ++ s.source }))
      (ih (addQueries s 1))
    have hcount : addQueries (addQueries s 1) n = addQueries s (n + 1) := by
      simp only [addQueries, List.append_assoc, ← List.replicate_append_replicate]
    simpa only [hcount, List.replicate_succ, List.cons_append, Nat.add_comm 1 n] using! h

private theorem read_queries (tail : List Bool) (n : Nat) :
    RunsIn (ready .queries { source := unary n ++ tail })
      (tablesStart n tail) (n + 1) := by
  have h := thenRun (query_prefix { source := false :: tail } n)
    (one (query_end (addQueries { source := tail } n)))
  simpa only [unary, tablesStart, addQueries, List.append_nil, List.append_assoc, List.singleton_append] using! h

theorem no_delimiter {bits : List Bool} (h : readUnary bits = none) :
    bits = List.replicate bits.length true := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    cases b with
    | false => cases h
    | true =>
      have ht : readUnary bits = none := by
        cases he : readUnary bits <;> simp [readUnary, he] at h ⊢
      simpa only [List.length_cons, List.replicate_succ] using congrArg (true :: ·) (ih ht)

private theorem query_failure {bits : List Bool} (h : readUnary bits = none) :
    RunsIn (ready .queries { source := bits })
      (config none clear (addQueries {} bits.length)) (bits.length + 1) := by
  have hr := thenRun (query_prefix {} bits.length) (one (query_reject (addQueries {} bits.length)))
  have hs : List.replicate bits.length true ++ ([] : List Bool) = bits := by
    rw [List.append_nil, ← no_delimiter h]
  simpa only [hs] using! hr

private theorem column_run (s : Stacks) (negative : Bool) (bits : List Bool) :
    RunsIn (ready (.column negative) { s with
        source := bits ++ s.source
        width := List.replicate bits.length () ++ s.width })
      (ready (.column negative) { s with
        scratch := List.replicate bits.length () ++ s.scratch
        reversed := bits.reverse ++ s.reversed }) bits.length := by
  induction bits generalizing s with
  | nil => exact ⟨EvalsToInTime.refl machine.step _⟩
  | cons bit bits ih =>
    have h := thenRun (one (column_bit
      { s with source := bits ++ s.source, width := List.replicate bits.length () ++ s.width } negative bit))
      (ih { s with scratch := () :: s.scratch, reversed := bit :: s.reversed })
    have hrep : List.replicate bits.length () ++ () :: s.scratch =
        List.replicate (bits.length + 1) () ++ s.scratch := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    dsimp only at h
    rw [hrep] at h
    simpa only [List.length_cons, List.replicate_succ, List.cons_append, List.reverse_cons,
      List.append_assoc, List.singleton_append, Nat.add_comm 1 bits.length] using! h

private theorem restore_run (s : Stacks) (negative : Bool) (n : Nat) :
    RunsIn (ready (.restore negative) { s with scratch := List.replicate n () })
      (ready (.row negative) { s with scratch := [], width := List.replicate n () ++ s.width }) (n + 1) := by
  induction n generalizing s with
  | zero => exact one (restore_end s negative)
  | succ n ih =>
    have h := thenRun (one (restore_bit { s with scratch := List.replicate n () } negative))
      (ih { s with width := () :: s.width })
    have hrep : List.replicate n () ++ () :: s.width = List.replicate (n + 1) () ++ s.width := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    dsimp only at h
    rw [hrep] at h
    simpa only [List.replicate_succ, Nat.add_comm 1 (n + 1)] using! h

private theorem reverse_run (s : Stacks) (bits : List Bool) :
    RunsIn (ready .reverse { s with reversed := bits })
      (config none { clear with accepted := true }
        { s with reversed := [], signs := bits.reverse ++ s.signs }) (bits.length + 1) := by
  induction bits generalizing s with
  | nil => exact one (reverse_end s)
  | cons bit bits ih =>
    have h := thenRun (one (reverse_bit { s with reversed := bits } bit))
      (ih { s with signs := bit :: s.signs })
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_comm 1 (bits.length + 1)] using! h

private theorem complete_row (s : Stacks) (negative : Bool) (count : List Unit) (bits : List Bool) :
    RunsIn (ready (.row negative) (rows negative (() :: count) { s with
        source := bits ++ s.source
        width := List.replicate bits.length ()
        scratch := [] }))
      (ready (.row negative) (rows negative count { s with
        width := List.replicate bits.length ()
        scratch := []
        reversed := bits.reverse ++ s.reversed }))
      (2 * bits.length + 3) := by
  let tail := rows negative count { s with width := [], scratch := [] }
  have hstep := one (row_step { s with
    source := bits ++ s.source
    width := List.replicate bits.length ()
    scratch := [] } negative count)
  have hstart :
      rows negative count { s with
        source := bits ++ s.source
        width := List.replicate bits.length ()
        scratch := [] } = { tail with source := bits ++ s.source, width := List.replicate bits.length () } := by
    cases negative <;> rfl
  rw [hstart] at hstep
  have hcols := column_run tail negative bits
  have htail : tail.source = s.source ∧ tail.width = [] ∧ tail.scratch = [] := by
    cases negative <;> exact ⟨rfl, rfl, rfl⟩
  simp only [htail.1, htail.2.1, htail.2.2, List.append_nil] at hstep hcols
  let after := { tail with reversed := bits.reverse ++ tail.reversed }
  have hend := one (column_end { after with scratch := List.replicate bits.length () } negative)
  have hrestore := restore_run after negative bits.length
  simp only [after, htail.1, htail.2.1, List.append_nil] at hend hrestore
  have h := thenRun (thenRun (thenRun hstep hcols) hend) hrestore
  have ht : 1 + bits.length + 1 + (bits.length + 1) = 2 * bits.length + 3 := by omega
  cases negative <;> simpa only [rows, tail, after, List.append_nil, ht] using! h

private theorem complete_rows (s : Stacks) (negative : Bool) (n count : Nat) (table : List Bool)
    (hlen : table.length = count * n) :
    RunsIn (ready (.row negative) (rows negative (List.replicate count ()) { s with
        source := table ++ s.source
        width := List.replicate n ()
        scratch := [] }))
      (ready (.row negative) (rows negative [] { s with
        width := List.replicate n ()
        scratch := []
        reversed := table.reverse ++ s.reversed })) (count * (2 * n + 3)) := by
  induction count generalizing s table with
  | zero =>
    have ht : table = [] := List.length_eq_zero_iff.mp (by simpa only [Nat.zero_mul] using hlen)
    subst table
    simpa only [Nat.zero_mul] using! (show RunsIn _ _ 0 from ⟨EvalsToInTime.refl machine.step _⟩)
  | succ count ih =>
    let head := table.take n
    let tail := table.drop n
    have hs : head ++ tail = table := List.take_append_drop _ _
    rw [Nat.succ_mul] at hlen
    have hhead : head.length = n := List.length_take_of_le (by omega)
    have htail : tail.length = count * n := by
      simp only [tail, List.length_drop]
      omega
    have hfront := complete_row { s with source := tail ++ s.source } negative (List.replicate count ()) head
    rw [hhead] at hfront
    have hback := ih { s with reversed := head.reverse ++ s.reversed } tail htail
    have h := thenRun hfront hback
    have hsrc : head ++ (tail ++ s.source) = table ++ s.source := by rw [← List.append_assoc, hs]
    have hrev : tail.reverse ++ (head.reverse ++ s.reversed) = table.reverse ++ s.reversed := by
      rw [← List.append_assoc, ← List.reverse_append, hs]
    dsimp only at h
    rw [hsrc, hrev] at h
    rw [Nat.add_comm (2 * n + 3)] at h
    simpa only [Nat.succ_mul, List.replicate_succ] using! h

private theorem incomplete_row (s : Stacks) (negative : Bool) (count : List Unit) (n : Nat)
    (hlen : s.source.length < n) :
    ∃ c, RunsIn (ready (.row negative) (rows negative (() :: count)
        { s with width := List.replicate n (), scratch := [] })) c (s.source.length + 2) ∧
      machine.step c = none ∧ result c = none := by
  let extra := n - (s.source.length + 1)
  let tail := rows negative count { s with
    source := []
    width := List.replicate (extra + 1) ()
    scratch := [] }
  let after := { tail with
    scratch := List.replicate s.source.length ()
    reversed := s.source.reverse ++ tail.reversed
    width := List.replicate extra () }
  have hw : s.source.length + (extra + 1) = n := by omega
  have hs : rows negative count { s with width := List.replicate n (), scratch := [] } =
      { tail with source := s.source, width := List.replicate n () } := by
    cases negative <;> rfl
  have hr := one (row_step { s with width := List.replicate n (), scratch := [] } negative count)
  rw [hs] at hr
  have hcols := column_run tail negative s.source
  have htail : tail.source = [] ∧ tail.width = List.replicate (extra + 1) () ∧ tail.scratch = [] := by
    cases negative <;> exact ⟨rfl, rfl, rfl⟩
  simp only [htail.2.2] at hr
  simp only [htail.1, htail.2.1, htail.2.2, List.append_nil, List.replicate_append_replicate, hw] at hcols
  have hend := one (column_reject after negative)
  have hmatch : { tail with
      source := []
      width := List.replicate (extra + 1) ()
      scratch := List.replicate s.source.length ()
      reversed := s.source.reverse ++ tail.reversed } =
      { after with source := [], width := () :: after.width } := by
    cases negative <;> rfl
  rw [hmatch] at hcols
  have he := thenRun (thenRun hr hcols) hend
  have ht : 1 + s.source.length + 1 = s.source.length + 2 := by omega
  rw [ht] at he
  exact ⟨_, he, rfl, rfl⟩

private theorem incomplete_rows (s : Stacks) (negative : Bool) (n count : Nat)
    (hlen : s.source.length < count * n) :
    ∃ c, RunsIn (ready (.row negative) (rows negative (List.replicate count ())
        { s with width := List.replicate n (), scratch := [] })) c (5 * s.source.length + 2) ∧
      machine.step c = none ∧ result c = none := by
  induction count generalizing s with
  | zero => simp at hlen
  | succ count ih =>
    by_cases hshort : s.source.length < n
    · obtain ⟨c, hr, hs, hn⟩ := incomplete_row s negative (List.replicate count ()) n hshort
      exact ⟨c, widen hr (by omega), hs, hn⟩
    · let head := s.source.take n
      let tail := s.source.drop n
      have hhead : head.length = n := List.length_take_of_le (by omega)
      have htail : tail.length < count * n := by
        simp only [tail, List.length_drop]
        rw [Nat.succ_mul] at hlen
        omega
      have hfront := complete_row { s with source := tail } negative (List.replicate count ()) head
      rw [hhead] at hfront
      have hs : head ++ tail = s.source := List.take_append_drop _ _
      dsimp only at hfront
      rw [hs] at hfront
      obtain ⟨c, hr, hstop, hn⟩ := ih { s with source := tail, reversed := head.reverse ++ s.reversed } htail
      have h := thenRun hfront hr
      refine ⟨c, widen h ?_, hstop, hn⟩
      have hnpos : 1 ≤ n := Nat.pos_of_ne_zero (fun hn => by simp [hn] at hlen)
      have hlen' : tail.length = s.source.length - n := List.length_drop
      change 2 * n + 3 + (5 * tail.length + 2) ≤ 5 * s.source.length + 2
      omega

private theorem init_eq (bits : List Bool) : initList machine bits = ready .queries { source := bits } := by
  unfold initList ready config
  congr
  funext k
  cases k <;> rfl

theorem read_tables_success (n : Nat) (pos neg suffix : List Bool)
    (hp : pos.length = n * n) (hn : neg.length = n * n) :
    Nonempty (EvalsToInTime machine.step (tablesStart n (pos ++ neg ++ suffix))
      (some (headerFinal ⟨n, pos ++ neg, suffix⟩)) (tablesTime n)) := by
  let counter := List.replicate n ()
  let afterPos : Stacks := {
    source := neg ++ suffix
    width := counter
    negativeRows := counter
    reversed := pos.reverse }
  let afterNeg : Stacks := {
    source := suffix
    width := counter
    reversed := neg.reverse ++ pos.reverse }
  have hpos := complete_rows { source := neg ++ suffix, negativeRows := counter } false n n pos hp
  simp only [rows, ite_false, Bool.false_eq_true, List.append_nil, counter] at hpos
  have hposEnd := one (row_end afterPos false)
  have hneg := complete_rows { source := suffix, reversed := pos.reverse } true n n neg hn
  have hnegEnd := one (row_end afterNeg true)
  have hrev := reverse_run { source := suffix, width := counter } (neg.reverse ++ pos.reverse)
  have hrun := thenRun (thenRun (thenRun (thenRun hpos hposEnd) hneg) hnegEnd) hrev
  have ht : n * (2 * n + 3) + 1 + n * (2 * n + 3) + 1 + (n * n + n * n + 1) = tablesTime n := by
    unfold tablesTime
    omega
  simpa only [tablesStart, headerFinal, List.append_assoc, List.append_nil, List.reverse_append, List.reverse_reverse,
    List.length_append, List.length_reverse, hp, hn, counter, ht] using! hrun

/-- With an empty second row counter, the table scanner reads one square and
leaves the rest of the source tape intact. -/
theorem read_first_square (n : Nat) (square suffix : List Bool) (hlen : square.length = n*n) :
    Nonempty (EvalsToInTime machine.step
      (ready (.row false) {
        source := square ++ suffix
        width := List.replicate n ()
        positiveRows := List.replicate n () })
      (some (headerFinal ⟨n, square, suffix⟩)) (n*(2*n+3)+n*n+3)) := by
  let counter := List.replicate n ()
  let after : Stacks := { source := suffix, width := counter, reversed := square.reverse }
  have scan : RunsIn (ready (.row false) { source := square ++ suffix, width := counter, positiveRows := counter })
      (ready (.row false) after) (n*(2*n+3)) := by
    simpa only [rows, Bool.false_eq_true, ite_false, List.append_nil, counter, after] using
      complete_rows { source := suffix } false n n square hlen
  have closeRows : RunsIn (ready (.row false) after) (ready .reverse after) (1+1) :=
    thenRun (one (row_end after false)) (one (row_end after true))
  have emit := reverse_run { source := suffix, width := counter } square.reverse
  have run := thenRun (thenRun scan closeRows) emit
  have ticks : n*(2*n+3)+(1+1)+(n*n+1) = n*(2*n+3)+n*n+3 := by omega
  simpa only [headerFinal, List.append_nil, List.reverse_reverse,
    List.length_reverse, hlen, counter, ticks] using! run

private theorem complete_header (n : Nat) (pos neg suffix : List Bool)
    (hp : pos.length = n * n) (hn : neg.length = n * n) :
    RunsIn (initList machine (unary n ++ pos ++ neg ++ suffix))
      (headerFinal ⟨n, pos ++ neg, suffix⟩) (headerTime n) := by
  have hq := read_queries ((pos ++ neg) ++ suffix) n
  rw [init_eq]
  simpa only [List.append_assoc, headerTime, tablesTime, Nat.add_assoc] using!
    thenRun hq (read_tables_success n pos neg suffix hp hn)

/-- Read the original query-count field and both sign tables. The machine
stops at the first circuit field, with the sign bits in their original order. -/
theorem read_header_success {bits : List Bool} {h : Header} (hr : readHeader bits = some h) :
    Nonempty (EvalsToInTime machine.step (initList machine bits) (some (headerFinal h)) (headerTime h.queries)) ∧
    h.queries + 1 + 2 * (h.queries * h.queries) ≤ bits.length := by
  unfold readHeader at hr
  cases hq : readUnary bits with
  | none => simp [hq] at hr
  | some ans =>
    obtain ⟨n, rest⟩ := ans
    by_cases hroom : 2 * (n * n) ≤ rest.length
    · simp only [hq, bind, Option.bind_some, hroom, ite_true, Option.some.injEq] at hr
      subst h
      let table := rest.take (2 * (n * n))
      let suffix := rest.drop (2 * (n * n))
      let pos := table.take (n * n)
      let neg := table.drop (n * n)
      have htable : table.length = 2 * (n * n) := List.length_take_of_le hroom
      have hp : pos.length = n * n := List.length_take_of_le (by omega)
      have hn : neg.length = n * n := by
        simp only [neg, List.length_drop, htable]
        omega
      have hsign : pos ++ neg = table := List.take_append_drop _ _
      have hrest : table ++ suffix = rest := List.take_append_drop _ _
      have hw := ThresholdEncoding.readUnary_prefix hq
      have he := complete_header n pos neg suffix hp hn
      rw [List.append_assoc (unary n) pos neg, hsign, List.append_assoc, hrest, ← hw] at he
      refine ⟨he, ?_⟩
      change n + 1 + 2 * (n * n) ≤ bits.length
      rw [hw, List.length_append, ThresholdEncoding.unary_length]
      omega
    · simp [hq, hroom] at hr

theorem read_tables_reject (n : Nat) (rest : List Bool) (hshort : rest.length < 2 * (n * n)) :
    ∃ c, Nonempty (EvalsToInTime machine.step (tablesStart n rest) (some c) (5 * rest.length + 3)) ∧
      machine.step c = none ∧ result c = none := by
  let counter := List.replicate n ()
  by_cases hfirst : rest.length < n * n
  · obtain ⟨c, hr, hs, hf⟩ := incomplete_rows { source := rest, negativeRows := counter } false n n hfirst
    have hw := widen hr (show 5 * rest.length + 2 ≤ 5 * rest.length + 3 by omega)
    exact ⟨c, by simpa only [tablesStart, counter, rows, Bool.false_eq_true, ite_false] using! hw,
      hs, hf⟩
  · let pos := rest.take (n * n)
    let tail := rest.drop (n * n)
    have hpos : pos.length = n * n := List.length_take_of_le (by omega)
    have htail : tail.length < n * n := by
      simp only [tail, List.length_drop]
      omega
    let afterPos : Stacks := {
      source := tail
      width := counter
      negativeRows := counter
      reversed := pos.reverse }
    have hfront := complete_rows { source := tail, negativeRows := counter } false n n pos hpos
    have htake : pos ++ tail = rest := List.take_append_drop _ _
    dsimp only at hfront
    rw [htake] at hfront
    simp only [List.append_nil] at hfront
    have hnext := one (row_end afterPos false)
    obtain ⟨c, hr, hs, hf⟩ :=
      incomplete_rows { source := tail, reversed := pos.reverse } true n n htail
    have h := thenRun (thenRun hfront hnext) hr
    have hl : tail.length = rest.length - n * n := List.length_drop
    have hnpos : 1 ≤ n := Nat.pos_of_ne_zero (fun he => by simp [he] at hshort)
    have hmul : n * (2 * n + 3) ≤ 5 * (n * n) := by
      rw [Nat.mul_left_comm 5 n n]
      exact Nat.mul_le_mul_left n (by omega)
    have htime : n * (2 * n + 3) + 1 + (5 * tail.length + 2) ≤ 5 * rest.length + 3 := by omega
    have hw := widen h htime
    exact ⟨c, by simpa only [tablesStart, counter, rows, Bool.false_eq_true, ite_false] using! hw,
      hs, hf⟩

theorem read_tables_tm (n : Nat) (bits : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (tablesStart n bits) (some c) (6 * (bits.length + 1))) ∧
      machine.step c = none ∧ result c = readTables n bits ∧
      ∀ h, readTables n bits = some h → c = headerFinal h := by
  by_cases room : 2 * (n * n) ≤ bits.length
  · let table := bits.take (2 * (n * n))
    let suffix := bits.drop (2 * (n * n))
    let pos := table.take (n * n)
    let neg := table.drop (n * n)
    have len : table.length = 2 * (n * n) := List.length_take_of_le room
    have hp : pos.length = n * n := List.length_take_of_le (by omega)
    have hn : neg.length = n * n := by simp only [neg, List.length_drop, len]; omega
    have htable : pos ++ neg = table := List.take_append_drop _ _
    have hbits : table ++ suffix = bits := List.take_append_drop _ _
    have run := read_tables_success n pos neg suffix hp hn
    rw [htable, hbits] at run
    have scale := Nat.le_mul_self n
    have clock : tablesTime n ≤ 6 * (bits.length + 1) := by
      unfold tablesTime
      rw [Nat.mul_add, Nat.mul_left_comm n 2 n]
      omega
    refine ⟨_, widen run clock, rfl, ?_, ?_⟩
    · simp [readTables, room, headerFinal, result, config, table, suffix]
      exact List.length_replicate
    · intro h read
      simp only [readTables, room, ite_true, Option.some.injEq] at read
      subst h
      rfl
  · obtain ⟨c, run, halt, no⟩ := read_tables_reject n bits (by omega)
    refine ⟨c, widen run (by omega), halt, ?_, ?_⟩
    · simpa [readTables, room] using no
    · intro h read
      simp [readTables, room] at read

/-- Both malformed headers are rejected within a linear clock: a missing
unary terminator, and running out of bits during either sign table. -/
theorem read_header_reject {bits : List Bool} (hr : readHeader bits = none) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine bits) (some c) (7 * (bits.length + 1))) ∧
      machine.step c = none ∧ result c = none := by
  rw [init_eq]
  cases hq : readUnary bits with
  | none =>
    exact ⟨_, widen (query_failure hq) (by omega), rfl, rfl⟩
  | some ans =>
    obtain ⟨n, rest⟩ := ans
    have hshort : rest.length < 2 * (n * n) := by
      by_contra! hroom
      simp [readHeader, hq, hroom] at hr
    obtain ⟨c, htail, hs, hf⟩ := read_tables_reject n rest hshort
    have h := thenRun (read_queries rest n) htail
    have hw := ThresholdEncoding.readUnary_prefix hq
    rw [hw, List.length_append, ThresholdEncoding.unary_length]
    exact ⟨c, widen h (by omega), hs, hf⟩

/-- The header machine agrees with the bitstring decoder on every input
and runs in time linear in the input length, including truncated tables. -/
theorem read_header_tm (bits : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine bits) (some c) (7 * (bits.length + 1))) ∧
      machine.step c = none ∧ result c = readHeader bits := by
  cases hr : readHeader bits with
  | none => exact read_header_reject hr
  | some h =>
    obtain ⟨he, hlength⟩ := read_header_success hr
    have hmul : h.queries * (2 * h.queries + 3) =
        2 * (h.queries * h.queries) + 3 * h.queries := by
      rw [Nat.mul_add, Nat.mul_left_comm h.queries 2, Nat.mul_comm h.queries 3]
    have hclock : headerTime h.queries ≤ 7 * (bits.length + 1) := by
      rw [headerTime, hmul]
      omega
    refine ⟨headerFinal h, widen he hclock, rfl, ?_⟩
    cases h
    simp [result, headerFinal, config, clear]
    exact List.length_replicate

private theorem read_sign_take {n k : Nat} (h : n * n ≤ k) (bits : List Bool) :
    ThresholdEncoding.readSign n (bits.take k) = ThresholdEncoding.readSign n bits := by
  funext i j
  unfold ThresholdEncoding.readSign ThresholdEncoding.readTable
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt ((Fin.isLt _).trans_le h)]

/-- Neither sign lookup can access any bit beyond the two sign tables. -/
theorem read_signs_take (n : Nat) (bits : List Bool) :
    ThresholdEncoding.readSigns n (bits.take (2 * (n * n))) = ThresholdEncoding.readSigns n bits := by
  unfold ThresholdEncoding.readSigns
  rw [read_sign_take (Nat.le_mul_of_pos_left _ (by decide)) bits, List.drop_take,
    show 2 * (n * n) - n * n = n * n by omega, read_sign_take le_rfl]

/-- Concatenating more bits after one complete sign plane leaves all its
sign lookups unchanged. -/
theorem read_sign_append {n : Nat} (plane suffix : List Bool) (h : plane.length = n * n) :
    ThresholdEncoding.readSign n (plane ++ suffix) = ThresholdEncoding.readSign n plane := by
  rw [← read_sign_take (k := n * n) le_rfl (plane ++ suffix), ← h, List.take_left]

theorem read_header_sign_length {input : List Bool} {header : Header} (h : readHeader input = some header) :
    header.signs.length = 2 * (header.queries * header.queries) := by
  cases hp : ThresholdEncoding.readUnary input with
  | none => simp [readHeader, hp] at h
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    by_cases room : 2 * (n * n) ≤ rest.length
    · simp only [readHeader, hp, bind, Option.bind_some, room, ite_true, Option.some.injEq] at h
      subst header
      exact List.length_take_of_le room
    · simp [readHeader, hp, room] at h

/-- Resume the existing instance decoder at the circuit boundary found
by the header reader. The sign and circuit fields have their original meaning. -/
theorem read_with_header_eq (bits : List Bool) :
    readWithHeader bits = ActualRankEncoding.readInstance bits := by
  cases hq : readUnary bits with
  | none => simp [readWithHeader, readHeader, ActualRankEncoding.readInstance, hq]
  | some ans =>
    obtain ⟨n, tail⟩ := ans
    by_cases hroom : 2 * (n * n) ≤ tail.length
    · simp [readWithHeader, readHeader, ActualRankEncoding.readInstance, hq, hroom, read_signs_take]
    · simp [readWithHeader, readHeader, ActualRankEncoding.readInstance, hq, hroom]

end NPOracle.RankHeaderTM
