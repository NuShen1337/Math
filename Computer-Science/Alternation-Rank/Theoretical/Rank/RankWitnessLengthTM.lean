import Theoretical.Rank.RankWitnessLengthTMModel
import Theoretical.Machines.Core.BinaryWord

namespace NPOracle.RankWitnessLengthTM

open Turing StateTransition
open BinaryWord

private abbrev RunsIn (a b : Cfg) (bound : Nat) : Prop :=
  Nonempty (EvalsToInTime machine.step a (some b) bound)

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {a b c : Cfg} {p q : Nat} (h : RunsIn a b p) (k : RunsIn b c q) :
    RunsIn a c (p + q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step p q a b (some c) h k⟩

private theorem widen {a b : Cfg} {p q : Nat} (h : RunsIn a b p) (hp : p ≤ q) : RunsIn a b q := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans hp⟩⟩

local macro "length_step" : tactic =>
  `(tactic| simp [machine, config, ready, instructions, jump, reject, accept, popUnit, storeThresholdBit,
    clear, FinTM2.step, TM2.step, TM2.stepAux, Function.update] <;>
    congr <;> funext k <;> cases k <;> rfl)

private theorem strip_zero (s : Stacks) :
    machine.step (ready .stripZeros { s with threshold := false :: s.threshold }) =
      some (ready .stripZeros s) := by length_step

private theorem strip_one (s : Stacks) :
    machine.step (ready .stripZeros { s with threshold := true :: s.threshold, width := () :: s.width }) =
      some (ready .readThreshold { s with widthScratch := () :: s.widthScratch, counter := true :: s.counter }) := by
  length_step

private theorem strip_overflow (s : Stacks) :
    machine.step (ready .stripZeros { s with threshold := true :: s.threshold, width := [] }) =
      some (config none clear { s with width := [] }) := by length_step

private theorem strip_end (s : Stacks) :
    machine.step (ready .stripZeros { s with threshold := [] }) =
      some (ready (.restoreWidth false) { s with threshold := [] }) := by length_step

private theorem threshold_bit (s : Stacks) (b : Bool) :
    machine.step (ready .readThreshold { s with threshold := b :: s.threshold, width := () :: s.width }) =
      some (ready .readThreshold { s with widthScratch := () :: s.widthScratch, counter := b :: s.counter }) := by
  length_step

private theorem threshold_overflow (s : Stacks) (b : Bool) :
    machine.step (ready .readThreshold { s with threshold := b :: s.threshold, width := [] }) =
      some (config none clear { s with width := [] }) := by length_step

private theorem threshold_end (s : Stacks) :
    machine.step (ready .readThreshold { s with threshold := [] }) =
      some (ready (.restoreWidth false) { s with threshold := [] }) := by length_step

private theorem restore_width_bit (s : Stacks) (row : Bool) :
    machine.step (ready (.restoreWidth row) { s with widthScratch := () :: s.widthScratch }) =
      some (ready (.restoreWidth row) { s with width := () :: s.width }) := by length_step

private theorem restore_width_end (s : Stacks) (row : Bool) :
    machine.step (ready (.restoreWidth row) { s with widthScratch := [] }) =
      some (ready (if row then .borrow else .row) { s with widthScratch := [] }) := by length_step

private theorem row_bit (s : Stacks) (b : Bool) :
    machine.step (ready .row { s with witness := b :: s.witness, width := () :: s.width }) =
      some (ready .row { s with scanned := b :: s.scanned, widthScratch := () :: s.widthScratch }) := by length_step

private theorem row_short (s : Stacks) :
    machine.step (ready .row { s with witness := [], width := () :: s.width }) =
      some (config none clear { s with witness := [] }) := by length_step

private theorem row_end (s : Stacks) :
    machine.step (ready .row { s with width := [] }) =
      some (ready (.restoreWidth true) { s with width := [] }) := by length_step

private theorem borrow_one (s : Stacks) :
    machine.step (ready .borrow { s with counter := true :: s.counter }) =
      some (ready .restoreBorrow { s with counter := false :: s.counter }) := by length_step

private theorem borrow_zero (s : Stacks) :
    machine.step (ready .borrow { s with counter := false :: s.counter }) =
      some (ready .borrow { s with borrowScratch := () :: s.borrowScratch }) := by length_step

private theorem borrow_end (s : Stacks) :
    machine.step (ready .borrow { s with counter := [] }) =
      some (ready .finish { s with counter := [] }) := by length_step

private theorem restore_borrow_bit (s : Stacks) :
    machine.step (ready .restoreBorrow { s with borrowScratch := () :: s.borrowScratch }) =
      some (ready .restoreBorrow { s with counter := true :: s.counter }) := by length_step

private theorem restore_borrow_end (s : Stacks) :
    machine.step (ready .restoreBorrow { s with borrowScratch := [] }) =
      some (ready .row { s with borrowScratch := [] }) := by length_step

private theorem surplus (s : Stacks) (b : Bool) :
    machine.step (ready .finish { s with witness := b :: s.witness }) =
      some (config none clear { s with witness := b :: s.witness }) := by length_step

private theorem finish_empty (s : Stacks) :
    machine.step (ready .finish { s with witness := [] }) =
      some (ready .restoreWitness { s with witness := [] }) := by length_step

private theorem restore_witness_bit (s : Stacks) (b : Bool) :
    machine.step (ready .restoreWitness { s with scanned := b :: s.scanned }) =
      some (ready .restoreWitness { s with witness := b :: s.witness }) := by length_step

private theorem restore_witness_end (s : Stacks) :
    machine.step (ready .restoreWitness { s with scanned := [] }) =
      some (config none { clear with accepted := true } { s with scanned := [] }) := by length_step

private theorem append_repeated {α : Type} (a : α) (k : Nat) (tail : List α) :
    List.replicate k a ++ a :: tail = List.replicate (k + 1) a ++ tail := by
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem strip_run (s : Stacks) (zeroes : Nat) :
    RunsIn (ready .stripZeros { s with threshold := List.replicate zeroes false ++ s.threshold })
      (ready .stripZeros s) zeroes := by
  induction zeroes with
  | zero => exact ⟨EvalsToInTime.refl machine.step _⟩
  | succ k ih =>
    have h := thenRun (one (strip_zero { s with threshold := List.replicate k false ++ s.threshold })) ih
    simpa only [List.replicate_succ, List.cons_append, Nat.add_comm 1 k] using! h

private theorem read_threshold_run (s : Stacks) (bits : List Bool) :
    RunsIn (ready .readThreshold { s with
        threshold := bits ++ s.threshold
        width := List.replicate bits.length () ++ s.width })
      (ready .readThreshold { s with
        counter := bits.reverse ++ s.counter
        widthScratch := List.replicate bits.length () ++ s.widthScratch }) bits.length := by
  induction bits generalizing s with
  | nil => exact ⟨EvalsToInTime.refl machine.step _⟩
  | cons b bits ih =>
    have h := thenRun (one (threshold_bit { s with
      threshold := bits ++ s.threshold
      width := List.replicate bits.length () ++ s.width } b))
      (ih { s with counter := b :: s.counter, widthScratch := () :: s.widthScratch })
    dsimp only at h
    rw [append_repeated () bits.length s.widthScratch] at h
    simpa only [List.length_cons, List.replicate_succ, List.cons_append, List.reverse_cons,
      List.append_assoc, List.singleton_append, Nat.add_comm 1 bits.length] using! h

private theorem restore_width_run (s : Stacks) (row : Bool) (k : Nat) :
    RunsIn (ready (.restoreWidth row) { s with widthScratch := List.replicate k () })
      (ready (if row then .borrow else .row) { s with
        widthScratch := []
        width := List.replicate k () ++ s.width }) (k + 1) := by
  induction k generalizing s with
  | zero => exact one (restore_width_end s row)
  | succ k ih =>
    have h := thenRun (one (restore_width_bit { s with widthScratch := List.replicate k () } row))
      (ih { s with width := () :: s.width })
    dsimp only at h
    rw [append_repeated () k s.width] at h
    simpa only [List.replicate_succ, Nat.add_comm 1 (k + 1)] using! h

private theorem start_countdown (n : Nat) (core witness : List Bool) (h : core.length ≤ n)
    (hc : core = [] ∨ ∃ tail, core = true :: tail) :
    RunsIn (start n core witness)
      (ready .row { width := List.replicate n (), witness := witness, counter := core.reverse })
      (2 * core.length + 2) := by
  rcases hc with rfl | ⟨tail, rfl⟩
  · have hrun := thenRun (one (strip_end { width := List.replicate n (), witness := witness }))
      (one (restore_width_end { width := List.replicate n (), witness := witness } false))
    exact hrun
  · let extra := n - (tail.length + 1)
    have hw : tail.length + extra + 1 = n := by simp only [List.length_cons] at h; omega
    have hscratch : tail.length + 1 + extra = n := by omega
    let frame : Stacks := { width := List.replicate extra (), witness := witness }
    have hstart := one (strip_one { frame with
      width := List.replicate (tail.length + extra) ()
      threshold := tail })
    have hbits := read_threshold_run { frame with counter := [true], widthScratch := [()] } tail
    have hbitsWidth : List.replicate tail.length () ++ List.replicate extra () =
        List.replicate (tail.length + extra) () := List.replicate_append_replicate
    dsimp only [frame] at hstart hbits
    simp only [List.append_nil, hbitsWidth] at hbits
    rw [append_repeated () tail.length []] at hbits
    simp only [List.append_nil] at hbits
    have hstop := one (threshold_end { frame with
      counter := tail.reverse ++ [true]
      widthScratch := List.replicate (tail.length + 1) () })
    have hrestore := restore_width_run { frame with counter := tail.reverse ++ [true] } false (tail.length + 1)
    have hrun := thenRun (thenRun (thenRun hstart hbits) hstop) hrestore
    have ht : 1 + tail.length + 1 + (tail.length + 1 + 1) = 2 * (tail.length + 1) + 2 := by omega
    simpa only [start, ← List.replicate_succ, hw, frame, ite_false, Bool.false_eq_true,
      List.reverse_cons, List.length_cons, List.replicate_append_replicate, hscratch, ht] using! hrun

private theorem reject_long_core (n : Nat) (core witness : List Bool) (h : n < core.length)
    (hc : core = [] ∨ ∃ tail, core = true :: tail) :
    ∃ c, RunsIn (start n core witness) c (2 * core.length + 2) ∧ machine.step c = none ∧ accepted c = false := by
  rcases hc with rfl | ⟨tail, rfl⟩
  · simp at h
  cases n with
  | zero => exact ⟨_, widen (one (strip_overflow { threshold := tail, witness := witness })) (by omega), rfl, rfl⟩
  | succ n =>
    let head := tail.take n
    have hlen : n < tail.length := by simp only [List.length_cons] at h; omega
    have hh : head.length = n := List.length_take_of_le hlen.le
    cases hd : tail.drop n with
    | nil =>
      have := congrArg List.length hd
      simp only [List.length_drop, List.length_nil] at this
      omega
    | cons b rest =>
      have hsource : head ++ b :: rest = tail := by
        rw [← hd]
        exact List.take_append_drop _ _
      have hbegin := one (strip_one {
        width := List.replicate n ()
        threshold := tail
        witness := witness })
      have hread := read_threshold_run {
        counter := [true]
        widthScratch := [()]
        threshold := b :: rest
        witness := witness } head
      dsimp only at hread
      simp only [List.append_nil, hh, hsource, append_repeated () n []] at hread
      have hrest := one (threshold_overflow {
        counter := head.reverse ++ [true]
        widthScratch := List.replicate (n + 1) ()
        threshold := rest
        witness := witness } b)
      have hrun := thenRun (thenRun hbegin hread) hrest
      exact ⟨_, widen hrun (by simp only [List.length_cons]; omega), rfl, rfl⟩

private theorem row_prefix (s : Stacks) (bits : List Bool) :
    RunsIn (ready .row { s with
        witness := bits ++ s.witness
        width := List.replicate bits.length () ++ s.width })
      (ready .row { s with
        scanned := bits.reverse ++ s.scanned
        widthScratch := List.replicate bits.length () ++ s.widthScratch }) bits.length := by
  induction bits generalizing s with
  | nil => exact ⟨EvalsToInTime.refl machine.step _⟩
  | cons b bits ih =>
    have h := thenRun (one (row_bit { s with
      witness := bits ++ s.witness
      width := List.replicate bits.length () ++ s.width } b))
      (ih { s with scanned := b :: s.scanned, widthScratch := () :: s.widthScratch })
    dsimp only at h
    rw [append_repeated () bits.length s.widthScratch] at h
    simpa only [List.length_cons, List.replicate_succ, List.cons_append, List.reverse_cons,
      List.append_assoc, List.singleton_append, Nat.add_comm 1 bits.length] using! h

private theorem read_row (s : Stacks) (bits : List Bool) :
    RunsIn (ready .row { s with
        witness := bits ++ s.witness
        width := List.replicate bits.length ()
        widthScratch := [] })
      (ready .borrow { s with
        scanned := bits.reverse ++ s.scanned
        width := List.replicate bits.length ()
        widthScratch := [] }) (2 * bits.length + 2) := by
  let frame : Stacks := { s with width := [], widthScratch := [], scanned := bits.reverse ++ s.scanned }
  have hp := row_prefix { s with width := [], widthScratch := [] } bits
  dsimp only at hp
  simp only [List.append_nil] at hp
  have h := thenRun (thenRun hp (one (row_end { frame with widthScratch := List.replicate bits.length () })))
    (restore_width_run frame true bits.length)
  have ht : bits.length + 1 + (bits.length + 1) = 2 * bits.length + 2 := by omega
  simpa only [frame, List.append_nil, ht, ite_true] using! h

private theorem reject_short_row (s : Stacks) (n : Nat) (h : s.witness.length < n) :
    ∃ c, RunsIn (ready .row { s with width := List.replicate n (), widthScratch := [] }) c
      (s.witness.length + 1) ∧ machine.step c = none ∧ accepted c = false := by
  let extra := n - (s.witness.length + 1)
  have hd : s.witness.length + (extra + 1) = n := by omega
  have hp := row_prefix { s with witness := [], width := List.replicate (extra + 1) (), widthScratch := [] }
    s.witness
  dsimp only at hp
  simp only [List.append_nil, List.replicate_append_replicate, hd] at hp
  have hs := one (row_short { s with
    width := List.replicate extra ()
    widthScratch := List.replicate s.witness.length ()
    scanned := s.witness.reverse ++ s.scanned })
  exact ⟨_, thenRun hp hs, rfl, rfl⟩

private theorem restore_borrow_run (s : Stacks) (k : Nat) :
    RunsIn (ready .restoreBorrow { s with borrowScratch := List.replicate k () })
      (ready .row { s with borrowScratch := [], counter := List.replicate k true ++ s.counter }) (k + 1) := by
  induction k generalizing s with
  | zero => exact one (restore_borrow_end s)
  | succ k ih =>
    have h := thenRun (one (restore_borrow_bit { s with borrowScratch := List.replicate k () }))
      (ih { s with counter := true :: s.counter })
    dsimp only at h
    rw [append_repeated true k s.counter] at h
    simpa only [List.replicate_succ, Nat.add_comm 1 (k + 1)] using! h

private def borrowTarget (s : Stacks) (bits : List Bool) (carry : Nat) : Cfg :=
  match decrement bits with
  | none => ready .finish { s with counter := [], borrowScratch := List.replicate (bits.length + carry) () }
  | some out => ready .row { s with counter := List.replicate carry true ++ out, borrowScratch := [] }

private theorem borrow_run (s : Stacks) (bits : List Bool) (carry : Nat) :
    RunsIn (ready .borrow { s with counter := bits, borrowScratch := List.replicate carry () })
      (borrowTarget s bits carry) (2 * bits.length + carry + 2) := by
  induction bits generalizing s carry with
  | nil =>
    simpa only [borrowTarget, decrement, List.length_nil, Nat.mul_zero, Nat.zero_add] using!
      widen (one (borrow_end { s with borrowScratch := List.replicate carry () })) (show 1 ≤ carry + 2 by omega)
  | cons b bits ih =>
    cases b with
    | true =>
      have h := thenRun (one (borrow_one { s with counter := bits, borrowScratch := List.replicate carry () }))
        (restore_borrow_run { s with counter := false :: bits } carry)
      exact widen h (by simp only [List.length_cons]; omega)
    | false =>
      have h := thenRun (one (borrow_zero { s with counter := bits, borrowScratch := List.replicate carry () }))
        (ih s (carry + 1))
      have ht : 1 + (2 * bits.length + (carry + 1) + 2) = 2 * (bits.length + 1) + carry + 2 := by omega
      have hrep : bits.length + (carry + 1) = (bits.length + 1) + carry := by omega
      have hsame (xs : List Bool) :
          true :: (List.replicate carry true ++ xs) = List.replicate carry true ++ true :: xs := by
        rw [append_repeated, List.replicate_succ, List.cons_append]
      cases hd : decrement bits <;>
        simp only [borrowTarget, decrement, hd, Option.map_none, Option.map_some, List.replicate_succ, List.length_cons]
          at h ⊢ <;>
        simpa only [ht, hrep, List.cons_append, hsame] using! h

private theorem restore_witness_run (s : Stacks) (bits : List Bool) :
    RunsIn (ready .restoreWitness { s with scanned := bits })
      (config none { clear with accepted := true } { s with
        scanned := []
        witness := bits.reverse ++ s.witness }) (bits.length + 1) := by
  induction bits generalizing s with
  | nil => exact one (restore_witness_end s)
  | cons b bits ih =>
    have h := thenRun (one (restore_witness_bit { s with scanned := bits } b))
      (ih { s with witness := b :: s.witness })
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_comm 1 (bits.length + 1)] using! h

private theorem finish_run (s : Stacks) :
    ∃ c, RunsIn (ready .finish s) c (s.scanned.length + 2) ∧
      machine.step c = none ∧ accepted c = decide (s.witness = []) ∧
      (accepted c = true → witnessTape c = s.scanned.reverse ++ s.witness) := by
  cases hw : s.witness with
  | nil =>
    have h := thenRun (one (finish_empty s)) (restore_witness_run { s with witness := [] } s.scanned)
    have ht : 1 + (s.scanned.length + 1) = s.scanned.length + 2 := by omega
    rw [ht] at h
    have hs : { s with witness := [] } = s := by cases s; simp_all
    rw [hs] at h
    refine ⟨_, h, rfl, by rw [hw]; rfl, fun _ => ?_⟩
    change s.scanned.reverse ++ s.witness = s.scanned.reverse ++ []
    rw [hw]
  | cons b bits =>
    have hs : { s with witness := b :: bits } = s := by cases s; simp_all
    have h := one (surplus { s with witness := bits } b)
    change RunsIn (ready .finish { s with witness := b :: bits }) _ 1 at h
    rw [hs] at h
    exact ⟨_, widen h (by omega), rfl, rfl, by intro hf; cases hf⟩

private def rowBudget (n : Nat) (witness scanned : List Bool) : Nat :=
  (4 * n + 6) * (witness.length + 1) + witness.length + scanned.length + 2

private theorem rows_run (n : Nat) (s : Stacks) (witness counter : List Bool) (hlen : counter.length ≤ n) :
    ∃ c, RunsIn (ready .row {
        s with
        witness := witness
        counter := counter
        width := List.replicate n ()
        widthScratch := []
        borrowScratch := [] }) c (rowBudget n witness s.scanned) ∧
      machine.step c = none ∧ accepted c = decide (witness.length = (littleValue counter + 1) * n) ∧
      (accepted c = true → witnessTape c = s.scanned.reverse ++ witness) := by
  induction hw : witness.length using Nat.strong_induction_on generalizing s witness counter with
  | h length ih =>
    by_cases hshort : witness.length < n
    · let frame : Stacks := { s with witness := witness, counter := counter, borrowScratch := [] }
      obtain ⟨c, hr, hstop, hfalse⟩ := reject_short_row frame n hshort
      have hno : witness.length ≠ (littleValue counter + 1) * n := by rw [Nat.succ_mul]; omega
      have ht : witness.length + 1 ≤ rowBudget n witness s.scanned := by unfold rowBudget; omega
      exact ⟨c, widen hr ht, hstop, by rw [← hw]; simp [hfalse, hno], fun ha => by simp [hfalse] at ha⟩
    · let front := witness.take n
      let rest := witness.drop n
      have hfront : front.length = n := List.length_take_of_le (by omega)
      have hsplit : front ++ rest = witness := List.take_append_drop _ _
      have htotal : n + rest.length = witness.length := by
        have hh := congrArg List.length hsplit
        simpa only [List.length_append, hfront] using hh
      let frame : Stacks := { s with
        witness := rest
        scanned := front.reverse ++ s.scanned
        width := List.replicate n ()
        widthScratch := []
        borrowScratch := [] }
      have hr := read_row { s with witness := rest, counter := counter, borrowScratch := [] } front
      dsimp only at hr
      rw [hfront, hsplit] at hr
      have hb := borrow_run frame counter 0
      simp only [List.replicate_zero, Nat.add_zero] at hb
      have hrun := thenRun hr hb
      have hkeep : frame.scanned.reverse ++ rest = s.scanned.reverse ++ witness := by
        simp only [frame, List.reverse_append, List.reverse_reverse, List.append_assoc, hsplit]
      have hseen : frame.scanned.length = n + s.scanned.length := by
        simp only [frame, List.length_append, List.length_reverse, hfront]
      cases hd : decrement counter with
      | none =>
        have hv := (decrement_none counter).mp hd
        let endFrame := { frame with counter := [], borrowScratch := List.replicate counter.length () }
        obtain ⟨c, hfinish, hstop, haccept, hrestored⟩ := finish_run endFrame
        simp only [borrowTarget, hd, Nat.add_zero] at hrun
        have hfinal := thenRun hrun hfinish
        have heq : frame.witness = [] ↔ witness.length = (littleValue counter + 1) * n := by
          change rest = [] ↔ witness.length = (littleValue counter + 1) * n
          rw [← List.length_eq_zero_iff, hv, Nat.zero_add, Nat.one_mul]
          omega
        have hclock : (2 * n + 2) + (2 * counter.length + 2) + (frame.scanned.length + 2) ≤
            rowBudget n witness s.scanned := by
          have hmul : 4 * n + 6 ≤ (4 * n + 6) * (witness.length + 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
          unfold rowBudget
          omega
        refine ⟨c, widen hfinal hclock, hstop, ?_, ?_⟩
        · simpa only [endFrame, heq, hw] using! haccept
        · intro ha
          exact (hrestored ha).trans hkeep
      | some prev =>
        obtain ⟨hprev, hv⟩ := decrement_some hd
        have hn : 0 < n := by
          cases counter <;> simp_all [decrement]
          omega
        have hlt : rest.length < length := by omega
        obtain ⟨c, htail, hstop, haccept, hrestored⟩ := ih rest.length hlt frame rest prev (by omega) rfl
        simp only [borrowTarget, hd, List.replicate_zero, List.nil_append] at hrun
        have hfinal := thenRun hrun htail
        have heq : rest.length = (littleValue prev + 1) * n ↔ witness.length = (littleValue counter + 1) * n := by
          rw [← hv, Nat.succ_mul (littleValue prev + 1) n]
          omega
        have hmul : (4 * n + 6) * (rest.length + 1) + (4 * n + 6) ≤ (4 * n + 6) * (witness.length + 1) := by
          rw [← Nat.mul_succ]
          exact Nat.mul_le_mul_left _ (by omega)
        have hclock : (2 * n + 2) + (2 * counter.length + 2) + rowBudget n rest frame.scanned ≤
            rowBudget n witness s.scanned := by
          unfold rowBudget
          omega
        exact ⟨c, widen hfinal hclock, hstop, by simpa only [heq, hw] using haccept,
          fun ha => (hrestored ha).trans hkeep⟩

/-- The finite machine decides the two guards of the encoded witness
checker and leaves the entire original witness available on acceptance. -/
theorem witness_length_tm (n : Nat) (threshold witness : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start n threshold witness) (some c)
        (timeBound n threshold.length witness.length)) ∧
      machine.step c = none ∧ accepted c = decide (fits n threshold witness) ∧
      (accepted c = true → witnessTape c = witness) := by
  obtain ⟨zeroes, core, hraw, hc⟩ := leading_zeros threshold
  have hv : ThresholdEncoding.readNat threshold = littleValue core.reverse := by
    rw [hraw, readNat_skip_zeroes]
  have hlen : threshold.length = zeroes + core.length := by
    rw [hraw, List.length_append, List.length_replicate]
  have hstrip : RunsIn (start n threshold witness) (start n core witness) zeroes := by
    rw [hraw]
    exact strip_run { threshold := core, witness := witness, width := List.replicate n () } zeroes
  by_cases hw : core.length ≤ n
  · have hstage := start_countdown n core witness hw hc
    have hwidth : core.reverse.length ≤ n := by simpa using hw
    obtain ⟨c, hrow, hstop, haccept, hrestore⟩ := rows_run n {} witness core.reverse hwidth
    have h := thenRun (thenRun hstrip hstage) hrow
    have hclock : zeroes + (2 * core.length + 2) + rowBudget n witness [] ≤
        timeBound n threshold.length witness.length := by
      unfold rowBudget timeBound
      simp only [List.length_nil, Nat.add_zero]
      omega
    have hvbound := (nonzero_width n core hc).mpr hw
    refine ⟨c, widen h hclock, hstop, ?_, ?_⟩
    · simpa only [fits, hv, hvbound, true_and] using haccept
    · simpa using! hrestore
  · obtain ⟨c, hn, hstop, hfalse⟩ := reject_long_core n core witness (by omega) hc
    have h := thenRun hstrip hn
    have hclock : zeroes + (2 * core.length + 2) ≤ timeBound n threshold.length witness.length := by
      unfold timeBound
      omega
    have hbound : ¬ThresholdEncoding.readNat threshold < 2 ^ n :=
      fun ht => hw ((nonzero_width n core hc).mp (hv ▸ ht))
    exact ⟨c, widen h hclock, hstop, by simp [fits, hfalse, hbound], by simp [hfalse]⟩

/-- Replace the range and length guards in the encoded witness checker
by the result of the finite machine. The certificate predicate is unchanged. -/
theorem witness_guard_tm {n : Nat} (threshold witness : List Bool) (G : CertificateVerifier.Signs n)
    (out legal : Transcript n → Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start n threshold witness) (some c)
        (timeBound n threshold.length witness.length)) ∧
      machine.step c = none ∧
      ThresholdEncoding.checkWitness (ThresholdEncoding.readNat threshold) G out legal witness =
        (accepted c && CertificateVerifier.check (k := ThresholdEncoding.readNat threshold) G out legal
          (ThresholdEncoding.readTable witness)) ∧
      (accepted c = true → witnessTape c = witness) := by
  obtain ⟨c, hrun, hstop, haccept, hrestore⟩ := witness_length_tm n threshold witness
  refine ⟨c, hrun, hstop, ?_, hrestore⟩
  rw [haccept]
  by_cases h : fits n threshold witness <;> unfold fits at h <;>
    simp [ThresholdEncoding.checkWitness, fits, h]

/-- The preprocessing clock is singly exponential for the witness-length
bound of the encoded rank language. -/
theorem witness_clock_exp {n t w L : Nat} (hn : n ≤ L) (ht : t ≤ L) (hw : w ≤ L * 2 ^ L) :
    timeBound n t w ≤ 2 ^ (3 * L + 4) := by
  let S := L + 1
  let p := 2 ^ L
  let D := S ^ 2 * p
  have hp : 1 ≤ p := Nat.two_pow_pos _
  have hpow : ∀ m : Nat, m + 1 ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  have hwidth : 1 ≤ S := by dsimp only [S]; omega
  have hlen : w + 1 ≤ S * p := by
    rw [show S * p = L * p + p by simp only [S, Nat.succ_mul]]
    exact Nat.add_le_add hw hp
  have hunit : S * p ≤ D := by
    unfold D
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hwidth)
  have hsmall : S ≤ D := (Nat.le_mul_of_pos_right S hp).trans hunit
  have hwD : w ≤ D := (Nat.le_succ _).trans (hlen.trans hunit)
  have htimes : (4 * n + 6) * (w + 1) ≤ 6 * D := calc
    _ ≤ (6 * S) * (S * p) := Nat.mul_le_mul (by dsimp only [S]; omega) hlen
    _ = 6 * D := by unfold D; ring
  have hbound : timeBound n t w ≤ 16 * D := by
    have hL : L + 1 ≤ D := hsmall
    unfold timeBound
    omega
  have hD : D ≤ 2 ^ (3 * L) := calc
    D ≤ p ^ 2 * p := Nat.mul_le_mul_right p (Nat.pow_le_pow_left (hpow L) _)
    _ = 2 ^ (3 * L) := by
      dsimp only [p]
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
  calc
    timeBound n t w ≤ 16 * D := hbound
    _ ≤ 16 * 2 ^ (3 * L) := Nat.mul_le_mul_left _ hD
    _ = 2 ^ (3 * L + 4) := by rw [pow_add, Nat.mul_comm (2 ^ (3 * L))]; rfl

end NPOracle.RankWitnessLengthTM
