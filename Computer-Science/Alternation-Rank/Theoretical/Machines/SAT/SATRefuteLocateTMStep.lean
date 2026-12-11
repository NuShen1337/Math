import Theoretical.Machines.SAT.SATRefuteLocateTMModel

namespace NPOracle.SATRefuteLocateTM

open Turing StateTransition

abbrev RunsIn (a b : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime machine.step a (some b) n)

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (g : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) first next⟩

theorem widen {a b : Cfg} {m n : Nat} (h : RunsIn a b m) (le : m ≤ n) : RunsIn a b n := by
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans le⟩⟩

local macro "locate_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, config, ready, jump,
      marker, Function.update] <;> congr 2 <;> funext k <;> cases k <;> rfl)

private theorem advance (b : Bool) (t : Tapes) :
    machine.step (ready .locate { t with answers := b :: t.answers, calls := () :: t.calls, index := () :: t.index }) =
      some (ready .locate { t with reversed := b :: t.reversed }) := by locate_step

private theorem advance_run (bits : List Bool) (t : Tapes) :
    RunsIn (ready .locate { t with
      answers := bits ++ t.answers
      calls := List.replicate bits.length () ++ t.calls, index := List.replicate bits.length () ++ t.index })
      (ready .locate { t with reversed := bits.reverse ++ t.reversed }) bits.length := by
  induction bits generalizing t with
  | nil => exact ⟨⟨⟨0, rfl⟩, le_rfl⟩⟩
  | cons b bits ih =>
    have first := one (advance b { t with
      answers := bits ++ t.answers
      calls := List.replicate bits.length () ++ t.calls
      index := List.replicate bits.length () ++ t.index })
    simpa only [List.cons_append, List.nil_append, List.length_cons, List.replicate_succ, List.reverse_cons,
      List.append_assoc, Nat.add_comm 1 bits.length] using follow first (ih { t with reversed := b :: t.reversed })

private theorem row_end (t : Tapes) : machine.step (ready .locate { t with calls := [] }) =
    some (ready .skipCoins { t with calls := [] }) := by locate_step

private theorem index_end (t : Tapes) : machine.step (ready .locate { t with calls := () :: t.calls, index := [] }) =
    some (ready .history { t with index := [] }) := by locate_step

private theorem skipCoins_bit (b : Bool) (t : Tapes) :
    machine.step (ready .skipCoins { t with coins := b :: t.coins, coinWidth := () :: t.coinWidth }) =
      some (ready .skipCoins { t with scratch := () :: t.scratch }) := by locate_step

private theorem skipCoins_end (t : Tapes) :
    machine.step (ready .skipCoins { t with coinWidth := [] }) =
      some (ready .restoreWidth { t with coinWidth := [] }) := by locate_step

private theorem skipCoins_run (bits : List Bool) (t : Tapes) (n : Nat) :
    RunsIn (ready .skipCoins { t with
      coins := bits ++ t.coins
      coinWidth := List.replicate bits.length ()
      scratch := List.replicate n () })
      (ready .restoreWidth { t with coinWidth := [], scratch := List.replicate (bits.length + n) () }) (bits.length + 1) := by
  induction bits generalizing n with
  | nil =>
    simpa only [List.length_nil, Nat.zero_add, List.nil_append, List.replicate_zero] using
      one (skipCoins_end { t with scratch := List.replicate n () })
  | cons b bits ih =>
    have first := one (skipCoins_bit b { t with
      coins := bits ++ t.coins
      coinWidth := List.replicate bits.length ()
      scratch := List.replicate n () })
    have eq : bits.length + (n + 1) = bits.length + 1 + n := by omega
    simpa only [List.length_cons, List.replicate_succ, eq, List.cons_append, Nat.add_comm 1 (bits.length + 1)] using
      follow first (ih (n + 1))

private theorem reset_bit (b : Bool) (t : Tapes) :
    machine.step (ready .reset { t with reversed := b :: t.reversed }) =
      some (ready .reset { t with calls := () :: t.calls }) := by locate_step

private theorem reset_end (t : Tapes) :
    machine.step (ready .reset { t with reversed := [] }) =
      some (ready .locate { t with reversed := [] }) := by locate_step

private theorem reset_run (bits : List Bool) (t : Tapes) (n : Nat) :
    RunsIn (ready .reset { t with
      reversed := bits
      calls := List.replicate n () })
      (ready .locate { t with reversed := [], calls := List.replicate (bits.length + n) () }) (bits.length + 1) := by
  induction bits generalizing n with
  | nil =>
    simpa only [List.length_nil, Nat.zero_add] using
      one (reset_end { t with calls := List.replicate n () })
  | cons b bits ih =>
    have first := one (reset_bit b { t with
      reversed := bits
      calls := List.replicate n () })
    have eq : bits.length + (n + 1) = bits.length + 1 + n := by omega
    simpa only [List.length_cons, List.replicate_succ, eq, Nat.add_comm 1 (bits.length + 1)] using
      follow first (ih (n + 1))

private theorem width_cell (t : Tapes) :
    machine.step (ready .restoreWidth { t with scratch := () :: t.scratch }) =
      some (ready .restoreWidth { t with coinWidth := () :: t.coinWidth }) := by locate_step

private theorem width_end (t : Tapes) :
    machine.step (ready .restoreWidth { t with scratch := [] }) =
      some (ready .reset { t with scratch := [] }) := by locate_step

private theorem width_run (t : Tapes) (m n : Nat) :
    RunsIn (ready .restoreWidth { t with scratch := List.replicate m (), coinWidth := List.replicate n () })
      (ready .reset { t with scratch := [], coinWidth := List.replicate (m + n) () }) (m + 1) := by
  induction m generalizing n with
  | zero => simpa only [Nat.zero_add, List.replicate_zero] using one (width_end { t with coinWidth := List.replicate n () })
  | succ m ih =>
    have first := one (width_cell { t with scratch := List.replicate m (), coinWidth := List.replicate n () })
    have eq : m + (n + 1) = m + 1 + n := by omega
    simpa only [List.replicate_succ, eq, Nat.add_comm 1 (m + 1)] using follow first (ih (n + 1))

private theorem take_bit (b : Bool) (t : Tapes) :
    machine.step (ready .take { t with coins := b :: t.coins, coinWidth := () :: t.coinWidth }) =
      some (ready .take { t with reversed := b :: t.reversed }) := by locate_step

private theorem take_end (t : Tapes) :
    machine.step (ready .take { t with coinWidth := [] }) =
      some (ready .restore { t with coinWidth := [] }) := by locate_step

private theorem take_run (bits : List Bool) (t : Tapes) :
    RunsIn (ready .take { t with coins := bits ++ t.coins, coinWidth := List.replicate bits.length () })
      (ready .restore { t with reversed := bits.reverse ++ t.reversed, coinWidth := [] }) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (take_end t)
  | cons b bits ih =>
    have first := one (take_bit b { t with coins := bits ++ t.coins, coinWidth := List.replicate bits.length () })
    simpa only [List.cons_append, List.length_cons, List.replicate_succ, List.reverse_cons, List.append_assoc,
      List.nil_append, Nat.add_comm 1 (bits.length + 1)] using follow first (ih { t with reversed := b :: t.reversed })

private theorem history_bit (b : Bool) (t : Tapes) :
    machine.step (ready .history { t with reversed := b :: t.reversed }) =
      some (ready .history { t with history := b :: t.history }) := by locate_step

private theorem history_end (t : Tapes) :
    machine.step (ready .history { t with reversed := [] }) =
      some (ready .take { t with reversed := [] }) := by locate_step

private theorem history_run (bits : List Bool) (t : Tapes) :
    RunsIn (ready .history { t with reversed := bits })
      (ready .take { t with history := bits.reverse ++ t.history, reversed := [] }) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (history_end t)
  | cons b bits ih =>
    have first := one (history_bit b { t with reversed := bits })
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (bits.length + 1)] using follow first (ih { t with history := b :: t.history })

private theorem restore_bit (b : Bool) (t : Tapes) :
    machine.step (ready .restore { t with reversed := b :: t.reversed }) =
      some (ready .restore { t with random := b :: t.random }) := by locate_step

private theorem restore_end (t : Tapes) (claim : Bool) :
    machine.step (ready .restore { t with reversed := [], answers := claim :: t.answers }) =
      some (config none (some claim) { t with reversed := [] }) := by locate_step

private theorem restore_run (bits : List Bool) (t : Tapes) (claim : Bool) :
    RunsIn (ready .restore { t with reversed := bits, answers := claim :: t.answers })
      (config none (some claim) { t with random := bits.reverse ++ t.random, reversed := [] }) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (restore_end t claim)
  | cons b bits ih =>
    have first := one (restore_bit b { t with reversed := bits, answers := claim :: t.answers })
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (bits.length + 1)] using follow first (ih { t with random := b :: t.random })

theorem skip_row (coins answers random trace : List Bool) (index : Nat) :
    RunsIn (start (random ++ coins) (trace ++ answers) random.length trace.length (trace.length + index))
      (start coins answers random.length trace.length index) (rowTime random.length trace.length) := by
  let t : Tapes := { coins := coins, answers := answers, index := List.replicate index (), reversed := trace.reverse }
  let a : Tapes := { t with coins := random ++ coins, coinWidth := List.replicate random.length () }
  have read := advance_run trace { a with reversed := [] }
  have endRow := one (row_end a)
  have skip := skipCoins_run random t 0
  have width := width_run t random.length 0
  have reset := reset_run trace.reverse { t with coinWidth := List.replicate random.length () } 0
  simp only [a, t, List.append_nil, List.length_reverse, Nat.add_zero, List.replicate_zero] at read endRow skip width reset
  have total := follow (follow (follow (follow read endRow) skip) width) reset
  have eq : trace.length + 1 + (random.length + 1) + (random.length + 1) + (trace.length + 1) =
      rowTime random.length trace.length := by unfold rowTime; omega
  simpa only [start, List.replicate_add, eq] using total

theorem take_row (coins answers random before : List Bool) (left : Nat) (claim : Bool) :
    RunsIn (start (random ++ coins) (before ++ claim :: answers) random.length (before.length + (left + 1)) before.length)
      (final coins answers random before left claim) (rowTime random.length before.length) := by
  let t : Tapes := { coins := coins, answers := answers, calls := List.replicate left (), history := before }
  let a : Tapes := { t with
    coins := random ++ coins
    coinWidth := List.replicate random.length ()
    answers := claim :: answers, history := [] }
  have read := advance_run before { a with calls := () :: a.calls }
  have endIndex := one (index_end { a with reversed := before.reverse })
  have past := history_run before.reverse a
  have take := take_run random { t with answers := claim :: answers }
  have out := restore_run random.reverse t claim
  simp only [a, t, List.append_nil, List.length_reverse, List.reverse_reverse] at read endIndex past take out
  have total := follow (follow (follow (follow read endIndex) past) take) out
  have eq : before.length + 1 + (before.length + 1) + (random.length + 1) + (random.length + 1) =
      rowTime random.length before.length := by unfold rowTime; omega
  simpa only [start, final, List.replicate_add, List.replicate_succ, eq] using total

end NPOracle.SATRefuteLocateTM
