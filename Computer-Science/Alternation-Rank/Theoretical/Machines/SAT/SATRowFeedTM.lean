import Theoretical.Machines.SAT.SATRowFeedTMModel

namespace NPOracle.SATRowFeedTM

open Turing StateTransition

abbrev RunsIn (a b : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime machine.step a (some b) n)

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (g : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) first next⟩

local macro "feed_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, config, ready, jump, finish,
      Function.update] <;> congr 2 <;> funext k <;> cases k <;> rfl)

private theorem begin_step (t : Tapes) : machine.step (ready .next { t with copies := () :: t.copies }) =
    some (ready .loadCoins t) := by feed_step

theorem empty_step (coins calls : Nat) : machine.step (start [] [] 0 coins calls) =
    some (config none (some false) (stream [] [] 0 coins calls)) := by
  unfold start stream
  feed_step

private theorem loadCoins_bit (b : Bool) (t : Tapes) :
    machine.step (ready .loadCoins { t with coins := b :: t.coins, coinWidth := () :: t.coinWidth }) =
      some (ready .loadCoins { t with scratch := b :: t.scratch }) := by feed_step

private theorem loadCoins_end (t : Tapes) :
    machine.step (ready .loadCoins { t with coinWidth := [] }) =
      some (ready .restoreCoins { t with coinWidth := [] }) := by feed_step

private theorem loadCoins_run (bits : List Bool) (t : Tapes) :
    RunsIn (ready .loadCoins { t with coins := bits ++ t.coins, coinWidth := List.replicate bits.length () })
      (ready .restoreCoins { t with scratch := bits.reverse ++ t.scratch, coinWidth := [] }) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (loadCoins_end t)
  | cons b bits ih =>
    have first := one (loadCoins_bit b { t with coins := bits ++ t.coins, coinWidth := List.replicate bits.length () })
    simpa only [List.cons_append, List.length_cons, List.replicate_succ, List.reverse_cons, List.append_assoc,
      List.nil_append, Nat.add_comm 1 (bits.length + 1)] using follow first (ih { t with scratch := b :: t.scratch })

private theorem restoreCoins_bit (b : Bool) (t : Tapes) :
    machine.step (ready .restoreCoins { t with scratch := b :: t.scratch }) =
      some (ready .restoreCoins { t with random := b :: t.random }) := by feed_step

private theorem restoreCoins_end (t : Tapes) :
    machine.step (ready .restoreCoins { t with scratch := [] }) =
      some (ready .loadTrace { t with scratch := [] }) := by feed_step

private theorem restoreCoins_run (bits : List Bool) (t : Tapes) :
    RunsIn (ready .restoreCoins { t with scratch := bits })
      (ready .loadTrace { t with random := bits.reverse ++ t.random, scratch := [] }) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (restoreCoins_end t)
  | cons b bits ih =>
    have first := one (restoreCoins_bit b { t with scratch := bits })
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (bits.length + 1)] using follow first (ih { t with random := b :: t.random })

private theorem clearCoins_bit (b : Bool) (t : Tapes) :
    machine.step (ready .clearCoins { t with random := b :: t.random }) =
      some (ready .clearCoins { t with coinWidth := () :: t.coinWidth }) := by feed_step

private theorem clearCoins_end (t : Tapes) :
    machine.step (ready .clearCoins { t with random := [] }) =
      some (ready .clearPast { t with random := [] }) := by feed_step

private theorem clearCoins_run (bits : List Bool) (t : Tapes) (n : Nat) :
    RunsIn (ready .clearCoins { t with random := bits, coinWidth := List.replicate n () })
      (ready .clearPast { t with random := [], coinWidth := List.replicate (bits.length + n) () }) (bits.length + 1) := by
  induction bits generalizing n with
  | nil => simpa only [List.length_nil, Nat.zero_add] using one (clearCoins_end { t with coinWidth := List.replicate n () })
  | cons b bits ih =>
    have first := one (clearCoins_bit b { t with random := bits, coinWidth := List.replicate n () })
    have eq : bits.length + (n + 1) = bits.length + 1 + n := by omega
    simpa only [List.length_cons, List.replicate_succ, eq, Nat.add_comm 1 (bits.length + 1)] using
      follow first (ih (n + 1))

private theorem loadTrace_bit (b : Bool) (t : Tapes) :
    machine.step (ready .loadTrace { t with answers := b :: t.answers, answerWidth := () :: t.answerWidth }) =
      some (ready .loadTrace { t with scratch := b :: t.scratch }) := by feed_step

private theorem loadTrace_end (t : Tapes) :
    machine.step (ready .loadTrace { t with answerWidth := [] }) =
      some (ready .restoreTrace { t with answerWidth := [] }) := by feed_step

private theorem loadTrace_run (bits : List Bool) (t : Tapes) :
    RunsIn (ready .loadTrace { t with answers := bits ++ t.answers, answerWidth := List.replicate bits.length () })
      (ready .restoreTrace { t with scratch := bits.reverse ++ t.scratch, answerWidth := [] }) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (loadTrace_end t)
  | cons b bits ih =>
    have first := one (loadTrace_bit b { t with answers := bits ++ t.answers, answerWidth := List.replicate bits.length () })
    simpa only [List.cons_append, List.length_cons, List.replicate_succ, List.reverse_cons, List.append_assoc,
      List.nil_append, Nat.add_comm 1 (bits.length + 1)] using follow first (ih { t with scratch := b :: t.scratch })

private theorem restoreTrace_bit (b : Bool) (t : Tapes) :
    machine.step (ready .restoreTrace { t with scratch := b :: t.scratch }) =
      some (ready .restoreTrace { t with trace := b :: t.trace }) := by feed_step

private theorem restoreTrace_end (t : Tapes) :
    machine.step (ready .restoreTrace { t with scratch := [] }) =
      some (config none (some true) { t with scratch := [] }) := by feed_step

private theorem restoreTrace_run (bits : List Bool) (t : Tapes) :
    RunsIn (ready .restoreTrace { t with scratch := bits })
      (config none (some true) { t with trace := bits.reverse ++ t.trace, scratch := [] }) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (restoreTrace_end t)
  | cons b bits ih =>
    have first := one (restoreTrace_bit b { t with scratch := bits })
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (bits.length + 1)] using follow first (ih { t with trace := b :: t.trace })

private theorem clearPast_bit (b : Bool) (t : Tapes) :
    machine.step (ready .clearPast { t with past := b :: t.past }) =
      some (ready .clearPast { t with answerWidth := () :: t.answerWidth }) := by feed_step

private theorem clearPast_end (t : Tapes) :
    machine.step (ready .clearPast { t with past := [] }) =
      some (ready .next { t with past := [] }) := by feed_step

private theorem clearPast_run (bits : List Bool) (t : Tapes) (n : Nat) :
    RunsIn (ready .clearPast { t with past := bits, answerWidth := List.replicate n () })
      (ready .next { t with past := [], answerWidth := List.replicate (bits.length + n) () }) (bits.length + 1) := by
  induction bits generalizing n with
  | nil => simpa only [List.length_nil, Nat.zero_add] using one (clearPast_end { t with answerWidth := List.replicate n () })
  | cons b bits ih =>
    have first := one (clearPast_bit b { t with past := bits, answerWidth := List.replicate n () })
    have eq : bits.length + (n + 1) = bits.length + 1 + n := by omega
    simpa only [List.length_cons, List.replicate_succ, eq, Nat.add_comm 1 (bits.length + 1)] using
      follow first (ih (n + 1))

theorem load_row (coins answers random trace : List Bool) (count : Nat) :
    RunsIn (start (random ++ coins) (trace ++ answers) (count + 1) random.length trace.length)
      (loaded coins answers random trace count) (loadTime random.length trace.length) := by
  let a := stream coins (trace ++ answers) count 0 trace.length
  let b : Tapes := { coins := coins, answers := answers, copies := List.replicate count (), random := random }
  have beginRow := one (begin_step (stream (random ++ coins) (trace ++ answers) count random.length trace.length))
  have c := loadCoins_run random a
  have d := restoreCoins_run random.reverse a
  have e := loadTrace_run trace b
  have f := restoreTrace_run trace.reverse b
  simp only [a, b, stream, List.replicate_zero, List.append_nil, List.reverse_reverse, List.length_reverse] at c d e f
  have clock : 1 + (random.length + 1) + (random.length + 1) + (trace.length + 1) + (trace.length + 1) =
      loadTime random.length trace.length := by unfold loadTime; omega
  simpa only [start, stream, loaded, List.replicate_succ, clock] using follow (follow (follow (follow beginRow c) d) e) f

theorem clear_row (coins answers random trace : List Bool) (count : Nat) :
    RunsIn (cleanup coins answers random trace count) (start coins answers count random.length trace.length)
      (clearTime random.length trace.length) := by
  let a : Tapes := { coins := coins, answers := answers, copies := List.replicate count (), past := trace.reverse }
  have c := clearCoins_run random a 0
  have d := clearPast_run trace.reverse { a with coinWidth := List.replicate random.length () } 0
  simp only [a, List.length_reverse, Nat.add_zero, List.replicate_zero] at c d
  have clock : random.length + 1 + (trace.length + 1) = clearTime random.length trace.length := by unfold clearTime; omega
  simpa only [start, stream, cleanup, clock] using follow c d

end NPOracle.SATRowFeedTM
