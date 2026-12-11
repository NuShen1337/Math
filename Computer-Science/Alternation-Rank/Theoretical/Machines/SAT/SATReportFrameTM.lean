import Theoretical.Machines.SAT.SATReportFrameTMModel

namespace NPOracle.SATReportFrameTM

open Turing StateTransition SATQueryCertificate ThresholdEncoding

abbrev RunsIn (a b : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime machine.step a (some b) n)

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (g : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨first⟩ := h
  obtain ⟨next⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) first next⟩

local macro "report_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, config, ready, jump, stop,
      marker, Function.update] <;> congr 2 <;> funext k <;> cases k <;> rfl)

private theorem replicate_push {α : Type} (a : α) (n : Nat) (tail : List α) :
    List.replicate n a ++ a :: tail = List.replicate (n + 1) a ++ tail := by
  rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']

private theorem readTrace_bit (b : Bool) (t : Tapes) :
    machine.step (ready .readTrace { t with answers := b :: t.answers, calls := () :: t.calls }) =
      some (ready .readTrace { t with reversed := b :: t.reversed }) := by report_step

private theorem readTrace_end (t : Tapes) :
    machine.step (ready .readTrace { t with calls := [] }) =
      some (ready .writeTrace { t with calls := [] }) := by report_step

private theorem readTrace_run (bits : List Bool) (t : Tapes) :
    RunsIn (ready .readTrace { t with answers := bits ++ t.answers, calls := List.replicate bits.length () })
      (ready .writeTrace { t with reversed := bits.reverse ++ t.reversed, calls := [] }) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (readTrace_end t)
  | cons b bits ih =>
    have first := one (readTrace_bit b { t with answers := bits ++ t.answers, calls := List.replicate bits.length () })
    simpa only [List.cons_append, List.length_cons, List.replicate_succ, List.reverse_cons, List.append_assoc,
      List.nil_append, Nat.add_comm 1 (bits.length + 1)] using follow first (ih { t with reversed := b :: t.reversed })

private theorem writeTrace_bit (b : Bool) (t : Tapes) :
    machine.step (ready .writeTrace { t with reversed := b :: t.reversed }) =
      some (ready .writeTrace { t with
        code := b :: t.code
        calls := () :: t.calls }) := by report_step

private theorem writeTrace_end (t : Tapes) :
    machine.step (ready .writeTrace { t with reversed := [] }) =
      some (ready .readCoins { t with reversed := [] }) := by report_step

private theorem writeTrace_run (bits : List Bool) (t : Tapes) :
    RunsIn (ready .writeTrace { t with reversed := bits })
      (ready .readCoins { t with
        reversed := []
        code := bits.reverse ++ t.code
        calls := List.replicate bits.length () ++ t.calls }) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (writeTrace_end t)
  | cons b bits ih =>
    have first := one (writeTrace_bit b { t with reversed := bits })
    have rest := ih { t with
      code := b :: t.code
      calls := () :: t.calls }
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      replicate_push, Nat.add_comm 1 (bits.length + 1)] using follow first rest

private theorem readCoins_bit (b : Bool) (t : Tapes) :
    machine.step (ready .readCoins { t with coins := b :: t.coins, coinWidth := () :: t.coinWidth }) =
      some (ready .readCoins { t with reversed := b :: t.reversed }) := by report_step

private theorem readCoins_end (t : Tapes) :
    machine.step (ready .readCoins { t with coinWidth := [] }) =
      some (ready .writeCoins { t with coinWidth := [] }) := by report_step

private theorem readCoins_run (bits : List Bool) (t : Tapes) :
    RunsIn (ready .readCoins { t with coins := bits ++ t.coins, coinWidth := List.replicate bits.length () })
      (ready .writeCoins { t with reversed := bits.reverse ++ t.reversed, coinWidth := [] }) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (readCoins_end t)
  | cons b bits ih =>
    have first := one (readCoins_bit b { t with coins := bits ++ t.coins, coinWidth := List.replicate bits.length () })
    simpa only [List.cons_append, List.length_cons, List.replicate_succ, List.reverse_cons, List.append_assoc,
      List.nil_append, Nat.add_comm 1 (bits.length + 1)] using follow first (ih { t with reversed := b :: t.reversed })

private theorem writeCoins_bit (b : Bool) (t : Tapes) :
    machine.step (ready .writeCoins { t with reversed := b :: t.reversed }) =
      some (ready .writeCoins { t with
        code := b :: t.code
        coinWidth := () :: t.coinWidth
        outerWidth := () :: t.outerWidth }) := by report_step

private theorem writeCoins_end (t : Tapes) :
    machine.step (ready .writeCoins { t with reversed := [] }) =
      some (ready .readWord { t with reversed := [] }) := by report_step

private theorem writeCoins_run (bits : List Bool) (t : Tapes) :
    RunsIn (ready .writeCoins { t with reversed := bits })
      (ready .readWord { t with
        reversed := []
        code := bits.reverse ++ t.code
        coinWidth := List.replicate bits.length () ++ t.coinWidth
        outerWidth := (List.replicate bits.length () ++ t.outerWidth) }) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (writeCoins_end t)
  | cons b bits ih =>
    have first := one (writeCoins_bit b { t with reversed := bits })
    have rest := ih { t with
      code := b :: t.code
      coinWidth := () :: t.coinWidth
      outerWidth := () :: t.outerWidth }
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      replicate_push, Nat.add_comm 1 (bits.length + 1)] using follow first rest

private theorem readWord_bit (b : Bool) (t : Tapes) :
    machine.step (ready .readWord { t with word := b :: t.word }) =
      some (ready .readWord { t with reversed := b :: t.reversed }) := by report_step

private theorem readWord_end (t : Tapes) :
    machine.step (ready .readWord { t with word := [] }) =
      some (ready .writeWord { t with word := [] }) := by report_step

private theorem readWord_run (bits : List Bool) (t : Tapes) :
    RunsIn (ready .readWord { t with word := bits })
      (ready .writeWord { t with reversed := bits.reverse ++ t.reversed, word := [] }) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (readWord_end t)
  | cons b bits ih =>
    have first := one (readWord_bit b { t with word := bits })
    simpa only [List.cons_append, List.length_cons, List.reverse_cons, List.append_assoc,
      List.nil_append, Nat.add_comm 1 (bits.length + 1)] using follow first (ih { t with reversed := b :: t.reversed })

private theorem writeWord_bit (b : Bool) (t : Tapes) :
    machine.step (ready .writeWord { t with reversed := b :: t.reversed }) =
      some (ready .writeWord { t with
        code := b :: t.code
        innerWidth := () :: t.innerWidth
        outerWidth := () :: t.outerWidth
        word := b :: t.word }) := by report_step

private theorem writeWord_end (t : Tapes) :
    machine.step (ready .writeWord { t with reversed := [] }) =
      some (ready .inner { t with reversed := [], code := false :: t.code, outerWidth := () :: t.outerWidth }) := by report_step

private theorem writeWord_run (bits : List Bool) (t : Tapes) :
    RunsIn (ready .writeWord { t with reversed := bits })
      (ready .inner { t with
        reversed := []
        code := false :: (bits.reverse ++ t.code)
        innerWidth := List.replicate bits.length () ++ t.innerWidth
        outerWidth := () :: (List.replicate bits.length () ++ t.outerWidth)
        word := bits.reverse ++ t.word }) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (writeWord_end t)
  | cons b bits ih =>
    have first := one (writeWord_bit b { t with reversed := bits })
    have rest := ih { t with
      code := b :: t.code
      innerWidth := () :: t.innerWidth
      outerWidth := () :: t.outerWidth
      word := b :: t.word }
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      replicate_push, Nat.add_comm 1 (bits.length + 1)] using follow first rest

private theorem inner_bit (t : Tapes) :
    machine.step (ready .inner { t with innerWidth := () :: t.innerWidth }) =
      some (ready .inner { t with code := true :: t.code, outerWidth := () :: t.outerWidth }) := by report_step

private theorem inner_end (t : Tapes) :
    machine.step (ready .inner { t with innerWidth := [] }) =
      some (ready .outer { t with innerWidth := [], code := false :: t.code }) := by report_step

private theorem inner_run (n : Nat) (t : Tapes) :
    RunsIn (ready .inner { t with innerWidth := List.replicate n () })
      (ready .outer { t with
        innerWidth := []
        code := false :: (List.replicate n true ++ t.code)
        outerWidth := List.replicate n () ++ t.outerWidth }) (n + 1) := by
  induction n generalizing t with
  | zero => exact one (inner_end t)
  | succ n ih =>
    have first := one (inner_bit { t with innerWidth := List.replicate n () })
    have rest := ih { t with code := true :: t.code, outerWidth := () :: t.outerWidth }
    rw [replicate_push, replicate_push] at rest
    simpa only [Nat.add_comm 1 (n + 1), List.replicate_succ] using follow first rest

private theorem outer_bit (t : Tapes) :
    machine.step (ready .outer { t with outerWidth := () :: t.outerWidth }) =
      some (ready .outer { t with code := true :: t.code }) := by report_step

private theorem outer_end (t : Tapes) :
    machine.step (ready .outer { t with outerWidth := [] }) =
      some (config none { t with outerWidth := [] }) := by report_step

private theorem outer_run (n : Nat) (t : Tapes) :
    RunsIn (ready .outer { t with outerWidth := List.replicate n () })
      (config none { t with outerWidth := [], code := List.replicate n true ++ t.code }) (n + 1) := by
  induction n generalizing t with
  | zero => exact one (outer_end t)
  | succ n ih =>
    have first := one (outer_bit { t with outerWidth := List.replicate n () })
    have rest := ih { t with code := true :: t.code }
    rw [replicate_push] at rest
    simpa only [Nat.add_comm 1 (n + 1), List.replicate_succ] using follow first rest

/-- Consume one coin block and one answer block, writing the actual
nested input frame for the timed output computation. -/
theorem run_frame (word coins answers random trace : List Bool) :
    RunsIn (start word (random ++ coins) (trace ++ answers) random.length trace.length)
      (final word coins answers (frame (frame word random) trace) random.length trace.length)
      (timeBound word.length random.length trace.length) := by
  let a := stream word (random ++ coins) answers random.length 0
  let b : Tapes := { stream word coins answers 0 trace.length with code := trace }
  let c : Tapes := { stream [] coins answers random.length trace.length with
    code := random ++ trace
    outerWidth := List.replicate random.length () }
  let d : Tapes := { stream word coins answers random.length trace.length with
    code := false :: (word ++ (random ++ trace))
    outerWidth := () :: (List.replicate word.length () ++ List.replicate random.length ()) }
  let e : Tapes := { stream word coins answers random.length trace.length with
    code := false :: (frame word random ++ trace) }
  have t1 := readTrace_run trace a
  have t2 := writeTrace_run trace.reverse a
  have c1 := readCoins_run random b
  have c2 := writeCoins_run random.reverse b
  have w1 := readWord_run word c
  have w2 := writeWord_run word.reverse c
  have h1 := inner_run word.length d
  have h2 := outer_run (frame word random).length e
  simp only [a,b,c,stream,List.length_reverse,List.reverse_reverse,List.append_nil,List.replicate_zero] at t1 t2 c1 c2 w1 w2
  have front := follow (follow (follow (follow (follow t1 t2) c1) c2) w1) w2
  have fields := follow front h1
  have len : (frame word random).length = word.length + ((word.length + random.length) + 1) := by
    simp [frame, unary]
  have widths : List.replicate (frame word random).length () =
      List.replicate word.length () ++ () :: (List.replicate word.length () ++ List.replicate random.length ()) := by
    rw [len, List.replicate_add, List.replicate_succ, List.replicate_add]
  rw [widths] at h2
  simp only [e,d,stream,frame,unary,List.append_assoc,List.cons_append,List.nil_append] at fields h2
  have full := follow fields h2
  have clock : (trace.length + 1) + (trace.length + 1) + (random.length + 1) + (random.length + 1) +
      (word.length + 1) + (word.length + 1) + (word.length + 1) + ((frame word random).length + 1) =
       timeBound word.length random.length trace.length := by unfold timeBound; omega
  simp only [frame,unary,List.append_assoc,List.cons_append,List.nil_append] at clock
  simpa only [start,final,stream,frame,unary,List.append_assoc,List.cons_append,List.nil_append,clock] using full

end NPOracle.SATReportFrameTM
