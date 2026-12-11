import Theoretical.Machines.Circuits.FormulaSpliceTMModel

namespace NPOracle.FormulaSpliceTM

open Turing StateTransition

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (x y : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step x (some y) n)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {x y z : Cfg} {p q : Nat} (a : RunsIn x y p) (b : RunsIn y z q) :
    RunsIn x z (p + q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q x y (some z) a b⟩

private theorem widen {x y : Cfg} {p q : Nat} (a : RunsIn x y p) (h : p ≤ q) : RunsIn x y q := by
  obtain ⟨a⟩ := a
  exact ⟨⟨a.toEvalsTo, a.steps_le_m.trans h⟩⟩

private def field (s : Tapes) (f : Field) (xs : List Bool) : Tapes :=
  { s with argument := Function.update s.argument f xs }

private def emitted (s : Tapes) (xs : List Bool) : Tapes :=
  { s with reversed := xs.reverse ++ s.reversed }

local macro "splice_step" : tactic =>
  `(tactic| simp [step, ready, config, instructions, jump, readBit, savedBit, literalPiece, isCopy,
    field, emitted, TM2.step, TM2.stepAux, Function.update] <;> funext k <;>
    cases k with | argument f => cases f <;> rfl | _ => rfl)

private theorem read_literal (s : Tapes) (b : Bool) (pattern : List Piece) :
    step (ready .read { s with pattern := .literal b :: pattern }) =
      some (ready .read { s with pattern, reversed := b :: s.reversed }) := by splice_step

private theorem read_copy (s : Tapes) (f : Field) (pattern : List Piece) :
    step (ready .read { s with pattern := .copy f :: pattern }) =
      some (ready (.field f) { s with pattern }) := by cases f <;> splice_step

private theorem read_end (s : Tapes) :
    step (ready .read { s with pattern := [] }) = some (ready .finish { s with pattern := [] }) := by
  splice_step

private theorem copy_bit (s : Tapes) (f : Field) (b : Bool) (xs : List Bool) :
    step (ready (.field f) (field s f (b :: xs))) =
      some (ready (.field f) (field { s with saved := b :: s.saved, reversed := b :: s.reversed } f xs)) := by
  cases f <;> splice_step

private theorem copy_end (s : Tapes) (f : Field) :
    step (ready (.field f) (field s f [])) = some (ready (.restore f) (field s f [])) := by
  cases f <;> splice_step

private theorem copy_run (s : Tapes) (f : Field) (xs : List Bool) :
    RunsIn (ready (.field f) (field s f xs))
      (ready (.restore f) (field (emitted { s with saved := xs.reverse ++ s.saved } xs) f [])) (xs.length + 1) := by
  induction xs generalizing s with
  | nil => exact one (copy_end s f)
  | cons x xs ih =>
    have h := thenRun (one (copy_bit s f x xs)) (ih { s with saved := x :: s.saved, reversed := x :: s.reversed })
    simpa only [List.length_cons, emitted, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (xs.length + 1)] using h

private theorem restore_bit (s : Tapes) (f : Field) (b : Bool) (xs : List Bool) :
    step (ready (.restore f) { s with saved := b :: xs }) =
      some (ready (.restore f) (field { s with saved := xs } f (b :: s.argument f))) := by
  cases f <;> splice_step

private theorem restore_end (s : Tapes) (f : Field) :
    step (ready (.restore f) { s with saved := [] }) = some (ready .read { s with saved := [] }) := by
  splice_step

private theorem restore_run (s : Tapes) (f : Field) (xs : List Bool) :
    RunsIn (ready (.restore f) { s with saved := xs })
      (ready .read (field { s with saved := [] } f (xs.reverse ++ s.argument f))) (xs.length + 1) := by
  induction xs generalizing s with
  | nil => simpa [field] using one (restore_end s f)
  | cons x xs ih =>
    have h := thenRun (one (restore_bit s f x xs)) (ih (field s f (x :: s.argument f)))
    simpa only [field, Function.update_self, Function.update_idem, List.length_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append, Nat.add_comm 1 (xs.length + 1)] using h

private theorem field_run (s : Tapes) (f : Field) (hs : s.saved = []) :
    RunsIn (ready (.field f) s) (ready .read (emitted s (s.argument f))) (2 * ((s.argument f).length + 1)) := by
  have a := copy_run s f (s.argument f)
  have b := restore_run (field (emitted s (s.argument f)) f []) f (s.argument f).reverse
  simp only [field, emitted, hs, Function.update_eq_self, Function.update_self, Function.update_idem,
    List.reverse_reverse, List.append_nil, List.length_reverse] at a b
  cases s
  simp_all only
  rw [two_mul]
  exact thenRun a b

private theorem pattern_run (args : Field → List Bool) (pattern : List Piece) (rev out : List Bool) :
    RunsIn (ready .read { pattern, argument := args, reversed := rev, output := out })
      (ready .finish { argument := args, reversed := (expand args pattern).reverse ++ rev, output := out })
      (3 * pattern.length + 2 * (expand args pattern).length + 1) := by
  induction pattern generalizing rev with
  | nil =>
    exact one (read_end { argument := args, reversed := rev, output := out })
  | cons p pattern ih =>
    let s : Tapes := { argument := args, reversed := rev, output := out }
    cases p with
    | literal b =>
      have h := thenRun (one (read_literal s b pattern)) (ih (b :: rev))
      have bound : 1 + (3 * pattern.length + 2 * (expand args pattern).length + 1) ≤
          3 * (pattern.length + 1) + 2 * ((expand args pattern).length + 1) + 1 := by omega
      have run := widen h bound
      simpa only [s, expand, Piece.expand, List.flatMap_cons, List.singleton_append, List.reverse_cons,
        List.append_assoc, List.length_cons] using run
    | copy f =>
      have a := one (read_copy s f pattern)
      have b := field_run { s with pattern } f rfl
      have c := ih ((args f).reverse ++ rev)
      have run := thenRun a (thenRun b c)
      have clock : 1 + (2 * ((args f).length + 1) + (3 * pattern.length + 2 * (expand args pattern).length + 1)) =
          3 * (pattern.length + 1) + 2 * ((args f).length + (expand args pattern).length) + 1 := by omega
      rw [clock] at run
      simpa only [s, expand, Piece.expand, List.flatMap_cons, List.reverse_append,
        List.append_assoc, List.length_cons, List.length_append] using run

private theorem finish_bit (s : Tapes) (b : Bool) (xs out : List Bool) :
    step (ready .finish { s with reversed := b :: xs, output := out }) =
      some (ready .finish { s with reversed := xs, output := b :: out }) := by splice_step

private theorem finish_end (s : Tapes) :
    step (ready .finish { s with reversed := [] }) = some (config none { s with reversed := [] }) := by splice_step

private theorem finish_run (s : Tapes) (xs out : List Bool) :
    RunsIn (ready .finish { s with reversed := xs, output := out })
      (config none { s with reversed := [], output := xs.reverse ++ out }) (xs.length + 1) := by
  induction xs generalizing out with
  | nil => exact one (finish_end { s with output := out })
  | cons b xs ih =>
    have h := thenRun (one (finish_bit s b xs out)) (ih (b :: out))
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (xs.length + 1)] using h

/-- Repeated substitutions consume no argument tape. The clock charges the
pattern and the number of output bits actually written. -/
theorem run_splice (args : Field → List Bool) (pattern : List Piece) :
    Nonempty (EvalsToInTime machine.step (start args pattern) (some (final args pattern))
      (timeBound args pattern)) ∧ machine.step (final args pattern) = none := by
  have a := pattern_run args pattern [] []
  have b := finish_run { argument := args } (expand args pattern).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at a b
  exact ⟨widen (thenRun a b) (by unfold timeBound; omega), rfl⟩

end NPOracle.FormulaSpliceTM
