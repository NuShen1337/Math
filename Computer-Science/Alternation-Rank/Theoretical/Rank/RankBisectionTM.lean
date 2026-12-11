import Theoretical.Rank.RankBisectionTMModel
import Theoretical.Machines.Core.BinaryWord
import Theoretical.Witness.OrderedLayer

namespace NPOracle.RankBisectionTM

open Turing StateTransition

private abbrev RunsIn (answer : List Bool → Bool) (a b : Cfg) (t : Nat) : Prop :=
  Nonempty (EvalsToInTime (step answer) a (some b) t)

private theorem one {answer : List Bool → Bool} {a b : Cfg} (h : step answer a = some b) :
    RunsIn answer a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {answer : List Bool → Bool} {a b c : Cfg} {s t : Nat}
    (ab : RunsIn answer a b s) (bc : RunsIn answer b c t) : RunsIn answer a c (s + t) := by
  obtain ⟨ab⟩ := ab
  obtain ⟨bc⟩ := bc
  exact ⟨Nat.add_comm t s ▸ EvalsToInTime.trans (step answer) s t a b (some c) ab bc⟩

private theorem widen {answer : List Bool → Bool} {a b : Cfg} {s t : Nat}
    (ab : RunsIn answer a b s) (h : s ≤ t) : RunsIn answer a b t := by
  obtain ⟨⟨run, hr⟩⟩ := ab
  exact ⟨⟨run, hr.trans h⟩⟩

private def afterCopy (f : Field) (s : Tapes) : Cfg :=
  match f with
  | .pending => ready (.copy .selected) { s with query := true :: s.query }
  | .selected => ready (.copy .header) s
  | .header => ready .ask s

local macro "bisection_step" : tactic =>
  `(tactic| simp [step, machine, ready, config, instructions, Field.afterCopy, afterCopy, jump,
    put, inputTapes, Function.update, TM2.step, TM2.stepAux] <;> congr <;>
    funext k <;> cases k with | source f => cases f <;> rfl | _ => rfl)

private theorem copy_bit (answer : List Bool → Bool) (f : Field) (s : Tapes) (b : Bool) (tail : List Bool) :
    step answer (ready (.copy f) (put s f (b :: tail))) =
      some (ready (.copy f) (put { s with saved := b :: s.saved, query := b :: s.query } f tail)) := by
  cases f <;> bisection_step

private theorem copy_end (answer : List Bool → Bool) (f : Field) (s : Tapes) :
    step answer (ready (.copy f) (put s f [])) = some (ready (.restore f) (put s f [])) := by
  cases f <;> bisection_step

private theorem copy_run (answer : List Bool → Bool) (f : Field) (word : List Bool) (s : Tapes) :
    RunsIn answer (ready (.copy f) (put s f word))
      (ready (.restore f) (put { s with saved := word.reverse ++ s.saved, query := word.reverse ++ s.query } f []))
      (word.length + 1) := by
  induction word generalizing s with
  | nil => exact one (copy_end answer f s)
  | cons b tail ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (tail.length + 1)] using!
      thenRun (one (copy_bit answer f s b tail)) (ih { s with saved := b :: s.saved, query := b :: s.query })

private theorem restore_bit (answer : List Bool → Bool) (f : Field) (s : Tapes)
    (b : Bool) (tail : List Bool) :
    step answer (ready (.restore f) { s with saved := b :: tail }) =
      some (ready (.restore f) (put { s with saved := tail } f (b :: s.fields f))) := by
  cases f <;> bisection_step

private theorem restore_end (answer : List Bool → Bool) (f : Field) (s : Tapes) :
    step answer (ready (.restore f) { s with saved := [] }) = some (afterCopy f { s with saved := [] }) := by
  cases f <;> bisection_step

private theorem restore_run (answer : List Bool → Bool) (f : Field) (word : List Bool) (s : Tapes) :
    RunsIn answer (ready (.restore f) { s with saved := word })
      (afterCopy f (put { s with saved := [] } f (word.reverse ++ s.fields f))) (word.length + 1) := by
  induction word generalizing s with
  | nil =>
    have he : put { s with saved := [] } f (s.fields f) = { s with saved := [] } := by
      simp [put, Function.update_eq_self]
    rw [List.reverse_nil, List.nil_append, he]
    exact one (restore_end answer f s)
  | cons b tail ih =>
    have a := one (restore_bit answer f s b tail)
    have b' := ih (put s f (b :: s.fields f))
    simpa only [put, Function.update_self, Function.update_idem, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.length_cons, Nat.add_comm 1 (tail.length + 1)] using! thenRun a b'

private theorem copy_preserving (answer : List Bool → Bool) (f : Field) (s : Tapes) (hs : s.saved = []) :
    RunsIn answer (ready (.copy f) s)
      (afterCopy f { s with query := (s.fields f).reverse ++ s.query }) (2 * (s.fields f).length + 2) := by
  have a := copy_run answer f (s.fields f) s
  have he : put s f (s.fields f) = s := by cases s; simp [put, Function.update_eq_self]
  rw [he, hs, List.append_nil] at a
  let base := put { s with query := (s.fields f).reverse ++ s.query } f []
  have b := restore_run answer f (s.fields f).reverse base
  have hb : put { base with saved := [] } f ((s.fields f).reverse.reverse ++ base.fields f) =
      { s with query := (s.fields f).reverse ++ s.query } := by
    cases s
    simp_all [base, put, Function.update_idem, Function.update_eq_self]
  rw [hb, List.length_reverse] at b
  replace b : RunsIn answer
      (ready (.restore f) (put { s with saved := (s.fields f).reverse, query := (s.fields f).reverse ++ s.query } f []))
      _ _ := b
  have hclock : (s.fields f).length + 1 + ((s.fields f).length + 1) =
      2 * (s.fields f).length + 2 := by omega
  exact hclock ▸ thenRun a b

private theorem clear_query (answer : List Bool → Bool) (word : List Bool) (s : Tapes) :
    RunsIn answer (ready .drain { s with query := word })
      (ready .beginRound { s with query := [] }) (word.length + 1) := by
  induction word with
  | nil => exact one (show step answer (ready .drain { s with query := [] }) = _ by bisection_step)
  | cons b word ih =>
    have h : step answer (ready .drain { s with query := b :: word }) =
        some (ready .drain { s with query := word }) := by bisection_step
    simpa only [List.length_cons, Nat.add_comm 1 (word.length + 1)] using! thenRun (one h) ih

private theorem finish_run (answer : List Bool → Bool) (word : List Bool) (s : Tapes) :
    RunsIn answer (ready .finish (put s .selected word))
      (config none (put { s with output := word.reverse ++ s.output } .selected [])) (word.length + 1) := by
  induction word generalizing s with
  | nil =>
    exact one (show step answer (ready .finish (put s .selected [])) = _ by bisection_step)
  | cons b word ih =>
    have h : step answer (ready .finish (put s .selected (b :: word))) =
        some (ready .finish (put { s with output := b :: s.output } .selected word)) := by
      bisection_step
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (word.length + 1)] using! thenRun (one h) (ih { s with output := b :: s.output })

private theorem assemble_round (answer : List Bool → Bool) (header chosen : List Bool) (n : Nat) :
    RunsIn answer (ready (.copy .pending) (inputTapes header chosen n))
      (ready .ask { inputTapes header chosen n with query := trialWord header chosen n })
      (2 * n + 2 + (2 * chosen.length + 2) + (2 * header.length + 2)) := by
  let s := inputTapes header chosen n
  let marker := { s with query := true :: List.replicate n false }
  let bits := { s with query := chosen.reverse ++ marker.query }
  have a : RunsIn answer (ready (.copy .pending) s) (ready (.copy .selected) marker) (2 * n + 2) := by
    simpa [s, marker, afterCopy, inputTapes, List.reverse_replicate] using
      copy_preserving answer .pending s rfl
  have b : RunsIn answer (ready (.copy .selected) marker) (ready (.copy .header) bits)
      (2 * chosen.length + 2) := copy_preserving answer .selected marker rfl
  have c : RunsIn answer (ready (.copy .header) bits)
      (ready .ask { s with query := trialWord header chosen n }) (2 * header.length + 2) := by
    simpa [s, bits, marker, trialWord, afterCopy, inputTapes, List.append_assoc] using
      copy_preserving answer .header bits rfl
  exact thenRun (thenRun a b) c

private theorem run_from (answer : List Bool → Bool) (header chosen : List Bool) (n : Nat) :
    RunsIn answer (ready .beginRound (inputTapes header chosen n))
      (final header (searchBits answer header chosen n)) (timeBound header chosen n) := by
  induction n generalizing chosen with
  | zero =>
    let s := inputTapes header chosen 0
    have h : step answer (ready .beginRound s) = some (ready .finish s) := by
      unfold s
      bisection_step
    have hput : put s .selected chosen = s := by
      simp [put, s, inputTapes]
    have e : config none (put { s with output := chosen.reverse ++ s.output } .selected []) =
        final header chosen.reverse := by
      simp [config, put, s, inputTapes, final, Function.update]
      funext k
      cases k with | source f => cases f <;> rfl | _ => rfl
    have done := finish_run answer chosen s
    rw [hput, e] at done
    exact widen (thenRun (one h) done) (by unfold timeBound; omega)
  | succ n ih =>
    let s := inputTapes header chosen n
    let query := trialWord header chosen n
    let next := answer query :: chosen
    let s' := inputTapes header next n
    have beginStep : step answer (ready .beginRound (inputTapes header chosen (n+1))) =
        some (ready (.copy .pending) s) := by
      unfold s
      simp only [inputTapes, List.replicate_succ]
      bisection_step
    have askStep : step answer (ready .ask { s with query }) = some (ready .drain { s' with query }) := by
      unfold s s' next
      bisection_step
    have drain := clear_query answer query s'
    have tail := ih next
    have total := thenRun (thenRun (thenRun (one beginStep) (assemble_round answer header chosen n))
      (one askStep)) (thenRun drain tail)
    refine widen (show RunsIn answer _ (final header (searchBits answer header chosen (n+1))) _ from total) ?_
    simp only [timeBound, next, List.length_cons, query, trialWord, List.length_append,
      List.length_reverse, List.length_replicate]
    nlinarith

/-- A fixed oracle TM2 carries out every threshold query and returns the
decided bits in a polynomial number of its own steps. Headers are preserved. -/
theorem run_bisection (answer : List Bool → Bool) (header : List Bool) (width : Nat) :
    Nonempty (EvalsToInTime (step answer) (start header width)
      (some (final header (searchBits answer header [] width))) (timeBound header [] width)) ∧
      step answer (final header (searchBits answer header [] width)) = none ∧
      (final header (searchBits answer header [] width)).stk .output = searchBits answer header [] width := by
  exact ⟨run_from answer header [] width, rfl, rfl⟩

theorem searchBits_length (answer : List Bool → Bool) (header chosen : List Bool) (width : Nat) :
    (searchBits answer header chosen width).length = chosen.length + width := by
  induction width generalizing chosen with
  | zero => simp [searchBits]
  | succ width ih =>
    rw [searchBits, ih, List.length_cons]
    omega

open BinaryWord ThresholdEncoding in
private theorem trial_value (chosen : List Bool) (n : Nat) :
    readNat (chosen.reverse ++ true :: List.replicate n false) =
      littleValue chosen * 2 ^ (n + 1) + 2 ^ n := by
  have zeros : littleValue (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, littleValue, ih]
  have one : littleValue (List.replicate n false ++ [true]) = 2 ^ n := by
    simp [little_append, zeros, littleValue]
  rw [readNat_little, List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.reverse_reverse, little_append, one]
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  ring

open BinaryWord ThresholdEncoding in
private theorem searchBits_eval_from (answer : List Bool → Bool) (numeric : Nat → Bool)
    (header chosen : List Bool) (n : Nat)
    (h : ∀ bits, answer (header ++ bits) = numeric (readNat bits)) :
    readNat (searchBits answer header chosen n) =
      (OracleDiagonal.rankSearch (littleValue chosen * 2 ^ n) n).eval numeric := by
  induction n generalizing chosen with
  | zero => simp [searchBits, OracleDiagonal.rankSearch, OracleDecision.eval, readNat_little]
  | succ n ih =>
    let low := littleValue chosen * 2 ^ (n + 1)
    let cut := low + 2 ^ n
    have hanswer : answer (trialWord header chosen n) = numeric cut := by
      unfold trialWord
      rw [List.append_assoc, h, trial_value]
    rw [searchBits, ih, hanswer]
    have hlow (b : Bool) : littleValue (b :: chosen) * 2 ^ n = if b then cut else low := by
      cases b <;> simp [low, cut, littleValue, pow_succ] <;> ring
    rw [hlow]
    rfl

/-- The machine computes the same value as the ordered threshold tree for
any replies that depend only on the numeric value of the query suffix. -/
theorem searchBits_eval (answer : List Bool → Bool) (numeric : Nat → Bool) (header : List Bool) (n : Nat)
    (h : ∀ bits, answer (header ++ bits) = numeric (ThresholdEncoding.readNat bits)) :
    ThresholdEncoding.readNat (searchBits answer header [] n) =
      (OracleDiagonal.rankSearch 0 n).eval numeric := by
  simpa [BinaryWord.littleValue] using searchBits_eval_from answer numeric header [] n h

end NPOracle.RankBisectionTM
