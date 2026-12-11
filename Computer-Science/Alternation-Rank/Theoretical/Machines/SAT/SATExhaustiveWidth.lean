import Theoretical.Machines.SAT.SATExhaustiveTMModel
import Theoretical.Rank.EncodingConsumption

namespace NPOracle.SATExhaustiveTM

open Turing StateTransition ThresholdEncoding

noncomputable section

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (a b : Cfg) (k : Nat) : Prop := Nonempty (EvalsToInTime step a (some b) k)

private theorem one {a b : Cfg} (h : step a = some b) : RunsIn a b 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩
private theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (g : RunsIn b c n) :
    RunsIn a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step m n a b (some c) h g⟩
private theorem widen {a b : Cfg} {m n : Nat} (h : RunsIn a b m) (le : m ≤ n) :
    RunsIn a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

private def widthTapes (word bits scratch : List Bool) : Tapes
  | .widthScratch => scratch
  | k => saved word bits k
private def widthCfg (l : Label) (word bits scratch : List Bool) : Cfg :=
  ⟨some l,.control none,widthTapes word bits scratch⟩

local macro "width_step" : tactic =>
  `(tactic| simp [step,TM2.step,TM2.stepAux,instructions,widthCfg,widthTapes,saved,
    ready,jump,finish,done,readBit,Function.update] <;> congr <;> funext k <;>
    cases k <;> first | rfl | (rename_i j; cases j <;> rfl))

private theorem initial (word : List Bool) : initList machine word = widthCfg .width word [] [] := by
  unfold initList widthCfg
  congr 1
  funext k
  cases k with
  | archive b => cases b <;> rfl
  | _ => rfl

private theorem width_bit (word bits scratch : List Bool) :
    step (widthCfg .width (true::word) bits scratch) = some (widthCfg .width word (false::bits) (true::scratch)) := by
  width_step

private theorem width_end (word bits scratch : List Bool) :
    step (widthCfg .width (false::word) bits scratch) = some (widthCfg .restore word bits (false::scratch)) := by
  width_step

private theorem width_empty (bits scratch : List Bool) :
    step (widthCfg .width [] bits scratch) = some (done false (widthTapes [] bits scratch)) := by width_step

private theorem restore_bit (b : Bool) (word bits scratch : List Bool) :
    step (widthCfg .restore word bits (b::scratch)) = some (widthCfg .restore (b::word) bits scratch) := by
  cases b <;> width_step

private theorem restore_end (word bits : List Bool) :
    step (widthCfg .restore word bits []) = some (ready word bits) := by width_step

private theorem replicate_cons {A : Type} (n : Nat) (x : A) (tail : List A) :
    List.replicate n x ++ x :: tail = x :: (List.replicate n x ++ tail) := by
  rw [← show [x] ++ tail = x :: tail from rfl, ← List.append_assoc, ← List.replicate_succ',
    List.replicate_succ, List.cons_append]

private theorem copy_width (n : Nat) (body bits scratch : List Bool) :
    RunsIn (widthCfg .width (unary n ++ body) bits scratch)
      (widthCfg .restore body (List.replicate n false ++ bits) ((unary n).reverse ++ scratch)) (n+1) := by
  induction n generalizing bits scratch with
  | zero => exact one (width_end body bits scratch)
  | succ n ih =>
    have rest := ih (false::bits) (true::scratch)
    have first := one (width_bit (unary n ++ body) bits scratch)
    have u : unary (n+1) = true :: unary n := by simp [unary,List.replicate_succ]
    simpa only [u,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      List.replicate_succ,List.cons_append,replicate_cons,Nat.add_comm 1 (n+1)] using follow first rest

private theorem restore_run (scratch word bits : List Bool) :
    RunsIn (widthCfg .restore word bits scratch) (ready (scratch.reverse ++ word) bits) (scratch.length+1) := by
  induction scratch generalizing word with
  | nil => exact one (restore_end word bits)
  | cons b scratch ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm 1 (scratch.length+1)]
      using follow (one (restore_bit b word bits scratch)) (ih (b::word))

/-- Read the unary variable count, keep a copy of the raw query, and
initialize one zero bit per variable. The next state starts enumeration. -/
theorem run_width {word body : List Bool} {n : Nat} (parsed : readUnary word = some (n,body)) :
    Nonempty (EvalsToInTime machine.step (initList machine word)
      (some (ready word (List.replicate n false))) (2*word.length+3)) := by
  rw [initial,readUnary_prefix parsed]
  have count := copy_width n body [] []
  simp only [List.append_nil] at count
  have restore := restore_run (unary n).reverse body (List.replicate n false)
  rw [List.reverse_reverse,List.length_reverse,unary_length] at restore
  exact widen (follow count restore) (by rw [List.length_append,unary_length]; omega)

private theorem run_missing (word bits scratch : List Bool) (bad : readUnary word = none) :
    ∃ c, RunsIn (widthCfg .width word bits scratch) c (word.length+1) ∧ c.l = none ∧ c.stk .answer = [false] := by
  induction word generalizing bits scratch with
  | nil =>
    have run := one (width_empty bits scratch)
    exact ⟨_,run,rfl,by simp [done]⟩
  | cons b word ih =>
    cases b with
    | false => cases bad
    | true =>
      have missing : readUnary word = none := by
        cases h : readUnary word with
        | none => rfl
        | some p => simp [readUnary,h] at bad
      obtain ⟨c,rest,halt,result⟩ := ih (false::bits) (true::scratch) missing
      have run := follow (one (width_bit word bits scratch)) rest
      exact ⟨c,by simpa only [List.length_cons,Nat.add_comm 1 (word.length+1)] using run,halt,result⟩

/-- A query whose width field has no terminating zero is rejected during
the first pass, before any verifier invocation. -/
theorem run_missing_width (word : List Bool) (bad : readUnary word = none) :
    ∃ c : Cfg, Nonempty (EvalsToInTime machine.step (initList machine word) (some c) (word.length+1)) ∧
      c.l = none ∧ c.stk .answer = [false] := by
  rw [initial]
  exact run_missing word [] [] bad

end

end NPOracle.SATExhaustiveTM
