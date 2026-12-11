import Theoretical.Machines.Core.ProgramShapeFieldsTMModel
import Theoretical.Machines.SAT.SATProgramWitness
import Mathlib.Tactic.Linarith

namespace NPOracle.ProgramShapeFieldsTM

open Turing StateTransition ThresholdEncoding SATQueryCertificate.ProgramRank

private abbrev step := TM2.step instructions
private abbrev Runs (a b : Cfg) (n : Nat) := Nonempty (EvalsToInTime step a (some b) n)

private theorem one {a b : Cfg} (h : step a = some b) : Runs a b 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩

private theorem follow {a b c : Cfg} {m n : Nat} (h : Runs a b m) (g : Runs b c n) : Runs a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step m n a b (some c) h g⟩

private theorem widen {a b : Cfg} {m n : Nat} (h : Runs a b m) (le : m ≤ n) : Runs a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

local macro "shape_step" : tactic =>
  `(tactic| simp [step,TM2.step,TM2.stepAux,instructions,jump,reject,pushBits,config,ready,bank,
      Function.update,Option.isSome,Option.getD] <;> congr <;> funext k <;> cases k <;> rfl)

private theorem choose (t : Tapes) : step (ready .next {t with remaining := ()::t.remaining}) = some (ready .length t) := by
  shape_step

private theorem choose_end (t : Tapes) :
    step (ready .next {t with remaining := []}) = some (ready .suffix {t with remaining := []}) := by shape_step

private theorem length_cell (t : Tapes) :
    step (ready .length {t with source := true::t.source}) = some (ready .length {t with length := ()::t.length}) := by shape_step

private theorem length_end (t : Tapes) :
    step (ready .length {t with source := false::t.source}) = some (ready .skip t) := by shape_step

private theorem skip_cell (t : Tapes) (b : Bool) :
    step (ready .skip {t with source := b::t.source, length := ()::t.length}) = some (ready .skip t) := by shape_step

private theorem begin_emit (t : Tapes) :
    step (ready .skip {t with length := []}) =
      some (ready .emitArity {t with length := [], backward := false::true::t.backward}) := by shape_step

private theorem arity_cell (t : Tapes) :
    step (ready .emitArity {t with arity := ()::t.arity}) =
      some (ready .emitArity {t with savedArity := ()::t.savedArity, backward := true::t.backward}) := by shape_step

private theorem arity_end (t : Tapes) :
    step (ready .emitArity {t with arity := []}) =
      some (ready .restoreArity {t with arity := [], backward := true::false::false::false::t.backward}) := by shape_step

private theorem restore_cell (t : Tapes) :
    step (ready .restoreArity {t with savedArity := ()::t.savedArity}) =
      some (ready .restoreArity {t with arity := ()::t.arity}) := by shape_step

private theorem restore_end (t : Tapes) :
    step (ready .restoreArity {t with savedArity := []}) =
      some (ready .next {t with savedArity := [], arity := ()::t.arity}) := by shape_step

private theorem copy_cell (t : Tapes) (b : Bool) :
    step (ready .suffix {t with source := b::t.source}) =
      some (ready .suffix {t with backward := b::t.backward}) := by shape_step

private theorem copy_end (t : Tapes) :
    step (ready .suffix {t with source := []}) = some (ready .reverse {t with source := []}) := by shape_step

private theorem reverse_cell (t : Tapes) (b : Bool) :
    step (ready .reverse {t with backward := b::t.backward}) =
      some (ready .reverse {t with output := b::t.output}) := by shape_step

private theorem reverse_end (t : Tapes) :
    step (ready .reverse {t with backward := []}) = some (config none {okay := true} {t with backward := []}) := by shape_step

private theorem push_replicate {A : Type} (a : A) (n : Nat) (tail : List A) :
    List.replicate n a ++ a::tail = List.replicate (n+1) a ++ tail := by
  rw [List.replicate_succ',List.append_assoc]
  rfl

theorem run_length (t : Tapes) (n : Nat) :
    Runs (ready .length {t with source := unary n++t.source})
      (ready .skip {t with length := List.replicate n ()++t.length}) (n+1) := by
  induction n generalizing t with
  | zero => exact one (length_end t)
  | succ n ih =>
    have first := one (length_cell {t with source := unary n++t.source})
    have next := ih {t with length := ()::t.length}
    simpa only [unary,List.replicate_succ,List.cons_append,push_replicate,Nat.add_comm 1 (n+1)] using follow first next

private theorem run_skip (t : Tapes) (program : List Bool) :
    Runs (ready .skip {t with source := program++t.source, length := List.replicate program.length ()})
      (ready .emitArity {t with length := [], backward := false::true::t.backward}) (program.length+1) := by
  induction program with
  | nil => exact one (begin_emit t)
  | cons b bs ih =>
    have first := one (skip_cell {t with source := bs++t.source, length := List.replicate bs.length ()} b)
    simpa only [List.length_cons,List.replicate_succ,List.cons_append,Nat.add_comm 1 (bs.length+1)] using follow first ih

private theorem run_emit (t : Tapes) (n : Nat) :
    Runs (ready .emitArity {t with arity := List.replicate n ()})
      (ready .restoreArity {
        t with
        arity := []
        savedArity := List.replicate n ()++t.savedArity
        backward := [true,false,false,false]++List.replicate n true++t.backward}) (n+1) := by
  induction n generalizing t with
  | zero => exact one (arity_end t)
  | succ n ih =>
    have first := one (arity_cell {t with arity := List.replicate n ()})
    have next := ih {t with savedArity := ()::t.savedArity, backward := true::t.backward}
    simpa only [List.replicate_succ,List.append_assoc,List.cons_append,push_replicate,Nat.add_comm 1 (n+1)] using follow first next

private theorem run_restore (t : Tapes) (n : Nat) :
    Runs (ready .restoreArity {t with savedArity := List.replicate n ()})
      (ready .next {t with savedArity := [], arity := ()::(List.replicate n ()++t.arity)}) (n+1) := by
  induction n generalizing t with
  | zero => exact one (restore_end t)
  | succ n ih =>
    have first := one (restore_cell {t with savedArity := List.replicate n ()})
    have next := ih {t with arity := ()::t.arity}
    simpa only [List.replicate_succ,push_replicate,List.cons_append,Nat.add_comm 1 (n+1)] using follow first next

private theorem run_copy (t : Tapes) (word : List Bool) :
    Runs (ready .suffix {t with source := word}) (ready .reverse {t with source := [], backward := word.reverse++t.backward})
      (word.length+1) := by
  induction word generalizing t with
  | nil => exact one (copy_end t)
  | cons b bs ih =>
    have first := one (copy_cell {t with source := bs} b)
    have next := ih {t with backward := b::t.backward}
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_comm 1 (bs.length+1)] using follow first next

private theorem run_reverse (t : Tapes) (word : List Bool) :
    Runs (ready .reverse {t with backward := word})
      (config none {okay := true} {t with backward := [], output := word.reverse++t.output}) (word.length+1) := by
  induction word generalizing t with
  | nil => exact one (reverse_end t)
  | cons b bs ih =>
    have first := one (reverse_cell {t with backward := bs} b)
    have next := ih {t with output := b::t.output}
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_comm 1 (bs.length+1)] using follow first next

private theorem true_fields_succ (i n : Nat) : trueFields i (n+1) =
    ActualRankEncoding.encodeCircuit (BooleanCircuit.constant i true) ++ trueFields (i+1) n := by
  unfold trueFields
  rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
  simp [Nat.add_assoc,Nat.add_comm 1]

private theorem run_one (program suffix backward : List Bool) (index remaining : Nat) :
    Runs (ready .next {
      source := encodeProgram program++suffix
      remaining := List.replicate (remaining+1) ()
      arity := List.replicate index ()
      backward := backward})
      (ready .next {
        source := suffix
        remaining := List.replicate remaining ()
        arity := List.replicate (index+1) ()
        backward := (ActualRankEncoding.encodeCircuit (BooleanCircuit.constant index true)).reverse++backward})
      (2*program.length+2*index+5) := by
  let t : Tapes := {source := suffix, remaining := List.replicate remaining (), arity := List.replicate index (), backward := backward}
  have enter := one (choose {t with source := unary program.length++(program++suffix)})
  have head := run_length {t with source := program++suffix} program.length
  have body := run_skip t program
  have write := run_emit {t with backward := false::true::backward} index
  have restore := run_restore {
    t with
    arity := []
    backward := [true,false,false,false]++List.replicate index true++false::true::backward} index
  dsimp only [t] at enter head body write restore
  simp only [List.append_nil] at head write restore
  have run := follow (follow (follow (follow enter head) body) write) restore
  have clock : 1+(program.length+1)+(program.length+1)+(index+1)+(index+1) = 2*program.length+2*index+5 := by omega
  have code : (ActualRankEncoding.encodeCircuit (BooleanCircuit.constant index true)).reverse++backward =
      [true,false,false,false]++List.replicate index true++false::true::backward := by
    simp [true_circuit_wire,unary,List.reverse_append,List.reverse_replicate,List.append_assoc]
  simpa only [clock,code,encodeProgram,List.replicate_succ,List.append_assoc] using run

theorem run_fields (programs : List (List Bool)) (index bound : Nat) (fits : index+programs.length ≤ bound)
    (suffix backward : List Bool) :
    Runs (ready .next {
      source := programs.flatMap encodeProgram++suffix
      remaining := List.replicate programs.length ()
      arity := List.replicate index ()
      backward := backward})
      (ready .next {
        source := suffix
        arity := List.replicate (index+programs.length) ()
        backward := (trueFields index programs.length).reverse++backward})
      (3*(programs.flatMap encodeProgram).length+programs.length*(2*bound+6)) := by
  induction programs generalizing index backward with
  | nil =>
    simp only [List.flatMap_nil,List.nil_append,List.length_nil,List.replicate_zero,Nat.add_zero,
      trueFields,List.range_zero,List.reverse_nil,Nat.mul_zero,Nat.zero_mul]
    exact ⟨EvalsToInTime.refl step _⟩
  | cons program programs ih =>
    have hi : index+1+programs.length ≤ bound := by simp at fits; omega
    have h := run_one program (programs.flatMap encodeProgram++suffix) backward index programs.length
    have run := follow h (ih (index+1) hi ((ActualRankEncoding.encodeCircuit (BooleanCircuit.constant index true)).reverse++backward))
    have idx : index+1+programs.length = index+(programs.length+1) := by omega
    have cost : 2*program.length+2*index+5 +
        (3*(programs.flatMap encodeProgram).length+programs.length*(2*bound+6)) ≤
          3*((program::programs).flatMap encodeProgram).length+(program::programs).length*(2*bound+6) := by
      simp only [List.flatMap_cons,List.length_cons,List.length_append,encodeProgram,unary_length,Nat.add_mul,Nat.one_mul]
      omega
    simpa only [List.flatMap_cons,List.length_cons,List.append_assoc,idx,true_fields_succ,List.reverse_append] using widen run cost

private theorem true_fields_bound (i n k : Nat) (fits : i+n ≤ k) : (trueFields i n).length ≤ n*(k+6) := by
  induction n generalizing i with
  | zero => simp [trueFields]
  | succ n ih =>
    rw [true_fields_succ,List.length_append,Nat.add_mul,Nat.one_mul]
    have base : (ActualRankEncoding.encodeCircuit (BooleanCircuit.constant i true)).length ≤ k+6 := by
      simp [true_circuit_wire,unary_length]; omega
    have step := ih (i+1) (by omega)
    omega

/-- Every local program body is consumed according to its raw length
prefix. Its replacement is the exact encoded constant-true circuit for
that field's arity. The final output-circuit and threshold bytes are
copied verbatim. -/
theorem run_shape_fields (programs : List (List Bool)) (front suffix : List Bool) :
    let n := programs.length
    let raw := programs.flatMap encodeProgram ++ suffix
    Nonempty (EvalsToInTime machine.step (start n raw front) (some (final n (front++trueFields 0 n++suffix)))
      (timeBound n raw.length front.length)) := by
  let n := programs.length
  let raw := programs.flatMap encodeProgram ++ suffix
  let code := trueFields 0 n
  let t : Tapes := {source := suffix, arity := List.replicate n (), backward := code.reverse++front.reverse}
  have locals := run_fields programs 0 n (by simp [n]) suffix front.reverse
  simp only [Nat.zero_add] at locals
  have choose := one (choose_end t)
  have copy := run_copy t suffix
  have reverse := run_reverse {t with source := []} (suffix.reverse++t.backward)
  have all := follow (follow (follow locals choose) copy) reverse
  have length := true_fields_bound 0 n n (by omega)
  have clock : 3*(programs.flatMap encodeProgram).length+n*(2*n+6)+1+(suffix.length+1)+
      ((suffix.reverse++t.backward).length+1) ≤ timeBound n raw.length front.length := by
    simp only [t,List.length_reverse,List.length_append,timeBound,raw]
    nlinarith
  change Runs _ _ _
  have h := widen all clock
  simpa only [start,final,raw,t,code,n,List.replicate_zero,List.reverse_append,List.reverse_reverse,List.append_assoc,List.append_nil] using h

/-- Replace a valid prefix of program fields while preserving the count
of fields that remain unread. This prefix can precede a malformed field. -/
theorem run_fields_with_remaining (programs : List (List Bool)) (index bound extra : Nat)
    (fits : index+programs.length ≤ bound) (suffix backward : List Bool) :
    Runs (ready .next {
      source := programs.flatMap encodeProgram++suffix
      remaining := List.replicate (programs.length+extra) ()
      arity := List.replicate index ()
      backward := backward})
      (ready .next {
        source := suffix
        remaining := List.replicate extra ()
        arity := List.replicate (index+programs.length) ()
        backward := (trueFields index programs.length).reverse++backward})
      (3*(programs.flatMap encodeProgram).length+programs.length*(2*bound+6)) := by
  induction programs generalizing index backward with
  | nil =>
    simp only [List.flatMap_nil,List.nil_append,List.length_nil,Nat.zero_add,Nat.add_zero,
      trueFields,List.range_zero,List.reverse_nil,Nat.mul_zero,Nat.zero_mul]
    exact ⟨EvalsToInTime.refl step _⟩
  | cons program programs ih =>
    have hi : index+1+programs.length ≤ bound := by simp at fits; omega
    have h := run_one program (programs.flatMap encodeProgram++suffix) backward index (programs.length+extra)
    have run := follow h (ih (index+1) hi ((ActualRankEncoding.encodeCircuit (BooleanCircuit.constant index true)).reverse++backward))
    have idx : index+1+programs.length = index+(programs.length+1) := by omega
    have left : programs.length+1+extra = programs.length+extra+1 := by omega
    have cost : 2*program.length+2*index+5 +
        (3*(programs.flatMap encodeProgram).length+programs.length*(2*bound+6)) ≤
          3*((program::programs).flatMap encodeProgram).length+(program::programs).length*(2*bound+6) := by
      simp only [List.flatMap_cons,List.length_cons,List.length_append,encodeProgram,unary_length,Nat.add_mul,Nat.one_mul]
      omega
    simp only [List.flatMap_cons,List.length_cons,List.append_assoc,left,idx,true_fields_succ,List.reverse_append] at *
    exact widen run cost

end NPOracle.ProgramShapeFieldsTM
