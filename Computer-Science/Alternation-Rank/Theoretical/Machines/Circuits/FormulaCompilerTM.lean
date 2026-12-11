import Theoretical.Machines.Circuits.FormulaCompilerTMModel
import Theoretical.Machines.Circuits.CircuitEvalTM
import Theoretical.Rank.EncodingConsumption

namespace NPOracle.FormulaCompilerTM

open Turing StateTransition
open CircuitEvalTM (Token formulaCode readCode)
open ThresholdEncoding (unary encodeFormula)

private abbrev RunsIn (start final : Cfg) (bound : Nat) : Prop :=
  Nonempty (EvalsToInTime machine.step start (some final) bound)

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

local macro "compiler_step" : tactic =>
  `(tactic| simp [machine, config, ready, instructions, beginGroup, emit, popWidth, readBit, jump,
     reject, clear, accept, resumeGate, FinTM2.step, TM2.step, TM2.stepAux, Function.update] <;>
     congr <;> funext k <;> cases k <;> rfl)

private theorem width_bit (s : Stacks) :
    machine.step (ready .readWidth { s with source := true :: s.source }) =
      some (ready .readWidth { s with width := () :: s.width }) := by compiler_step

private theorem width_end (s : Stacks) :
    machine.step (ready .readWidth { s with source := false :: s.source }) =
      some (ready .parse s) := by compiler_step

private theorem literal_step (s : Stacks) (b : Bool) :
    machine.step (ready .parse { s with source := false :: false :: b :: s.source }) =
      some (ready .resume { s with code := (if b then Token.one else Token.zero) :: s.code }) := by
  cases b <;> compiler_step

private theorem negate_step (s : Stacks) :
    machine.step (ready .parse { s with source := false :: true :: true :: s.source }) =
      some (ready .parse { s with pending := .negate :: s.pending }) := by compiler_step

private theorem negate_end (s : Stacks) :
    machine.step (ready .resume { s with pending := .negate :: s.pending }) =
      some (ready .resume { s with code := .neg :: s.code }) := by compiler_step

private theorem group_step (s : Stacks) (d : Bool) :
    machine.step (ready .parse { s with source := true :: false :: d :: s.source }) =
      some (ready (.arity d) { s with
        pending := .neutral d :: s.pending
        operators := .boundary :: s.operators }) := by
  cases d <;> compiler_step

private theorem arity_bit (s : Stacks) (d : Bool) :
    machine.step (ready (.arity d) { s with source := true :: s.source }) =
      some (ready (.arity d) { s with pending := .argument d :: s.pending }) := by compiler_step

private theorem arity_end (s : Stacks) (d : Bool) :
    machine.step (ready (.arity d) { s with source := false :: s.source }) =
      some (ready .resume s) := by compiler_step

private theorem argument_step (s : Stacks) (d : Bool) :
    machine.step (ready .resume { s with pending := .argument d :: s.pending }) =
      some (ready .parse { s with operators := .reduce d :: s.operators }) := by
  cases d <;> compiler_step

private theorem neutral_step (s : Stacks) (d : Bool) :
    machine.step (ready .resume { s with pending := .neutral d :: s.pending }) =
      some (ready .reduce { s with code := (if d then Token.zero else Token.one) :: s.code }) := by
  cases d <;> compiler_step

private theorem reduce_step (s : Stacks) (d : Bool) :
    machine.step (ready .reduce { s with operators := .reduce d :: s.operators }) =
      some (ready .reduce { s with code := (if d then Token.disj else Token.conj) :: s.code }) := by
  cases d <;> compiler_step

private theorem reduce_end (s : Stacks) :
    machine.step (ready .reduce { s with operators := .boundary :: s.operators }) =
      some (ready .resume s) := by compiler_step

private theorem index_step (s : Stacks) :
    machine.step (ready .parse { s with source := false :: true :: false :: s.source }) =
      some (ready .index s) := by compiler_step

private theorem index_bit (s : Stacks) :
    machine.step (ready .index { s with source := true :: s.source, width := () :: s.width }) =
      some (ready .index { s with scratch := () :: s.scratch }) := by compiler_step

private theorem index_end (s : Stacks) :
    machine.step (ready .index { s with source := false :: s.source, width := () :: s.width }) =
      some (ready .skipWidth { s with code := .read :: s.code, scratch := () :: s.scratch }) := by
  compiler_step

private theorem skip_step (s : Stacks) :
    machine.step (ready .skipWidth { s with width := () :: s.width }) =
      some (ready .skipWidth { s with code := .skip :: s.code, scratch := () :: s.scratch }) := by
  compiler_step

private theorem skip_end (s : Stacks) :
    machine.step (ready .skipWidth { s with width := [] }) =
      some (ready .restoreWidth { s with width := [], code := .endIndex :: s.code }) := by compiler_step

private theorem restore_step (s : Stacks) :
    machine.step (ready .restoreWidth { s with scratch := () :: s.scratch }) =
      some (ready .restoreWidth { s with width := () :: s.width }) := by compiler_step

private theorem restore_end (s : Stacks) :
    machine.step (ready .restoreWidth { s with scratch := [] }) =
      some (ready .resume { s with scratch := [] }) := by compiler_step

private theorem finish_step (s : Stacks) :
    machine.step (ready .resume { s with pending := [] }) =
      some (config none { clear with accepted := true } { s with pending := [] }) := by compiler_step

private theorem gate_step (s : Stacks) :
    machine.step (ready .resume { s with pending := .gate :: s.pending }) =
      some (ready .parse { s with pending := .saveGate :: s.pending }) := by compiler_step

private theorem save_gate_step (s : Stacks) :
    machine.step (ready .resume { s with pending := .saveGate :: s.pending }) =
      some (ready .resume { s with code := .save :: s.code, width := () :: s.width }) := by compiler_step

private theorem gate_count_bit (s : Stacks) :
    machine.step (ready .countGates { s with source := true :: s.source }) =
      some (ready .countGates { s with pending := .gate :: s.pending }) := by compiler_step

private theorem gate_count_end (s : Stacks) :
    machine.step (ready .countGates { s with source := false :: s.source }) =
      some (ready .readOutputIndex s) := by compiler_step

private theorem output_index_bit (s : Stacks) :
    machine.step (ready .readOutputIndex { s with source := true :: s.source }) =
      some (ready .readOutputIndex { s with outputIndex := () :: s.outputIndex }) := by compiler_step

private theorem output_index_end (s : Stacks) :
    machine.step (ready .readOutputIndex { s with source := false :: s.source }) =
      some (ready .resume s) := by compiler_step

private theorem read_output_step (s : Stacks) :
    machine.step (ready .resume { s with pending := .readOutput :: s.pending }) =
      some (ready .restoreOutputIndex { s with source := false :: s.source }) := by compiler_step

private theorem restore_output_bit (s : Stacks) :
    machine.step (ready .restoreOutputIndex { s with outputIndex := () :: s.outputIndex }) =
      some (ready .restoreOutputIndex { s with source := true :: s.source }) := by compiler_step

private theorem restore_output_end (s : Stacks) :
    machine.step (ready .restoreOutputIndex { s with outputIndex := [] }) =
      some (ready .index { s with outputIndex := [] }) := by compiler_step

private theorem finish_circuit_step (s : Stacks) :
    machine.step (ready .resume { s with pending := .finishCircuit :: s.pending }) =
      some (ready .reverseCode s) := by compiler_step

private theorem reverse_code_step (s : Stacks) (t : Token) :
    machine.step (ready .reverseCode { s with code := t :: s.code }) =
      some (ready .reverseCode { s with program := t :: s.program }) := by compiler_step

private theorem reverse_code_end (s : Stacks) :
    machine.step (ready .reverseCode { s with code := [] }) =
      some (config none { clear with accepted := true } { s with code := [] }) := by compiler_step

private theorem width_run (s : Stacks) (k : Nat) :
    RunsIn (ready .readWidth { s with source := unary k ++ s.source })
      (ready .parse { s with width := List.replicate k () ++ s.width }) (k + 1) := by
  induction k generalizing s with
  | zero => exact one (width_end s)
  | succ k ih =>
    have h := thenRun (one (width_bit { s with source := unary k ++ s.source }))
      (ih { s with width := () :: s.width })
    have hrep : List.replicate k () ++ () :: s.width =
        List.replicate (k + 1) () ++ s.width := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    dsimp only at h
    rw [hrep] at h
    simpa only [unary, List.replicate_succ, List.cons_append, Nat.add_comm 1 (k + 1)] using! h

private theorem arity_run (s : Stacks) (d : Bool) (k : Nat) :
    RunsIn (ready (.arity d) { s with source := unary k ++ s.source })
      (ready .resume { s with pending := List.replicate k (.argument d) ++ s.pending }) (k + 1) := by
  induction k generalizing s with
  | zero => exact one (arity_end s d)
  | succ k ih =>
    have h := thenRun (one (arity_bit { s with source := unary k ++ s.source } d))
      (ih { s with pending := .argument d :: s.pending })
    have hrep : List.replicate k (.argument d) ++ .argument d :: s.pending =
        List.replicate (k + 1) (.argument d) ++ s.pending := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep] at h
    simpa only [unary, List.replicate_succ, List.cons_append, Nat.add_comm 1 (k + 1)] using! h

private theorem reduce_run (s : Stacks) (d : Bool) (k : Nat) :
    RunsIn (ready .reduce { s with operators := List.replicate k (.reduce d) ++ .boundary :: s.operators })
      (ready .resume { s with code := List.replicate k (if d then Token.disj else Token.conj) ++ s.code })
      (k + 1) := by
  induction k generalizing s with
  | zero => exact one (reduce_end s)
  | succ k ih =>
    let tok := if d then Token.disj else Token.conj
    have h := thenRun (one (reduce_step
      { s with operators := List.replicate k (.reduce d) ++ .boundary :: s.operators } d))
      (ih { s with code := tok :: s.code })
    have hrep : List.replicate k tok ++ tok :: s.code = List.replicate (k + 1) tok ++ s.code := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    dsimp only at h
    rw [hrep] at h
    simpa only [List.replicate_succ, List.cons_append, Nat.add_comm 1 (k + 1), tok] using! h

private theorem index_run (s : Stacks) (i w : Nat) :
    RunsIn (ready .index { s with source := unary i ++ s.source, width := List.replicate (w + 1 + i) () })
      (ready .skipWidth { s with
        width := List.replicate w ()
        code := .read :: s.code
        scratch := List.replicate (i + 1) () ++ s.scratch }) (i + 1) := by
  induction i generalizing s with
  | zero => simpa only [Nat.add_zero, unary, List.replicate_succ, List.replicate_zero,
      List.nil_append, List.cons_append] using! one (index_end { s with width := List.replicate w () })
  | succ i ih =>
    have h := thenRun (one (index_bit { s with source := unary i ++ s.source, width := List.replicate (w + 1 + i) () }))
      (ih { s with scratch := () :: s.scratch })
    have hrep : List.replicate (i + 1) () ++ () :: s.scratch =
        List.replicate (i + 1 + 1) () ++ s.scratch := by
      rw [List.replicate_succ' (n := i + 1), List.append_assoc, List.singleton_append]
    dsimp only at h
    rw [hrep] at h
    simpa only [unary, Nat.add_succ, List.replicate_succ, List.cons_append, Nat.add_comm 1 (i + 1)] using! h

private theorem skip_run (s : Stacks) (k : Nat) :
    RunsIn (ready .skipWidth { s with width := List.replicate k () })
      (ready .restoreWidth { s with
        width := []
        code := .endIndex :: (List.replicate k .skip ++ s.code)
        scratch := List.replicate k () ++ s.scratch }) (k + 1) := by
  induction k generalizing s with
  | zero => exact one (skip_end s)
  | succ k ih =>
    have h := thenRun (one (skip_step { s with width := List.replicate k () }))
      (ih { s with code := .skip :: s.code, scratch := () :: s.scratch })
    have hcode : List.replicate k .skip ++ Token.skip :: s.code =
        List.replicate (k + 1) .skip ++ s.code := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    have hscratch : List.replicate k () ++ () :: s.scratch =
        List.replicate (k + 1) () ++ s.scratch := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    dsimp only at h
    rw [hcode, hscratch] at h
    simpa only [List.replicate_succ, Nat.add_comm 1 (k + 1)] using! h

private theorem restore_run (s : Stacks) (k : Nat) :
    RunsIn (ready .restoreWidth { s with scratch := List.replicate k () })
      (ready .resume { s with scratch := [], width := List.replicate k () ++ s.width }) (k + 1) := by
  induction k generalizing s with
  | zero => exact one (restore_end s)
  | succ k ih =>
    have h := thenRun (one (restore_step { s with scratch := List.replicate k () }))
      (ih { s with width := () :: s.width })
    have hrep : List.replicate k () ++ () :: s.width =
        List.replicate (k + 1) () ++ s.width := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    dsimp only at h
    rw [hrep] at h
    simpa only [List.replicate_succ, Nat.add_comm 1 (k + 1)] using! h

private theorem read_run {n : Nat} (s : Stacks) (i : Fin n) :
    RunsIn (ready .index { s with
        source := unary i.val ++ s.source
        width := List.replicate n ()
        scratch := [] })
      (ready .resume { s with
        width := List.replicate n ()
        scratch := []
        code := (readCode (n - 1 - i.val)).reverse ++ s.code }) (2 * n + 2) := by
  let w := n - 1 - i.val
  have hn : w + 1 + i.val = n := by have := i.isLt; omega
  have hmem : w + (i.val + 1) = n := by omega
  have hread := index_run { s with scratch := [] } i.val w
  have hskip := skip_run { s with code := .read :: s.code, scratch := List.replicate (i.val + 1) () } w
  simp only [List.append_nil] at hread
  have h := thenRun hread hskip
  dsimp only at h
  rw [List.replicate_append_replicate, hmem] at h
  let code := .endIndex :: (List.replicate w Token.skip ++ Token.read :: s.code)
  have hrestore := restore_run { s with width := [], code := code } n
  have h := thenRun h hrestore
  have htime : i.val + 1 + (w + 1) + (n + 1) = 2 * n + 2 := by omega
  simp only [htime, hn, List.append_nil, code] at h
  simpa only [readCode, w, List.reverse_cons, List.reverse_append, List.reverse_replicate,
    List.reverse_nil, List.nil_append, List.reverse_singleton, List.append_assoc,
    List.singleton_append, List.cons_append] using! h

private def Compiles {n : Nat} (p : UnboundedFormula (Fin n)) : Prop :=
  ∀ s : Stacks,
    RunsIn (ready .parse { s with
        source := encodeFormula p ++ s.source
        width := List.replicate n ()
        scratch := [] })
      (ready .resume { s with
        width := List.replicate n ()
        scratch := []
        code := (formulaCode p.lower).reverse ++ s.code })
      ((2 * n + 4) * (encodeFormula p).length)

private theorem arguments_run {n : Nat} (d : Bool) (args : List (UnboundedFormula (Fin n)))
    (hargs : ∀ p ∈ args, Compiles p) (s : Stacks) :
    RunsIn (ready .resume { s with
        source := args.flatMap encodeFormula ++ s.source
        pending := List.replicate args.length (.argument d) ++ s.pending
        width := List.replicate n ()
        scratch := [] })
      (ready .resume { s with
        width := List.replicate n ()
        scratch := []
        code := (args.flatMap fun p => formulaCode p.lower).reverse ++ s.code
        operators := List.replicate args.length (.reduce d) ++ s.operators })
      (args.length + (2 * n + 4) * (args.flatMap encodeFormula).length) := by
  induction args generalizing s with
  | nil => exact ⟨EvalsToInTime.refl machine.step _⟩
  | cons p args ih =>
    let tail := args.flatMap encodeFormula ++ s.source
    let todo := List.replicate args.length (.argument d) ++ s.pending
    have hstart := one (argument_step { s with
      source := encodeFormula p ++ tail
      pending := todo
      width := List.replicate n ()
      scratch := [] } d)
    have hhead := hargs p (by simp) { s with source := tail, pending := todo, operators := .reduce d :: s.operators }
    have htail := ih (fun q hq => hargs q (List.mem_cons_of_mem p hq))
      { s with code := (formulaCode p.lower).reverse ++ s.code, operators := .reduce d :: s.operators }
    have h := thenRun (thenRun hstart hhead) htail
    have hop : List.replicate args.length (.reduce d) ++ .reduce d :: s.operators =
        List.replicate (args.length + 1) (.reduce d) ++ s.operators := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    have ht : 1 + (2 * n + 4) * (encodeFormula p).length +
          (args.length + (2 * n + 4) * (args.flatMap encodeFormula).length) =
        (args.length + 1) + (2 * n + 4) * ((encodeFormula p).length + (args.flatMap encodeFormula).length) := by
      rw [Nat.mul_add]
      omega
    dsimp only at h
    rw [hop, ht] at h
    simpa only [List.flatMap_cons, List.length_cons, List.length_append, List.replicate_succ,
      List.cons_append, List.reverse_append, List.append_assoc, tail, todo] using! h

private theorem group_run {n : Nat} (d : Bool) (args : List (UnboundedFormula (Fin n)))
    (hargs : ∀ p ∈ args, Compiles p) (s : Stacks) :
    let body := args.flatMap encodeFormula
    let bits := [true, false, d] ++ unary args.length ++ body
    let tok := if d then Token.disj else Token.conj
    let unit := if d then Token.zero else Token.one
    let code := (args.flatMap fun p => formulaCode p.lower) ++ [unit] ++ List.replicate args.length tok
    RunsIn (ready .parse { s with
        source := bits ++ s.source
        width := List.replicate n ()
        scratch := [] })
      (ready .resume { s with
        width := List.replicate n ()
        scratch := []
        code := code.reverse ++ s.code })
      ((2 * n + 4) * bits.length) := by
  dsimp only
  let body := args.flatMap encodeFormula
  let tail := body ++ s.source
  let k := args.length
  let tok := if d then Token.disj else Token.conj
  let unit := if d then Token.zero else Token.one
  let inner := (args.flatMap fun p => formulaCode p.lower).reverse ++ s.code
  let start : Stacks := { s with width := List.replicate n (), scratch := [] }
  have hstart := one (group_step { start with source := unary k ++ tail } d)
  have harity := arity_run
    { start with source := tail, pending := .neutral d :: s.pending, operators := .boundary :: s.operators } d k
  have hall := arguments_run d args hargs { start with
    pending := .neutral d :: s.pending
    operators := .boundary :: s.operators }
  have hbase := one (neutral_step { start with
    code := inner
    source := s.source
    operators := List.replicate k (.reduce d) ++ .boundary :: s.operators } d)
  have hreduce := reduce_run { start with code := unit :: inner } d k
  have h := thenRun (thenRun (thenRun (thenRun hstart harity) hall) hbase) hreduce
  apply widen
  · simpa only [List.reverse_append, List.reverse_replicate, List.reverse_singleton, List.reverse_cons,
      List.append_assoc, List.nil_append, List.singleton_append, List.cons_append,
      start, k, body, tail, tok, unit, inner] using! h
  · simp only [unary, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    have hbase : 4 * (k + 4) ≤ (2 * n + 4) * (k + 4) := Nat.mul_le_mul_right _ (by omega)
    have ht : (2 * n + 4) * (0 + 1 + 1 + 1 + (k + (0 + 1)) + body.length) =
        (2 * n + 4) * (k + 4) + (2 * n + 4) * body.length := by
      rw [show 0 + 1 + 1 + 1 + (k + (0 + 1)) + body.length = k + 4 + body.length by omega, Nat.mul_add]
    change 1 + (k + 1) + (k + (2 * n + 4) * body.length) + 1 + (k + 1) ≤ _
    change _ ≤ (2 * n + 4) * (0 + 1 + 1 + 1 + (k + (0 + 1)) + body.length)
    rw [ht]
    omega

private theorem group_code {n : Nat} (d : Bool) (args : List (BoolFormula (Fin n))) :
    formulaCode (if d then BoolFormula.any args else BoolFormula.all args) =
      args.flatMap formulaCode ++ [if d then Token.zero else Token.one] ++
        List.replicate args.length (if d then Token.disj else Token.conj) := by
  cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true, BoolFormula.all, BoolFormula.any]
  all_goals
    induction args with
    | nil => rfl
    | cons p args ih =>
      rw [List.foldr_cons, formulaCode, ih, List.flatMap_cons, List.length_cons, List.replicate_succ']
      simp [List.append_assoc]

private theorem compile_group {n k : Nat} (d : Bool) (args : Fin k → UnboundedFormula (Fin n))
    (ih : ∀ i, Compiles (args i)) : Compiles (if d then .any args else .all args) := by
  let xs := (List.finRange k).map args
  have hmem : ∀ p ∈ xs, Compiles p := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact ih i
  have hcode := group_code d (xs.map UnboundedFormula.lower)
  rw [List.flatMap_map, List.length_map] at hcode
  intro s
  have h := group_run d xs hmem s
  cases d <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, UnboundedFormula.lower, encodeFormula, xs,
      List.length_map, List.length_finRange, List.flatMap_map, List.map_map, Function.comp_def] at hcode h ⊢ <;>
    rw [hcode] <;> exact h

private theorem compile_formula {n : Nat} (p : UnboundedFormula (Fin n)) : Compiles p := by
  induction p with
  | literal b =>
    intro s
    apply widen (p := 1)
    · simpa only [encodeFormula, formulaCode, UnboundedFormula.lower, List.reverse_singleton,
        List.cons_append, List.nil_append, List.singleton_append] using!
        one (literal_step { s with width := List.replicate n (), scratch := [] } b)
    · simp [encodeFormula]
      omega
  | input i =>
    intro s
    have htag := one (index_step { s with
      source := unary i.val ++ s.source
      width := List.replicate n ()
      scratch := [] })
    have h := thenRun htag (read_run s i)
    apply widen (p := 1 + (2 * n + 2))
    · simpa only [encodeFormula, UnboundedFormula.lower, formulaCode, List.cons_append, List.nil_append] using! h
    · simp only [encodeFormula, List.length_append, List.length_cons, List.length_nil]
      exact (by omega : 1 + (2 * n + 2) ≤ 2 * n + 4).trans
        (Nat.le_mul_of_pos_right _ (by omega))
  | neg p ih =>
    intro s
    let start : Stacks := { s with width := List.replicate n (), scratch := [] }
    have htag := one (negate_step { start with source := encodeFormula p ++ s.source })
    have hchild := ih { s with pending := .negate :: s.pending }
    have hend := one (negate_end { start with code := (formulaCode p.lower).reverse ++ s.code })
    have h := thenRun (thenRun htag hchild) hend
    apply widen
    · simpa only [encodeFormula, UnboundedFormula.lower, formulaCode, List.cons_append, List.nil_append,
        List.reverse_append, List.reverse_singleton, List.append_assoc, List.singleton_append, start] using! h
    · simp only [encodeFormula, List.length_append, List.length_cons, List.length_nil, Nat.mul_add,
        Nat.mul_one]
      omega
  | all args ih => exact compile_group false args ih
  | any args ih => exact compile_group true args ih

/-- Compile a formula prefix from the raw bit encoding. The width, pending
continuations and prior code can be supplied by the caller. -/
theorem compile_formula_fragment {n : Nat} (p : UnboundedFormula (Fin n)) (s : Stacks) :
    Nonempty (EvalsToInTime machine.step
      (ready .parse { s with
        source := encodeFormula p ++ s.source
        width := List.replicate n ()
        scratch := [] })
      (some (ready .resume { s with
        width := List.replicate n ()
        scratch := []
        code := (formulaCode p.lower).reverse ++ s.code }))
      ((2 * n + 4) * (encodeFormula p).length)) :=
  compile_formula p s

/-- The raw word starts with a unary width. A successful run stops at the
exact formula boundary and leaves the reversed evaluator program. -/
theorem compile_formula_from_input {n : Nat} (p : UnboundedFormula (Fin n)) (suffix : List Bool) :
    Nonempty (EvalsToInTime machine.step (initList machine (formulaInput p suffix))
      (some (formulaFinal p suffix)) (n + 1 + (2 * n + 4) * (encodeFormula p).length + 1)) ∧
    machine.step (formulaFinal p suffix) = none := by
  have hstart : initList machine (formulaInput p suffix) =
      ready .readWidth { source := formulaInput p suffix } := by
    unfold initList ready config
    congr
    funext k
    cases k <;> rfl
  have hwidth := width_run { source := encodeFormula p ++ suffix } n
  have hbody := compile_formula p { source := suffix }
  dsimp only at hwidth hbody
  simp only [List.append_nil] at hwidth hbody
  have hend := one (finish_step {
    source := suffix
    width := List.replicate n ()
    code := (formulaCode p.lower).reverse })
  rw [hstart]
  refine ⟨?_, rfl⟩
  simpa only [List.append_nil, formulaInput, formulaFinal, List.append_assoc] using!
    thenRun (thenRun hwidth hbody) hend

/-- On a prefix accepted by the existing decoder, the compiler emits the
same postfix code and leaves the decoder's exact suffix on the source stack. -/
theorem compile_decoded_formula {n fuel : Nat} {bits suffix : List Bool} {p : UnboundedFormula (Fin n)}
    (h : ThresholdEncoding.readFormula n fuel bits = some (p, suffix)) :
    Nonempty (EvalsToInTime machine.step (formulaStart (n := n) bits)
      (some (formulaFinal p suffix)) ((2 * n + 4) * bits.length + 1)) ∧
    machine.step (formulaFinal p suffix) = none := by
  have he := ThresholdEncoding.readFormula_prefix h
  have hbody := compile_formula p { source := suffix }
  dsimp only at hbody
  simp only [List.append_nil, ← he] at hbody
  have hend := one (finish_step {
    source := suffix
    width := List.replicate n ()
    code := (formulaCode p.lower).reverse })
  have hrun : RunsIn (formulaStart (n := n) bits) (formulaFinal p suffix)
      ((2 * n + 4) * (encodeFormula p).length + 1) := thenRun hbody hend
  have hlen : (encodeFormula p).length ≤ bits.length := by rw [he, List.length_append]; omega
  exact ⟨widen hrun (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlen) _), rfl⟩

private theorem gate_count_run (s : Stacks) (k : Nat) :
    RunsIn (ready .countGates { s with source := unary k ++ s.source })
      (ready .readOutputIndex { s with pending := List.replicate k .gate ++ s.pending }) (k + 1) := by
  induction k generalizing s with
  | zero => exact one (gate_count_end s)
  | succ k ih =>
    have h := thenRun (one (gate_count_bit { s with source := unary k ++ s.source }))
      (ih { s with pending := .gate :: s.pending })
    have hrep : List.replicate k .gate ++ Task.gate :: s.pending =
        List.replicate (k + 1) .gate ++ s.pending := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    dsimp only at h
    rw [hrep] at h
    simpa only [unary, List.replicate_succ, List.cons_append, Nat.add_comm 1 (k + 1)] using! h

private theorem output_index_run (s : Stacks) (i : Nat) :
    RunsIn (ready .readOutputIndex { s with source := unary i ++ s.source })
      (ready .resume { s with outputIndex := List.replicate i () ++ s.outputIndex }) (i + 1) := by
  induction i generalizing s with
  | zero => exact one (output_index_end s)
  | succ i ih =>
    have h := thenRun (one (output_index_bit { s with source := unary i ++ s.source }))
      (ih { s with outputIndex := () :: s.outputIndex })
    have hrep : List.replicate i () ++ () :: s.outputIndex =
        List.replicate (i + 1) () ++ s.outputIndex := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    dsimp only at h
    rw [hrep] at h
    simpa only [unary, List.replicate_succ, List.cons_append, Nat.add_comm 1 (i + 1)] using! h

private theorem restore_output_run (s : Stacks) (i : Nat) :
    RunsIn (ready .restoreOutputIndex { s with outputIndex := List.replicate i () })
      (ready .index { s with outputIndex := [], source := List.replicate i true ++ s.source }) (i + 1) := by
  induction i generalizing s with
  | zero => exact one (restore_output_end s)
  | succ i ih =>
    have h := thenRun (one (restore_output_bit { s with outputIndex := List.replicate i () }))
      (ih { s with source := true :: s.source })
    have hrep : List.replicate i true ++ true :: s.source =
        List.replicate (i + 1) true ++ s.source := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    dsimp only at h
    rw [hrep] at h
    simpa only [List.replicate_succ, Nat.add_comm 1 (i + 1)] using! h

private def rawGates {n : Nat} (C : BooleanCircuit n) (k : Nat) (h : k ≤ C.gateCount) : List Bool :=
  (List.finRange k).flatMap fun i => encodeFormula (C.gate (i.castLE h))

private theorem raw_gates_succ {n : Nat} (C : BooleanCircuit n) (k : Nat) (h : k + 1 ≤ C.gateCount) :
    rawGates C (k + 1) h = rawGates C k (Nat.le_of_succ_le h) ++ encodeFormula (C.gate ⟨k, h⟩) := by
  simp only [rawGates, List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

private theorem gates_run {n : Nat} (C : BooleanCircuit n) (k : Nat) (h : k ≤ C.gateCount) (s : Stacks) :
    RunsIn (ready .resume { s with
        source := rawGates C k h ++ s.source
        width := List.replicate n ()
        scratch := []
        pending := List.replicate k .gate ++ s.pending })
      (ready .resume { s with
        width := List.replicate (n + k) ()
        scratch := []
        code := (CircuitEvalTM.gatesCode C k h).reverse ++ s.code })
      ((2 * (n + C.gateCount) + 4) * (rawGates C k h).length + 2 * k) := by
  induction k generalizing s with
  | zero => exact ⟨EvalsToInTime.refl machine.step _⟩
  | succ k ih =>
    let prev := Nat.le_of_succ_le h
    let gate := C.gate ⟨k, h⟩
    let code := (CircuitEvalTM.gatesCode C k prev).reverse ++ s.code
    let current : Stacks := { s with
      code := code
      width := List.replicate (n + k) ()
      scratch := [] }
    have hprev := ih prev { s with source := encodeFormula gate ++ s.source, pending := .gate :: s.pending }
    have hgate := one (gate_step { current with source := encodeFormula gate ++ s.source })
    have hf := compile_formula gate { current with pending := .saveGate :: s.pending }
    have hsave := one (save_gate_step { current with code := (formulaCode gate.lower).reverse ++ code })
    have hexec := thenRun (thenRun (thenRun hprev hgate) hf) hsave
    have hpending : List.replicate k .gate ++ Task.gate :: s.pending =
        List.replicate (k + 1) .gate ++ s.pending := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    dsimp only at hexec
    rw [hpending] at hexec
    apply widen
    · rw [raw_gates_succ, CircuitEvalTM.gatesCode]
      simpa only [List.append_assoc, List.reverse_append, List.reverse_singleton, List.singleton_append,
        Nat.add_succ, List.replicate_succ, current, code, gate, prev] using! hexec
    · change (2 * (n + C.gateCount) + 4) * (rawGates C k prev).length + 2 * k + 1 +
          (2 * (n + k) + 4) * (encodeFormula gate).length + 1 ≤
        (2 * (n + C.gateCount) + 4) * (rawGates C (k + 1) h).length + 2 * (k + 1)
      rw [raw_gates_succ, List.length_append, Nat.mul_add (2 * (n + C.gateCount) + 4), Nat.mul_succ 2]
      have hcost : (2 * (n + k) + 4) * (encodeFormula gate).length ≤
          (2 * (n + C.gateCount) + 4) * (encodeFormula gate).length := Nat.mul_le_mul_right _ (by omega)
      dsimp only [gate, prev] at hcost ⊢
      omega

private theorem compile_budget_mono (n : Nat) {a b : Nat} (h : a ≤ b) :
    circuitCompileBudget n a ≤ circuitCompileBudget n b := by
  unfold circuitCompileBudget circuitParseBudget circuitTokenBudget
  gcongr

private theorem reverse_code_run (s : Stacks) (code : List Token) :
    RunsIn (ready .reverseCode { s with code := code })
      (config none { clear with accepted := true }
        { s with code := [], program := code.reverse ++ s.program }) (code.length + 1) := by
  induction code generalizing s with
  | nil => exact one (reverse_code_end s)
  | cons t code ih =>
    have h := thenRun (one (reverse_code_step { s with code := code } t))
      (ih { s with program := t :: s.program })
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (code.length + 1)] using! h

private theorem circuit_code_bound {n : Nat} (C : BooleanCircuit n) :
    (CircuitEvalTM.circuitCode C).length ≤ circuitTokenBudget n (ActualRankEncoding.encodeCircuit C).length := by
  let L := (ActualRankEncoding.encodeCircuit C).length
  have hg : C.gateCount ≤ L := by
    simp only [L, ActualRankEncoding.encodeCircuit, unary, List.length_append,
      List.length_replicate, List.length_singleton]
    omega
  have hn := ActualRankEncoding.circuit_nodes_le_encoding C
  change C.formulaNodes ≤ L at hn
  have hm : (n + C.gateCount + 2) * (3 * C.formulaNodes + 1) ≤ (n + L + 2) * (3 * L + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  let x : Transcript n := fun _ => false
  have he := CircuitEvalTM.encoded_circuit_length C x
  have hc : (CircuitEvalTM.circuitCode C).length ≤ (CircuitEvalTM.encodedCircuit C x).length := by
    simp only [CircuitEvalTM.encodedCircuit, List.length_append, List.length_replicate]
    omega
  unfold circuitTokenBudget
  change _ ≤ 2 * n + (n + L + 2) * (3 * L + 1) + L + (n + L)
  omega

/-- Compile the actual-rank wire format with no precompiled gates. The
input-width stack is the only field supplied from outside this circuit. -/
theorem compile_circuit_prefix {n : Nat} (C : BooleanCircuit n) (suffix : List Bool) :
    Nonempty (EvalsToInTime machine.step (circuitStart n (ActualRankEncoding.encodeCircuit C ++ suffix))
      (some (circuitFinal C suffix)) (circuitCompileBudget n (ActualRankEncoding.encodeCircuit C).length)) ∧
    machine.step (circuitFinal C suffix) = none := by
  let k := C.gateCount
  let i := C.output.val
  let raw := rawGates C k le_rfl
  let gateCode := (CircuitEvalTM.gatesCode C k le_rfl).reverse
  let initial : Stacks := { width := List.replicate n (), pending := [.readOutput, .finishCircuit] }
  let waiting : Stacks := { initial with
    source := raw ++ suffix
    pending := List.replicate k .gate ++ initial.pending }
  let compiled : Stacks := {
    source := suffix
    width := List.replicate (n + k) ()
    code := gateCode
    pending := [.finishCircuit] }
  have hcount := gate_count_run { initial with source := unary i ++ (raw ++ suffix) } k
  have hindex := output_index_run waiting i
  dsimp only [waiting, initial] at hcount hindex
  simp only [List.append_nil] at hindex
  have hgates := gates_run C k le_rfl { initial with source := suffix, outputIndex := List.replicate i () }
  dsimp only [initial] at hgates
  simp only [List.append_nil] at hgates
  have hread := one (read_output_step { compiled with outputIndex := List.replicate i () })
  have hrestore := restore_output_run { compiled with source := false :: suffix } i
  have hselect := read_run compiled C.output
  have hstart := thenRun (thenRun hcount hindex) hgates
  have htransfer := thenRun hread hrestore
  have hsource : List.replicate i true ++ false :: suffix = unary i ++ suffix := by
    simp only [unary, List.append_assoc, List.singleton_append]
  dsimp only [compiled] at htransfer
  rw [hsource] at htransfer
  let code := CircuitEvalTM.circuitCode C
  let ending : Stacks := { compiled with pending := [], code := code.reverse }
  have hfinish := one (finish_circuit_step ending)
  have hreversal := reverse_code_run ending code.reverse
  have heval := thenRun (thenRun hstart htransfer) hselect
  have hcode : code.reverse = (readCode (n + k - 1 - i)).reverse ++ gateCode := by
    simp only [code, CircuitEvalTM.circuitCode, List.reverse_append, i, k, gateCode]
  dsimp only [compiled] at heval
  rw [← hcode] at heval
  have hrun := thenRun (thenRun heval hfinish) hreversal
  have hraw : ActualRankEncoding.encodeCircuit C = unary k ++ unary i ++ raw := rfl
  refine ⟨?_, rfl⟩
  rw [hraw]
  apply widen
  · simpa only [circuitStart, circuitFinal, List.reverse_reverse, List.append_nil, List.append_assoc,
      initial, compiled, ending, code, k, i, raw] using! hrun
  · let L := (unary k ++ unary i ++ raw).length
    have hlen : L = k + i + raw.length + 2 := by
      simp only [L, unary, List.length_append, List.length_replicate, List.length_singleton]
      omega
    have hmul : (2 * (n + k) + 4) * raw.length ≤ (2 * (n + L) + 4) * L :=
      Nat.mul_le_mul (by omega) (by omega)
    have hparse : k + 1 + (i + 1) + ((2 * (n + k) + 4) * raw.length + 2 * k) +
        (1 + (i + 1)) + (2 * (n + k) + 2) ≤ circuitParseBudget n L := by
      rw [circuitParseBudget, Nat.mul_add _ L 1, Nat.mul_one,
      show 2 * (n + L) + 10 = (2 * (n + L) + 4) + 6 by omega,
      Nat.add_mul (2 * (n + L) + 4) 6 L]
      omega
    have hrev := circuit_code_bound C
    rw [hraw] at hrev
    change code.length ≤ circuitTokenBudget n L at hrev
    change k + 1 + (i + 1) + ((2 * (n + k) + 4) * raw.length + 2 * k) +
        (1 + (i + 1)) + (2 * (n + k) + 2) + 1 + (code.reverse.length + 1) ≤ circuitCompileBudget n L
    simp only [circuitCompileBudget, List.length_reverse]
    omega

/-- The timed compiler agrees with the original circuit decoder on its
successful outputs, including when a suffix follows the circuit. -/
theorem compile_decoded_circuit {n : Nat} {bits suffix : List Bool} {C : BooleanCircuit n}
    (h : ActualRankEncoding.readCircuit n bits = some (C, suffix)) :
    Nonempty (EvalsToInTime machine.step (circuitStart n bits)
      (some (circuitFinal C suffix)) (circuitCompileBudget n bits.length)) ∧
    machine.step (circuitFinal C suffix) = none := by
  rw [ActualRankEncoding.readCircuit_prefix h]
  obtain ⟨hexec, hhalt⟩ := compile_circuit_prefix C suffix
  exact ⟨widen hexec (compile_budget_mono n (by simp)), hhalt⟩

/-- The tokens left by the compiler can be passed directly to the evaluator
with a preloaded input. The two time bounds refer to the two machines. -/
theorem compiled_circuit_pipeline {n : Nat} {bits suffix : List Bool} {C : BooleanCircuit n}
    (h : ActualRankEncoding.readCircuit n bits = some (C, suffix)) (x : Transcript n) :
    ∃ compiled : Cfg,
      Nonempty (EvalsToInTime machine.step (circuitStart n bits) (some compiled)
        (circuitCompileBudget n bits.length)) ∧
      machine.step compiled = none ∧ compiled.stk .source = suffix ∧
      Nonempty (EvalsToInTime CircuitEvalTM.machine.step
        (CircuitEvalTM.ready (compiled.stk .program) (CircuitEvalTM.wireStore x) [])
        (some (CircuitEvalTM.circuitFinal C x)) (CircuitEvalTM.circuitTime C)) := by
  obtain ⟨hcompile, hhalt⟩ := compile_decoded_circuit h
  exact ⟨circuitFinal C suffix, hcompile, hhalt, rfl, (CircuitEvalTM.run_circuit C x).1⟩

private def RejectsIn (a : Cfg) (bound : Nat) : Prop :=
  ∃ s : Stacks, RunsIn a (config none clear s) bound

private theorem rejects_after {a b : Cfg} {p q r : Nat} (h : RunsIn a b p) (k : RejectsIn b q)
    (clock : p + q ≤ r) : RejectsIn a r := by
  obtain ⟨final, run⟩ := k
  exact ⟨final, widen (thenRun h run) clock⟩

private theorem reject_missing_unary (l : Label) (push : Stacks → Stacks)
    (step : ∀ s : Stacks, machine.step (ready l { s with source := true :: s.source }) =
      some (ready l { push s with source := s.source }))
    (eof : ∀ s : Stacks, machine.step (ready l { s with source := [] }) =
      some (config none clear { s with source := [] }))
    (s : Stacks) (bits : List Bool) (h : ThresholdEncoding.readUnary bits = none) :
    RejectsIn (ready l { s with source := bits }) (bits.length + 1) := by
  induction bits generalizing s with
  | nil => exact ⟨_, one (eof s)⟩
  | cons b rest ih =>
    cases b with
    | false => simp [ThresholdEncoding.readUnary] at h
    | true =>
      simp only [ThresholdEncoding.readUnary, Option.map_eq_none_iff] at h
      exact rejects_after (one (step { s with source := rest })) (ih (push { s with source := rest }) h)
        (by simp [Nat.add_left_comm])

private theorem reject_arity (s : Stacks) (d : Bool) (bits : List Bool)
    (h : ThresholdEncoding.readUnary bits = none) :
    RejectsIn (ready (.arity d) { s with source := bits }) (bits.length + 1) :=
  reject_missing_unary (.arity d) (fun f => { f with pending := .argument d :: f.pending })
    (fun f => arity_bit f d) (by intro f; compiler_step) s bits h

private theorem reject_index (s : Stacks) (n : Nat) (bits : List Bool)
    (h : ∀ i tail, ThresholdEncoding.readUnary bits = some (i, tail) → n ≤ i) :
    RejectsIn (ready .index { s with source := bits, width := List.replicate n () }) (bits.length + 1) := by
  induction bits generalizing s n with
  | nil =>
    exact ⟨_, one (show machine.step (ready .index { s with source := [], width := List.replicate n () }) =
      some (config none clear { s with source := [], width := List.replicate n () }) by compiler_step)⟩
  | cons b tail ih =>
    cases n with
    | zero =>
      have step : machine.step (ready .index { s with source := b :: tail, width := [] }) =
          some (config none clear { s with source := tail, width := [] }) := by
        cases b <;> compiler_step
      exact ⟨_, widen (one step) (by simp)⟩
    | succ n =>
      cases b with
      | false => exact False.elim (Nat.not_succ_le_zero n (h 0 tail rfl))
      | true =>
        have step := one (index_bit { s with source := tail, width := List.replicate n () })
        have tailRun := ih { s with scratch := () :: s.scratch } n (fun i rest hr => by
          have hi := h (i + 1) rest (by simp [ThresholdEncoding.readUnary, hr])
          omega)
        exact rejects_after step tailRun (by simp [Nat.add_left_comm])

private theorem reject_tag (s : Stacks) (bits : List Bool)
    (hlit : ∀ b tail, bits ≠ false :: false :: b :: tail)
    (hvar : ∀ tail, bits ≠ false :: true :: false :: tail)
    (hneg : ∀ tail, bits ≠ false :: true :: true :: tail)
    (hgroup : ∀ d tail, bits ≠ true :: false :: d :: tail) :
    RejectsIn (ready .parse { s with source := bits }) 1 := by
  rcases bits with _ | ⟨a, _ | ⟨b, _ | ⟨d, tail⟩⟩⟩
  · exact ⟨_, one (show machine.step (ready .parse { s with source := [] }) =
      some (config none clear { s with source := [] }) by compiler_step)⟩
  · refine ⟨{ s with source := [] }, one ?_⟩
    cases a <;> compiler_step
  · refine ⟨{ s with source := [] }, one ?_⟩
    cases a <;> cases b <;> compiler_step
  · cases a <;> cases b <;> cases d
    all_goals first
      | exact False.elim (hlit _ _ rfl)
      | exact False.elim (hvar _ rfl)
      | exact False.elim (hneg _ rfl)
      | exact False.elim (hgroup _ _ rfl)
      | exact ⟨{ s with source := _ :: tail }, one (by compiler_step)⟩

open ThresholdEncoding (readUnary readUnary_prefix readFormula readArguments) in
private theorem reject_formula_and_args (n : Nat) :
    (∀ fuel bits, bits.length ≤ fuel → readFormula n fuel bits = none → ∀ s : Stacks,
      RejectsIn (ready .parse { s with source := bits, width := List.replicate n (), scratch := [] })
        ((2 * n + 8) * (bits.length + 1))) ∧
    (∀ fuel count bits, bits.length ≤ fuel → readArguments n fuel count bits = none → ∀ (s : Stacks) (d : Bool),
      RejectsIn (ready .resume
        { s with
          source := bits
          width := List.replicate n ()
          scratch := []
          pending := List.replicate count (.argument d) ++ s.pending })
        ((2 * n + 8) * (bits.length + 1) + 1)) := by
  refine readFormula.mutual_induct
    (fun fuel bits => bits.length ≤ fuel → readFormula n fuel bits = none → ∀ s : Stacks,
      RejectsIn (ready .parse { s with source := bits, width := List.replicate n (), scratch := [] })
        ((2 * n + 8) * (bits.length + 1)))
    (fun fuel count bits => bits.length ≤ fuel → readArguments n fuel count bits = none →
      ∀ (s : Stacks) (d : Bool),
      RejectsIn (ready .resume
        { s with
          source := bits
          width := List.replicate n ()
          scratch := []
          pending := List.replicate count (.argument d) ++ s.pending })
        ((2 * n + 8) * (bits.length + 1) + 1))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro bits hf _ s
    have he : bits = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hf)
    subst bits
    obtain ⟨f, run⟩ := reject_tag { s with width := List.replicate n (), scratch := [] } [] (by simp)
      (by simp) (by simp) (by simp)
    exact ⟨f, widen run (by simp)⟩
  · intro fuel b rest _ h
    simp [readFormula.eq_2] at h
  · intro fuel rest _ h s
    have badIndex : ∀ i tail, readUnary rest = some (i, tail) → n ≤ i := by
      intro i tail hi
      by_contra! hlt
      simp [readFormula.eq_3, hi, hlt] at h
    refine rejects_after
      (one (index_step { s with source := rest, width := List.replicate n (), scratch := [] }))
      (reject_index { s with scratch := [] } n rest badIndex) ?_
    exact (by simp only [List.length_cons]; omega :
        1 + (rest.length + 1) ≤ (false :: true :: false :: rest).length + 1).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  · intro fuel rest ih hf h s
    have hr : readFormula n fuel rest = none := by
      cases he : readFormula n fuel rest with
      | none => rfl
      | some out => obtain ⟨p, tail⟩ := out; simp [readFormula.eq_4, he] at h
    refine rejects_after
      (one (negate_step { s with source := rest, width := List.replicate n (), scratch := [] }))
      (ih (by simp only [List.length_cons] at hf; omega) hr { s with pending := .negate :: s.pending }) ?_
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega
  · intro fuel d rest ih hf h s
    let frame : Stacks := { s with width := List.replicate n (), scratch := [] }
    have enter := one (group_step { frame with source := rest } d)
    let group : Stacks := { frame with pending := .neutral d :: s.pending, operators := .boundary :: s.operators }
    cases hu : readUnary rest with
    | none =>
      refine rejects_after enter (reject_arity group d rest hu) ?_
      exact (by simp only [List.length_cons]; omega :
          1 + (rest.length + 1) ≤ (true :: false :: d :: rest).length + 1).trans
        (Nat.le_mul_of_pos_left _ (by omega))
    | some out =>
      obtain ⟨k, body⟩ := out
      have hbad : readArguments n fuel k body = none := by
        cases ha : readArguments n fuel k body with
        | none => rfl
        | some result =>
          obtain ⟨children, tail⟩ := result
          simp [readFormula.eq_5, hu, ha] at h
      have he := readUnary_prefix hu
      have hlen : rest.length = k + 1 + body.length := by
        simp only [he, List.length_append, ThresholdEncoding.unary_length]
      have htail := ih k body (by simp only [List.length_cons] at hf; omega) hbad group d
      have harity := arity_run { group with source := body } d k
      rw [he] at enter
      have start := thenRun enter harity
      dsimp only at start
      rw [← he] at start
      refine rejects_after start htail ?_
      rw [show (true :: false :: d :: rest).length + 1 = (body.length + 1) + (k + 4) by
        simp only [List.length_cons, hlen]; omega,
        Nat.mul_add (2 * n + 8) (body.length + 1) (k + 4)]
      have hclock : k + 3 ≤ (2 * n + 8) * (k + 4) := by
        exact (by omega : k + 3 ≤ k + 4).trans (Nat.le_mul_of_pos_left _ (by omega))
      omega
  · intro bits fuel hlit hvar hneg hgroup _ _ s
    obtain ⟨f, run⟩ := reject_tag { s with width := List.replicate n (), scratch := [] }
      bits hlit hvar hneg hgroup
    exact ⟨f, widen run ((by omega : 1 ≤ 2 * n + 8).trans (Nat.le_mul_of_pos_right _ (by omega)))⟩
  · intro fuel bits _ h
    simp [readArguments.eq_1] at h
  · intro fuel bits count ihHead ihTail hf h s d
    let tail := List.replicate count (.argument d) ++ s.pending
    let frame : Stacks := { s with
      source := bits
      pending := tail
      width := List.replicate n ()
      scratch := [] }
    have enter := one (argument_step frame d)
    cases hr : readFormula n fuel bits with
    | none =>
      exact rejects_after enter (ihHead hf hr { frame with operators := .reduce d :: s.operators }) (by omega)
    | some out =>
      obtain ⟨p, rest⟩ := out
      have hb : readArguments n fuel count rest = none := by
        cases ha : readArguments n fuel count rest with
        | none => rfl
        | some out =>
          obtain ⟨children, suffix⟩ := out
          simp [readArguments.eq_2, hr, ha] at h
      have he := ThresholdEncoding.readFormula_prefix hr
      have hlen : bits.length = (encodeFormula p).length + rest.length := by rw [he, List.length_append]
      have hpos : 0 < (encodeFormula p).length := (ThresholdEncoding.formula_lengths p).1 |> Nat.zero_lt_of_lt
      have comp := compile_formula p { frame with source := rest, operators := .reduce d :: s.operators }
      have next := ihTail rest (by omega) hb
        { s with code := (formulaCode p.lower).reverse ++ s.code, operators := .reduce d :: s.operators } d
      dsimp only [frame] at enter comp
      rw [he] at enter
      have start := thenRun enter comp
      rw [← he] at start
      refine rejects_after start next ?_
      rw [hlen, Nat.add_assoc (encodeFormula p).length rest.length 1,
        Nat.mul_add (2 * n + 8) (encodeFormula p).length (rest.length + 1)]
      have hcost : 1 + (2 * n + 4) * (encodeFormula p).length ≤ (2 * n + 8) * (encodeFormula p).length := by
        rw [show 2 * n + 8 = (2 * n + 4) + 4 by omega]
        simp only [Nat.add_mul]
        omega
      omega

private def gateStart (s : Stacks) (width count : Nat) (bits : List Bool) : Cfg :=
  ready .resume
    { s with
      source := bits
      width := List.replicate width ()
      scratch := []
      pending := List.replicate count .gate ++ s.pending }

/-- Evaluate the decoder's gate sequence up to the first failure or up to
the source boundary returned by the decoder. -/
private theorem run_gate_fields (count n boundWidth : Nat) (bits : List Bool)
    (width : Fin count → Nat) (hw : ∀ i, width i = n + i.val) (hW : n + count ≤ boundWidth)
    (s : Stacks) :
    match ActualRankEncoding.readFields
        (fun i (bs : List Bool) => ThresholdEncoding.readFormula (width i) bs.length bs) bits with
    | none => RejectsIn (gateStart s n count bits) ((2 * boundWidth + 8) * (bits.length + 1) + 1)
    | some (_, suffix) =>
      suffix.length ≤ bits.length ∧ ∃ code, RunsIn (gateStart s n count bits)
        (ready .resume { s with source := suffix, width := List.replicate (n + count) (), scratch := [], code := code })
        ((2 * boundWidth + 8) * (bits.length - suffix.length)) := by
  induction count generalizing n bits s with
  | zero =>
    refine ⟨le_rfl, s.code, ?_⟩
    simpa [gateStart] using (show RunsIn
      (ready .resume { s with source := bits, width := List.replicate n (), scratch := [] })
      (ready .resume { s with source := bits, width := List.replicate n (), scratch := [] }) 0 from
      ⟨EvalsToInTime.refl machine.step _⟩)
  | succ count ih =>
    let tail := List.replicate count Task.gate ++ s.pending
    let frame : Stacks := { s with source := bits, width := List.replicate n (), scratch := [], pending := tail }
    have enter := one (gate_step frame)
    have hn : width 0 = n := hw 0
    have hrep : List.replicate (width 0) () = List.replicate n () := congrArg (fun t => List.replicate t ()) hn
    have htWidth (j : Fin count) : width j.succ = (n + 1) + j.val := by
      rw [hw]
      simp only [Fin.val_succ]
      omega
    rw [ActualRankEncoding.readFields.eq_2]
    cases hh : ThresholdEncoding.readFormula (width 0) bits.length bits with
    | none =>
      simp only [bind, Option.bind_none]
      have bad := (reject_formula_and_args (width 0)).1 bits.length bits le_rfl hh
        { frame with pending := .saveGate :: tail }
      rw [hrep] at bad
      exact rejects_after enter bad (by
        have hm : (2 * width 0 + 8) * (bits.length + 1) ≤ (2 * boundWidth + 8) * (bits.length + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega)
    | some head =>
      obtain ⟨p, rest⟩ := head
      have he := ThresholdEncoding.readFormula_prefix hh
      have hl : bits.length = (encodeFormula p).length + rest.length := by rw [he, List.length_append]
      have hlen : 1 ≤ (encodeFormula p).length := by have := (ThresholdEncoding.formula_lengths p).1; omega
      let code := (formulaCode p.lower).reverse ++ s.code
      have comp := compile_formula p { frame with source := rest, pending := .saveGate :: tail }
      rw [hrep] at comp
      have save := one (save_gate_step { frame with source := rest, code := code })
      dsimp only [frame] at enter comp
      rw [he] at enter
      have first := thenRun (thenRun enter comp) save
      dsimp only [frame] at first
      rw [← he] at first
      let next : Stacks := { s with code := .save :: code }
      have firstRun : RunsIn (gateStart s n (count + 1) bits) (gateStart next (n + 1) count rest)
          (1 + (2 * width 0 + 4) * (encodeFormula p).length + 1) := by
        simpa only [gateStart, next, List.replicate_succ, List.cons_append, tail, code] using first
      have budget : 1 + (2 * width 0 + 4) * (encodeFormula p).length + 1 ≤
          (2 * boundWidth + 8) * (encodeFormula p).length := by
        have hm : (2 * width 0 + 8) * (encodeFormula p).length ≤
            (2 * boundWidth + 8) * (encodeFormula p).length := Nat.mul_le_mul_right _ (by omega)
        apply le_trans _ hm
        rw [show 2 * width 0 + 8 = (2 * width 0 + 4) + 4 by omega]
        simp only [Nat.add_mul]
        omega
      have remaining := ih (n + 1) rest (fun j => width j.succ) htWidth (by omega) next
      cases hr : ActualRankEncoding.readFields
          (fun j (bs : List Bool) => ThresholdEncoding.readFormula (width j.succ) bs.length bs) rest with
      | none =>
        simp only [hr] at remaining
        simp only [hr, bind, Option.bind_some, Option.bind_none]
        refine rejects_after firstRun remaining ?_
        rw [hl, Nat.add_assoc (encodeFormula p).length rest.length 1,
          Nat.mul_add (2 * boundWidth + 8) (encodeFormula p).length (rest.length + 1)]
        omega
      | some out =>
        obtain ⟨gates, suffix⟩ := out
        simp only [hr] at remaining
        simp only [hr, bind, Option.bind_some, Option.pure_def]
        obtain ⟨hs, emitted, run⟩ := remaining
        refine ⟨by omega, emitted, widen
          (p := (1 + (2 * width 0 + 4) * (encodeFormula p).length + 1) +
            (2 * boundWidth + 8) * (rest.length - suffix.length)) ?_ ?_⟩
        · have h := thenRun firstRun run
          simpa only [next, show n + 1 + count = n + count.succ by omega] using h
        · rw [show bits.length - suffix.length = (encodeFormula p).length + (rest.length - suffix.length) by
              omega, Nat.mul_add]
          omega

private theorem reject_circuit_count (s : Stacks) (bits : List Bool) (h : ThresholdEncoding.readUnary bits = none) :
    RejectsIn (ready .countGates { s with source := bits }) (bits.length + 1) :=
  reject_missing_unary .countGates (fun f => { f with pending := .gate :: f.pending })
    gate_count_bit (by intro f; compiler_step) s bits h

private theorem reject_output_index (s : Stacks) (bits : List Bool) (h : ThresholdEncoding.readUnary bits = none) :
    RejectsIn (ready .readOutputIndex { s with source := bits }) (bits.length + 1) :=
  reject_missing_unary .readOutputIndex (fun f => { f with outputIndex := () :: f.outputIndex })
    output_index_bit (by intro f; compiler_step) s bits h

private theorem reject_decoded_circuit_run {n : Nat} {bits : List Bool}
    (h : ActualRankEncoding.readCircuit n bits = none) :
    RejectsIn (circuitStart n bits) (circuitParseBudget n bits.length) := by
  let start : Stacks := { width := List.replicate n (), pending := [.readOutput, .finishCircuit] }
  let rate := 2 * (n + bits.length) + 8
  have clock : rate * (bits.length + 1) ≤ circuitParseBudget n bits.length := by
    unfold circuitParseBudget
    have hm : rate * (bits.length + 1) ≤ (2 * (n + bits.length) + 10) * (bits.length + 1) :=
      Nat.mul_le_mul_right _ (by dsimp [rate]; omega)
    exact hm.trans (Nat.le_add_right _ _)
  cases hc : ThresholdEncoding.readUnary bits with
  | none =>
    obtain ⟨final, run⟩ := reject_circuit_count start bits hc
    exact ⟨final, widen run ((Nat.le_mul_of_pos_left _ (by dsimp [rate]; omega)).trans clock)⟩
  | some header =>
    obtain ⟨k, rest⟩ := header
    have hbits := ThresholdEncoding.readUnary_prefix hc
    let waitIndex : Stacks := { start with pending := List.replicate k .gate ++ start.pending }
    have count : RunsIn (circuitStart n bits) (ready .readOutputIndex { waitIndex with source := rest }) (k + 1) := by
      simpa only [circuitStart, hbits, waitIndex, start] using gate_count_run { start with source := rest } k
    have hl : bits.length = k + 1 + rest.length := ThresholdEncoding.readUnary_length hc
    cases hi : ThresholdEncoding.readUnary rest with
    | none =>
      exact rejects_after count (reject_output_index waitIndex rest hi) <|
        (by omega : k + 1 + (rest.length + 1) ≤ bits.length + 1).trans
          ((Nat.le_mul_of_pos_left _ (by dsimp [rate]; omega)).trans clock)
    | some index =>
      obtain ⟨i, body⟩ := index
      have wirePrefix := ThresholdEncoding.readUnary_prefix hi
      have hrest : rest.length = i + 1 + body.length := ThresholdEncoding.readUnary_length hi
      let frame : Stacks := { start with outputIndex := List.replicate i () }
      have readIndex :
          RunsIn (ready .readOutputIndex { waitIndex with source := rest }) (gateStart frame n k body) (i + 1) := by
        simpa only [gateStart, frame, waitIndex, start, wirePrefix, List.append_nil] using
          output_index_run { waitIndex with source := body } i
      have headerRun := thenRun count readIndex
      have gates := run_gate_fields k n (n + bits.length) body (fun j => n + j.val) (fun _ => rfl) (by omega) frame
      cases hg : ActualRankEncoding.readFields
          (fun (j : Fin k) (bs : List Bool) => ThresholdEncoding.readFormula (n + j.val) bs.length bs) body with
      | none =>
        rw [hg] at gates
        refine rejects_after headerRun gates (le_trans ?_ clock)
        have room : k + 1 + (i + 1) + 1 ≤ rate * (k + 1 + (i + 1)) := by
          have hm := Nat.mul_le_mul_right (k + 1 + (i + 1)) (show 2 ≤ rate by dsimp [rate]; omega)
          omega
        change k + 1 + (i + 1) + (rate * (body.length + 1) + 1) ≤ _
        rw [show bits.length + 1 = (body.length + 1) + (k + 1 + (i + 1)) by omega,
          Nat.mul_add rate (body.length + 1) (k + 1 + (i + 1))]
        omega
      | some read =>
        obtain ⟨fs, suffix⟩ := read
        rw [hg] at gates
        obtain ⟨hs, code, compiled⟩ := gates
        have bad : n + k ≤ i := by
          by_contra! hgood
          simp [ActualRankEncoding.readCircuit, hc, hi, hgood, hg] at h
        let out : Stacks := {
          source := suffix
          width := List.replicate (n + k) ()
          code := code
          pending := [.finishCircuit] }
        have replay := one (read_output_step { out with outputIndex := List.replicate i () })
        have restored := restore_output_run { out with source := false :: suffix } i
        have valid : ∀ j tail, ThresholdEncoding.readUnary (unary i ++ suffix) = some (j, tail) → n + k ≤ j := by
          intro j tail hj
          simp only [ThresholdEncoding.readUnary_encode, Option.some.injEq, Prod.mk.injEq] at hj
          omega
        have failed := reject_index out (n + k) (unary i ++ suffix) valid
        have rewind := thenRun replay restored
        have reconstruct : List.replicate i true ++ false :: suffix = unary i ++ suffix := by
          simp only [unary, List.append_assoc, List.singleton_append]
        dsimp only [out] at rewind
        rw [reconstruct] at rewind
        refine rejects_after (thenRun (thenRun headerRun compiled) rewind) failed (le_trans ?_ clock)
        have room : k + 1 + (i + 1) + (1 + (i + 1)) + ((unary i ++ suffix).length + 1) ≤
            rate * (k + 1 + (i + 1) + suffix.length + 1) := by
          have hm := Nat.mul_le_mul_right (k + 1 + (i + 1) + suffix.length + 1)
            (show 3 ≤ rate by dsimp [rate]; omega)
          simp only [List.length_append, ThresholdEncoding.unary_length]
          omega
        change k + 1 + (i + 1) + rate * (body.length - suffix.length) + (1 + (i + 1)) +
          ((unary i ++ suffix).length + 1) ≤ _
        rw [show bits.length + 1 = (body.length - suffix.length) + (k + 1 + (i + 1) + suffix.length + 1) by
          omega, Nat.mul_add rate (body.length - suffix.length)]
        omega

/-- Every circuit rejected by the raw decoder reaches the rejecting halt
within the parse budget, including malformed formulas and wire indices. -/
theorem reject_decoded_circuit {n : Nat} {bits : List Bool} (h : ActualRankEncoding.readCircuit n bits = none) :
    ∃ s : Stacks, Nonempty (EvalsToInTime machine.step (circuitStart n bits)
      (some (config none clear s)) (circuitParseBudget n bits.length)) :=
  reject_decoded_circuit_run h

end NPOracle.FormulaCompilerTM
