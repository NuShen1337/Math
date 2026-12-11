import Theoretical.Rank.RankSignInstanceTMModel
import Theoretical.Rank.RankSignRowTM

namespace NPOracle.RankSignInstanceTM

open Turing StateTransition

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (a b : Cfg) (time : Nat) : Prop := Nonempty (EvalsToInTime step a (some b) time)

private theorem one {a b : Cfg} (h : step a = some b) : RunsIn a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {a b c : Cfg} {p q : Nat} (h : RunsIn a b p) (k : RunsIn b c q) :
    RunsIn a c (p + q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q a b (some c) h k⟩

private theorem widen {a b : Cfg} {p q : Nat} (h : RunsIn a b p) (hp : p ≤ q) : RunsIn a b q := by
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans hp⟩⟩

private def ready (l : Label) (ok : Bool) (s : Stacks) (r : RankSignRowTM.Stacks)
    (field : List RankInstanceTM.Token := []) : Cfg :=
  config (some l) (status ok) s (RankSignRowTM.stores r (RankSignRowTM.fieldStacks field))

private def rowImage (ok : Bool) (s : Stacks) (c : RankSignRowTM.Cfg) : Cfg :=
  config (some (c.l.elim .afterRow Label.row)) { status ok with row := c.var } s c.stk

private theorem row_update (s : Stacks) (r : ∀ k, List (RankSignRowTM.Alphabet k))
    (k : RankSignRowTM.Stack) (w : List (RankSignRowTM.Alphabet k)) :
    Function.update (stores s r) (.row k) w = stores s (Function.update r k w) := by
  funext j
  cases j with
  | row j =>
    by_cases h : j = k
    · subst j; simp [stores]
    · have ne : Stack.row j ≠ .row k := fun e => h (Stack.row.inj e)
      simp [stores, Function.update_of_ne ne, Function.update_of_ne h]
  | rows | usedRows | width | usedWidth | reversedSigns | program | reversedField => simp [stores, Function.update]

private theorem row_aux (ok : Bool) (s : Stacks) (q : RankSignRowTM.Code)
    (r : RankSignRowTM.Register) (p : ∀ k, List (RankSignRowTM.Alphabet k)) :
    TM2.stepAux (liftRow q) { status ok with row := r } (stores s p) =
      rowImage ok s (TM2.stepAux q r p) := by
  induction q generalizing r p with
  | push k f q ih =>
    simp only [liftRow, TM2.stepAux]
    exact (congrArg (TM2.stepAux (liftRow q) _) (row_update s p k (f r :: p k))).trans (ih _ _)
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [liftRow, TM2.stepAux]
    exact (congrArg (TM2.stepAux (liftRow q) _) (row_update s p k (p k).tail)).trans (ih _ _)
  | load f q ih => exact ih _ _
  | branch f p q hp hq => cases hf : f r <;> simp [liftRow, TM2.stepAux, hf, hp, hq]
  | goto f => rfl
  | halt => rfl

private theorem row_step_lift (ok : Bool) (s : Stacks) {a b : RankSignRowTM.Cfg}
    (h : RankSignRowTM.machine.step a = some b) : step (rowImage ok s a) = some (rowImage ok s b) := by
  cases a with
  | mk l r p =>
    cases l with
    | none => cases h
    | some l =>
      change some (TM2.stepAux (RankSignRowTM.instructions l) r p) = some b at h
      cases h
      exact congrArg some (row_aux ok s (RankSignRowTM.instructions l) r p)

private def restoreLabel (padding : Bool) : Label := if padding then .restorePadding else .restoreRows
private def afterRestore (padding : Bool) : Label := if padding then .nextField else .planeRow

local macro "instance_step" : tactic =>
  `(tactic| simp [step, ready, config, stores, rowImage, status, instructions, jump, reject, popUnit,
    restoreLabel, afterRestore, fieldStack, isInstruction, RankSignRowTM.start, RankSignRowTM.ready,
    RankSignRowTM.final, RankSignRowTM.config, RankSignRowTM.stores, RankSignRowTM.fieldStacks,
    RankCoordinateTM.stores, RankRowTM.start, RankRowTM.withEval, RankRowTM.config, RankRowTM.stores,
    Option.elim, TM2.step, TM2.stepAux, Function.update] <;> congr <;> funext k <;>
    cases k with
    | row k => cases k with
      | part b => cases b <;> rfl
      | coordinate k => cases k with
        | row k => cases k <;> rfl
        | assignment | scratch => rfl
      | positive | negative | scratch => rfl
    | rows | usedRows | width | usedWidth | reversedSigns | program | reversedField => rfl)

private theorem copy_width_bit (s : Stacks) (r : RankSignRowTM.Stacks) :
    step (ready .copyWidth true { s with rows := () :: s.rows } r) =
      some (ready .copyWidth true { s with usedRows := () :: s.usedRows, width := () :: s.width } r) := by
  instance_step

private theorem copy_width_end (s : Stacks) (r : RankSignRowTM.Stacks) :
    step (ready .copyWidth true { s with rows := [] } r) =
      some (ready .restoreRows true { s with rows := [] } r) := by instance_step

private theorem restore_rows_bit (padding ok : Bool) (s : Stacks) (r : RankSignRowTM.Stacks) :
    step (ready (restoreLabel padding) ok { s with usedRows := () :: s.usedRows } r) =
      some (ready (restoreLabel padding) ok { s with rows := () :: s.rows } r) := by
  cases padding <;> instance_step

private theorem restore_rows_end (padding ok : Bool) (s : Stacks) (r : RankSignRowTM.Stacks) :
    step (ready (restoreLabel padding) ok { s with usedRows := [] } r) =
      some (ready (afterRestore padding) ok { s with usedRows := [] } r) := by
  cases padding <;> instance_step

private theorem plane_row_bit (s : Stacks) (r : RankSignRowTM.Stacks) :
    step (ready .planeRow true { s with rows := () :: s.rows } r) =
      some (ready .planeColumn true { s with usedRows := () :: s.usedRows } r) := by instance_step

private theorem plane_row_end (s : Stacks) (r : RankSignRowTM.Stacks) :
    step (ready .planeRow true { s with rows := [] } r) =
      some (ready .writePositive true { s with rows := [] } r) := by instance_step

private theorem plane_column_bit (s : Stacks) (r : RankSignRowTM.Stacks) (b : Bool) :
    step (ready .planeColumn true { s with width := () :: s.width } { r with negative := b :: r.negative }) =
      some (ready .planeColumn true { s with usedWidth := () :: s.usedWidth, reversedSigns := b :: s.reversedSigns }
        r) := by instance_step

private theorem plane_column_end (s : Stacks) (r : RankSignRowTM.Stacks) :
    step (ready .planeColumn true { s with width := [] } r) =
      some (ready .restoreWidth true { s with width := [] } r) := by instance_step

private theorem restore_width_bit (s : Stacks) (r : RankSignRowTM.Stacks) :
    step (ready .restoreWidth true { s with usedWidth := () :: s.usedWidth } r) =
      some (ready .restoreWidth true { s with width := () :: s.width } r) := by instance_step

private theorem restore_width_end (s : Stacks) (r : RankSignRowTM.Stacks) :
    step (ready .restoreWidth true { s with usedWidth := [] } r) =
      some (ready .planeRow true { s with usedWidth := [] } r) := by instance_step

private theorem write_positive_bit (s : Stacks) (r : RankSignRowTM.Stacks) (b : Bool) :
    step (ready .writePositive true { s with reversedSigns := b :: s.reversedSigns } r) =
      some (ready .writePositive true s { r with positive := b :: r.positive }) := by instance_step

private theorem write_positive_end (s : Stacks) (r : RankSignRowTM.Stacks) :
    step (ready .writePositive true { s with reversedSigns := [] } r) =
      some (ready .restorePadding true { s with reversedSigns := [] } r) := by instance_step

private theorem replicate_push (n : Nat) (xs : List Unit) :
    List.replicate n () ++ () :: xs = List.replicate (n + 1) () ++ xs := by
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem copy_width_run (s : Stacks) (r : RankSignRowTM.Stacks) (n : Nat) :
    RunsIn (ready .copyWidth true { s with rows := List.replicate n () } r)
      (ready .restoreRows true
        { s with rows := [], usedRows := List.replicate n () ++ s.usedRows, width := List.replicate n () ++ s.width } r)
      (n + 1) := by
  induction n generalizing s with
  | zero => exact one (copy_width_end s r)
  | succ n ih =>
    have first := one (copy_width_bit { s with rows := List.replicate n () } r)
    have rest := ih { s with usedRows := () :: s.usedRows, width := () :: s.width }
    simpa only [replicate_push, List.replicate_succ, Nat.add_comm 1 (n + 1)] using thenRun first rest

private theorem restore_rows_run (padding ok : Bool) (s : Stacks) (r : RankSignRowTM.Stacks) (n : Nat) :
    RunsIn (ready (restoreLabel padding) ok { s with usedRows := List.replicate n () } r)
      (ready (afterRestore padding) ok { s with usedRows := [], rows := List.replicate n () ++ s.rows } r) (n + 1) := by
  induction n generalizing s with
  | zero => exact one (restore_rows_end padding ok s r)
  | succ n ih =>
    have first := one (restore_rows_bit padding ok { s with usedRows := List.replicate n () } r)
    simpa only [replicate_push, List.replicate_succ, Nat.add_comm 1 (n + 1)] using
      thenRun first (ih { s with rows := () :: s.rows })

private theorem restore_width_run (s : Stacks) (r : RankSignRowTM.Stacks) (n : Nat) :
    RunsIn (ready .restoreWidth true { s with usedWidth := List.replicate n () } r)
      (ready .planeRow true { s with usedWidth := [], width := List.replicate n () ++ s.width } r) (n + 1) := by
  induction n generalizing s with
  | zero => exact one (restore_width_end s r)
  | succ n ih =>
    have first := one (restore_width_bit { s with usedWidth := List.replicate n () } r)
    simpa only [replicate_push, List.replicate_succ, Nat.add_comm 1 (n + 1)] using
      thenRun first (ih { s with width := () :: s.width })

private theorem plane_column_run (s : Stacks) (r : RankSignRowTM.Stacks) (bits : List Bool) :
    RunsIn (ready .planeColumn true { s with width := List.replicate bits.length () }
      { r with negative := bits ++ r.negative })
      (ready .restoreWidth true
        { s with
          width := [], usedWidth := List.replicate bits.length () ++ s.usedWidth,
          reversedSigns := bits.reverse ++ s.reversedSigns } r) (bits.length + 1) := by
  induction bits generalizing s with
  | nil => exact one (plane_column_end s r)
  | cons b bits ih =>
    have first := one (plane_column_bit { s with width := List.replicate bits.length () }
      { r with negative := bits ++ r.negative } b)
    simpa only [List.length_cons, List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.nil_append, replicate_push, List.replicate_succ, Nat.add_comm 1 (bits.length + 1)] using
      thenRun first (ih { s with usedWidth := () :: s.usedWidth, reversedSigns := b :: s.reversedSigns })

private theorem write_positive_run (s : Stacks) (r : RankSignRowTM.Stacks) (bits : List Bool) :
    RunsIn (ready .writePositive true { s with reversedSigns := bits } r)
      (ready .restorePadding true { s with reversedSigns := [] } { r with positive := bits.reverse ++ r.positive })
      (bits.length + 1) := by
  induction bits generalizing r with
  | nil => exact one (write_positive_end s r)
  | cons b bits ih =>
    have first := one (write_positive_bit { s with reversedSigns := bits } r b)
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (bits.length + 1)] using thenRun first (ih { r with positive := b :: r.positive })

private theorem plane_rows_run (s : Stacks) (r : RankSignRowTM.Stacks) (n count : Nat)
    (bits : List Bool) (h : bits.length = count * n) :
    RunsIn (ready .planeRow true { s with rows := List.replicate count (), width := List.replicate n (), usedWidth := [] }
      { r with negative := bits ++ r.negative })
      (ready .writePositive true
        { s with
          rows := [], usedRows := List.replicate count () ++ s.usedRows, width := List.replicate n (), usedWidth := [],
          reversedSigns := bits.reverse ++ s.reversedSigns } r) (count * (2 * n + 3) + 1) := by
  induction count generalizing s bits with
  | zero =>
    have hb : bits = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst bits
    simpa only [List.replicate_zero, List.nil_append, List.reverse_nil, Nat.zero_mul, Nat.zero_add] using
      one (plane_row_end { s with width := List.replicate n (), usedWidth := [] } r)
  | succ count ih =>
    let front := bits.take n
    let rest := bits.drop n
    have hfront : front.length = n := List.length_take_of_le (by rw [h, Nat.succ_mul]; omega)
    have hrest : rest.length = count * n := by simp [rest, h, Nat.succ_mul]
    have split : front ++ rest = bits := List.take_append_drop _ _
    let frame := { s with
      rows := List.replicate count (), usedRows := () :: s.usedRows, width := List.replicate n (), usedWidth := [] }
    let inputs := { r with negative := rest ++ r.negative }
    have enter := one (plane_row_bit { frame with usedRows := s.usedRows } { r with negative := bits ++ r.negative })
    have columns := plane_column_run frame inputs front
    have finish := restore_width_run { frame with width := [], reversedSigns := front.reverse ++ s.reversedSigns } inputs n
    have next := ih { frame with reversedSigns := front.reverse ++ s.reversedSigns } rest hrest
    dsimp only [frame, inputs] at enter columns finish next
    simp only [hfront, List.append_nil, ← List.append_assoc, split] at columns
    simp only [List.append_nil] at finish
    have all := thenRun enter (thenRun columns (thenRun finish next))
    rw [replicate_push, ← List.append_assoc, ← List.reverse_append, split] at all
    exact widen all (by rw [Nat.add_mul, Nat.one_mul]; omega)

private def prepared (n : Nat) (program : List RankInstanceTM.Token) (positive negative : List Bool) : Cfg :=
  ready .nextField true { rows := List.replicate n (), width := List.replicate n (), program := program }
    { positive := positive, negative := negative }

private theorem prepare_run (n : Nat) (program : List RankInstanceTM.Token) (positive negative : List Bool)
    (hp : positive.length = n * n) :
    RunsIn (start n program (positive ++ negative)) (prepared n program positive negative) (n * (3 * n + 6) + 5) := by
  let s : Stacks := { program := program }
  let rs : RankSignRowTM.Stacks := { negative := positive ++ negative }
  let r : RankSignRowTM.Stacks := { negative := negative }
  have copy := copy_width_run s rs n
  simp only [s, List.append_nil] at copy
  have restore := restore_rows_run false true { s with width := List.replicate n () } rs n
  simp only [restoreLabel, afterRestore, Bool.false_eq_true, ite_false, s, List.append_nil] at restore
  have plane := plane_rows_run s r n n positive hp
  simp only [s, r, List.append_nil] at plane
  let split := { s with usedRows := List.replicate n (), width := List.replicate n () }
  have write := write_positive_run split r positive.reverse
  simp only [List.reverse_reverse, List.length_reverse, hp, r, List.append_nil] at write
  have finish := restore_rows_run true true { s with width := List.replicate n () }
    { positive := positive, negative := negative } n
  simp only [restoreLabel, afterRestore, ite_true, s, List.append_nil] at finish
  have all := thenRun copy (thenRun restore (thenRun plane (thenRun write finish)))
  exact widen all (by nlinarith)

private theorem next_field (s : Stacks) (r : RankSignRowTM.Stacks) (ok : Bool) (code : List RankInstanceTM.Token) :
    step (ready .nextField ok { s with rows := () :: s.rows, program := .boundary :: code } r) =
      some (ready .readField ok { s with rows := () :: s.rows, program := code, reversedField := .boundary :: s.reversedField } r) := by
  instance_step

private theorem next_end (s : Stacks) (r : RankSignRowTM.Stacks) (ok : Bool) :
    step (ready .nextField ok { s with rows := [] } r) =
      some (config none (status ok) { s with rows := [] } (RankSignRowTM.stores r (RankSignRowTM.fieldStacks []))) := by
  instance_step

private theorem read_inst (s : Stacks) (r : RankSignRowTM.Stacks) (ok : Bool) (t : CircuitEvalTM.Token) :
    step (ready .readField ok { s with program := .instruction t :: s.program } r) =
      some (ready .readField ok { s with reversedField := .instruction t :: s.reversedField } r) := by
  instance_step

private theorem read_boundary (s : Stacks) (r : RankSignRowTM.Stacks) (ok : Bool)
    (h : ∃ tail, s.program = .boundary :: tail) :
    step (ready .readField ok s r) = some (ready .installField ok s r) := by
  obtain ⟨tail, ht⟩ := h
  cases s
  simp only at ht
  subst_vars
  instance_step

private theorem install_bit (s : Stacks) (r : RankSignRowTM.Stacks) (ok : Bool)
    (t : RankInstanceTM.Token) (field : List RankInstanceTM.Token) :
    step (ready .installField ok { s with reversedField := t :: s.reversedField } r field) =
      some (ready .installField ok s r (t :: field)) := by instance_step

private theorem install_end (s : Stacks) (ok : Bool) (n : Nat) (positive negative : List Bool)
    (field : List RankInstanceTM.Token) :
    step (ready .installField ok { s with reversedField := [] }
      { positive := positive, negative := negative, future := List.replicate n () } field) =
      some (rowImage ok { s with reversedField := [] } (RankSignRowTM.start n field positive negative)) := by
  instance_step

private theorem after_row (s : Stacks) (ok result : Bool) (n : Nat) (positive negative : List Bool)
    (field : List RankInstanceTM.Token) :
    step (rowImage ok s (RankSignRowTM.final n field positive negative result)) =
      some (ready .clearField (ok && result) s
        { positive := positive, negative := negative, past := List.replicate n () } field) := by instance_step

private theorem clear_field_bit (s : Stacks) (r : RankSignRowTM.Stacks) (ok : Bool)
    (t : RankInstanceTM.Token) (field : List RankInstanceTM.Token) :
    step (ready .clearField ok s r (t :: field)) = some (ready .clearField ok s r field) := by instance_step

private theorem clear_field_end (s : Stacks) (r : RankSignRowTM.Stacks) (ok : Bool) :
    step (ready .clearField ok s r) = some (ready .skipPadding ok s r) := by instance_step

private theorem padding_bit (s : Stacks) (r : RankSignRowTM.Stacks) (ok p n : Bool) :
    step (ready .skipPadding ok { s with rows := () :: s.rows }
      { r with positive := p :: r.positive, negative := n :: r.negative }) =
      some (ready .skipPadding ok { s with usedRows := () :: s.usedRows } r) := by instance_step

private theorem padding_end (s : Stacks) (r : RankSignRowTM.Stacks) (ok : Bool) :
    step (ready .skipPadding ok { s with rows := [], usedRows := () :: s.usedRows } r) =
      some (ready .advanceArity ok { s with rows := [] } r) := by instance_step

private theorem arity_bit (s : Stacks) (r : RankSignRowTM.Stacks) (ok : Bool) :
    step (ready .advanceArity ok s { r with past := () :: r.past }) =
      some (ready .advanceArity ok s { r with future := () :: r.future }) := by instance_step

private theorem arity_end (s : Stacks) (r : RankSignRowTM.Stacks) (ok : Bool) :
    step (ready .advanceArity ok s { r with past := [] }) =
      some (ready .restorePadding ok s { r with past := [], future := () :: r.future }) := by instance_step

private theorem read_field_run (s : Stacks) (r : RankSignRowTM.Stacks) (ok : Bool) (code : List CircuitEvalTM.Token)
    (h : ∃ tail, s.program = .boundary :: tail) :
    RunsIn (ready .readField ok { s with program := code.map .instruction ++ s.program } r)
      (ready .installField ok { s with reversedField := (code.map .instruction).reverse ++ s.reversedField } r)
      (code.length + 1) := by
  induction code generalizing s with
  | nil => exact one (read_boundary s r ok h)
  | cons t code ih =>
    have first := one (read_inst { s with program := code.map .instruction ++ s.program } r ok t)
    have rest := ih { s with reversedField := .instruction t :: s.reversedField } h
    simpa only [List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.nil_append, List.length_cons, Nat.add_comm 1 (code.length + 1)] using thenRun first rest

private theorem install_field_run (s : Stacks) (ok : Bool) (n : Nat) (positive negative : List Bool)
    (source field : List RankInstanceTM.Token) :
    RunsIn (ready .installField ok { s with reversedField := source }
      { positive := positive, negative := negative, future := List.replicate n () } field)
      (rowImage ok { s with reversedField := [] } (RankSignRowTM.start n (source.reverse ++ field) positive negative))
      (source.length + 1) := by
  induction source generalizing field with
  | nil => exact one (install_end s ok n positive negative field)
  | cons t tail ih =>
    have first := one (install_bit { s with reversedField := tail }
      { positive := positive, negative := negative, future := List.replicate n () } ok t field)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (tail.length + 1)] using thenRun first (ih (t :: field))

private theorem load_field_run {n : Nat} (C : BooleanCircuit n) (s : Stacks) (ok : Bool) (positive negative : List Bool)
    (h : ∃ tail, s.program = .boundary :: tail) :
    let code := RankInstanceTM.fieldCode C
    RunsIn (ready .nextField ok { s with rows := () :: s.rows, program := code ++ s.program, reversedField := [] }
      { positive := positive, negative := negative, future := List.replicate n () })
      (rowImage ok { s with rows := () :: s.rows, reversedField := [] } (RankSignRowTM.start n code positive negative))
      (2 * code.length + 2) := by
  let code := CircuitEvalTM.circuitCode C
  let r : RankSignRowTM.Stacks := { positive := positive, negative := negative, future := List.replicate n () }
  let frame := { s with rows := () :: s.rows, reversedField := [] }
  have enter := one (next_field { s with reversedField := [] } r ok (code.map .instruction ++ s.program))
  have read := read_field_run { frame with reversedField := [.boundary] } r ok code h
  have install := install_field_run frame ok n positive negative (RankInstanceTM.fieldCode C).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at install
  have same : (code.map RankInstanceTM.Token.instruction).reverse ++ [.boundary] =
      (RankInstanceTM.fieldCode C).reverse := by simp [RankInstanceTM.fieldCode, code]
  dsimp only [frame] at read
  rw [same] at read
  exact widen (thenRun enter (thenRun read install)) (by simp [RankInstanceTM.fieldCode, code]; omega)

private theorem clear_field_run (s : Stacks) (r : RankSignRowTM.Stacks) (ok : Bool) (field : List RankInstanceTM.Token) :
    RunsIn (ready .clearField ok s r field) (ready .skipPadding ok s r) (field.length + 1) := by
  induction field with
  | nil => exact one (clear_field_end s r ok)
  | cons t field ih =>
    simpa only [List.length_cons, Nat.add_comm 1 (field.length + 1)] using
      thenRun (one (clear_field_bit s r ok t field)) ih

private theorem padding_run (s : Stacks) (r : RankSignRowTM.Stacks) (ok : Bool) (positive negative : List Bool)
    (h : positive.length = negative.length) :
    RunsIn (ready .skipPadding ok { s with rows := List.replicate positive.length () }
      { r with positive := positive ++ r.positive, negative := negative ++ r.negative })
      (ready .skipPadding ok { s with rows := [], usedRows := List.replicate positive.length () ++ s.usedRows } r)
      positive.length := by
  induction positive generalizing s negative with
  | nil =>
    have hn : negative = [] := List.length_eq_zero_iff.mp (by simpa using h.symm)
    subst negative
    exact ⟨EvalsToInTime.refl step _⟩
  | cons p positive ih =>
    obtain _ | ⟨n, negative⟩ := negative
    · simp at h
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have first := one (padding_bit { s with rows := List.replicate positive.length () }
        { r with positive := positive ++ r.positive, negative := negative ++ r.negative } ok p n)
      have rest := ih { s with usedRows := () :: s.usedRows } negative h
      simpa only [List.length_cons, List.cons_append, replicate_push, List.replicate_succ,
        Nat.add_comm 1 positive.length] using thenRun first rest

private theorem advance_arity_run (s : Stacks) (r : RankSignRowTM.Stacks) (ok : Bool) (n : Nat) :
    RunsIn (ready .advanceArity ok s { r with past := List.replicate n () })
      (ready .restorePadding ok s { r with past := [], future := List.replicate (n + 1) () ++ r.future }) (n + 1) := by
  induction n generalizing r with
  | zero => exact one (arity_end s r ok)
  | succ n ih =>
    have first := one (arity_bit s { r with past := List.replicate n () } ok)
    have rest := ih { r with future := () :: r.future }
    have all := thenRun first rest
    rw [replicate_push (n + 1)] at all
    simpa only [List.replicate_succ, Nat.add_comm 1 (n + 1)] using all

private def fieldTest (I : ActualRankEncoding.Instance) (i : Fin I.queries) : Bool :=
  (List.finRange i.val).all fun j => RankSign.scanCoordinate (I.localCircuit i) j (I.signs.positive i j) (I.signs.negative i j)

private def beforeField (n index : Nat) (program : List RankInstanceTM.Token) (positive negative : List Bool)
    (ok : Bool) : Cfg :=
  ready .nextField ok { rows := List.replicate (n - index) (), width := List.replicate n (), program := program }
    { positive := positive.drop (index * n), negative := negative.drop (index * n), future := List.replicate index () }

private theorem run_one_field (I : ActualRankEncoding.Instance) (i : Fin I.queries) (positive negative : List Bool)
    (hp : positive.length = I.queries * I.queries) (hn : negative.length = I.queries * I.queries)
    (hs : ThresholdEncoding.readSigns I.queries (positive ++ negative) = I.signs) (ok : Bool)
    (suffix : List RankInstanceTM.Token) (hSuffix : ∃ tail, suffix = .boundary :: tail) :
    let C := I.localCircuit i
    RunsIn (beforeField I.queries i.val (RankInstanceTM.fieldCode C ++ suffix) positive negative ok)
      (beforeField I.queries (i.val + 1) suffix positive negative (ok && fieldTest I i)) (fieldTime I.queries C) := by
  let n := I.queries
  let C := I.localCircuit i
  let code := RankInstanceTM.fieldCode C
  let result := fieldTest I i
  let left := n - (i.val + 1)
  let pad := n - i.val
  let offset := i.val * n
  let padStart := offset + i.val
  let nextStart := (i.val + 1) * n
  have padSucc : pad = left + 1 := by dsimp only [pad, left, n]; omega
  have padEnd : padStart + pad = nextStart := by
    dsimp only [padStart, offset, nextStart, pad]
    rw [Nat.add_mul, Nat.one_mul]; dsimp only [n]; omega
  have within : nextStart ≤ n * n := Nat.mul_le_mul_right n i.isLt
  let frame : Stacks := { rows := List.replicate left (), width := List.replicate n (), program := suffix }
  let working := { frame with rows := () :: frame.rows }
  have enter := load_field_run C frame ok (positive.drop offset) (negative.drop offset) hSuffix
  have row := RankSignRowTM.run_raw_row I i positive negative hp hn hs
  have evaluate := map_timed_run (rowImage ok working) (fun _ _ => row_step_lift ok working) row
  have combine := one (after_row working ok result i.val (positive.drop padStart) (negative.drop padStart) code)
  let pending : RankSignRowTM.Stacks :=
    { positive := positive.drop padStart, negative := negative.drop padStart, past := List.replicate i.val () }
  have clear := clear_field_run working pending (ok && result) code
  let rest : RankSignRowTM.Stacks :=
    { positive := positive.drop nextStart, negative := negative.drop nextStart, past := List.replicate i.val () }
  have padPlan (plane : List Bool) (length : plane.length = n * n) : ((plane.drop padStart).take pad).length = pad := by
    apply List.length_take_of_le
    rw [List.length_drop, length]
    omega
  have consume (plane : List Bool) : (plane.drop padStart).take pad ++ plane.drop nextStart = plane.drop padStart := by
    calc
      _ = (plane.drop padStart).take pad ++ (plane.drop padStart).drop pad := by rw [List.drop_drop, padEnd]
      _ = _ := List.take_append_drop _ _
  have padLoop := padding_run { frame with usedRows := [] } rest (ok && result)
    ((positive.drop padStart).take pad) ((negative.drop padStart).take pad) ((padPlan positive hp).trans (padPlan negative hn).symm)
  dsimp only [rest] at padLoop
  simp only [padPlan positive hp, consume, List.append_nil] at padLoop
  simp only [padSucc, List.replicate_succ] at padLoop
  let remaining := { frame with rows := [], usedRows := List.replicate left () }
  have padDone := one (padding_end remaining rest (ok && result))
  have arity := advance_arity_run remaining rest (ok && result) i.val
  simp only [rest, List.append_nil] at arity
  have restore := restore_rows_run true (ok && result) { frame with rows := [] }
    { rest with past := [], future := List.replicate (i.val + 1) () } left
  simp only [restoreLabel, afterRestore, ite_true, List.append_nil] at restore
  have all := thenRun enter (thenRun evaluate (thenRun combine (thenRun clear
    (thenRun padLoop (thenRun padDone (thenRun arity restore))))))
  dsimp only
  change RunsIn (beforeField n i.val (code ++ suffix) positive negative ok)
    (beforeField n (i.val + 1) suffix positive negative (ok && result)) (fieldTime n C)
  simp only [beforeField, show n - i.val = left + 1 from padSucc, List.replicate_succ]
  exact widen (q := fieldTime n C) all (by unfold fieldTime; dsimp only [left, n, C, code]; have := i.isLt; omega)

private def remainingProgram (I : ActualRankEncoding.Instance) (indices : List (Fin I.queries)) : List RankInstanceTM.Token :=
  indices.flatMap (fun i => RankInstanceTM.fieldCode (I.localCircuit i)) ++ RankInstanceTM.fieldCode I.outputCircuit

private theorem remaining_boundary (I : ActualRankEncoding.Instance) (indices : List (Fin I.queries)) :
    ∃ tail, remainingProgram I indices = .boundary :: tail := by
  cases indices <;> simp [remainingProgram, RankInstanceTM.fieldCode]

private theorem remaining_cons {n j : Nat} (hj : j < n) :
    (List.finRange n).drop j = ⟨j, hj⟩ :: (List.finRange n).drop (j + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hj), List.getElem_finRange]
  rfl

private theorem run_fields (I : ActualRankEncoding.Instance) (positive negative : List Bool)
    (hp : positive.length = I.queries * I.queries) (hn : negative.length = I.queries * I.queries)
    (hs : ThresholdEncoding.readSigns I.queries (positive ++ negative) = I.signs)
    (count index : Nat) (hcount : index + count = I.queries) (ok : Bool) :
    let todo := (List.finRange I.queries).drop index
    RunsIn (beforeField I.queries index (remainingProgram I todo) positive negative ok)
      (final I (ok && todo.all (fieldTest I))) ((todo.map fun i => fieldTime I.queries (I.localCircuit i)).sum + 1) := by
  induction count generalizing index ok with
  | zero =>
    have hx : index = I.queries := by omega
    subst index
    rw [show (List.finRange I.queries).drop I.queries = [] from List.drop_of_length_le (by simp)]
    have hp' : positive.drop (I.queries * I.queries) = [] := List.drop_of_length_le hp.le
    have hn' : negative.drop (I.queries * I.queries) = [] := List.drop_of_length_le hn.le
    simpa only [beforeField, remainingProgram, Nat.sub_self, List.replicate_zero, hp', hn',
      List.flatMap_nil, List.nil_append, List.all_nil, Bool.and_true, List.map_nil, List.sum_nil, Nat.zero_add,
      final] using one (next_end { width := List.replicate I.queries (), program := RankInstanceTM.fieldCode I.outputCircuit }
        { future := List.replicate I.queries () } ok)
  | succ count ih =>
    have lt : index < I.queries := by omega
    let i : Fin I.queries := ⟨index, lt⟩
    let todo := (List.finRange I.queries).drop (index + 1)
    rw [remaining_cons lt]
    have first := run_one_field I i positive negative hp hn hs ok (remainingProgram I todo) (remaining_boundary I todo)
    have rest := ih (index + 1) (by omega) (ok && fieldTest I i)
    simpa only [remainingProgram, List.flatMap_cons, List.append_assoc, List.all_cons, Bool.and_assoc,
      List.map_cons, List.sum_cons, Nat.add_assoc] using thenRun first rest

/-- Starting with the instance compiler's complete program and raw sign
tables, the machine halts with the original sign decision and the untouched output field. -/
theorem run_instance (I : ActualRankEncoding.Instance) (signs : List Bool)
    (length : signs.length = 2 * (I.queries * I.queries))
    (hSigns : ThresholdEncoding.readSigns I.queries signs = I.signs) :
    Nonempty (EvalsToInTime machine.step (start I.queries (RankInstanceTM.instanceCode I) signs)
      (some (final I (ActualRankEncoding.respectsBit I))) (timeBound I)) := by
  change RunsIn _ _ _
  let n := I.queries
  let positive := signs.take (n * n)
  let negative := signs.drop (n * n)
  have hp : positive.length = n * n := List.length_take_of_le (by rw [length]; dsimp [n]; omega)
  have hn : negative.length = n * n := by simp only [negative, List.length_drop, length, n, Nat.two_mul, Nat.add_sub_cancel_left]
  have split : positive ++ negative = signs := List.take_append_drop _ _
  have prepare := prepare_run n (RankInstanceTM.instanceCode I) positive negative hp
  have process := run_fields I positive negative hp hn (split ▸ hSigns) n 0 (Nat.zero_add n) true
  simp only [List.drop_zero, Bool.true_and] at process
  have beforeFirst : beforeField n 0 (remainingProgram I (List.finRange n)) positive negative true =
      prepared n (RankInstanceTM.instanceCode I) positive negative := by
    simp [beforeField, prepared, remainingProgram, RankInstanceTM.instanceCode, n]
  rw [beforeFirst] at process
  have all := thenRun prepare process
  rw [split, show (List.finRange n).all (fieldTest I) = ActualRankEncoding.respectsBit I from RankSign.allCoordinates_eq I] at all
  simpa only [timeBound, Nat.add_assoc] using all

private theorem field_clock_sum (I : ActualRankEncoding.Instance) (indices : List (Fin I.queries)) :
    (indices.map (fun i => fieldTime I.queries (I.localCircuit i))).sum =
    (indices.map (fun i => RankSignRowTM.rowTime (I.localCircuit i))).sum +
      3 * (indices.flatMap (fun i => RankInstanceTM.fieldCode (I.localCircuit i))).length +
        indices.length * (2 * I.queries + 6) := by
  induction indices with
  | nil => simp
  | cons i indices ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      fieldTime, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega

private theorem overhead_le {n L m P : Nat} (hq : n ≤ L) (hm : m ≤ 81 * P)
    (hL : L ≤ P) (hL2 : L ^ 2 ≤ P) (hOne : 1 ≤ P) :
    n * (3 * n + 6) + 5 + 3 * m + n * (2 * n + 6) + 1 ≤ 270 * P := by
  have hprep := Nat.mul_le_mul hq (show 3 * n + 6 ≤ 3 * L + 6 by omega)
  have hwalk := Nat.mul_le_mul hq (show 2 * n + 6 ≤ 2 * L + 6 by omega)
  nlinarith only [hm, hprep, hwalk, hL, hL2, hOne]

/-- The full sign pass has a uniform single-exponential bound in the
length of the original instance, including table and program traversal. -/
theorem decoded_sign_clock {input : List Bool} {I : ActualRankEncoding.Instance}
    (hd : ActualRankEncoding.readInstance input = some I) : timeBound I ≤ 2 ^ (10 * input.length + 26) := by
  let L := input.length
  let n := I.queries
  let indices := List.finRange n
  let rows := (indices.map (fun i => RankSignRowTM.rowTime (I.localCircuit i))).sum
  let m := (indices.flatMap (fun i => RankInstanceTM.fieldCode (I.localCircuit i))).length
  let P := (L + 1) ^ 3
  have hsize := ActualRankEncoding.readInstance_nodes hd
  have hq : n ≤ L := by dsimp only [n, L]; omega
  have program : n + (RankInstanceTM.instanceCode I).length + 1 ≤ 81 * P := RankInstanceTM.decoded_program_bound hd
  have hm : m ≤ 81 * P := by
    have hlen : (RankInstanceTM.instanceCode I).length = m + (RankInstanceTM.fieldCode I.outputCircuit).length := by
      simp only [RankInstanceTM.instanceCode, List.length_append, m, indices, n]
    omega
  have hrows : rows ≤ 2 ^ (10 * L + 25) := RankSignRowTM.decoded_row_clocks hd
  have hBase : 0 < L + 1 := Nat.succ_pos L
  have hL : L ≤ P := calc
    _ ≤ (L + 1) ^ 1 := by rw [pow_one]; exact Nat.le_succ L
    _ ≤ _ := Nat.pow_le_pow_right hBase (by decide)
  have hL2 : L ^ 2 ≤ P := calc
    _ ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ L) _
    _ ≤ _ := Nat.pow_le_pow_right hBase (by decide)
  have hOne : 1 ≤ P := Nat.pow_pos hBase
  have hpoly : n * (3 * n + 6) + 5 + 3 * m + n * (2 * n + 6) + 1 ≤ 270 * P := by
    exact overhead_le hq hm hL hL2 hOne
  have hP : P ≤ 2 ^ (3 * L) := by
    rw [Nat.mul_comm 3 L, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self _
  have hOverhead : 270 * P ≤ 2 ^ (10 * L + 25) := calc
    _ ≤ 2 ^ 9 * 2 ^ (3 * L) := Nat.mul_le_mul (by decide) hP
    _ = 2 ^ (9 + 3 * L) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  unfold timeBound
  rw [field_clock_sum, List.length_finRange]
  change n * (3 * n + 6) + 5 + (rows + 3 * m + n * (2 * n + 6)) + 1 ≤ 2 ^ (10 * L + 26)
  rw [show 10 * L + 26 = (10 * L + 25) + 1 by omega, pow_succ]
  omega

/-- The sign pass can start on the compiler's program and sign tape,
with a uniform clock in the length of the raw input. -/
theorem run_decoded_signs {input : List Bool} {I : ActualRankEncoding.Instance}
    (hd : ActualRankEncoding.readInstance input = some I) :
    ∃ signs threshold,
      Nonempty (EvalsToInTime RankInstanceTM.machine.step (initList RankInstanceTM.machine input)
        (some (RankInstanceTM.final I signs threshold)) (80 * (input.length + 1) ^ 3)) ∧
      Nonempty (EvalsToInTime machine.step
        (start I.queries ((RankInstanceTM.final I signs threshold).stk .output)
          ((RankInstanceTM.final I signs threshold).stk (.header .signs)))
        (some (final I (ActualRankEncoding.respectsBit I))) (2 ^ (10 * input.length + 26))) := by
  obtain ⟨signs, threshold, length, correct, _, _, compiler, _⟩ := RankInstanceTM.compile_decoded_instance_with_tapes hd
  obtain ⟨run⟩ := run_instance I signs length correct
  exact ⟨signs, threshold, compiler, ⟨⟨run.toEvalsTo, run.steps_le_m.trans (decoded_sign_clock hd)⟩⟩⟩

end NPOracle.RankSignInstanceTM
