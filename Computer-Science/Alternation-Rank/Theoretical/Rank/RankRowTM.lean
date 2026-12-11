import Theoretical.Rank.RankRowTMModel
import Theoretical.Rank.RankInstanceTM
import Theoretical.Machines.Core.TimedMachine

namespace NPOracle.RankRowTM

open Turing StateTransition
open RankInstanceTM (fieldCode)
open CircuitEvalTM (wireStore circuitCode circuitTime)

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
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans hp⟩⟩

private def evalImage (legal : Bool) (s : Stacks) (c : CircuitEvalTM.Cfg) : Cfg :=
  config (some (c.l.elim .afterEval Label.evaluate)) { status legal with evaluator := c.var } s c.stk

private theorem eval_update (s : Stacks)
    (e : ∀ k, List (CircuitEvalTM.Alphabet k)) (k : CircuitEvalTM.Stack)
    (v : List (CircuitEvalTM.Alphabet k)) :
    Function.update (stores s e) (.evaluator k) v = stores s (Function.update e k v) := by
  funext j
  cases j with
  | evaluator j =>
    by_cases h : j = k
    · subst j; simp [stores]
    · have ne : Stack.evaluator j ≠ .evaluator k := fun h' => h (Stack.evaluator.inj h')
      simp [stores, Function.update_of_ne ne, Function.update_of_ne h]
  | fields | seen | unread | prior | priorScratch | reverseCode =>
    simp [stores, Function.update]

private theorem eval_aux (legal : Bool) (s : Stacks) (q : CircuitEvalTM.Code)
    (r : CircuitEvalTM.Register) (e : ∀ k, List (CircuitEvalTM.Alphabet k)) :
    TM2.stepAux (liftEvaluator q) { status legal with evaluator := r } (config none (status legal) s e).stk =
      evalImage legal s (TM2.stepAux q r e) := by
  induction q generalizing r e with
  | push k f q ih =>
    simp only [liftEvaluator, TM2.stepAux]
    exact (congrArg (TM2.stepAux (liftEvaluator q) _) (eval_update s e k (f r :: e k))).trans (ih _ _)
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [liftEvaluator, TM2.stepAux]
    exact (congrArg (TM2.stepAux (liftEvaluator q) _) (eval_update s e k (e k).tail)).trans (ih _ _)
  | load f q ih => exact ih _ _
  | branch f p q hp hq =>
    cases hf : f r <;> simp [liftEvaluator, TM2.stepAux, hf, hp, hq] <;> rfl
  | goto f => rfl
  | halt => rfl

private theorem eval_step_lift (legal : Bool) (s : Stacks) {a b : CircuitEvalTM.Cfg}
    (h : CircuitEvalTM.machine.step a = some b) :
    machine.step (evalImage legal s a) = some (evalImage legal s b) := by
  cases a with
  | mk l r e =>
    cases l with
    | none => cases h
    | some l =>
      change some (TM2.stepAux (CircuitEvalTM.instructions l) r e) = some b at h
      cases h
      exact congrArg some (eval_aux legal s (CircuitEvalTM.instructions l) r e)

local macro "row_step" : tactic =>
  `(tactic| simp [machine, config, stores, withEval, status, instructions, jump, reject, fieldInstruction,
    CircuitEvalTM.config, FinTM2.step, TM2.step, TM2.stepAux, Function.update] <;>
    congr <;> funext k <;> cases k with
    | evaluator j => cases j <;> rfl
    | fields | seen | unread | prior | priorScratch | reverseCode => rfl)

private theorem field_step (s : Stacks) (ok : Bool) :
    machine.step (withEval .field ok none { s with fields := .boundary :: s.fields }) =
      some (withEval .collect ok none { s with seen := .boundary :: s.seen }) := by row_step

private theorem collect_step (s : Stacks) (ok : Bool) (t : CircuitEvalTM.Token) :
    machine.step (withEval .collect ok none { s with fields := .instruction t :: s.fields }) =
      some (withEval .collect ok none { s with seen := .instruction t :: s.seen, reverseCode := t :: s.reverseCode }) := by
  row_step

private theorem collect_end (s : Stacks) (ok : Bool)
    (h : s.fields = [] ∨ ∃ ts, s.fields = .boundary :: ts) :
    machine.step (withEval .collect ok none s) = some (withEval .reverseCode ok none s) := by
  rcases s with ⟨fields, seen, unread, prior, scratch, code⟩
  change fields = [] ∨ ∃ ts, fields = .boundary :: ts at h
  rcases h with rfl | ⟨ts, rfl⟩ <;> row_step

private theorem reverse_step (s : Stacks) (ok : Bool) (t : CircuitEvalTM.Token)
    (program : List CircuitEvalTM.Token) :
    machine.step (withEval .reverseCode ok none { s with reverseCode := t :: s.reverseCode } program) =
      some (withEval .reverseCode ok none s (t :: program)) := by row_step

private theorem reverse_end (s : Stacks) (ok : Bool) (program : List CircuitEvalTM.Token) :
    machine.step (withEval .reverseCode ok none { s with reverseCode := [] } program) =
      some (withEval .copyPrefix ok none { s with reverseCode := [] } program) := by row_step

private theorem copy_step (s : Stacks) (ok b : Bool) (program : List CircuitEvalTM.Token) :
    machine.step (withEval .copyPrefix ok none { s with prior := b :: s.prior } program) =
      some (withEval .copyPrefix ok none { s with priorScratch := b :: s.priorScratch } program) := by row_step

private theorem copy_end (s : Stacks) (ok : Bool) (program : List CircuitEvalTM.Token) :
    machine.step (withEval .copyPrefix ok none { s with prior := [] } program) =
      some (withEval .restorePrefix ok none { s with prior := [] } program) := by row_step

private theorem restore_prefix_step (s : Stacks) (ok b : Bool) (program : List CircuitEvalTM.Token)
    (wires : List Bool) :
    machine.step (withEval .restorePrefix ok none { s with priorScratch := b :: s.priorScratch } program wires) =
      some (withEval .restorePrefix ok none { s with prior := b :: s.prior } program (b :: wires)) := by row_step

private theorem restore_prefix_end (s : Stacks) (ok : Bool) (program : List CircuitEvalTM.Token) (wires : List Bool) :
    machine.step (withEval .restorePrefix ok none { s with priorScratch := [] } program wires) =
      some (withEval (.evaluate .dispatch) ok none { s with priorScratch := [] } program wires) := by row_step

private theorem record_local (s : Stacks) (ok b value : Bool) (wires : List Bool) :
    machine.step (withEval .afterEval ok none { s with unread := b :: s.unread } [] wires [value]) =
      some (withEval (.clearWires false) (ok && (!b || value)) none { s with prior := b :: s.prior } [] wires) := by
  row_step

private theorem record_output (s : Stacks) (ok value : Bool) (wires : List Bool) :
    machine.step (withEval .afterEval ok none { s with unread := [] } [] wires [value]) =
      some (withEval (.clearWires true) ok (some value) { s with unread := [] } [] wires) := by row_step

private theorem clear_step (s : Stacks) (last ok b : Bool) (output : Option Bool) (wires : List Bool) :
    machine.step (withEval (.clearWires last) ok output s [] (b :: wires)) =
      some (withEval (.clearWires last) ok output s [] wires) := by row_step

private theorem clear_end (s : Stacks) (last ok : Bool) (output : Option Bool) :
    machine.step (withEval (.clearWires last) ok output s) =
      some (withEval (if last then .restoreWord else .field) ok output s) := by row_step

private theorem restore_word_step (s : Stacks) (ok b : Bool) (output : Option Bool) :
    machine.step (withEval .restoreWord ok output { s with prior := b :: s.prior }) =
      some (withEval .restoreWord ok output { s with unread := b :: s.unread }) := by row_step

private theorem restore_word_end (s : Stacks) (ok : Bool) (output : Option Bool) :
    machine.step (withEval .restoreWord ok output { s with prior := [] }) =
      some (withEval .restoreFields ok output { s with prior := [] }) := by row_step

private theorem restore_fields_step (s : Stacks) (ok : Bool) (output : Option Bool) (t : RankInstanceTM.Token) :
    machine.step (withEval .restoreFields ok output { s with seen := t :: s.seen }) =
      some (withEval .restoreFields ok output { s with fields := t :: s.fields }) := by row_step

private theorem restore_fields_end (s : Stacks) (ok : Bool) (output : Option Bool) :
    machine.step (withEval .restoreFields ok output { s with seen := [] }) =
      some (config none (status ok output) { s with seen := [] } (fun _ => [])) := by row_step

private theorem collect_run (s : Stacks) (ok : Bool) (ts : List CircuitEvalTM.Token)
    (h : s.fields = [] ∨ ∃ rest, s.fields = .boundary :: rest) :
    RunsIn (withEval .collect ok none { s with fields := ts.map .instruction ++ s.fields })
      (withEval .reverseCode ok none
        { s with seen := ts.reverse.map .instruction ++ s.seen, reverseCode := ts.reverse ++ s.reverseCode })
      (ts.length + 1) := by
  induction ts generalizing s with
  | nil => simpa using one (collect_end s ok h)
  | cons t ts ih =>
    have step := one (collect_step { s with fields := ts.map .instruction ++ s.fields } ok t)
    have tail := ih { s with seen := .instruction t :: s.seen, reverseCode := t :: s.reverseCode } h
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using thenRun step tail

private theorem reverse_run (s : Stacks) (ok : Bool) (ts program : List CircuitEvalTM.Token) :
    RunsIn (withEval .reverseCode ok none { s with reverseCode := ts } program)
      (withEval .copyPrefix ok none { s with reverseCode := [] } (ts.reverse ++ program))
      (ts.length + 1) := by
  induction ts generalizing program s with
  | nil => simpa using one (reverse_end s ok program)
  | cons t ts ih =>
    have step := one (reverse_step { s with reverseCode := ts } ok t program)
    have tail := ih s (t :: program)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using thenRun step tail

private theorem copy_run (s : Stacks) (ok : Bool) (prior : List Bool) (program : List CircuitEvalTM.Token) :
    RunsIn (withEval .copyPrefix ok none { s with prior := prior } program)
      (withEval .restorePrefix ok none { s with prior := [], priorScratch := prior.reverse ++ s.priorScratch } program)
      (prior.length + 1) := by
  induction prior generalizing s with
  | nil => simpa using one (copy_end s ok program)
  | cons b prior ih =>
    have step := one (copy_step { s with prior := prior } ok b program)
    have tail := ih { s with priorScratch := b :: s.priorScratch }
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using thenRun step tail

private theorem restore_prefix_run (s : Stacks) (ok : Bool) (scratch : List Bool) (program : List CircuitEvalTM.Token)
    (wires : List Bool) :
    RunsIn (withEval .restorePrefix ok none { s with priorScratch := scratch } program wires)
      (withEval (.evaluate .dispatch) ok none
        { s with priorScratch := [], prior := scratch.reverse ++ s.prior } program (scratch.reverse ++ wires))
      (scratch.length + 1) := by
  induction scratch generalizing s wires with
  | nil => simpa using one (restore_prefix_end s ok program wires)
  | cons b scratch ih =>
    have step := one (restore_prefix_step { s with priorScratch := scratch } ok b program wires)
    have tail := ih { s with prior := b :: s.prior } (b :: wires)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using thenRun step tail

private theorem clear_run (s : Stacks) (last ok : Bool) (out : Option Bool) (wires : List Bool) :
    RunsIn (withEval (.clearWires last) ok out s [] wires)
      (withEval (if last then .restoreWord else .field) ok out s)
      (wires.length + 1) := by
  induction wires with
  | nil => exact one (clear_end s last ok out)
  | cons b wires ih =>
    simpa [Nat.add_left_comm] using thenRun (one (clear_step s last ok b out wires)) ih

private theorem restore_word_run (s : Stacks) (ok : Bool) (out : Option Bool) (prior : List Bool) :
    RunsIn (withEval .restoreWord ok out { s with prior := prior })
      (withEval .restoreFields ok out { s with prior := [], unread := prior.reverse ++ s.unread })
      (prior.length + 1) := by
  induction prior generalizing s with
  | nil => simpa using one (restore_word_end s ok out)
  | cons b prior ih =>
    have step := one (restore_word_step { s with prior := prior } ok b out)
    have tail := ih { s with unread := b :: s.unread }
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using thenRun step tail

private theorem restore_fields_run (s : Stacks) (ok : Bool) (out : Option Bool) (seen : List RankInstanceTM.Token) :
    RunsIn (withEval .restoreFields ok out { s with seen := seen })
      (config none (status ok out) { s with seen := [], fields := seen.reverse ++ s.fields } (fun _ => []))
      (seen.length + 1) := by
  induction seen generalizing s with
  | nil => simpa using one (restore_fields_end s ok out)
  | cons t seen ih =>
    have step := one (restore_fields_step { s with seen := seen } ok out t)
    have tail := ih { s with fields := t :: s.fields }
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using thenRun step tail

private theorem evaluate_field {n : Nat} (C : BooleanCircuit n) (x : Transcript n) (s : Stacks) (ok : Bool)
    (hs : s.fields = [] ∨ ∃ rest, s.fields = .boundary :: rest) :
    RunsIn (withEval .field ok none
      { s with fields := fieldCode C ++ s.fields, prior := wireStore x, priorScratch := [], reverseCode := [] })
      (withEval .afterEval ok none
        { s with seen := (fieldCode C).reverse ++ s.seen, prior := wireStore x, priorScratch := [], reverseCode := [] }
        [] (wireStore (C.values x C.gateCount le_rfl)) [C.eval x])
      (2 * (circuitCode C).length + 2 * n + circuitTime C + 5) := by
  let p := circuitCode C
  let frame : Stacks := { s with prior := wireStore x, priorScratch := [], reverseCode := [] }
  let stored : Stacks := { frame with seen := (fieldCode C).reverse ++ s.seen }
  have enter := one (field_step { frame with fields := p.map .instruction ++ s.fields } ok)
  have gather := collect_run { frame with seen := .boundary :: s.seen } ok p hs
  have reverse := reverse_run stored ok p.reverse []
  have copy := copy_run stored ok (wireStore x) p
  have restore := restore_prefix_run { stored with prior := [] } ok (wireStore x).reverse p []
  simp only [List.reverse_reverse, List.append_nil] at reverse restore
  change RunsIn _ (withEval .restorePrefix ok none
      { stored with prior := [], priorScratch := (wireStore x).reverse ++ [] } p) _ at copy
  simp only [List.append_nil, List.reverse_reverse] at copy
  have compiled := thenRun enter gather
  have loaded := thenRun reverse copy
  have ready := thenRun loaded restore
  have lift := map_timed_run (evalImage ok stored) (fun _ _ => eval_step_lift ok stored)
    (CircuitEvalTM.run_circuit C x).1
  have hc : p.reverse.map RankInstanceTM.Token.instruction ++ .boundary :: s.seen =
      (fieldCode C).reverse ++ s.seen := by
    simp [fieldCode, p, List.reverse_cons, List.map_reverse, List.append_assoc]
  dsimp only [frame] at compiled
  simp only [hc, List.append_nil] at compiled
  have prepared := thenRun compiled ready
  have run := thenRun prepared lift
  simp only [List.length_reverse, List.length_ofFn] at run
  have ht : 1 + (p.length + 1) + (p.length + 1 + (n + 1) + (n + 1)) + circuitTime C =
      2 * (circuitCode C).length + 2 * n + circuitTime C + 5 := by
    dsimp only [p]
    omega
  simpa only [ht, fieldCode, p, stored, frame, List.cons_append, evalImage, CircuitEvalTM.circuitFinal,
    withEval, CircuitEvalTM.config, Option.elim, status] using run

private theorem run_local {n : Nat} (C : BooleanCircuit n) (x : Transcript n) (s : Stacks) (ok b : Bool)
    (hs : s.fields = [] ∨ ∃ rest, s.fields = .boundary :: rest) :
    RunsIn (withEval .field ok none
      { s with
        fields := fieldCode C ++ s.fields
        unread := b :: s.unread
        prior := wireStore x
        priorScratch := []
        reverseCode := [] })
      (withEval .field (ok && (!b || C.eval x)) none
        { s with
          seen := (fieldCode C).reverse ++ s.seen
          prior := b :: wireStore x
          priorScratch := []
          reverseCode := [] })
      (fieldTime C) := by
  let wires := wireStore (C.values x C.gateCount le_rfl)
  let frame : Stacks :=
    { s with seen := (fieldCode C).reverse ++ s.seen, prior := wireStore x, priorScratch := [], reverseCode := [] }
  have eval := evaluate_field C x { s with unread := b :: s.unread } ok hs
  have record := one (record_local frame ok b (C.eval x) wires)
  have cleanup := clear_run { frame with prior := b :: wireStore x } false (ok && (!b || C.eval x)) none wires
  have run := thenRun (thenRun eval record) cleanup
  have hw : wires.length = n + C.gateCount := by simp [wires, wireStore]
  have time : 2 * (circuitCode C).length + 2 * n + circuitTime C + 5 + 1 + (wires.length + 1) = fieldTime C := by
    rw [hw, fieldTime]
    omega
  simpa only [time, frame, Bool.false_eq_true, ite_false] using run

private theorem run_output {n : Nat} (C : BooleanCircuit n) (x : Transcript n) (seen : List RankInstanceTM.Token)
    (ok : Bool) :
    RunsIn (withEval .field ok none { fields := fieldCode C, seen := seen, prior := wireStore x })
      (withEval .restoreWord ok (some (C.eval x)) { seen := (fieldCode C).reverse ++ seen, prior := wireStore x })
      (fieldTime C) := by
  let wires := wireStore (C.values x C.gateCount le_rfl)
  let frame : Stacks := { seen := (fieldCode C).reverse ++ seen, prior := wireStore x }
  have eval := evaluate_field C x { seen := seen } ok (Or.inl rfl)
  have record := one (record_output frame ok (C.eval x) wires)
  have cleanup := clear_run frame true ok (some (C.eval x)) wires
  have run := thenRun (thenRun eval record) cleanup
  have hw : wires.length = n + C.gateCount := by simp [wires, wireStore]
  have time : 2 * (circuitCode C).length + 2 * n + circuitTime C + 5 + 1 + (wires.length + 1) = fieldTime C := by
    rw [hw, fieldTime]
    omega
  simpa only [time, frame, List.append_nil, ite_true] using run

/-- A preloaded input word can be evaluated using just one compiled field.
The field and the input word are both recovered at the halt. -/
theorem run_one_output {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    Nonempty (EvalsToInTime machine.step (outputStart (fieldCode C) (wireStore x))
      (some (final (fieldCode C) (List.ofFn x) true (C.eval x))) (outputTime C)) := by
  have eval := run_output C x [] true
  have word := restore_word_run { seen := (fieldCode C).reverse } true (some (C.eval x)) (wireStore x)
  have fields := restore_fields_run { unread := List.ofFn x } true (some (C.eval x)) (fieldCode C).reverse
  simp only [List.append_nil] at eval
  simp only [wireStore, List.reverse_reverse, List.length_reverse, List.length_ofFn, List.append_nil] at word
  simpa only [outputStart, final, outputTime, List.reverse_reverse, List.append_nil, List.length_reverse] using
    thenRun (thenRun eval word) fields

private def wordPrefix {n : Nat} (x : Transcript n) (k : Nat) (h : k ≤ n) : Transcript k :=
  fun i => x (i.castLE h)

private theorem wordPrefix_succ {n k : Nat} (x : Transcript n) (h : k + 1 ≤ n) :
    List.ofFn (wordPrefix x (k + 1) h) =
      List.ofFn (wordPrefix x k (Nat.le_of_succ_le h)) ++ [x ⟨k, h⟩] := by
  rw [List.ofFn_succ_last]
  rfl

private theorem run_local_prefix (I : ActualRankEncoding.Instance) (x : Transcript I.queries)
    (k : Nat) (h : k ≤ I.queries) (ok : Bool) (s : Stacks)
    (hs : s.fields = [] ∨ ∃ rest, s.fields = .boundary :: rest) :
    let order := RankInstanceTM.localOrder k h
    let fields := order.flatMap fun i => fieldCode (I.localCircuit i)
    let valid := order.all fun i => CertificateVerifier.implies (x i) ((I.localCircuit i).eval (history x i))
    RunsIn (withEval .field ok none
      { s with
        fields := fields ++ s.fields
        unread := List.ofFn (wordPrefix x k h) ++ s.unread
        prior := []
        priorScratch := []
        reverseCode := [] })
      (withEval .field (ok && valid) none
        { s with
          seen := fields.reverse ++ s.seen
          prior := wireStore (wordPrefix x k h)
          priorScratch := []
          reverseCode := [] })
      ((order.map fun i => fieldTime (I.localCircuit i)).sum) := by
  induction k generalizing s with
  | zero =>
    simp only [RankInstanceTM.localOrder, List.finRange_zero, List.map_nil, List.flatMap_nil, List.all_nil,
      Bool.and_true, List.ofFn_zero, List.nil_append, List.reverse_nil, List.sum_nil]
    exact ⟨EvalsToInTime.refl machine.step _⟩
  | succ k ih =>
    let prev := Nat.le_of_succ_le h
    let i : Fin I.queries := ⟨k, h⟩
    let order := RankInstanceTM.localOrder k prev
    let earlier := order.flatMap fun j => fieldCode (I.localCircuit j)
    let valid := order.all fun j => CertificateVerifier.implies (x j) ((I.localCircuit j).eval (history x j))
    let C := I.localCircuit i
    have prior := ih prev { s with fields := fieldCode C ++ s.fields, unread := x i :: s.unread }
      (Or.inr ⟨_, rfl⟩)
    have step := run_local C (history x i) { s with seen := earlier.reverse ++ s.seen }
      (ok && valid) (x i) hs
    have run := thenRun prior step
    dsimp only
    rw [RankInstanceTM.localOrder_succ, wordPrefix_succ]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, List.all_append,
      List.all_cons, List.all_nil, Bool.and_true, CertificateVerifier.implies, List.reverse_append,
      List.append_assoc, List.singleton_append, earlier, order, valid, C, i, Bool.and_assoc,
      wireStore] at run ⊢
    simp only [wordPrefix_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact run

/-- Check the local YES claims and compute the output bit of a preloaded
certificate word. The program is exactly the whole-instance compiler's
output. Both the program and the word are restored at halt. -/
theorem run_row (I : ActualRankEncoding.Instance) (x : Transcript I.queries) :
    Nonempty (EvalsToInTime machine.step
      (start (RankInstanceTM.instanceCode I) (List.ofFn x))
      (some (final (RankInstanceTM.instanceCode I) (List.ofFn x) (ActualRankEncoding.certifiedBit I x)
        (I.outputCircuit.eval x))) (timeBound I)) ∧
    machine.step (final (RankInstanceTM.instanceCode I) (List.ofFn x) (ActualRankEncoding.certifiedBit I x)
      (I.outputCircuit.eval x)) = none := by
  let out := I.outputCircuit
  let ok := ActualRankEncoding.certifiedBit I x
  let locals := (List.finRange I.queries).flatMap fun i => fieldCode (I.localCircuit i)
  let seen := (RankInstanceTM.instanceCode I).reverse
  have hx : wordPrefix x I.queries le_rfl = x := by funext i; rfl
  have localRun := run_local_prefix I x I.queries le_rfl true { fields := fieldCode out } (Or.inr ⟨_, rfl⟩)
  dsimp only at localRun
  rw [RankInstanceTM.localOrder_all, hx] at localRun
  have first : RunsIn (start (RankInstanceTM.instanceCode I) (List.ofFn x))
      (withEval .field ok none { fields := fieldCode out, seen := locals.reverse, prior := wireStore x })
      ((List.finRange I.queries).map fun i => fieldTime (I.localCircuit i)).sum := by
    simpa only [RankInstanceTM.instanceCode, locals, ok, start, out, ActualRankEncoding.certifiedBit,
      List.append_nil, Bool.true_and] using localRun
  have second := run_output out x locals.reverse ok
  have hseen : (fieldCode out).reverse ++ locals.reverse = seen := by
    simp only [seen, RankInstanceTM.instanceCode, out, locals, List.reverse_append]
  rw [hseen] at second
  have word := restore_word_run { seen := seen } ok (some (out.eval x)) (wireStore x)
  have fields := restore_fields_run { unread := List.ofFn x } ok (some (out.eval x)) seen
  simp only [wireStore, List.reverse_reverse, List.append_nil, List.length_reverse, List.length_ofFn] at word
  have run := thenRun (thenRun (thenRun first second) word) fields
  refine ⟨?_, rfl⟩
  simpa only [final, timeBound, seen, out, ok, List.reverse_reverse, List.append_nil, List.length_reverse] using run

private theorem fieldTime_le {n L : Nat} (C : BooleanCircuit n) (hn : n ≤ L)
    (hp : (circuitCode C).length ≤ L) :
    fieldTime C ≤ (16 * (L + 1)) * (fieldCode C).length := by
  let p := (circuitCode C).length
  have hsize := CircuitEvalTM.circuitCode_size_le C
  change C.formulaNodes + C.gateCount ≤ p at hsize
  change p ≤ L at hp
  have hprod :
      (2 * (n + C.gateCount) + 3) * (3 * C.formulaNodes) ≤ (4 * L + 3) * (3 * p) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold fieldTime circuitTime
  simp only [fieldCode, List.length_cons, List.length_map]
  change 2 * p + 3 * n + C.gateCount +
    ((2 * (n + C.gateCount) + 3) * (3 * C.formulaNodes) + C.gateCount + (2 * (n + C.gateCount) + 4)) + 7 ≤
    16 * (L + 1) * (p + 1)
  nlinarith only [hprod, hsize, hn, hp, Nat.zero_le (L * p)]

private theorem sum_weighted {α : Type} (xs : List α) (f g : α → Nat) (scale : Nat)
    (h : ∀ i ∈ xs, f i ≤ scale * g i) :
    (xs.map f).sum ≤ scale * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h i (by simp)) (ih (fun j hj => h j (List.mem_cons_of_mem i hj)))

/-- Charging each field in proportion to its number of tokens gives a
quadratic total clock in the number of input bits and compiled tokens. -/
theorem timeBound_quadratic (I : ActualRankEncoding.Instance) :
    timeBound I ≤ 18 * (I.queries + (RankInstanceTM.instanceCode I).length + 1) ^ 2 := by
  let n := I.queries
  let m := (RankInstanceTM.instanceCode I).length
  let L := n + m
  let scale := 16 * (L + 1)
  let localLengths := ((List.finRange n).map fun i => (fieldCode (I.localCircuit i)).length).sum
  let finalLength := (fieldCode I.outputCircuit).length
  have hm : m = localLengths + finalLength := by
    simp only [m, RankInstanceTM.instanceCode, List.length_append, List.length_flatMap, localLengths, finalLength, n]
  have terminals : fieldTime I.outputCircuit ≤ scale * finalLength := by
    apply fieldTime_le _ (Nat.le_add_right _ _)
    have hp : (circuitCode I.outputCircuit).length ≤ finalLength := by simp [finalLength, fieldCode]
    have hm' : finalLength ≤ m := by omega
    exact hp.trans (hm'.trans (Nat.le_add_left _ _))
  have locals :
      ((List.finRange n).map fun i => fieldTime (I.localCircuit i)).sum ≤ scale * localLengths := by
    apply sum_weighted
    intro i hi
    have hcode : (fieldCode (I.localCircuit i)).length ≤ localLengths :=
      List.le_sum_of_mem (List.mem_map_of_mem hi)
    have hn : i.val ≤ L := i.isLt.le.trans (Nat.le_add_right _ _)
    have hP : (circuitCode (I.localCircuit i)).length ≤ (fieldCode (I.localCircuit i)).length := by simp [fieldCode]
    exact fieldTime_le _ hn (hP.trans (hcode.trans (by omega)))
  have htotal : timeBound I ≤ scale * m + (n + 1) + (m + 1) := by
    unfold timeBound
    change ((List.finRange n).map fun i => fieldTime (I.localCircuit i)).sum + fieldTime I.outputCircuit +
      (n + 1) + (m + 1) ≤ _
    rw [hm, Nat.mul_add]
    omega
  apply htotal.trans
  change scale * m + (n + 1) + (m + 1) ≤ 18 * (L + 1) ^ 2
  have hprod : scale * m ≤ scale * L := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hsum : n + 1 + (m + 1) = L + 2 := by dsimp only [L]; omega
  dsimp only [scale] at hprod ⊢
  nlinarith only [hprod, hsum, Nat.zero_le L, Nat.zero_le (L ^ 2)]

/-- Run the word checker on the program produced by compiling a decoded
instance, with a uniform polynomial bound in the original input length. -/
theorem run_decoded_row {bits : List Bool} {I : ActualRankEncoding.Instance}
    (hd : ActualRankEncoding.readInstance bits = some I) (x : Transcript I.queries) :
    ∃ signs threshold,
      Nonempty (EvalsToInTime RankInstanceTM.machine.step (initList RankInstanceTM.machine bits)
        (some (RankInstanceTM.final I signs threshold)) (80 * (bits.length + 1) ^ 3)) ∧
      Nonempty (EvalsToInTime machine.step
        (start ((RankInstanceTM.final I signs threshold).stk .output) (List.ofFn x))
        (some (final ((RankInstanceTM.final I signs threshold).stk .output) (List.ofFn x)
          (ActualRankEncoding.certifiedBit I x) (I.outputCircuit.eval x)))
        (18 * (81 * (bits.length + 1) ^ 3) ^ 2)) := by
  obtain ⟨signs, threshold, _, _, compiled, _⟩ := RankInstanceTM.compile_decoded_instance_cubic hd
  refine ⟨signs, threshold, compiled, widen (run_row I x).1 ?_⟩
  exact (timeBound_quadratic I).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (RankInstanceTM.decoded_program_bound hd) _))

end NPOracle.RankRowTM
