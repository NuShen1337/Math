import Theoretical.Rank.RankInstanceTMModel
import Theoretical.Rank.RankHeaderTM
import Theoretical.Machines.Circuits.FormulaCompilerTM
import Theoretical.Machines.Core.TimedMachine

namespace NPOracle.RankInstanceTM

open Turing StateTransition

private abbrev HeaderStacks := ∀ k, List (RankHeaderTM.Alphabet k)
private abbrev CompilerStacks := ∀ k, List (FormulaCompilerTM.Alphabet k)
private abbrev HeaderCfg := TM2.Cfg RankHeaderTM.Alphabet RankHeaderTM.Label RankHeaderTM.Register
private abbrev CompilerCfg :=
  TM2.Cfg FormulaCompilerTM.Alphabet FormulaCompilerTM.Label FormulaCompilerTM.Register

private def headerStores (s : HeaderStacks) (k : Stack) : List (Alphabet k) :=
  match k with
  | .header .source => []
  | .header j => s j
  | .compiler .source => s .source
  | _ => []

private def headerImage (c : HeaderCfg) : Cfg :=
  ⟨some (c.l.elim .afterHeader Label.header), { clear with header := c.var }, headerStores c.stk⟩

private structure Loop where
  remaining : List Unit := []
  arity : List Unit := []
  signs : List Bool := []
  collected : List Token := []

private def compilerStores (s : CompilerStacks) (l : Loop) (k : Stack) : List (Alphabet k) :=
  match k with
  | .compiler j => s j
  | .header .width => l.remaining
  | .header .signs => l.signs
  | .arity => l.arity
  | .collected => l.collected
  | _ => []

private def compilerImage (last : Bool) (l : Loop) (c : CompilerCfg) : Cfg :=
  ⟨some (c.l.elim (.afterCircuit last) (Label.compile last)),
    { clear with compiler := c.var }, compilerStores c.stk l⟩

private theorem header_push (s : HeaderStacks) (k : RankHeaderTM.Stack) (v : RankHeaderTM.Alphabet k) :
    Function.update (headerStores s) (headerStack k)
        (cast (headerAlphabet k) v :: headerStores s (headerStack k)) =
      headerStores (Function.update s k (v :: s k)) := by
  funext j
  cases k <;> cases j with
  | header j | compiler j => cases j <;> rfl
  | arity | collected | output => rfl

private theorem header_peek (s : HeaderStacks) (k : RankHeaderTM.Stack) :
    (headerStores s (headerStack k)).head?.map (cast (headerAlphabet k).symm) = (s k).head? := by
  cases k <;> change Option.map id _ = _ <;> simp <;> rfl

private theorem header_pop (s : HeaderStacks) (k : RankHeaderTM.Stack) :
    Function.update (headerStores s) (headerStack k) (headerStores s (headerStack k)).tail =
      headerStores (Function.update s k (s k).tail) := by
  funext j
  cases k <;> cases j with
  | header j | compiler j => cases j <;> rfl
  | arity | collected | output => rfl

private theorem header_aux (q : RankHeaderTM.Code) (r : RankHeaderTM.Register) (s : HeaderStacks) :
    TM2.stepAux (liftHeader q) { clear with header := r } (headerStores s) =
      headerImage (TM2.stepAux q r s) := by
  induction q generalizing r s with
  | push k f q ih =>
    simp only [liftHeader, TM2.stepAux]
    exact (congrArg (TM2.stepAux (liftHeader q) _) (header_push s k (f r))).trans (ih _ _)
  | peek k f q ih =>
    simp only [liftHeader, TM2.stepAux]
    exact (congrArg (fun b => TM2.stepAux (liftHeader q) { clear with header := f r b }
      (headerStores s)) (header_peek s k)).trans (ih _ _)
  | pop k f q ih =>
    simp only [liftHeader, TM2.stepAux]
    exact (congrArg₂ (fun b tape => TM2.stepAux (liftHeader q) { clear with header := f r b } tape)
      (header_peek s k) (header_pop s k)).trans (ih _ _)
  | load f q ih => exact ih _ _
  | branch f p q hp hq =>
    cases hf : f r <;> simp [liftHeader, TM2.stepAux, hf, hp, hq] <;> rfl
  | goto f => rfl
  | halt => rfl

private theorem header_step_lift {a b : HeaderCfg} (h : RankHeaderTM.machine.step a = some b) :
    machine.step (headerImage a) = some (headerImage b) := by
  cases a with
  | mk lab r s =>
    cases lab with
    | none => cases h
    | some lab =>
      change some (TM2.stepAux (RankHeaderTM.instructions lab) r s) = some b at h
      cases h
      exact congrArg some (header_aux (RankHeaderTM.instructions lab) r s)

private theorem compiler_update (s : CompilerStacks) (l : Loop)
    (k : FormulaCompilerTM.Stack) (v : List (FormulaCompilerTM.Alphabet k)) :
    Function.update (compilerStores s l) (.compiler k) v =
      compilerStores (Function.update s k v) l := by
  funext j
  cases j with
  | compiler j =>
    by_cases hj : j = k
    · subst j
      simp [compilerStores]
    · have hh : Stack.compiler j ≠ Stack.compiler k := by simpa using hj
      simp [compilerStores, Function.update_of_ne hh, Function.update_of_ne hj]
  | header j => cases j <;> rfl
  | arity | collected | output => rfl

private theorem compiler_aux (last : Bool) (l : Loop) (q : FormulaCompilerTM.Code)
    (r : FormulaCompilerTM.Register) (s : CompilerStacks) :
    TM2.stepAux (liftCompiler last q) { clear with compiler := r } (compilerStores s l) =
      compilerImage last l (TM2.stepAux q r s) := by
  induction q generalizing r s with
  | push k f q ih =>
    simp only [liftCompiler, TM2.stepAux, compiler_update]
    exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [liftCompiler, TM2.stepAux, compiler_update]
    exact ih _ _
  | load f q ih => exact ih _ _
  | branch f p q hp hq =>
    cases hf : f r <;> simp [liftCompiler, TM2.stepAux, hf, hp, hq] <;> rfl
  | goto f => rfl
  | halt => rfl

private theorem compiler_step_lift (last : Bool) (l : Loop) {a b : CompilerCfg}
    (h : FormulaCompilerTM.machine.step a = some b) :
    machine.step (compilerImage last l a) = some (compilerImage last l b) := by
  cases a with
  | mk lab r s =>
    cases lab with
    | none => cases h
    | some lab =>
      change some (TM2.stepAux (FormulaCompilerTM.instructions lab) r s) = some b at h
      cases h
      exact congrArg some (compiler_aux last l (FormulaCompilerTM.instructions lab) r s)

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

private structure Frame extends Loop where
  source : List Bool := []
  scratch : List Unit := []
  width : List Unit := []
  pending : List FormulaCompilerTM.Task := []
  program : List CircuitEvalTM.Token := []
  output : List Token := []

private def config (l : Option Label) (r : Register) (s : Frame) : Cfg :=
  ⟨l, r, fun k => match k with
    | .compiler .source => s.source
    | .compiler .width => s.width
    | .compiler .pending => s.pending
    | .compiler .program => s.program
    | .header .width => s.remaining
    | .header .scratch => s.scratch
    | .header .signs => s.signs
    | .arity => s.arity
    | .collected => s.collected
    | .output => s.output
    | _ => []⟩

private def ready (l : Label) (s : Frame) : Cfg := config (some l) clear s

local macro "instance_step" : tactic =>
  `(tactic| simp [machine, config, ready, instructions, jump, popUnit, clear, FinTM2.step,
    TM2.step, TM2.stepAux, Function.update] <;> congr <;> funext k <;> cases k with
    | header j | compiler j => cases j <;> rfl
    | arity | collected | output => rfl)

private theorem next_local (s : Frame) :
    machine.step (ready .nextCircuit { s with remaining := () :: s.remaining }) =
      some (ready (.copyArity false) s) := by instance_step

private theorem next_last (s : Frame) :
    machine.step (ready .nextCircuit { s with remaining := [] }) =
      some (ready (.copyArity true) { s with remaining := [] }) := by instance_step

private theorem copy_bit (s : Frame) (last : Bool) :
    machine.step (ready (.copyArity last) { s with arity := () :: s.arity }) =
      some (ready (.copyArity last) { s with scratch := () :: s.scratch, width := () :: s.width }) := by
  instance_step

private theorem copy_end (s : Frame) (last : Bool) :
    machine.step (ready (.copyArity last) { s with arity := [] }) =
      some (ready (.restoreArity last) { s with arity := [] }) := by instance_step

private theorem restore_bit (s : Frame) (last : Bool) :
    machine.step (ready (.restoreArity last) { s with scratch := () :: s.scratch }) =
      some (ready (.restoreArity last) { s with arity := () :: s.arity }) := by instance_step

private theorem restore_end (s : Frame) (last : Bool) :
    machine.step (ready (.restoreArity last) { s with scratch := [] }) =
      some (ready (.compile last .countGates) { s with
        scratch := []
        pending := .readOutput :: .finishCircuit :: s.pending }) := by instance_step

private theorem save_bit (s : Frame) (last : Bool) (token : CircuitEvalTM.Token) :
    machine.step (ready (.saveProgram last) { s with program := token :: s.program }) =
      some (ready (.saveProgram last) { s with collected := .instruction token :: s.collected }) := by
  instance_step

private theorem save_end (s : Frame) (last : Bool) :
    machine.step (ready (.saveProgram last) { s with program := [] }) =
      some (ready (.clearWidth last) { s with program := [] }) := by instance_step

private theorem clear_bit (s : Frame) (last : Bool) :
    machine.step (ready (.clearWidth last) { s with width := () :: s.width }) =
      some (ready (.clearWidth last) s) := by instance_step

private def afterField (last : Bool) (s : Frame) : Cfg :=
  if last then ready .reverseOutput s else ready .nextCircuit { s with arity := () :: s.arity }

private theorem clear_end (s : Frame) (last : Bool) :
    machine.step (ready (.clearWidth last) { s with width := [] }) =
      some (afterField last { s with width := [] }) := by
  cases last <;> unfold afterField <;> instance_step

private theorem reverse_bit (s : Frame) (token : Token) :
    machine.step (ready .reverseOutput { s with collected := token :: s.collected }) =
      some (ready .reverseOutput { s with output := token :: s.output }) := by instance_step

private theorem reverse_end (s : Frame) :
    machine.step (ready .reverseOutput { s with collected := [] }) =
      some (config none { clear with accepted := true } { s with collected := [] }) := by instance_step

private theorem after_header (h : RankHeaderTM.Header) :
    machine.step (headerImage (RankHeaderTM.headerFinal h)) =
      some (ready .nextCircuit {
        source := h.circuits
        remaining := List.replicate h.queries ()
        signs := h.signs }) := by
  unfold headerImage headerStores RankHeaderTM.headerFinal RankHeaderTM.config
  instance_step

private theorem after_circuit {n : Nat} (C : BooleanCircuit n) (last : Bool) (l : Loop) (suffix : List Bool) :
    machine.step (compilerImage last l (FormulaCompilerTM.circuitFinal C suffix)) =
      some (ready (.saveProgram last) {
        toLoop := { l with collected := .boundary :: l.collected }
        source := suffix
        width := List.replicate (n + C.gateCount) ()
        program := CircuitEvalTM.circuitCode C }) := by
  unfold compilerImage compilerStores FormulaCompilerTM.circuitFinal FormulaCompilerTM.config
  instance_step

private theorem append_unit (k : Nat) (tail : List Unit) :
    List.replicate k () ++ () :: tail = List.replicate (k + 1) () ++ tail := by
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem copy_run (s : Frame) (last : Bool) (n : Nat) :
    RunsIn (ready (.copyArity last) { s with arity := List.replicate n () })
      (ready (.restoreArity last) { s with
        arity := []
        scratch := List.replicate n () ++ s.scratch
        width := List.replicate n () ++ s.width }) (n + 1) := by
  induction n generalizing s with
  | zero => exact one (copy_end s last)
  | succ n ih =>
    have h := thenRun (one (copy_bit { s with arity := List.replicate n () } last))
      (ih { s with scratch := () :: s.scratch, width := () :: s.width })
    dsimp only at h
    rw [append_unit n s.scratch, append_unit n s.width] at h
    simpa only [List.replicate_succ, Nat.add_comm 1 (n + 1)] using! h

private theorem restore_run (s : Frame) (last : Bool) (n : Nat) :
    RunsIn (ready (.restoreArity last) { s with scratch := List.replicate n () })
      (ready (.compile last .countGates) { s with
        scratch := []
        arity := List.replicate n () ++ s.arity
        pending := .readOutput :: .finishCircuit :: s.pending }) (n + 1) := by
  induction n generalizing s with
  | zero => exact one (restore_end s last)
  | succ n ih =>
    have h := thenRun (one (restore_bit { s with scratch := List.replicate n () } last))
      (ih { s with arity := () :: s.arity })
    dsimp only at h
    rw [append_unit n s.arity] at h
    simpa only [List.replicate_succ, Nat.add_comm 1 (n + 1)] using! h

private theorem save_run (s : Frame) (last : Bool) (program : List CircuitEvalTM.Token) :
    RunsIn (ready (.saveProgram last) { s with program := program })
      (ready (.clearWidth last) { s with
        program := []
        collected := program.reverse.map Token.instruction ++ s.collected }) (program.length + 1) := by
  induction program generalizing s with
  | nil => exact one (save_end s last)
  | cons token program ih =>
    have h := thenRun (one (save_bit { s with program := program } last token))
      (ih { s with collected := .instruction token :: s.collected })
    simpa only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append, List.length_cons, Nat.add_comm 1 (program.length + 1)] using! h

private theorem clear_run (s : Frame) (last : Bool) (n : Nat) :
    RunsIn (ready (.clearWidth last) { s with width := List.replicate n () })
      (afterField last { s with width := [] }) (n + 1) := by
  induction n with
  | zero => exact one (clear_end s last)
  | succ n ih =>
    have h := thenRun (one (clear_bit { s with width := List.replicate n () } last)) ih
    simpa only [List.replicate_succ, Nat.add_comm 1 (n + 1)] using! h

private theorem reverse_run (s : Frame) (code : List Token) :
    RunsIn (ready .reverseOutput { s with collected := code })
      (config none { clear with accepted := true }
        { s with collected := [], output := code.reverse ++ s.output }) (code.length + 1) := by
  induction code generalizing s with
  | nil => exact one (reverse_end s)
  | cons token code ih =>
    have h := thenRun (one (reverse_bit { s with collected := code } token))
      (ih { s with output := token :: s.output })
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_comm 1 (code.length + 1)] using! h

private theorem start_compiler (last : Bool) (l : Loop) (n : Nat) (bits : List Bool) :
    RunsIn (ready (.copyArity last) { toLoop := { l with arity := List.replicate n () }, source := bits })
      (compilerImage last { l with arity := List.replicate n () } (FormulaCompilerTM.circuitStart n bits))
      (2 * n + 2) := by
  have hp := copy_run { toLoop := l, source := bits } last n
  have hr := restore_run { toLoop := { l with arity := [] }, source := bits, width := List.replicate n () } last n
  dsimp only at hp hr
  simp only [List.append_nil] at hp hr
  have h := thenRun hp hr
  have hb :
      ready (.compile last .countGates) {
        toLoop := { l with arity := List.replicate n () }
        source := bits
        width := List.replicate n ()
        pending := [.readOutput, .finishCircuit] } =
        compilerImage last { l with arity := List.replicate n () } (FormulaCompilerTM.circuitStart n bits) := by
    unfold ready config compilerImage compilerStores FormulaCompilerTM.circuitStart FormulaCompilerTM.ready
      FormulaCompilerTM.config
    congr
    funext k
    cases k with
    | header j | compiler j => cases j <;> rfl
    | arity | collected | output => rfl
  have ht : n + 1 + (n + 1) = 2 * n + 2 := by omega
  simpa only [hb, ht] using! h

private theorem run_field {n : Nat} (C : BooleanCircuit n) (last : Bool) (l : Loop) (suffix : List Bool) :
    RunsIn (ready (.copyArity last) {
        toLoop := { l with arity := List.replicate n () }
        source := ActualRankEncoding.encodeCircuit C ++ suffix })
      (afterField last {
        toLoop := { l with arity := List.replicate n (), collected := (fieldCode C).reverse ++ l.collected }
        source := suffix })
      (fieldTime C - 1) := by
  let current : Loop := { l with arity := List.replicate n () }
  let code := CircuitEvalTM.circuitCode C
  let frame : Frame := {
    toLoop := { current with collected := .boundary :: current.collected }
    source := suffix
    width := List.replicate (n + C.gateCount) () }
  have hstart := start_compiler last l n (ActualRankEncoding.encodeCircuit C ++ suffix)
  have hcomp := map_timed_run (compilerImage last current) (fun _ _ => compiler_step_lift last current)
    (FormulaCompilerTM.compile_circuit_prefix C suffix).1
  have hpass := one (after_circuit C last current suffix)
  have hsave := save_run frame last code
  have hclear := clear_run { frame with collected := code.reverse.map Token.instruction ++ frame.collected }
    last (n + C.gateCount)
  have h := thenRun (thenRun (thenRun (thenRun hstart hcomp) hpass) hsave) hclear
  have hcode : (fieldCode C).reverse ++ l.collected = code.reverse.map Token.instruction ++ .boundary :: l.collected := by
    simp [fieldCode, code, List.reverse_cons, List.map_reverse, List.append_assoc]
  have ht : 2 * n + 2 + FormulaCompilerTM.circuitCompileBudget n (ActualRankEncoding.encodeCircuit C).length + 1 +
      (code.length + 1) + (n + C.gateCount + 1) = fieldTime C - 1 := by
    unfold fieldTime
    dsimp only [code]
    omega
  simpa only [ht, hcode, frame, current] using! h

private theorem run_local {n : Nat} (C : BooleanCircuit n) (l : Loop) (suffix : List Bool) :
    RunsIn (ready .nextCircuit {
        toLoop := { l with arity := List.replicate n (), remaining := () :: l.remaining }
        source := ActualRankEncoding.encodeCircuit C ++ suffix })
      (ready .nextCircuit {
        toLoop := { l with arity := List.replicate (n + 1) (), collected := (fieldCode C).reverse ++ l.collected }
        source := suffix }) (fieldTime C) := by
  have h := thenRun (one (next_local {
    toLoop := { l with arity := List.replicate n () }
    source := ActualRankEncoding.encodeCircuit C ++ suffix })) (run_field C false l suffix)
  have ht : 1 + (fieldTime C - 1) = fieldTime C := by unfold fieldTime; omega
  simpa only [ht, afterField, Bool.false_eq_true, ite_false, List.replicate_succ] using! h

private theorem run_last {n : Nat} (C : BooleanCircuit n) (signs : List Bool) (collected : List Token)
    (suffix : List Bool) :
    RunsIn (ready .nextCircuit {
        arity := List.replicate n ()
        signs := signs
        collected := collected
        source := ActualRankEncoding.encodeCircuit C ++ suffix })
      (ready .reverseOutput {
        arity := List.replicate n ()
        signs := signs
        collected := (fieldCode C).reverse ++ collected
        source := suffix }) (fieldTime C) := by
  have h := thenRun (one (next_last {
    arity := List.replicate n ()
    signs := signs
    collected := collected
    source := ActualRankEncoding.encodeCircuit C ++ suffix }))
    (run_field C true { signs := signs, collected := collected } suffix)
  have ht : 1 + (fieldTime C - 1) = fieldTime C := by unfold fieldTime; omega
  simpa only [ht, afterField, ite_true] using! h

def localOrder {n : Nat} (k : Nat) (h : k ≤ n) : List (Fin n) :=
  (List.finRange k).map fun i => i.castLE h

theorem localOrder_succ {n : Nat} (k : Nat) (h : k + 1 ≤ n) :
    localOrder (k + 1) h = localOrder k (Nat.le_of_succ_le h) ++ [⟨k, h⟩] := by
  simp only [localOrder, List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
  rfl

theorem localOrder_all (n : Nat) : localOrder n (Nat.le_refl n) = List.finRange n := by
  change (List.finRange n).map id = List.finRange n
  exact List.map_id _

private theorem run_locals (I : ActualRankEncoding.Instance) (k : Nat) (hk : k ≤ I.queries) (more : Nat)
    (signs : List Bool) (collected : List Token) (suffix : List Bool) :
    let order := localOrder k hk
    RunsIn (ready .nextCircuit {
        remaining := List.replicate (k + more) ()
        signs := signs
        collected := collected
        source := order.flatMap (fun i => ActualRankEncoding.encodeCircuit (I.localCircuit i)) ++ suffix })
      (ready .nextCircuit {
        remaining := List.replicate more ()
        arity := List.replicate k ()
        signs := signs
        collected := (order.flatMap (fun i => fieldCode (I.localCircuit i))).reverse ++ collected
        source := suffix })
      (order.map (fun i => fieldTime (I.localCircuit i))).sum := by
  induction k generalizing more suffix with
  | zero => simpa only [localOrder, List.finRange_zero, List.map_nil, List.flatMap_nil, List.nil_append,
      List.reverse_nil, Nat.zero_add, List.sum_nil] using!
        (show RunsIn _ _ 0 from ⟨EvalsToInTime.refl machine.step _⟩)
  | succ k ih =>
    let hprev := Nat.le_of_succ_le hk
    let C := I.localCircuit ⟨k, hk⟩
    let earlier := (localOrder k hprev).flatMap (fun i => fieldCode (I.localCircuit i))
    have hp := ih hprev (more + 1) (ActualRankEncoding.encodeCircuit C ++ suffix)
    have hc := run_local C {
      remaining := List.replicate more ()
      signs := signs
      collected := earlier.reverse ++ collected } suffix
    have ht := thenRun hp hc
    dsimp only
    rw [localOrder_succ]
    have hcount : k + 1 + more = k + (more + 1) := by omega
    simpa only [hcount, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.reverse_append, List.append_assoc, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, earlier, C, hprev] using! ht

private theorem init_header (bits : List Bool) :
    initList machine bits = headerImage (initList RankHeaderTM.machine bits) := by
  unfold initList headerImage headerStores
  congr
  funext k
  cases k with
  | header j | compiler j => cases j <;> rfl
  | arity | collected | output => rfl

/-- Start from the raw instance word and compile every circuit in sequence.
The sign tables and the threshold suffix stay available to the rank checker. -/
theorem compile_header_body (bits : List Bool) (I : ActualRankEncoding.Instance)
    (signs thresholdBits : List Bool)
    (h : RankHeaderTM.readHeader bits = some ⟨I.queries, signs,
      ActualRankEncoding.encodeFields (fun i => ActualRankEncoding.encodeCircuit (I.localCircuit i)) ++
        ActualRankEncoding.encodeCircuit I.outputCircuit ++ thresholdBits⟩) :
    Nonempty (EvalsToInTime machine.step (initList machine bits)
      (some (final I signs thresholdBits)) (instanceTime I)) ∧ machine.step (final I signs thresholdBits) = none := by
  let body := ActualRankEncoding.encodeFields (fun i => ActualRankEncoding.encodeCircuit (I.localCircuit i)) ++
    ActualRankEncoding.encodeCircuit I.outputCircuit ++ thresholdBits
  let hdr : RankHeaderTM.Header := ⟨I.queries, signs, body⟩
  have hb : RankHeaderTM.readHeader bits = some hdr := h
  have hh := map_timed_run headerImage (fun _ _ => header_step_lift) (RankHeaderTM.read_header_success hb).1
  have hpass := one (after_header hdr)
  let locals := (List.finRange I.queries).flatMap (fun i => fieldCode (I.localCircuit i))
  have hl := run_locals I I.queries (Nat.le_refl _) 0 signs []
    (ActualRankEncoding.encodeCircuit I.outputCircuit ++ thresholdBits)
  dsimp only at hl
  simp only [localOrder_all, Nat.add_zero, List.append_nil] at hl
  have hl' :
      RunsIn (ready .nextCircuit {
          remaining := List.replicate I.queries ()
          signs := signs
          source := body })
        (ready .nextCircuit {
          arity := List.replicate I.queries ()
          signs := signs
          collected := locals.reverse
          source := ActualRankEncoding.encodeCircuit I.outputCircuit ++ thresholdBits })
        ((List.finRange I.queries).map (fun i => fieldTime (I.localCircuit i))).sum := by
    simpa only [body, ActualRankEncoding.encodeFields, List.append_assoc, locals] using! hl
  have hout := run_last I.outputCircuit signs locals.reverse thresholdBits
  have hrev := reverse_run { arity := List.replicate I.queries (), signs := signs, source := thresholdBits }
    ((fieldCode I.outputCircuit).reverse ++ locals.reverse)
  have h := thenRun (thenRun (thenRun (thenRun hh hpass) hl') hout) hrev
  have hcode : (fieldCode I.outputCircuit).reverse ++ locals.reverse = (instanceCode I).reverse := by
    simp only [instanceCode, List.reverse_append, locals]
  have hfinal : config none { clear with accepted := true }
      { arity := List.replicate I.queries (), signs := signs, source := thresholdBits, output := instanceCode I } =
      final I signs thresholdBits := by
    unfold config final
    congr
    funext k
    cases k with
    | header j | compiler j => cases j <;> rfl
    | arity | collected | output => rfl
  rw [init_header]
  refine ⟨?_, rfl⟩
  simpa only [hcode, List.reverse_reverse, List.length_reverse, List.append_nil, instanceTime, hdr, hfinal] using! h

theorem decoded_layout {bits : List Bool} {I : ActualRankEncoding.Instance}
    (h : ActualRankEncoding.readInstance bits = some I) :
    ∃ signs thresholdBits,
      RankHeaderTM.readHeader bits = some ⟨I.queries, signs,
        ActualRankEncoding.encodeFields (fun i => ActualRankEncoding.encodeCircuit (I.localCircuit i)) ++
          ActualRankEncoding.encodeCircuit I.outputCircuit ++ thresholdBits⟩ ∧
      ThresholdEncoding.readSigns I.queries signs = I.signs ∧
      ThresholdEncoding.readNat thresholdBits = I.threshold := by
  rw [← RankHeaderTM.read_with_header_eq] at h
  cases hh : RankHeaderTM.readHeader bits with
  | none => simp [RankHeaderTM.readWithHeader, hh] at h
  | some header =>
    cases hl : ActualRankEncoding.readFields
        (fun i : Fin header.queries => ActualRankEncoding.readCircuit i.val) header.circuits with
    | none => simp [RankHeaderTM.readWithHeader, hh, hl] at h
    | some locals =>
      obtain ⟨cs, afterLocals⟩ := locals
      cases ho : ActualRankEncoding.readCircuit header.queries afterLocals with
      | none => simp [RankHeaderTM.readWithHeader, hh, hl, ho] at h
      | some last =>
        obtain ⟨out, thresholdBits⟩ := last
        simp only [RankHeaderTM.readWithHeader, hh, hl, ho, bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        subst I
        have hs := ActualRankEncoding.readCircuitFields_prefix hl
        have ht := ActualRankEncoding.readCircuit_prefix ho
        refine ⟨header.signs, thresholdBits, ?_, rfl, rfl⟩
        apply congrArg some
        change (⟨header.queries, header.signs, header.circuits⟩ : RankHeaderTM.Header) =
          ⟨header.queries, header.signs, ActualRankEncoding.encodeFields
            (fun i => ActualRankEncoding.encodeCircuit (cs i)) ++ ActualRankEncoding.encodeCircuit out ++ thresholdBits⟩
        rw [hs, ht, List.append_assoc]

/-- The compiled programs agree with every circuit of a decoded instance.
The original sign bits and binary threshold stay on their own stacks. -/
theorem compile_decoded_instance {bits : List Bool} {I : ActualRankEncoding.Instance}
    (h : ActualRankEncoding.readInstance bits = some I) :
    ∃ signs thresholdBits,
      ThresholdEncoding.readSigns I.queries signs = I.signs ∧
      ThresholdEncoding.readNat thresholdBits = I.threshold ∧
      Nonempty (EvalsToInTime machine.step (initList machine bits)
        (some (final I signs thresholdBits)) (instanceTime I)) ∧
      machine.step (final I signs thresholdBits) = none := by
  obtain ⟨signs, thresholdBits, hraw, hsigns, hk⟩ := decoded_layout h
  exact ⟨signs, thresholdBits, hsigns, hk, compile_header_body bits I signs thresholdBits hraw⟩

/-- Rejection at the header propagates through the combined machine
without starting the circuit compiler. -/
theorem reject_bad_header {bits : List Bool} (h : RankHeaderTM.readHeader bits = none) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine bits) (some c) (7 * (bits.length + 1) + 1)) ∧
      machine.step c = none ∧ (show Register from c.var).accepted = false := by
  obtain ⟨stop, hrun, hstop, hrejected⟩ := RankHeaderTM.read_header_reject h
  have hl : stop.l = none := by
    cases stop with
    | mk l r s => cases l <;> simp [RankHeaderTM.machine, FinTM2.step, TM2.step] at hstop ⊢
  have hflag : (show RankHeaderTM.Register from stop.var).accepted = false := by
    cases he : (show RankHeaderTM.Register from stop.var).accepted <;> simp [RankHeaderTM.result, he] at hrejected ⊢
  let c : Cfg := ⟨none, clear, headerStores stop.stk⟩
  have hnext : machine.step (headerImage stop) = some c := by
    simp [machine, FinTM2.step, TM2.step, TM2.stepAux, headerImage, hl, Option.elim, instructions, hflag, c]
    rfl
  have hrun := map_timed_run headerImage (fun _ _ => header_step_lift) hrun
  exact ⟨c, init_header bits ▸ thenRun hrun (one hnext), rfl, rfl⟩

private theorem header_suffix_length {bits : List Bool} {hdr : RankHeaderTM.Header}
    (h : RankHeaderTM.readHeader bits = some hdr) : hdr.circuits.length ≤ bits.length := by
  unfold RankHeaderTM.readHeader at h
  cases hu : ThresholdEncoding.readUnary bits with
  | none => simp [hu] at h
  | some ans =>
    obtain ⟨n, rest⟩ := ans
    by_cases hr : 2 * (n * n) ≤ rest.length
    · simp only [hu, bind, Option.bind_some, hr, ite_true, Option.some.injEq] at h
      subst hdr
      change (rest.drop (2 * (n * n))).length ≤ bits.length
      rw [List.length_drop, ThresholdEncoding.readUnary_length hu]
      omega
    · simp [hu, hr] at h

private theorem field_time_le {n L : Nat} (C : BooleanCircuit n)
    (hn : n ≤ L) (hc : (ActualRankEncoding.encodeCircuit C).length ≤ L) :
    fieldTime C + (fieldCode C).length ≤ 64 * (L + 1) ^ 2 := by
  let size := (ActualRankEncoding.encodeCircuit C).length
  have hgate : C.gateCount ≤ size := by
    simp only [size, ActualRankEncoding.encodeCircuit, List.length_append, ThresholdEncoding.unary_length]
    omega
  have hnodes : C.formulaNodes ≤ size := ActualRankEncoding.circuit_nodes_le_encoding C
  have hs : size ≤ L := hc
  have hg : C.gateCount ≤ L := hgate.trans hs
  have hparse : (2 * (n + size) + 10) * (size + 1) ≤ (4 * L + 10) * (L + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have htokens : (n + size + 2) * (3 * size + 1) ≤ (2 * L + 2) * (3 * L + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hcompile : (n + C.gateCount + 2) * (3 * C.formulaNodes + 1) ≤ (2 * L + 2) * (3 * L + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  let x : Transcript n := fun _ => false
  have he := CircuitEvalTM.encoded_circuit_length C x
  have hcode : (CircuitEvalTM.circuitCode C).length ≤ (CircuitEvalTM.encodedCircuit C x).length := by
    simp only [CircuitEvalTM.encodedCircuit, List.length_append]
    omega
  have hp : (CircuitEvalTM.circuitCode C).length ≤ 5 * L + (2 * L + 2) * (3 * L + 1) := by omega
  have htime :
      (2 * n + 3) + ((2 * (n + size) + 10) * (size + 1) + 2 * n +
        (2 * n + (n + size + 2) * (3 * size + 1) + size + (n + size)) + 2) + 1 +
        ((CircuitEvalTM.circuitCode C).length + 1) + (n + C.gateCount + 1) +
        ((CircuitEvalTM.circuitCode C).length + 1) ≤ 64 * (L + 1) ^ 2 := by
    nlinarith only [hparse, htokens, hp, hn, hs, hg, Nat.zero_le L, Nat.zero_le (L ^ 2)]
  simpa only [fieldTime, fieldCode, List.length_cons, List.length_map, FormulaCompilerTM.circuitCompileBudget,
    FormulaCompilerTM.circuitParseBudget, FormulaCompilerTM.circuitTokenBudget, size] using! htime

private theorem sum_le_bound {α : Type} (xs : List α) (f : α → Nat) (B : Nat) (hf : ∀ x, f x ≤ B) :
    (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (xs.length * B)]
    exact Nat.add_le_add (hf x) ih

private theorem instance_time_le {bits : List Bool} {I : ActualRankEncoding.Instance}
    {signs thresholdBits : List Bool}
    (h : RankHeaderTM.readHeader bits = some ⟨I.queries, signs,
      ActualRankEncoding.encodeFields (fun i => ActualRankEncoding.encodeCircuit (I.localCircuit i)) ++
        ActualRankEncoding.encodeCircuit I.outputCircuit ++ thresholdBits⟩) :
    instanceTime I ≤ 80 * (bits.length + 1) ^ 3 := by
  let L := bits.length
  let B := 64 * (L + 1) ^ 2
  have hheader := (RankHeaderTM.read_header_success h).2
  change I.queries + 1 + 2 * (I.queries * I.queries) ≤ L at hheader
  have hsize := header_suffix_length h
  change (ActualRankEncoding.encodeFields (fun i => ActualRankEncoding.encodeCircuit (I.localCircuit i)) ++
    ActualRankEncoding.encodeCircuit I.outputCircuit ++ thresholdBits).length ≤ L at hsize
  simp only [List.length_append] at hsize
  have hn : I.queries ≤ L := by omega
  have ho : fieldTime I.outputCircuit + (fieldCode I.outputCircuit).length ≤ B :=
    field_time_le _ hn (by omega)
  have hl (i : Fin I.queries) : fieldTime (I.localCircuit i) + (fieldCode (I.localCircuit i)).length ≤ B := by
    apply field_time_le _ (by have := i.isLt; omega)
    have hbytes : (ActualRankEncoding.encodeCircuit (I.localCircuit i)).length ≤
        (ActualRankEncoding.encodeFields (fun j => ActualRankEncoding.encodeCircuit (I.localCircuit j))).length := by
      rw [ActualRankEncoding.encodeFields, List.length_flatMap]
      exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_finRange i))
    omega
  have hsum := sum_le_bound (List.finRange I.queries)
    (fun i => fieldTime (I.localCircuit i) + (fieldCode (I.localCircuit i)).length) B hl
  rw [List.length_finRange, List.sum_map_add] at hsum
  have hhead : RankHeaderTM.headerTime I.queries ≤ 7 * (L + 1) := by
    unfold RankHeaderTM.headerTime
    nlinarith only [hheader, Nat.zero_le (I.queries * I.queries)]
  have htotal : I.queries * B + B ≤ 64 * (L + 1) ^ 3 := by
    rw [← Nat.succ_mul]
    calc
      (I.queries + 1) * B ≤ (L + 1) * B := Nat.mul_le_mul_right _ (by omega)
      _ = 64 * (L + 1) ^ 3 := by dsimp only [B]; ring
  have hrest : 7 * (L + 1) + 2 ≤ 16 * (L + 1) ^ 3 := by
    nlinarith only [Nat.zero_le L, Nat.zero_le (L ^ 2), Nat.zero_le (L ^ 3)]
  change instanceTime I ≤ 80 * (L + 1) ^ 3
  unfold instanceTime instanceCode
  simp only [List.length_append, List.length_flatMap]
  omega

theorem compile_layout_cubic {bits : List Bool} (I : ActualRankEncoding.Instance) (signs thresholdBits : List Bool)
    (hraw : RankHeaderTM.readHeader bits = some ⟨I.queries, signs,
      ActualRankEncoding.encodeFields (fun i => ActualRankEncoding.encodeCircuit (I.localCircuit i)) ++
        ActualRankEncoding.encodeCircuit I.outputCircuit ++ thresholdBits⟩) :
    Nonempty (EvalsToInTime machine.step (initList machine bits)
      (some (final I signs thresholdBits)) (80 * (bits.length + 1) ^ 3)) ∧
    machine.step (final I signs thresholdBits) = none := by
  obtain ⟨⟨run⟩, halt⟩ := compile_header_body bits I signs thresholdBits hraw
  exact ⟨⟨⟨run.toEvalsTo, run.steps_le_m.trans (instance_time_le hraw)⟩⟩, halt⟩

/-- Whole-instance compilation has a uniform polynomial clock in the raw
input length on every input accepted by the original decoder. The sign
tape has exactly the two original square tables. -/
theorem compile_decoded_instance_with_tapes {bits : List Bool} {I : ActualRankEncoding.Instance}
    (h : ActualRankEncoding.readInstance bits = some I) :
    ∃ signs thresholdBits,
      signs.length = 2 * (I.queries * I.queries) ∧
      ThresholdEncoding.readSigns I.queries signs = I.signs ∧
      ThresholdEncoding.readNat thresholdBits = I.threshold ∧
      thresholdBits.length ≤ bits.length ∧
      Nonempty (EvalsToInTime machine.step (initList machine bits)
        (some (final I signs thresholdBits)) (80 * (bits.length + 1) ^ 3)) ∧
      machine.step (final I signs thresholdBits) = none := by
  obtain ⟨signs, thresholdBits, hraw, hsigns, hk⟩ := decoded_layout h
  have hlen := header_suffix_length hraw
  simp only [List.length_append] at hlen
  obtain ⟨run, halt⟩ := compile_layout_cubic I signs thresholdBits hraw
  exact ⟨signs, thresholdBits, RankHeaderTM.read_header_sign_length hraw, hsigns, hk,
    by omega, run, halt⟩

theorem compile_decoded_instance_cubic {bits : List Bool} {I : ActualRankEncoding.Instance}
    (h : ActualRankEncoding.readInstance bits = some I) :
    ∃ signs thresholdBits,
      ThresholdEncoding.readSigns I.queries signs = I.signs ∧
      ThresholdEncoding.readNat thresholdBits = I.threshold ∧
      Nonempty (EvalsToInTime machine.step (initList machine bits)
        (some (final I signs thresholdBits)) (80 * (bits.length + 1) ^ 3)) ∧
      machine.step (final I signs thresholdBits) = none := by
  obtain ⟨signs, thresholdBits, _, hsigns, hthreshold, _, run, halt⟩ := compile_decoded_instance_with_tapes h
  exact ⟨signs, thresholdBits, hsigns, hthreshold, run, halt⟩

/-- Both the compiled program length and its input width fit a polynomial
budget in the raw input length. -/
theorem decoded_program_bound {bits : List Bool} {I : ActualRankEncoding.Instance}
    (h : ActualRankEncoding.readInstance bits = some I) :
    I.queries + (instanceCode I).length + 1 ≤ 81 * (bits.length + 1) ^ 3 := by
  obtain ⟨signs, threshold, hraw, _, _⟩ := decoded_layout h
  have hheader := (RankHeaderTM.read_header_success hraw).2
  change I.queries + 1 + 2 * (I.queries * I.queries) ≤ bits.length at hheader
  have htime := instance_time_le hraw
  unfold instanceTime at htime
  have hP : bits.length ≤ (bits.length + 1) ^ 3 := by
    nlinarith only [Nat.zero_le bits.length, Nat.zero_le (bits.length ^ 2), Nat.zero_le (bits.length ^ 3)]
  omega

private theorem widen {a b : Cfg} {p q : Nat} (h : RunsIn a b p) (hp : p ≤ q) : RunsIn a b q := by
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans hp⟩⟩

private def RejectsIn (a : Cfg) (bound : Nat) : Prop :=
  ∃ c, RunsIn a c bound ∧ machine.step c = none ∧ (show Register from c.var).accepted = false

private theorem rejects_after {a b : Cfg} {p q r : Nat} (h : RunsIn a b p) (k : RejectsIn b q)
    (clock : p + q ≤ r) : RejectsIn a r := by
  obtain ⟨c, run, halt, flag⟩ := k
  exact ⟨c, widen (thenRun h run) clock, halt, flag⟩

private theorem reject_copied_field (last : Bool) (l : Loop) (n : Nat) (bits : List Bool)
    (h : ActualRankEncoding.readCircuit n bits = none) :
    RejectsIn (ready (.copyArity last) { toLoop := { l with arity := List.replicate n () }, source := bits })
      (2 * n + 2 + FormulaCompilerTM.circuitParseBudget n bits.length + 1) := by
  let current : Loop := { l with arity := List.replicate n () }
  obtain ⟨s, run⟩ := FormulaCompilerTM.reject_decoded_circuit h
  let stopped := FormulaCompilerTM.config none FormulaCompilerTM.clear s
  let rejected : Cfg := ⟨none, clear, compilerStores stopped.stk current⟩
  have lifted := map_timed_run (compilerImage last current) (fun _ _ => compiler_step_lift last current) run
  have halt : machine.step (compilerImage last current stopped) = some rejected := rfl
  exact ⟨rejected, thenRun (thenRun (start_compiler last l n bits) lifted) (one halt), rfl, rfl⟩

private def nextField (l : Loop) (n count : Nat) (bits : List Bool) : Cfg :=
  ready .nextCircuit {
    toLoop := { l with arity := List.replicate n (), remaining := List.replicate count () }
    source := bits }

private theorem reject_next_field (l : Loop) (n count L : Nat) (bits : List Bool)
    (h : ActualRankEncoding.readCircuit n bits = none) (hn : n ≤ L) (hs : bits.length ≤ L) :
    RejectsIn (nextField l n count bits) (64 * (L + 1) ^ 2) := by
  have parse : (2 * (n + bits.length) + 10) * (bits.length + 1) ≤ (4 * L + 10) * (L + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have bound : 1 + (2 * n + 2 + FormulaCompilerTM.circuitParseBudget n bits.length + 1) ≤
      64 * (L + 1) ^ 2 := by
    unfold FormulaCompilerTM.circuitParseBudget
    nlinarith only [parse, hn, Nat.zero_le L, Nat.zero_le (L ^ 2)]
  cases count with
  | zero =>
    let current : Loop := { l with remaining := [] }
    exact rejects_after (one (next_last { toLoop := { current with arity := List.replicate n () }, source := bits }))
      (reject_copied_field true current n bits h) bound
  | succ count =>
    let current : Loop := { l with remaining := List.replicate count () }
    exact rejects_after (one (next_local { toLoop := { current with arity := List.replicate n () }, source := bits }))
      (reject_copied_field false current n bits h) bound

/-- Local circuit fields can stop at the first decoding error, or return
the source boundary with the next width ready for the output circuit. -/
private theorem run_local_fields (count n L : Nat) (bits : List Bool)
    (width : Fin count → Nat) (hw : ∀ i, width i = n + i.val) (hW : n + count ≤ L)
    (hs : bits.length ≤ L) (l : Loop) :
    match ActualRankEncoding.readFields (fun i => ActualRankEncoding.readCircuit (width i)) bits with
    | none => RejectsIn (nextField l n count bits) (count * (64 * (L + 1) ^ 2))
    | some (_, suffix) =>
      suffix.length ≤ bits.length ∧ ∃ code, RunsIn (nextField l n count bits)
        (nextField { l with collected := code } (n + count) 0 suffix) (count * (64 * (L + 1) ^ 2)) := by
  let B := 64 * (L + 1) ^ 2
  induction count generalizing n bits l with
  | zero =>
    simp only [ActualRankEncoding.readFields.eq_1, Nat.add_zero, Nat.zero_mul]
    exact ⟨le_rfl, l.collected, ⟨EvalsToInTime.refl machine.step _⟩⟩
  | succ count ih =>
    have hwidth : width 0 = n := hw 0
    have htWidth (j : Fin count) : width j.succ = n + 1 + j.val := by
      rw [hw, Fin.val_succ]
      omega
    rw [ActualRankEncoding.readFields.eq_2]
    cases hc : ActualRankEncoding.readCircuit (width 0) bits with
    | none =>
      simp only [bind, Option.bind_none]
      have hbad : ActualRankEncoding.readCircuit n bits = none := hwidth ▸ hc
      exact rejects_after (⟨EvalsToInTime.refl machine.step _⟩ : RunsIn _ _ 0)
        (reject_next_field l n (count + 1) L bits hbad (by omega) hs)
        (by rw [Nat.zero_add]; exact Nat.le_mul_of_pos_left _ (by omega))
    | some out =>
      obtain ⟨C, rest⟩ := out
      have he := ActualRankEncoding.readCircuit_prefix hc
      have hl : bits.length = (ActualRankEncoding.encodeCircuit C).length + rest.length := by
        rw [he, List.length_append]
      let tail : Loop := { l with remaining := List.replicate count () }
      let next : Loop := { l with collected := (fieldCode C).reverse ++ l.collected }
      have first := run_local C tail rest
      have hrep : List.replicate (width 0) () = List.replicate n () := congrArg (fun t => List.replicate t ()) hwidth
      have hrepNext : List.replicate (width 0 + 1) () = List.replicate (n + 1) () :=
        congrArg (fun t => List.replicate (t + 1) ()) hwidth
      rw [← he, hrep, hrepNext] at first
      have budget : fieldTime C ≤ B := (Nat.le_add_right _ _).trans (field_time_le C (by omega) (by omega))
      have firstRun : RunsIn (nextField l n (count + 1) bits) (nextField next (n + 1) count rest) B := by
        have normalized := widen first budget
        simpa only [nextField, next, tail, List.replicate_succ] using normalized
      have remaining := ih (n + 1) rest (fun j => width j.succ) htWidth (by omega) (by omega) next
      cases hr : ActualRankEncoding.readFields (fun j => ActualRankEncoding.readCircuit (width j.succ)) rest with
      | none =>
        simp only [hr] at remaining
        simp only [hr, bind, Option.bind_some, Option.bind_none]
        exact rejects_after firstRun remaining (by
          change B + count * B ≤ (count + 1) * B
          rw [Nat.succ_mul, Nat.add_comm B])
      | some result =>
        obtain ⟨gates, suffix⟩ := result
        simp only [hr] at remaining
        simp only [hr, bind, Option.bind_some, Option.pure_def]
        obtain ⟨hlast, code, run⟩ := remaining
        have ht : B + count * B = (count + 1) * B := by rw [Nat.succ_mul]; omega
        refine ⟨by omega, code, ?_⟩
        simpa only [show 64 * (L + 1) ^ 2 = B from rfl, ht, next,
          show n + 1 + count = n + (count + 1) by omega] using
          thenRun firstRun run

private theorem reject_clock {q L : Nat} (h : q ≤ L) :
    7 * (L + 1) + 1 + (q + 1) * (64 * (L + 1) ^ 2) ≤ 80 * (L + 1) ^ 3 := by
  have hm : (q + 1) * (64 * (L + 1) ^ 2) ≤ 64 * (L + 1) ^ 3 := by
    calc
      _ ≤ (L + 1) * (64 * (L + 1) ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hh : 7 * (L + 1) + 1 ≤ 16 * (L + 1) ^ 3 := by
    nlinarith only [Nat.zero_le L, Nat.zero_le (L ^ 2), Nat.zero_le (L ^ 3)]
  omega

/-- A failed instance decode also halts within the whole-instance clock.
This includes an error in any local circuit or in the final output circuit. -/
theorem reject_decoded_instance_cubic {bits : List Bool} (h : ActualRankEncoding.readInstance bits = none) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine bits) (some c) (80 * (bits.length + 1) ^ 3)) ∧
      machine.step c = none ∧ (show Register from c.var).accepted = false := by
  let L := bits.length
  let B := 64 * (L + 1) ^ 2
  cases hh : RankHeaderTM.readHeader bits with
  | none =>
    obtain ⟨c, hr, halt, flag⟩ := reject_bad_header hh
    have hb : 7 * (L + 1) + 1 ≤ 80 * (L + 1) ^ 3 :=
      (Nat.le_add_right _ _).trans (reject_clock (q := 0) (Nat.zero_le L))
    exact ⟨c, widen hr hb, halt, flag⟩
  | some hdr =>
    let l : Loop := { signs := hdr.signs }
    let q := hdr.queries
    have ⟨headRun, headLen⟩ := RankHeaderTM.read_header_success hh
    have hhead : RankHeaderTM.headerTime q ≤ 7 * (L + 1) := by
      change q + 1 + 2 * (q * q) ≤ L at headLen
      unfold RankHeaderTM.headerTime
      nlinarith only [headLen, Nat.zero_le (q * q)]
    have hq : q ≤ L := by change q + 1 + 2 * (q * q) ≤ L at headLen; omega
    have sourceLen := header_suffix_length hh
    have headLift := map_timed_run headerImage (fun _ _ => header_step_lift) headRun
    have start : RunsIn (initList machine bits) (nextField l 0 q hdr.circuits) (7 * (L + 1) + 1) :=
      init_header bits ▸ thenRun (widen headLift hhead) (one (after_header hdr))
    have locals := run_local_fields q 0 L hdr.circuits (fun i => i.val) (by simp) (by simpa using hq)
      sourceLen l
    have budget := reject_clock hq
    cases hl : ActualRankEncoding.readFields (fun i : Fin q => ActualRankEncoding.readCircuit i.val) hdr.circuits with
    | none =>
      rw [hl] at locals
      refine rejects_after start locals (le_trans ?_ budget)
      change 7 * (L + 1) + 1 + q * B ≤ 7 * (L + 1) + 1 + (q + 1) * B
      rw [Nat.succ_mul q B, ← Nat.add_assoc]
      exact Nat.le_add_right _ _
    | some result =>
      obtain ⟨circuits, suffix⟩ := result
      rw [hl] at locals
      obtain ⟨hs, collected, run⟩ := locals
      have badOutput : ActualRankEncoding.readCircuit q suffix = none := by
        have hnone : RankHeaderTM.readWithHeader bits = none := (RankHeaderTM.read_with_header_eq bits).trans h
        cases ho : ActualRankEncoding.readCircuit q suffix with
        | none => rfl
        | some out =>
          obtain ⟨C, remaining⟩ := out
          dsimp only [q] at hl ho
          simp [RankHeaderTM.readWithHeader, hh, hl, ho] at hnone
      have rejected := reject_next_field { l with collected := collected } q 0 L suffix badOutput hq (hs.trans sourceLen)
      rw [Nat.zero_add] at run
      have beforeOutput := thenRun start run
      refine rejects_after beforeOutput rejected (le_trans ?_ budget)
      change 7 * (L + 1) + 1 + q * B + B ≤ 7 * (L + 1) + 1 + (q + 1) * B
      rw [Nat.succ_mul q B, Nat.add_assoc (7 * (L + 1) + 1)]

/-- The raw instance compiler halts on every input, and its acceptance
flag agrees with the original instance decoder. -/
theorem compile_instance_total (bits : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine bits) (some c) (80 * (bits.length + 1) ^ 3)) ∧
      machine.step c = none ∧ (show Register from c.var).accepted = (ActualRankEncoding.readInstance bits).isSome := by
  cases hd : ActualRankEncoding.readInstance bits with
  | none => exact reject_decoded_instance_cubic hd
  | some I =>
    obtain ⟨signs, threshold, _, _, run, halt⟩ := compile_decoded_instance_cubic hd
    exact ⟨final I signs threshold, run, halt, rfl⟩

end NPOracle.RankInstanceTM
