import Theoretical.Machines.Circuits.RawCircuitTMModel
import Theoretical.Machines.Circuits.FormulaCompilerTM
import Theoretical.Machines.Core.TimedMachine

namespace NPOracle.RawCircuitTM

open Turing StateTransition

private abbrev CompilerStacks := ∀ k, List (FormulaCompilerTM.Alphabet k)
private abbrev EvaluatorStacks := ∀ k, List (CircuitEvalTM.Alphabet k)
private abbrev CompilerCfg :=
  TM2.Cfg FormulaCompilerTM.Alphabet FormulaCompilerTM.Label FormulaCompilerTM.Register
private abbrev EvaluatorCfg := TM2.Cfg CircuitEvalTM.Alphabet CircuitEvalTM.Label CircuitEvalTM.Register

/-- The compiler can access its own stacks while the input wires remain in place. -/
private def compileStacks (c : CompilerStacks) (wires : List Bool) (k : Stack) : List (Alphabet k) :=
  match k with
  | .compiler j => c j
  | .wires => wires
  | .results | .displaced => []

private def compileCfg (c : CompilerCfg) (wires : List Bool) : Cfg :=
  ⟨some (c.l.elim .handoff Label.compile), { clear with compiler := c.var }, compileStacks c.stk wires⟩

/-- Both stages use the same program stack. The evaluator ignores the
compiler's other stacks, including the unread bits. -/
private def evalStacks (c : CompilerStacks) (e : EvaluatorStacks) (k : Stack) : List (Alphabet k) :=
  match k with
  | .compiler .program => e .program
  | .compiler j => c j
  | .wires => e .wires
  | .results => e .results
  | .displaced => e .displaced

private def evalCfg (c : CompilerCfg) (e : EvaluatorCfg) : Cfg :=
  ⟨some (e.l.elim .cleanupWires Label.evaluate),
    { clear with compiler := c.var, evaluator := e.var }, evalStacks c.stk e.stk⟩

private theorem compile_update (c : CompilerStacks) (wires : List Bool)
    (k : FormulaCompilerTM.Stack) (v : List (FormulaCompilerTM.Alphabet k)) :
    Function.update (compileStacks c wires) (.compiler k) v =
      compileStacks (Function.update c k v) wires := by
  funext j
  cases j with
  | compiler j =>
    by_cases hj : j = k
    · subst j
      simp [compileStacks]
    · have hh : Stack.compiler j ≠ Stack.compiler k := by simpa using hj
      simp [compileStacks, Function.update_of_ne hh, Function.update_of_ne hj]
  | wires | results | displaced => simp [compileStacks, Function.update]

private theorem compile_aux (wires : List Bool) (q : FormulaCompilerTM.Code)
    (reg : FormulaCompilerTM.Register) (c : CompilerStacks) :
    TM2.stepAux (liftCompiler q) { clear with compiler := reg } (compileStacks c wires) =
      compileCfg (TM2.stepAux q reg c) wires := by
  induction q generalizing reg c with
  | push k f q ih =>
    simp only [liftCompiler, TM2.stepAux, compile_update]
    exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [liftCompiler, TM2.stepAux, compile_update]
    exact ih _ _
  | load f q ih => exact ih _ _
  | branch f p q hp hq =>
    cases hf : f reg <;> simp [liftCompiler, TM2.stepAux, hf, hp, hq] <;> rfl
  | goto f => rfl
  | halt => rfl

private theorem compile_step_lift (wires : List Bool) {a b : CompilerCfg}
    (h : FormulaCompilerTM.machine.step a = some b) :
    machine.step (compileCfg a wires) = some (compileCfg b wires) := by
  cases a with
  | mk l reg c =>
    cases l with
    | none => cases h
    | some l =>
      change some (TM2.stepAux (FormulaCompilerTM.instructions l) reg c) = some b at h
      cases h
      change some (TM2.stepAux (liftCompiler (FormulaCompilerTM.instructions l)) _ _) = _
      exact congrArg some (compile_aux wires (FormulaCompilerTM.instructions l) reg c)

private theorem eval_push (c : CompilerStacks) (e : EvaluatorStacks)
    (k : CircuitEvalTM.Stack) (v : CircuitEvalTM.Alphabet k) :
    Function.update (evalStacks c e) (evalStack k)
        (cast (evalAlphabet k) v :: evalStacks c e (evalStack k)) =
      evalStacks c (Function.update e k (v :: e k)) := by
  funext j
  cases k <;> cases j with
  | compiler j => cases j <;> rfl
  | wires | results | displaced => rfl

private theorem eval_peek (c : CompilerStacks) (e : EvaluatorStacks) (k : CircuitEvalTM.Stack) :
    (evalStacks c e (evalStack k)).head?.map (cast (evalAlphabet k).symm) = (e k).head? := by
  cases k <;> change Option.map id _ = _ <;> simp <;> rfl

private theorem eval_pop (c : CompilerStacks) (e : EvaluatorStacks) (k : CircuitEvalTM.Stack) :
    Function.update (evalStacks c e) (evalStack k) (evalStacks c e (evalStack k)).tail =
      evalStacks c (Function.update e k (e k).tail) := by
  funext j
  cases k <;> cases j with
  | compiler j => cases j <;> rfl
  | wires | results | displaced => rfl

private theorem eval_aux (comp : CompilerCfg) (q : CircuitEvalTM.Code)
    (reg : CircuitEvalTM.Register) (e : EvaluatorStacks) :
    TM2.stepAux (liftEvaluator q) { clear with compiler := comp.var, evaluator := reg }
      (evalStacks comp.stk e) = evalCfg comp (TM2.stepAux q reg e) := by
  induction q generalizing reg e with
  | push k f q ih =>
    simp only [liftEvaluator, TM2.stepAux]
    exact (congrArg (TM2.stepAux (liftEvaluator q) _) (eval_push comp.stk e k (f reg))).trans (ih _ _)
  | peek k f q ih =>
    simp only [liftEvaluator, TM2.stepAux]
    exact (congrArg (fun b => TM2.stepAux (liftEvaluator q)
      { clear with compiler := comp.var, evaluator := f reg b } (evalStacks comp.stk e))
      (eval_peek comp.stk e k)).trans (ih _ _)
  | pop k f q ih =>
    simp only [liftEvaluator, TM2.stepAux]
    exact (congrArg₂ (fun b s => TM2.stepAux (liftEvaluator q)
      { clear with compiler := comp.var, evaluator := f reg b } s)
      (eval_peek comp.stk e k) (eval_pop comp.stk e k)).trans (ih _ _)
  | load f q ih => exact ih _ _
  | branch f p q hp hq =>
    cases hf : f reg <;> simp [liftEvaluator, TM2.stepAux, hf, hp, hq] <;> rfl
  | goto f => rfl
  | halt => rfl

private theorem eval_step_lift (comp : CompilerCfg) {a b : EvaluatorCfg}
    (h : CircuitEvalTM.machine.step a = some b) :
    machine.step (evalCfg comp a) = some (evalCfg comp b) := by
  cases a with
  | mk l reg e =>
    cases l with
    | none => cases h
    | some l =>
      change some (TM2.stepAux (CircuitEvalTM.instructions l) reg e) = some b at h
      cases h
      change some (TM2.stepAux (liftEvaluator (CircuitEvalTM.instructions l)) _ _) = _
      exact congrArg some (eval_aux comp (CircuitEvalTM.instructions l) reg e)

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

private def config (l : Option Label) (r : Register) (s : FormulaCompilerTM.Stacks)
    (wires results : List Bool) : Cfg :=
  ⟨l, r, fun k => match k with
    | .compiler j => (FormulaCompilerTM.config none FormulaCompilerTM.clear s).stk j
    | .wires => wires
    | .results => results
    | .displaced => []⟩

private def ready (l : Label) (s : FormulaCompilerTM.Stacks) (wires results : List Bool) : Cfg :=
  config (some l) clear s wires results

local macro "raw_step" : tactic =>
  `(tactic| simp [machine, config, ready, instructions, jump, readBit, loadInputBit, clear,
    FormulaCompilerTM.config, FinTM2.step, TM2.step, TM2.stepAux, Function.update] <;>
    congr <;> funext k <;> cases k with
    | compiler j => cases j <;> rfl
    | wires | results | displaced => rfl)

private theorem width_bit (s : FormulaCompilerTM.Stacks) :
    machine.step (ready .inputWidth { s with source := true :: s.source } [] []) =
      some (ready .inputWidth { s with width := () :: s.width } [] []) := by raw_step

private theorem width_end (s : FormulaCompilerTM.Stacks) :
    machine.step (ready .inputWidth { s with source := false :: s.source } [] []) =
      some (ready .inputBits s [] []) := by raw_step

private theorem input_bit (s : FormulaCompilerTM.Stacks) (wires : List Bool) (bit : Bool) :
    machine.step (ready .inputBits { s with source := bit :: s.source, width := () :: s.width } wires []) =
      some (ready .inputBits { s with scratch := () :: s.scratch } (bit :: wires) []) := by
  cases bit <;> raw_step

private theorem input_bits_end (s : FormulaCompilerTM.Stacks) (wires : List Bool) :
    machine.step (ready .inputBits { s with width := [] } wires []) =
      some (ready .restoreWidth { s with width := [] } wires []) := by raw_step

private theorem restore_bit (s : FormulaCompilerTM.Stacks) (wires : List Bool) :
    machine.step (ready .restoreWidth { s with scratch := () :: s.scratch } wires []) =
      some (ready .restoreWidth { s with width := () :: s.width } wires []) := by raw_step

private theorem restore_end (s : FormulaCompilerTM.Stacks) (wires : List Bool) :
    machine.step (ready .restoreWidth { s with scratch := [] } wires []) =
      some (ready (.compile .countGates)
        { s with scratch := [], pending := .readOutput :: .finishCircuit :: s.pending } wires []) := by
  raw_step

private theorem cleanup_wire (s : FormulaCompilerTM.Stacks) (r : Register) (wires results : List Bool) (b : Bool) :
    machine.step (config (some .cleanupWires) r s (b :: wires) results) =
      some (ready .cleanupWires s wires results) := by raw_step

private theorem cleanup_wires_end (s : FormulaCompilerTM.Stacks) (r : Register) (results : List Bool) :
    machine.step (config (some .cleanupWires) r s [] results) =
      some (ready .cleanupWidth s [] results) := by raw_step

private theorem cleanup_width (s : FormulaCompilerTM.Stacks) (results : List Bool) :
    machine.step (ready .cleanupWidth { s with width := () :: s.width } [] results) =
      some (ready .cleanupWidth s [] results) := by raw_step

private theorem cleanup_width_end (s : FormulaCompilerTM.Stacks) (results : List Bool) :
    machine.step (ready .cleanupWidth { s with width := [] } [] results) =
      some (config none clear { s with width := [] } [] results) := by raw_step

private theorem width_run (s : FormulaCompilerTM.Stacks) (k : Nat) :
    RunsIn (ready .inputWidth { s with source := ThresholdEncoding.unary k ++ s.source } [] [])
      (ready .inputBits { s with width := List.replicate k () ++ s.width } [] []) (k + 1) := by
  induction k generalizing s with
  | zero => exact one (width_end s)
  | succ k ih =>
    have h := thenRun (one (width_bit { s with source := ThresholdEncoding.unary k ++ s.source }))
      (ih { s with width := () :: s.width })
    have hrep : List.replicate k () ++ () :: s.width =
        List.replicate (k + 1) () ++ s.width := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    dsimp only at h
    rw [hrep] at h
    simpa only [ThresholdEncoding.unary, List.replicate_succ, List.cons_append,
      Nat.add_comm 1 (k + 1)] using! h

private theorem input_bits_run (s : FormulaCompilerTM.Stacks) (bits wires : List Bool) :
    RunsIn (ready .inputBits { s with source := bits ++ s.source, width := List.replicate bits.length () } wires [])
      (ready .restoreWidth { s with width := [], scratch := List.replicate bits.length () ++ s.scratch }
        (bits.reverse ++ wires) []) (bits.length + 1) := by
  induction bits generalizing s wires with
  | nil => exact one (input_bits_end s wires)
  | cons b bits ih =>
    have h := thenRun (one (input_bit
      { s with source := bits ++ s.source, width := List.replicate bits.length () } wires b))
      (ih { s with scratch := () :: s.scratch } (b :: wires))
    have hrep : List.replicate bits.length () ++ () :: s.scratch =
        List.replicate (bits.length + 1) () ++ s.scratch := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    dsimp only at h
    rw [hrep] at h
    simpa only [List.length_cons, List.replicate_succ, List.cons_append, List.reverse_cons,
      List.append_assoc, List.singleton_append, Nat.add_comm 1 (bits.length + 1)] using! h

private theorem restore_input_width (s : FormulaCompilerTM.Stacks) (wires : List Bool) (k : Nat) :
    RunsIn (ready .restoreWidth { s with scratch := List.replicate k () } wires [])
      (ready (.compile .countGates) { s with
        scratch := []
        width := List.replicate k () ++ s.width
        pending := .readOutput :: .finishCircuit :: s.pending } wires []) (k + 1) := by
  induction k generalizing s with
  | zero => exact one (restore_end s wires)
  | succ k ih =>
    have h := thenRun (one (restore_bit { s with scratch := List.replicate k () } wires))
      (ih { s with width := () :: s.width })
    have hrep : List.replicate k () ++ () :: s.width =
        List.replicate (k + 1) () ++ s.width := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    dsimp only at h
    rw [hrep] at h
    simpa only [List.replicate_succ, Nat.add_comm 1 (k + 1)] using! h

private theorem load_input {n : Nat} (x : Transcript n) (bits : List Bool) :
    RunsIn (initList machine (input x bits))
      (compileCfg (FormulaCompilerTM.circuitStart n bits) (CircuitEvalTM.wireStore x)) (3 * n + 3) := by
  have hstart : initList machine (input x bits) = ready .inputWidth { source := input x bits } [] [] := by
    unfold initList ready config
    congr
    funext k
    cases k with
    | compiler j => cases j <;> rfl
    | wires | results | displaced => rfl
  have hwidth := width_run { source := List.ofFn x ++ bits } n
  have hbits := input_bits_run { source := bits } (List.ofFn x) []
  have hrestore := restore_input_width { source := bits } (CircuitEvalTM.wireStore x) n
  dsimp only at hwidth hbits hrestore
  simp only [List.length_ofFn, List.append_nil] at hwidth hbits hrestore
  have h := thenRun (thenRun hwidth hbits) hrestore
  have ht : (n + 1) + (n + 1) + (n + 1) = 3 * n + 3 := by omega
  have hcompiled :
      ready (.compile .countGates) {
        source := bits
        width := List.replicate n ()
        pending := [.readOutput, .finishCircuit] } (CircuitEvalTM.wireStore x) [] =
        compileCfg (FormulaCompilerTM.circuitStart n bits) (CircuitEvalTM.wireStore x) := rfl
  rw [hstart]
  simpa only [input, List.append_assoc, ht, hcompiled] using! h

private theorem cleanup_wires (s : FormulaCompilerTM.Stacks) (r : Register) (wires results : List Bool) :
    RunsIn (config (some .cleanupWires) r s wires results)
      (ready .cleanupWidth s [] results) (wires.length + 1) := by
  induction wires generalizing r with
  | nil => exact one (cleanup_wires_end s r results)
  | cons b wires ih =>
    simpa only [List.length_cons, Nat.add_comm 1 (wires.length + 1)] using!
      thenRun (one (cleanup_wire s r wires results b)) (ih clear)

private theorem cleanup_counter (s : FormulaCompilerTM.Stacks) (results : List Bool) (k : Nat) :
    RunsIn (ready .cleanupWidth { s with width := List.replicate k () } [] results)
      (config none clear { s with width := [] } [] results) (k + 1) := by
  induction k with
  | zero => exact one (cleanup_width_end s results)
  | succ k ih =>
    simpa only [List.replicate_succ, Nat.add_comm 1 (k + 1)] using!
      thenRun (one (cleanup_width { s with width := List.replicate k () } results)) ih

private theorem handoff_step {n : Nat} (C : BooleanCircuit n) (x : Transcript n) (suffix : List Bool) :
    machine.step (compileCfg (FormulaCompilerTM.circuitFinal C suffix) (CircuitEvalTM.wireStore x)) =
      some (evalCfg (FormulaCompilerTM.circuitFinal C suffix) (CircuitEvalTM.circuitStart C x)) := by
  change (some { compileCfg (FormulaCompilerTM.circuitFinal C suffix) (CircuitEvalTM.wireStore x) with
      l := some (Label.evaluate CircuitEvalTM.Label.dispatch) } : Option Cfg) = _
  unfold compileCfg evalCfg
  dsimp only
  congr
  funext k
  cases k with
  | compiler j => cases j <;> rfl
  | wires | results | displaced => rfl

private theorem cleanup_run {n : Nat} (C : BooleanCircuit n) (x : Transcript n) (suffix : List Bool) :
    RunsIn (evalCfg (FormulaCompilerTM.circuitFinal C suffix) (CircuitEvalTM.circuitFinal C x))
      (result suffix (C.eval x)) (2 * (n + C.gateCount) + 2) := by
  let width := n + C.gateCount
  let wires := CircuitEvalTM.wireStore (C.values x C.gateCount le_rfl)
  let s : FormulaCompilerTM.Stacks := { source := suffix, width := List.replicate width () }
  let r : Register := { clear with compiler := { FormulaCompilerTM.clear with accepted := true } }
  have hw := cleanup_wires s r wires [C.eval x]
  have hc := cleanup_counter { source := suffix } [C.eval x] width
  have h := thenRun hw hc
  have hwlen : wires.length = width := by simp [wires, width]
  have heq : width + 1 + (width + 1) = 2 * width + 2 := by omega
  have hs : evalCfg (FormulaCompilerTM.circuitFinal C suffix) (CircuitEvalTM.circuitFinal C x) =
      config (some .cleanupWires) r s wires [C.eval x] := by
    unfold evalCfg config
    congr
    funext k
    cases k with
    | compiler j => cases j <;> rfl
    | wires | results | displaced => rfl
  have hf : config none clear { source := suffix } [] [C.eval x] = result suffix (C.eval x) := by
    unfold config result
    congr
    funext k
    cases k with
    | compiler j => cases j <;> rfl
    | wires | results | displaced => rfl
  rw [hwlen, heq] at h
  rw [hs, ← hf]
  exact h

/-- From a single input word the machine loads the input wires, compiles
one circuit field, evaluates the resulting code and clears its workspace.
The unconsumed suffix and the answer bit remain on their designated stacks. -/
theorem decode_and_evaluate {n : Nat} {bits suffix : List Bool} {C : BooleanCircuit n}
    (h : ActualRankEncoding.readCircuit n bits = some (C, suffix)) (x : Transcript n) :
    Nonempty (EvalsToInTime machine.step (initList machine (input x bits))
      (some (result suffix (C.eval x))) (timeBound C bits.length)) ∧
    machine.step (result suffix (C.eval x)) = none := by
  let wires := CircuitEvalTM.wireStore x
  let compiled := FormulaCompilerTM.circuitFinal C suffix
  have hinput := load_input x bits
  have hcompiler := map_timed_run (fun c => compileCfg c wires) (fun _ _ => compile_step_lift wires)
    (FormulaCompilerTM.compile_decoded_circuit h).1
  have hhandoff := one (handoff_step C x suffix)
  have hsolver := map_timed_run (evalCfg compiled) (fun _ _ => eval_step_lift compiled)
    (CircuitEvalTM.run_circuit C x).1
  have hcleanup := cleanup_run C x suffix
  exact ⟨thenRun (thenRun (thenRun (thenRun hinput hcompiler) hhandoff) hsolver) hcleanup, rfl⟩

/-- When the input ends at the circuit boundary, the initial and final
states are exactly the standard TM2 input and output configurations. -/
theorem raw_circuit_outputs {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    Nonempty (TM2OutputsInTime machine (input x (ActualRankEncoding.encodeCircuit C))
      (some [C.eval x]) (timeBound C (ActualRankEncoding.encodeCircuit C).length)) := by
  have h := ActualRankEncoding.readCircuit_encode C []
  simp only [List.append_nil] at h
  have hout : result [] (C.eval x) = haltList machine [C.eval x] := by
    unfold result haltList
    congr
    funext k
    cases k with
    | compiler j => cases j <;> rfl
    | wires | results | displaced => rfl
  have hr := (decode_and_evaluate h x).1
  rw [hout] at hr
  exact hr

private theorem input_time_bound {n : Nat} (C : BooleanCircuit n) (x : Transcript n)
    {bits suffix : List Bool} (h : ActualRankEncoding.readCircuit n bits = some (C, suffix)) :
    timeBound C bits.length ≤ 32 * ((input x bits).length + 1) ^ 2 := by
  let L := (input x bits).length
  let c := bits.length
  have hlen : L = 2 * n + c + 1 := by
    simp only [L, c, input, List.length_append, List.length_ofFn, ThresholdEncoding.unary_length]
    omega
  have hc : (ActualRankEncoding.encodeCircuit C).length ≤ c := by
    dsimp only [c]
    rw [ActualRankEncoding.readCircuit_prefix h, List.length_append]
    omega
  have hg : C.gateCount ≤ (ActualRankEncoding.encodeCircuit C).length := by
    simp only [ActualRankEncoding.encodeCircuit, ThresholdEncoding.unary_length, List.length_append]
    omega
  have hn := ActualRankEncoding.circuit_nodes_le_encoding C
  have hparse : (2 * (n + c) + 10) * (c + 1) ≤ (2 * L + 10) * (L + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have htokens : (n + c + 2) * (3 * c + 1) ≤ (L + 2) * (3 * L + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have heval : (2 * (n + C.gateCount) + 3) * (3 * C.formulaNodes) ≤ (2 * L + 3) * (3 * L) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hwidth : n + C.gateCount ≤ L := by omega
  have hraw : n + c ≤ L := by omega
  have hgL : C.gateCount ≤ L := by omega
  have hcL : c ≤ L := by omega
  have hnL : n ≤ L := by omega
  change timeBound C c ≤ 32 * (L + 1) ^ 2
  unfold timeBound FormulaCompilerTM.circuitCompileBudget FormulaCompilerTM.circuitParseBudget
    FormulaCompilerTM.circuitTokenBudget CircuitEvalTM.circuitTime
  nlinarith only [hparse, htokens, heval, hwidth, hraw, hgL, hcL, hnL, Nat.zero_le L, Nat.zero_le (L ^ 2)]

/-- A successful circuit-field run takes quadratic time in the complete
input word even when it leaves a suffix for a caller. -/
theorem decode_and_evaluate_quadratic {n : Nat} {bits suffix : List Bool} {C : BooleanCircuit n}
    (h : ActualRankEncoding.readCircuit n bits = some (C, suffix)) (x : Transcript n) :
    Nonempty (EvalsToInTime machine.step (initList machine (input x bits))
      (some (result suffix (C.eval x))) (32 * ((input x bits).length + 1) ^ 2)) ∧
    machine.step (result suffix (C.eval x)) = none := by
  obtain ⟨⟨hr⟩, hhalt⟩ := decode_and_evaluate h x
  exact ⟨⟨⟨hr.toEvalsTo, hr.steps_le_m.trans (input_time_bound C x h)⟩⟩, hhalt⟩

/-- A malformed circuit body halts after input loading and the rejecting
compiler run. The evaluator is never entered, so the result stack is empty. -/
theorem reject_malformed_body {n : Nat} {bits : List Bool} (h : ActualRankEncoding.readCircuit n bits = none)
    (x : Transcript n) :
    ∃ finish : Cfg, finish.l = none ∧ finish.stk .results = [] ∧
      Nonempty (EvalsToInTime machine.step (initList machine (input x bits)) (some finish)
        (3 * n + 3 + FormulaCompilerTM.circuitParseBudget n bits.length + 1)) := by
  obtain ⟨s, rejected⟩ := FormulaCompilerTM.reject_decoded_circuit h
  let wires := CircuitEvalTM.wireStore x
  let failed := compileCfg (FormulaCompilerTM.config none FormulaCompilerTM.clear s) wires
  let finish : Cfg := { failed with l := none }
  have load := load_input x bits
  have compile := map_timed_run (fun c => compileCfg c wires) (fun _ _ => compile_step_lift wires) rejected
  have handoff : machine.step failed = some finish := rfl
  exact ⟨finish, rfl, rfl, thenRun (thenRun load compile) (one handoff)⟩

/-- A quadratic bound in the input length for the same single finite TM2,
using its standard entry point and single-bit output. -/
theorem raw_circuit_quadratic {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    Nonempty (TM2OutputsInTime machine (input x (ActualRankEncoding.encodeCircuit C))
      (some [C.eval x]) (32 * ((input x (ActualRankEncoding.encodeCircuit C)).length + 1) ^ 2)) := by
  have h := ActualRankEncoding.readCircuit_encode C []
  simp only [List.append_nil] at h
  obtain ⟨hr⟩ := raw_circuit_outputs C x
  exact ⟨⟨hr.toEvalsTo, hr.steps_le_m.trans (input_time_bound C x h)⟩⟩

end NPOracle.RawCircuitTM
